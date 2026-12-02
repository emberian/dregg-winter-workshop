//! Zero-knowledge mode of the spine.
//!
//! The plain spine ([`crate::spine`]) commits the table with `BinPcs` and lets every coprocessor
//! reveal its sumcheck messages and its claim values, all functions of the witness. Here:
//!
//! * **Commitments.** The table is `data ‖ blinding`: the coprocessors' segments in the low half,
//!   uniform bits in the high half (the table's top variable), committed with the hiding
//!   [`dsig_binfield::zk_bitpcs`]. Every sumcheck mask of the whole proof is drawn before the
//!   first challenge, stored in one [`MaskBank`] and committed with [`dsig_binfield::zk_pcs`].
//! * **Coprocessors** ([`ZkCoProver`] / [`ZkCoVerifier`]) run masked sumchecks
//!   ([`dsig_binfield::zk_sumcheck`]) with the masks the spine hands them, return the mask
//!   values their verifiers read ([`MaskQueries`]), and return claims at points whose
//!   **blinding** coordinates hide the claim value: a [`ZkClaim`] names the coordinate that selects
//!   its blinding bits and the coordinates whose `eq` values must span `GF(2^320)` over `GF(2)`.
//!   Segment-blinded claims are hidden by their segment's own blinding rows; table-blinded claims
//!   by the table's high half, jointly with the final opening's lanes.
//! * **One opening.** All claims are batched by a masked sumcheck of `Σ_x m(x) W(x)`,
//!   `W = Σ_i η^i eq(z_i, ·)`, to one point `ρ` (uniform, its top coordinate included), opened
//!   with `zk_bitpcs`; all mask queries are opened with one `zk_pcs` opening.
//!
//! **Checks.** Every blinding condition is decided at run time and failure rejects, so the
//! unproved span bound costs completeness and never hiding: per segment-blinded claim, its
//! blinding coordinate is nonzero and its span coordinates' `eq` values have `GF(2)`-rank 320, and
//! segment-blinded claims read pairwise disjoint sub-cubes of blinding bits, whose fixed
//! coordinates must be bits (a second evaluation of the same blinding bits would reveal a second
//! linear view of the data under them); for the table-blinded claims
//! and the lanes jointly, the joint rank condition of [`table_blinding_holds`]. The verifier
//! accepts only the commitments bound before the first challenge.
//!
//! **Lean.** `Dsig.Crypto.ZkSpine.spine_simulator` composes the masked sumchecks' simulators
//! (`Dsig.Crypto.ZkSumcheckChar2`), a joint flip of the random bits and the two openings'
//! (`Dsig.Crypto.ZkBaseFold`) into one coin bijection for a whole spine proof. That is honest-verifier
//! zero knowledge in the interactive model with ideal commitments and fixed coins:
//! - `Dsig.Crypto.ZkSpine.jointSpans_of_checked_regions` derives `JointSpans` from the run-time
//!   region and table-blinding checks above;
//! - `Dsig.Crypto.PadsInterpolation.novelBaseFold_right_inverse` discharges Diamond's Lemma 4.4
//!   for the Lin–Chung–Han novel basis on the affine domain (`spine_simulator_of_checked_novel`);
//! - each coprocessor's completeness supplies the round-polynomial consistency hypothesis.
//!
//! The salted Merkle layer and Fiat–Shamir are not modelled.

use dsig_binfield::poly::{StreamingEq, eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::zk_bitpcs::{self, LANE_VARS, ZkBitCommitment, ZkBitParams, ZkBitProof, ZkBitState};
use dsig_binfield::zk_masks::{MaskBank, MaskLayout, SparseQuery, sumcheck_queries};
use dsig_binfield::zk_pcs::{self, Query, Weight, ZkCommitment, ZkPcsParams, ZkPcsProof, ZkProverState};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::keccak::DIGEST_BYTES;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::layout::Layout;

const LABEL_STATEMENT: &[u8] = b"dsig-spine/zk/statement";
const LABEL_ROOTS: &[u8] = b"dsig-spine/zk/roots";
const LABEL_RUN: &[u8] = b"dsig-spine/zk/coprocessor";
const LABEL_BATCH: &[u8] = b"dsig-spine/zk/batch";
const LABEL_MU: &[u8] = b"dsig-spine/zk/mu";

/// How a claim's value is hidden.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Blinding {
    /// By blinding bits that only this claim reads: `point[coord]` selects them, and the `eq`
    /// values of `point[span]` must span `GF(2^320)`.
    Segment { coord: usize, span: core::ops::Range<usize> },
    /// By the table's high half, jointly with the final opening's lanes.
    Table,
}

/// `m~(point) = value` on the whole table (`point.len() = data vars + 1`), with how it is hidden.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkClaim {
    pub point: Vec<BinExt>,
    pub value: BinExt,
    pub blind: Blinding,
}

/// The prover's view of the table: the data layout and the whole table's words (data half,
/// then blinding half).
pub struct ZkBits<'a> {
    pub layout: &'a Layout,
    pub words: &'a [u64],
}

impl ZkBits<'_> {
    pub fn bit(&self, position: usize) -> bool {
        (self.words[position / 64] >> (position % 64)) & 1 == 1
    }

    /// Variables of the whole table.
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
pub enum ZkSpineError<E> {
    TableSize,
    ClaimShape,
    /// The opening's commitments are not the ones bound before the first challenge.
    Commitment,
    /// Two segment-blinded claims read the same blinding region.
    BlindingReused,
    /// A claim's blinding condition fails at its point.
    Blinding,
    /// The coprocessor used a different number of masks or queries than it declared.
    Masks,
    Batch,
    Bit(zk_bitpcs::ZkBitError),
    Pcs(dsig_binfield::BinPcsError),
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

/// The joint condition for the table-blinded claims at `points` and the lanes of the final
/// opening at `rho`. The high half's bits for lane `u` sit at `(u, y, 1)`; the lanes are each
/// hidden by their own bits (`zk_bitpcs::blinding_spans(rho)`), and the table-blinded claims are
/// absorbed by lane 0's bits jointly with lane 0: the vectors
/// `(eq(rho', y), eq(z'_1, y), …, eq(z'_t, y))` over lane 0's `y` must have full rank `320 (t+1)`,
/// and every claim must give lane 0 and the high half nonzero weight.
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

/// The blinding region a segment-blinded claim reads, as a sub-cube: every coordinate outside
/// the span is fixed (the blinding coordinate to `1`, the others to the claim point's value there,
/// which must be a bit). `None` for a table-blinded claim; `Err` if the blinding coordinate or
/// span is out of bounds, empty/inverted, or overlapping, or if a fixed coordinate is not a bit.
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
        Blinding::Table => Ok(None),
    }
}

/// Two sub-cubes share a point iff no coordinate is fixed to different bits in them.
fn overlap(a: &[(usize, bool)], b: &[(usize, bool)]) -> bool {
    a.iter().all(|&(i, x)| b.iter().all(|&(j, y)| i != j || x == y))
}

/// The segment-blinded claims, among `earlier` and `claims` together:
///
/// * each fixes the table's top coordinate to `0`, so it gives the blinding half (the lanes' and
///   the table-blinded claims' random bits) no weight;
/// * claims with the same region form a group, and a group's `eq(point[span], .)` vectors, stacked,
///   have full joint rank `320 t` for `t` claims ([`group_blinding_holds`]): several claims on one
///   column at different points (Twist's `wa` and `inc`) reveal `t` independent views of the
///   column's random bits;
/// * no claim gives weight to another group's region: the sub-cube of positions a claim weighs
///   (its *support*, every coordinate outside its span and blinding coordinate fixed to the point's
///   bit there) is disjoint from every other group's region. Disjoint regions alone do not suffice:
///   claim `i` can weigh claim `j`'s region and so read two linear views of those bits.
///
/// The argument below takes as given that every declared region holds uniform bits that the
/// honest prover drew for it and that no relation reads: a coprocessor's `fill` must make it so
/// (`tests/zk_regions.rs` checks it for the gate circuit and Twist). A region that held data
/// would hide nothing, whatever these checks say.
///
/// With [`segment_blinding_holds`] for each claim and [`table_blinding_holds`] for the lanes and
/// the table-blinded claims, the random bits can then be solved in order: each group's region for
/// its own claims, then the blinding half for the lanes and table-blinded claims (which weigh the
/// segment regions only through values already fixed). That is the joint condition
/// `Dsig.Crypto.ZkSpine.JointSpans`, mechanised by `Dsig.Crypto.ZkSpine.jointSpans_of_checked_regions`
/// (the check here is stricter than needed: an acyclic pattern of one claim weighing another's
/// region would also suffice).
/// A coprocessor that reveals further linear views of a region's bits besides its claims (Twist's
/// `v` reads the increment column's) must check their joint rank itself.
fn check_regions<E>(earlier: &[ZkClaim], claims: &[ZkClaim]) -> Result<(), ZkSpineError<E>> {
    // (region, support, the claims' points restricted to the span)
    let mut groups: Vec<(Vec<(usize, bool)>, Vec<(usize, bool)>, Vec<Vec<BinExt>>)> = Vec::new();
    for c in earlier.iter().chain(claims) {
        let Some(r) = region(c).map_err(|_| ZkSpineError::Blinding)? else { continue };
        let Blinding::Segment { span, .. } = &c.blind else { continue };
        if c.point.is_empty() || !r.contains(&(c.point.len() - 1, false)) {
            return Err(ZkSpineError::Blinding);
        }
        let support = r[1..].to_vec();
        let local = c.point[span.clone()].to_vec();
        if let Some(g) = groups.iter_mut().find(|g| g.0 == r) {
            g.2.push(local);
            if !group_blinding_holds(&g.2) {
                return Err(ZkSpineError::BlindingReused);
            }
            continue;
        }
        if groups.iter().any(|(q, s, _)| overlap(&support, q) || overlap(s, &r)) {
            return Err(ZkSpineError::BlindingReused);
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

fn check_claims<E>(claims: &[ZkClaim], table_vars: usize) -> Result<(), ZkSpineError<E>> {
    for c in claims {
        if c.point.len() != table_vars {
            return Err(ZkSpineError::ClaimShape);
        }
        if let Blinding::Segment { coord, span } = &c.blind
            && !segment_blinding_holds(&c.point, *coord, span)
        {
            return Err(ZkSpineError::Blinding);
        }
    }
    Ok(())
}

/// The masked batching sumcheck's witness: `m · W` over the table. Round 0 reads packed bit words
/// directly and streams `W` from factored `StreamingEq` blocks (`<= 80 KiB` per claim), so neither
/// `m` nor `W` ever allocates a `2^n`-element `Vec<BinExt>`.
enum BatchM<'a> {
    Bits(&'a [u64]),
    Folded(Vec<BinExt>),
}

enum BatchW {
    /// Round 0 streaming form: `(eta^i, z_{i,0}, StreamingEq(z_i[1..]))` per claim, `half = 2^(n-1)`.
    Streaming { half: usize, streams: Vec<(BinExt, BinExt, StreamingEq)> },
    Folded(Vec<BinExt>),
}

struct BatchOracle<'a> {
    m: BatchM<'a>,
    w: BatchW,
}

impl<'a> BatchOracle<'a> {
    fn new(words: &'a [u64], claims: &[ZkClaim], eta: BinExt) -> Self {
        let n = claims[0].point.len();
        assert!(n >= 1);
        let half = 1usize << (n - 1);
        let mut pow = BinExt::ONE;
        let mut streams = Vec::with_capacity(claims.len());
        for c in claims {
            streams.push((pow, c.point[0], StreamingEq::new(&c.point[1..])));
            pow *= eta;
        }
        Self { m: BatchM::Bits(words), w: BatchW::Streaming { half, streams } }
    }
}

impl RoundOracle for BatchOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        assert_eq!(degree, 2);
        let x2 = <BinExt as dsig_field::Field>::domain_node(2);
        let one_plus_x2 = BinExt::ONE ^ x2;
        let (e0, e1, e2) = match (&self.m, &self.w) {
            (BatchM::Bits(words), BatchW::Streaming { half, streams }) => {
                let lo_len = streams[0].2.lo_len();
                let n_blocks = *half / lo_len;
                par::fold_range(
                    n_blocks,
                    1,
                    || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                    |(mut a0, mut a1, mut a2), blk| {
                        let mut w0 = [BinExt::ZERO; 1024];
                        let mut w1 = [BinExt::ZERO; 1024];
                        for (pow, z0, stream) in streams {
                            let s = *pow * stream.block_scale(blk);
                            if s == BinExt::ZERO {
                                continue;
                            }
                            let s0 = s * (BinExt::ONE ^ *z0);
                            let s1 = s * *z0;
                            let lo_tab = stream.lo_table();
                            for k in 0..lo_len {
                                let e = lo_tab[k];
                                w0[k] ^= s0 * e;
                                w1[k] ^= s1 * e;
                            }
                        }
                        let base = blk * lo_len;
                        for k in 0..lo_len {
                            let j = base + k;
                            let b0 = (words[j / 32] >> (2 * (j % 32))) & 1 == 1;
                            let b1 = (words[j / 32] >> (2 * (j % 32) + 1)) & 1 == 1;
                            let (wv0, wv1) = (w0[k], w1[k]);
                            if b0 {
                                a0 += wv0;
                            }
                            if b1 {
                                a1 += wv1;
                            }
                            let m2 = match (b0, b1) {
                                (false, false) => BinExt::ZERO,
                                (true, false) => one_plus_x2,
                                (false, true) => x2,
                                (true, true) => BinExt::ONE,
                            };
                            if m2 != BinExt::ZERO {
                                a2 += m2 * (wv0 + x2 * (wv1 + wv0));
                            }
                        }
                        (a0, a1, a2)
                    },
                    |(x0, x1, x2), (y0, y1, y2)| (x0 + y0, x1 + y1, x2 + y2),
                )
            }
            (BatchM::Folded(m), BatchW::Folded(w)) => par::fold_range(
                w.len() / 2,
                1 << 12,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(mut a0, mut a1, mut a2), j| {
                    let (m0, m1, w0, w1) = (m[2 * j], m[2 * j + 1], w[2 * j], w[2 * j + 1]);
                    a0 += m0 * w0;
                    a1 += m1 * w1;
                    a2 += (m0 + x2 * (m1 + m0)) * (w0 + x2 * (w1 + w0));
                    (a0, a1, a2)
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 + y0, x1 + y1, x2 + y2),
            ),
            _ => unreachable!("m and w transition from round 0 to folded in lockstep"),
        };
        vec![e0, e1, e2]
    }

    fn bind(&mut self, r: BinExt) {
        let half = match &self.w {
            BatchW::Streaming { half, .. } => *half,
            BatchW::Folded(w) => w.len() / 2,
        };
        match &mut self.m {
            BatchM::Bits(words) => {
                let one_plus_r = BinExt::ONE ^ r;
                let next = par::map_range(half, 1 << 12, |j| {
                    let b0 = (words[j / 32] >> (2 * (j % 32))) & 1 == 1;
                    let b1 = (words[j / 32] >> (2 * (j % 32) + 1)) & 1 == 1;
                    match (b0, b1) {
                        (false, false) => BinExt::ZERO,
                        (true, false) => one_plus_r,
                        (false, true) => r,
                        (true, true) => BinExt::ONE,
                    }
                });
                self.m = BatchM::Folded(next);
            }
            BatchM::Folded(m) => {
                *m = fold(m, r);
            }
        }
        match &mut self.w {
            BatchW::Streaming { half, streams } => {
                let mut next = vec![BinExt::ZERO; *half];
                for (pow, z0, stream) in streams.iter() {
                    // In characteristic 2, `eq(z0, r) = 1 ^ z0 ^ r`.
                    let scale = *pow * (BinExt::ONE ^ *z0 ^ r);
                    stream.accumulate_scaled(&mut next, scale);
                }
                self.w = BatchW::Folded(next);
            }
            BatchW::Folded(w) => {
                *w = fold(w, r);
            }
        }
    }
}

fn batch_value(claims: &[ZkClaim], eta: BinExt) -> BinExt {
    claims.iter().rev().fold(BinExt::ZERO, |acc, claim| acc * eta + claim.value)
}

fn sparse_mask_queries(queries: &[SparseQuery], bank_vars: usize) -> Option<Vec<Query<'static>>> {
    let limit = 1usize << bank_vars;
    queries
        .iter()
        .map(|q| {
            if q.terms.iter().any(|&(slot, _)| slot >= limit) {
                return None;
            }
            Some((Weight::sparse(q.terms.iter().copied()), q.value))
        })
        .collect()
}

/// The proof's opening part.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkOpening {
    pub table: ZkBitCommitment,
    pub masks: ZkCommitment,
    pub batch: ZkSumcheckProof,
    pub mu: BinExt,
    pub bit: ZkBitProof,
    pub mask_opening: ZkPcsProof,
}

impl ZkOpening {
    const WIRE_TAG: &'static [u8; 4] = b"ZKO1";

    pub fn byte_len(&self) -> usize {
        Self::WIRE_TAG.len()
            + 2 * DIGEST_BYTES
            + BIN_EXT_BYTES
            + 8
            + self.batch.byte_len()
            + 8
            + self.bit.byte_len()
            + 8
            + self.mask_opening.byte_len()
    }

    /// Canonical bounded little-endian encoding of a zero-knowledge spine opening.
    pub fn to_bytes(&self) -> Vec<u8> {
        let batch_bytes = self.batch.to_bytes();
        let bit_bytes = self.bit.to_bytes();
        let mask_bytes = self.mask_opening.to_bytes();
        let mut out = Vec::with_capacity(
            Self::WIRE_TAG.len()
                + 2 * DIGEST_BYTES
                + BIN_EXT_BYTES
                + 24
                + batch_bytes.len()
                + bit_bytes.len()
                + mask_bytes.len(),
        );
        out.extend_from_slice(Self::WIRE_TAG);
        out.extend_from_slice(&self.table.0.root);
        out.extend_from_slice(&self.masks.root);
        out.extend_from_slice(&self.mu.to_bytes());
        for sub in [&batch_bytes, &bit_bytes, &mask_bytes] {
            out.extend_from_slice(&(sub.len() as u64).to_le_bytes());
            out.extend_from_slice(sub);
        }
        out
    }

    /// Decode one complete zero-knowledge spine opening, checking every length prefix against
    /// remaining wire bytes before decoding or allocating.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        fn take<'a>(inp: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = inp.split_at_checked(n)?;
            *inp = tail;
            Some(head)
        }
        fn take_sub<'a>(inp: &mut &'a [u8]) -> Option<&'a [u8]> {
            let len = usize::try_from(u64::from_le_bytes(take(inp, 8)?.try_into().ok()?)).ok()?;
            take(inp, len)
        }
        let mut input = bytes.strip_prefix(Self::WIRE_TAG.as_slice())?;
        let table = ZkBitCommitment(ZkCommitment { root: take(&mut input, DIGEST_BYTES)?.try_into().ok()? });
        let masks = ZkCommitment { root: take(&mut input, DIGEST_BYTES)?.try_into().ok()? };
        let mu = BinExt::from_bytes(take(&mut input, BIN_EXT_BYTES)?.try_into().ok()?);
        let batch = ZkSumcheckProof::from_bytes(take_sub(&mut input)?)?;
        let bit = ZkBitProof::from_bytes(take_sub(&mut input)?)?;
        let mask_opening = ZkPcsProof::from_bytes(take_sub(&mut input)?)?;
        input.is_empty().then_some(Self { table, masks, batch, mu, bit, mask_opening })
    }
}

/// Mask-bank size for a list of coprocessor mask shapes plus the batching sumcheck.
fn bank_vars(shapes: &[Vec<Vec<usize>>], table_vars: usize) -> usize {
    let mut slots: usize = shapes.iter().flatten().flatten().map(|d| d + 1).sum();
    slots += 3 * table_vars;
    // zk_pcs needs room for its pads.
    let mut v = slots.next_power_of_two().trailing_zeros() as usize;
    while ZkPcsParams::qrom_128(v).is_err() {
        v += 1;
    }
    v
}

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

pub struct ZkSpineProver {
    layout: Layout,
    words: Vec<u64>,
    bit: ZkBitState,
    bank: MaskBank,
    bank_state: ZkProverState,
    bank_commitment: ZkCommitment,
    bank_vars: usize,
    masks: Vec<Vec<(Char2Mask, MaskLayout)>>,
    batch_mask: (Char2Mask, MaskLayout),
    next: usize,
    claims: Vec<ZkClaim>,
    queries: Vec<(MaskLayout, MaskQueries)>,
}

impl ZkSpineProver {
    /// Commit the data half `data` (`layout.words()` words), a uniform blinding half, and every
    /// mask of the coprocessors with mask shapes `shapes` (in the order they will run), then bind
    /// the statement and both roots.
    pub fn commit(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSpineError<core::convert::Infallible>> {
        if data.len() != layout.words() {
            return Err(ZkSpineError::TableSize);
        }
        let n = layout.bit_vars() + 1;
        let params = ZkBitParams::qrom_128(n).map_err(ZkSpineError::Pcs)?;
        let mut words = data.to_vec();
        words.extend((0..data.len()).map(|_| rng.next_u64()));
        let bit = zk_bitpcs::commit(&params, &words, || ext(rng));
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
        let bank_vars = bank_vars(shapes, n);
        let (bank_c, bank_state) = zk_pcs::commit(&ZkPcsParams::qrom_128(bank_vars).map_err(ZkSpineError::Pcs)?, &bank.message(bank_vars), || ext(rng));
        t.absorb(LABEL_STATEMENT, statement);
        t.absorb(LABEL_STATEMENT, &layout.descriptor());
        t.absorb_digest(LABEL_ROOTS, &bit.commitment().0.root);
        t.absorb_digest(LABEL_ROOTS, &bank_c.root);
        Ok(Self {
            layout,
            words,
            bit,
            bank,
            bank_state,
            bank_commitment: bank_c.clone(),
            bank_vars,
            masks,
            batch_mask: (bm, bl),
            next: 0,
            claims: Vec::new(),
            queries: Vec::new(),
        })
    }

    /// Run the next coprocessor.
    pub fn run<C: ZkCoProver>(&mut self, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, ZkSpineError<C::Error>> {
        let masks = self.masks.get(self.next).ok_or(ZkSpineError::Masks)?;
        if c.mask_degrees(&self.layout).len() != masks.len() {
            return Err(ZkSpineError::Masks);
        }
        t.absorb(LABEL_RUN, &(self.next as u64).to_le_bytes());
        let plain: Vec<Char2Mask> = masks.iter().map(|(m, _)| m.clone()).collect();
        let bits = ZkBits { layout: &self.layout, words: &self.words };
        let (proof, claims, queries) = c.prove_zk(&bits, &plain, rng, t).map_err(ZkSpineError::Coprocessor)?;
        if queries.len() != masks.len() {
            return Err(ZkSpineError::Masks);
        }
        check_claims(&claims, self.layout.bit_vars() + 1)?;
        check_regions(&self.claims, &claims)?;
        self.queries.extend(masks.iter().map(|(_, l)| l.clone()).zip(queries));
        self.claims.extend(claims);
        self.next += 1;
        Ok(proof)
    }

    /// Batch every claim to one point, open it, and open every mask value.
    pub fn open(self, t: &mut BinTranscript) -> Result<ZkOpening, ZkSpineError<core::convert::Infallible>> {
        if self.next != self.masks.len() || self.claims.is_empty() {
            return Err(ZkSpineError::Masks);
        }
        let n = self.layout.bit_vars() + 1;
        let eta = t.challenge_ext();
        let h = batch_value(&self.claims, eta);
        let mut oracle = BatchOracle::new(&self.words, &self.claims, eta);
        let (batch, rho) = zk_sumcheck::prove(h, &mut oracle, &vec![2; n], &self.batch_mask.0, LABEL_BATCH, t);
        let BatchM::Folded(m_final) = oracle.m else {
            unreachable!("batch sumcheck runs at least one round");
        };
        let mu = m_final[0];
        t.absorb_ext(LABEL_MU, &[mu]);
        let table_points: Vec<&[BinExt]> =
            self.claims.iter().filter(|c| c.blind == Blinding::Table).map(|c| c.point.as_slice()).collect();
        if !table_blinding_holds(&table_points, &rho) {
            return Err(ZkSpineError::Blinding);
        }
        let table = self.bit.commitment();
        let bit = zk_bitpcs::open(self.bit, &rho, mu, t).map_err(ZkSpineError::Bit)?;
        let mut sparse = Vec::new();
        for (layout, q) in &self.queries {
            sparse.extend(sumcheck_queries(layout, q));
        }
        let batch_q = MaskQueries { point: rho.clone(), evals: batch.mask_evals.clone() };
        sparse.extend(sumcheck_queries(&self.batch_mask.1, &batch_q));
        let structured = sparse_mask_queries(&sparse, self.bank_vars).ok_or(ZkSpineError::Masks)?;
        debug_assert!(sparse.iter().all(|q| self.bank.evaluate(q) == q.value));
        let masks = self.bank_commitment.clone();
        let mask_opening = zk_pcs::open_structured(self.bank_state, &structured, t).map_err(ZkSpineError::Pcs)?;
        Ok(ZkOpening { table, masks, batch, mu, bit, mask_opening })
    }
}

pub struct ZkSpineVerifier {
    layout: Layout,
    /// The commitments bound before the first challenge; `finish` accepts only these.
    table: ZkBitCommitment,
    masks: ZkCommitment,
    shapes: Vec<Vec<Vec<usize>>>,
    bank_vars: usize,
    bank_layouts: Vec<Vec<MaskLayout>>,
    batch_layout: MaskLayout,
    next: usize,
    claims: Vec<ZkClaim>,
    queries: Vec<(MaskLayout, MaskQueries)>,
}

impl ZkSpineVerifier {
    pub fn new(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkOpening,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSpineError<core::convert::Infallible>> {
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
        let (batch_layout, _) = MaskLayout::at(slot, &vec![2; n]);
        t.absorb(LABEL_STATEMENT, statement);
        t.absorb(LABEL_STATEMENT, &layout.descriptor());
        t.absorb_digest(LABEL_ROOTS, &opening.table.0.root);
        t.absorb_digest(LABEL_ROOTS, &opening.masks.root);
        Ok(Self {
            bank_vars: bank_vars(shapes, n),
            table: opening.table.clone(),
            masks: opening.masks.clone(),
            layout,
            shapes: shapes.to_vec(),
            bank_layouts,
            batch_layout,
            next: 0,
            claims: Vec::new(),
            queries: Vec::new(),
        })
    }

    pub fn run<C: ZkCoVerifier>(&mut self, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), ZkSpineError<C::Error>> {
        let layouts = self.bank_layouts.get(self.next).ok_or(ZkSpineError::Masks)?.clone();
        if c.mask_degrees(&self.layout) != self.shapes[self.next] {
            return Err(ZkSpineError::Masks);
        }
        t.absorb(LABEL_RUN, &(self.next as u64).to_le_bytes());
        let (claims, queries) = c.verify_zk(&self.layout, proof, t).map_err(ZkSpineError::Coprocessor)?;
        if queries.len() != layouts.len() {
            return Err(ZkSpineError::Masks);
        }
        check_claims(&claims, self.layout.bit_vars() + 1)?;
        check_regions(&self.claims, &claims)?;
        self.queries.extend(layouts.into_iter().zip(queries));
        self.claims.extend(claims);
        self.next += 1;
        Ok(())
    }

    /// Check the batching, the table opening and the mask opening. Nothing a coprocessor
    /// accepted is established before this returns `Ok`.
    pub fn finish(self, opening: &ZkOpening, t: &mut BinTranscript) -> Result<(), ZkSpineError<core::convert::Infallible>> {
        if self.next != self.shapes.len() || self.claims.is_empty() {
            return Err(ZkSpineError::Masks);
        }
        // The masks must have been committed before every challenge the coprocessors drew.
        if opening.table != self.table || opening.masks != self.masks {
            return Err(ZkSpineError::Commitment);
        }
        let n = self.layout.bit_vars() + 1;
        let eta = t.challenge_ext();
        let h = batch_value(&self.claims, eta);
        let (rho, f_final, batch_q) =
            zk_sumcheck::verify(h, &opening.batch, &vec![2; n], LABEL_BATCH, t).ok_or(ZkSpineError::Batch)?;
        let mut w_rho = BinExt::ZERO;
        let mut pow = BinExt::ONE;
        for c in &self.claims {
            w_rho += pow * eq_eval(&c.point, &rho);
            pow *= eta;
        }
        if f_final != opening.mu * w_rho {
            return Err(ZkSpineError::Batch);
        }
        t.absorb_ext(LABEL_MU, &[opening.mu]);
        let table_points: Vec<&[BinExt]> =
            self.claims.iter().filter(|c| c.blind == Blinding::Table).map(|c| c.point.as_slice()).collect();
        if !table_blinding_holds(&table_points, &rho) {
            return Err(ZkSpineError::Blinding);
        }
        let params = ZkBitParams::qrom_128(n).map_err(ZkSpineError::Pcs)?;
        zk_bitpcs::verify(&params, &opening.table, &rho, opening.mu, &opening.bit, t).map_err(ZkSpineError::Bit)?;
        let mut sparse = Vec::new();
        for (layout, q) in &self.queries {
            sparse.extend(sumcheck_queries(layout, q));
        }
        sparse.extend(sumcheck_queries(&self.batch_layout, &batch_q));
        let structured = sparse_mask_queries(&sparse, self.bank_vars).ok_or(ZkSpineError::Masks)?;
        zk_pcs::verify_structured(
            &ZkPcsParams::qrom_128(self.bank_vars).map_err(ZkSpineError::Pcs)?,
            &opening.masks,
            &structured,
            &opening.mask_opening,
            t,
        )
        .map_err(ZkSpineError::Pcs)
    }
}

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
        assert_eq!(check_regions::<()>(&[a.clone()], &[b]), Err(ZkSpineError::BlindingReused));
        let c = claim(pt(&[BinExt::basis(5), BinExt::basis(2)]), 9, 0..9);
        assert_eq!(check_regions::<()>(&[], &[c]), Err(ZkSpineError::Blinding));
    }

    /// A segment-blinded claim whose blinding coordinate is the table's top coordinate reads the
    /// lanes' random bits: at `(0, ..., 0) ‖ rho[6..]` with `coord` the top and `span = 6..15` it
    /// is lane 0 itself. Every check before this one accepted it (its region is a sub-cube with bit
    /// selectors, its `eq` values have rank 320); the top-coordinate rule refuses it.
    #[test]
    fn a_segment_claim_on_the_blinding_half_is_refused() {
        let mut rng = XofRng::from_seed([7; 32]);
        let mut point = vec![BinExt::ZERO; LANE_VARS];
        point.extend((LANE_VARS..16).map(|_| ext(&mut rng)));
        let c = claim(point.clone(), 15, LANE_VARS..15);
        assert!(segment_blinding_holds(&c.point, 15, &(LANE_VARS..15)));
        assert!(matches!(region(&c), Ok(Some(_))));
        assert_eq!(check_regions::<()>(&[], &[c]), Err(ZkSpineError::Blinding));
    }

    /// Two claims on one region are accepted only with full joint rank: at two random points of a
    /// 10-variable span (1024 vectors) they reach 640; at the same point twice they reach 320; on
    /// a 9-variable span (512 vectors) two claims cannot reach 640.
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
            Err(ZkSpineError::BlindingReused)
        );
        let (q1, q2) = (at(9), at(9));
        assert_eq!(check_regions::<()>(&[claim(q1, 9, 0..9)], &[claim(q2, 9, 0..9)]), Err(ZkSpineError::BlindingReused));
    }

    /// Two claims with disjoint regions where the second weighs the first's region: claim `a`
    /// blinds with `x9` (region `x9 = 1, x10 = 0`), claim `b` blinds with `x10` at `x9 = 1`, so
    /// its support `x9 = 1` contains `a`'s region. The region-overlap check alone accepted the
    /// pair; the support rule refuses it.
    #[test]
    fn a_claim_that_weighs_another_claims_region_is_refused() {
        let a = claim(pt(&[BinExt::basis(5), BinExt::ZERO]), 9, 0..9);
        let b = claim(pt(&[BinExt::ONE, BinExt::basis(5)]), 10, 0..9);
        let (ra, rb) = (region(&a).unwrap().unwrap(), region(&b).unwrap().unwrap());
        assert!(!overlap(&ra, &rb), "the regions are disjoint");
        assert_eq!(check_regions::<()>(&[a], &[b]), Err(ZkSpineError::BlindingReused));
    }

    /// Inverted, empty, out-of-bounds, and `coord`-overlapping spans return `false` / `Err`
    /// cleanly without panicking or aliasing distinct spans to the same region key.
    #[test]
    fn malformed_or_overlapping_segment_spans_are_refused() {
        let mut rng = XofRng::from_seed([9; 32]);
        let mut p: Vec<BinExt> = (0..10).map(|_| ext(&mut rng)).collect();
        p.push(BinExt::basis(4));
        p.push(BinExt::ZERO);
        assert!(segment_blinding_holds(&p, 10, &(0..10)));
        assert!(!segment_blinding_holds(&p, 10, &(6..3)), "inverted span must return false");
        assert!(!segment_blinding_holds(&p, 10, &(4..4)), "empty span must return false");
        assert!(!segment_blinding_holds(&p, 5, &(0..10)), "coord inside span must return false");

        let inverted = claim(pt(&[BinExt::basis(5)]), 9, 6..3);
        let empty = claim(pt(&[BinExt::basis(5)]), 9, 4..4);
        let oob_span = claim(pt(&[BinExt::basis(5)]), 9, 0..20);
        let oob_coord = claim(pt(&[BinExt::basis(5)]), 20, 0..9);
        let coord_in_span = claim(pt(&[BinExt::basis(5)]), 5, 0..6);
        for bad in [inverted, empty, oob_span, oob_coord, coord_in_span] {
            assert_eq!(region(&bad), Err(()));
            assert_eq!(check_regions::<()>(&[], &[bad]), Err(ZkSpineError::Blinding));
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
        let opening = ZkOpening {
            table: ZkBitCommitment(ZkCommitment { root: [1u8; DIGEST_BYTES] }),
            masks: ZkCommitment { root: [2u8; DIGEST_BYTES] },
            batch: ZkSumcheckProof {
                mask_sum: BinExt::ONE,
                rounds: vec![vec![BinExt::basis(1), BinExt::basis(2)]],
                mask_evals: vec![BinExt::basis(3)],
            },
            mu: BinExt::basis(4),
            bit: ZkBitProof {
                lanes: [BinExt::basis(5); 64],
                pcs: ZkPcsProof {
                    mask_claim: BinExt::basis(6),
                    fold_sumcheck: vec![[BinExt::basis(7), BinExt::basis(8)]],
                    inner_roots: vec![[3u8; DIGEST_BYTES]],
                    final_coeffs: vec![BinExt::basis(9); 4],
                    stage0: zk_pcs::ZkStage0Opening {
                        fibers1: vec![BinExt::ONE],
                        fibers2: vec![BinExt::ZERO],
                        salts: vec![BinExt::basis(10)],
                        siblings: vec![[4u8; DIGEST_BYTES]],
                    },
                    inner: vec![zk_pcs::ZkInnerOpening {
                        fibers: vec![BinExt::basis(11)],
                        siblings: vec![[5u8; DIGEST_BYTES]],
                    }],
                },
            },
            mask_opening: ZkPcsProof {
                mask_claim: BinExt::basis(12),
                fold_sumcheck: vec![[BinExt::basis(13), BinExt::basis(14)]],
                inner_roots: vec![],
                final_coeffs: vec![BinExt::basis(15); 2],
                stage0: zk_pcs::ZkStage0Opening {
                    fibers1: vec![BinExt::ONE],
                    fibers2: vec![BinExt::ONE],
                    salts: vec![BinExt::basis(16)],
                    siblings: vec![],
                },
                inner: vec![],
            },
        };
        let bytes = opening.to_bytes();
        assert_eq!(bytes.len(), opening.byte_len());
        assert_eq!(ZkOpening::from_bytes(&bytes), Some(opening));
        assert_eq!(ZkOpening::from_bytes(&bytes[..bytes.len() - 1]), None);
        let mut with_tail = bytes.clone();
        with_tail.push(0);
        assert_eq!(ZkOpening::from_bytes(&with_tail), None);
        let mut bad_tag = bytes;
        bad_tag[0] ^= 1;
        assert_eq!(ZkOpening::from_bytes(&bad_tag), None);

        // OOM length header in sub-proof length prefix rejected before allocation.
        for huge in [u64::MAX, 1u64 << 50, 1_000_000] {
            let mut bad = b"ZKO1".to_vec();
            bad.extend_from_slice(&[0u8; 2 * DIGEST_BYTES + BIN_EXT_BYTES]);
            bad.extend_from_slice(&huge.to_le_bytes());
            assert_eq!(ZkOpening::from_bytes(&bad), None);
        }
    }
}

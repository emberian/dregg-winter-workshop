// SPDX-License-Identifier: AGPL-3.0-or-later
//! Projection proofs over a model that is never in memory as a whole.
//!
//! A release is a list of matrices, each named by `(layer, slot, expert)` and cut into row tiles.
//! [`Manifest`] is a Merkle tree with one leaf per tile ([`TileEntry`]): the tile's place, the shape
//! of its matrix, a digest of its `PTQ1_0` blocks, a digest of its scales, and optionally the root
//! of a WHIR commitment to its effective weights over `Fp` and a 144-byte tensor-ZODA commitment to
//! its bytes. A leaf fixes its matrix's shape and tiling, so a verifier knows which tiles make up a
//! matrix.
//!
//! [`prove_segment`] proves one projection `Y = X W^T` with one sumcheck over the inner dimension,
//! reading `W` one tile at a time. With row point `r_n = (lo, hi)`, `lo` the variables inside a tile,
//! `W~(r_n, r_k) = sum_i eq(hi, i) W_i~(lo, r_k)`, so the proof carries one value per tile and the
//! verifier checks each against that tile alone: by recomputing it from the published bytes
//! ([`TileAuth::Bytes`]) or by a WHIR opening ([`TileAuth::Whir`]). Segments share one transcript and
//! are proved and verified in order.
//!
//! [`prove_moe`] proves a mixture-of-experts block: the router projection, whose logits fix the `k`
//! experts of every token ([`check_top_k`], `Dsig.Infer.SparseMoeRouting`), then a segment for each
//! expert some token was routed to. Tiles of the other experts are not read.
//!
//! The optional binary ZODA commitment recovers packed bytes. [`Manifest::build_fp_zoda`]
//! instead commits the effective Fp matrix, including exact dyadic scales and zero padding.
//! [`TileAuth::FpZoda`] checks each tile evaluation directly from sampled strips, with no
//! weight file. Use [`folded`] to share a single WHIR opening across an entire group.

/// Weightless layer and routed group proofs over one compact WHIR table.
pub mod folded;

use std::borrow::Cow;

use dsig_binfield::zoda::{commit_zoda, TensorZodaPlan, ZodaCommitment, ZodaProverState, ZodaSecurityTarget};
use dsig_binfield::GF2_64;
use dsig_field::merkle::{root_from_opening, MerkleTree};
use dsig_field::rng::XofRng;
use dsig_whir::fp_zoda::{self, FpTensorZoda};
use dsig_whir::merkle::Digest;
use dsig_whir::{Commitment, ProverState, WhirProof};

use super::whir::{chained_whir_transcript, fill_effective_weights, prove_inner_sumcheck, whir_params, MIN_WHIR_TABLE_VARS};
use super::{
    bind_x_rows, commit_fp_matrix, eq_evals, eval_deg2_at, eval_w_mle_four_russians, eval_x_mle, eval_y_mle,
    fp_to_centered_i64, log2_ceil, B61Ext5, Fp, FourRussiansTranscript, PackedFourRussiansTernary,
    SumcheckVerifyError, TurboShake256, ACTIVATION_COMMIT_DOMAIN, PTQ1_0_BLOCK_BYTES, PTQ1_0_BLOCK_ELEMS,
};

const LEAF_DOMAIN: &[u8] = b"dww/4r-manifest-leaf/v1";
const PAD_DOMAIN: &[u8] = b"dww/4r-manifest-pad/v1";
const BLOCKS_DOMAIN: &[u8] = b"dww/4r-manifest-blocks/v1";
const SEGMENT_DOMAIN: &[u8] = b"dww/4r-segment/v1";
const MOE_DOMAIN: &[u8] = b"dww/4r-moe/v1";
const FP_ZODA_TR: &[u8] = b"dww/4r-fp-zoda-tile/v1";
const WHIR_TILE_TR: &[u8] = b"dww/4r-whir-tile/v1";

/// `expert` of a matrix that belongs to no expert.
pub const DENSE: u32 = u32::MAX;

fn shape(why: impl Into<String>) -> SumcheckVerifyError {
    SumcheckVerifyError::InvalidShape(why.into())
}

/// The name of a matrix in a release. `slot` is the caller's numbering of a layer's projections.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MatrixId {
    pub layer: u32,
    pub slot: u32,
    pub expert: u32,
}

/// One matrix of a release: `rows x cols`, `tile_rows` (a power of two) rows to a tile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatrixShape {
    pub id: MatrixId,
    pub rows: usize,
    pub cols: usize,
    pub tile_rows: usize,
}

impl MatrixShape {
    /// The tiling whose padded tiles have at most `2^log_cells` cells.
    pub fn tiled(id: MatrixId, rows: usize, cols: usize, log_cells: usize) -> Self {
        let log = log_cells.saturating_sub(log2_ceil(cols)).min(log2_ceil(rows));
        Self { id, rows, cols, tile_rows: 1 << log }
    }

    pub fn tiles(&self) -> usize {
        self.rows.div_ceil(self.tile_rows)
    }

    /// First row and row count of tile `i`.
    pub fn tile(&self, i: usize) -> (usize, usize) {
        let start = i * self.tile_rows;
        (start, self.tile_rows.min(self.rows - start))
    }

    fn valid(&self) -> bool {
        self.rows > 0
            && self.cols > 0
            && self.cols % PTQ1_0_BLOCK_ELEMS == 0
            && self.tile_rows.is_power_of_two()
            && self.rows <= 1 << 24
            && self.cols <= 1 << 24
    }

    fn tile_vars(&self) -> usize {
        self.tile_rows.trailing_zeros() as usize
    }
}

/// Where the `PTQ1_0` blocks of a release are read from: `rows` whole rows of matrix `m` starting at
/// `start`, row-major.
pub trait BlockSource {
    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>, SumcheckVerifyError>;
}

/// The bytes of `rows` rows of a `PTQ1_0` matrix with `cols` columns.
pub fn block_bytes(rows: usize, cols: usize) -> usize {
    rows * (cols / PTQ1_0_BLOCK_ELEMS) * PTQ1_0_BLOCK_BYTES
}

/// What the manifest says of one tile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TileEntry {
    pub matrix: MatrixShape,
    pub tile: u32,
    /// Digest of the tile's `PTQ1_0` blocks.
    pub blocks_digest: [u8; 32],
    /// [`commit_fp_matrix`] of the tile's group scales.
    pub scale_digest: [u8; 32],
    /// Largest `|M|` of the tile's group scales `M = f16 * 2^24`.
    pub scale_max: u64,
    /// Root of the transparent WHIR commitment to the tile's effective weights.
    pub whir_root: Option<Digest>,
    /// Tensor-ZODA commitment to the tile's bytes ([`zoda_plan`]).
    pub zoda: Option<ZodaCommitment>,
    /// Tensor-ZODA commitment to the effective weight table ([`fp_zoda_tile`]).
    pub fp_zoda: Option<fp_zoda::Commitment>,
}

impl TileEntry {
    fn leaf(&self) -> Digest {
        let m = &self.matrix;
        let mut b = LEAF_DOMAIN.to_vec();
        for v in [m.id.layer, m.id.slot, m.id.expert, self.tile] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        for v in [m.rows, m.cols, m.tile_rows] {
            b.extend_from_slice(&(v as u64).to_le_bytes());
        }
        b.extend_from_slice(&self.blocks_digest);
        b.extend_from_slice(&self.scale_digest);
        b.extend_from_slice(&self.scale_max.to_le_bytes());
        b.push(u8::from(self.whir_root.is_some()));
        if let Some(r) = &self.whir_root {
            b.extend_from_slice(r);
        }
        b.push(u8::from(self.zoda.is_some()));
        if let Some(z) = &self.zoda {
            for r in [&z.rt_x, &z.rt_y, &z.rt_z] {
                b.extend_from_slice(r.as_ref());
            }
        }
        // The optional fixed-length suffix preserves all existing leaf hashes.
        if let Some(z) = self.fp_zoda {
            b.extend_from_slice(&z.to_bytes());
        }
        leaf_hash(&b)
    }

    /// Bytes of the entry on the wire.
    pub fn wire_bytes(&self) -> usize {
        16 + 24 + 64 + 8 + 2 + self.whir_root.map_or(0, |r| r.len()) + self.zoda.map_or(0, |_| 144)
            + self.fp_zoda.map_or(0, |_| fp_zoda::COMMITMENT_BYTES)
    }
}

fn leaf_hash(b: &[u8]) -> Digest {
    let mut out: Digest = [0; dsig_whir::merkle::DIGEST_BYTES];
    super::turboshake256(b, 0x1F, &mut out);
    out
}

fn blocks_digest(raw: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(0x1F);
    h.absorb(BLOCKS_DOMAIN).absorb_u64(raw.len() as u64).absorb(raw);
    h.digest32()
}

fn scale_max(w: &PackedFourRussiansTernary) -> u64 {
    w.group_scales_i64().unwrap_or(&[1]).iter().map(|m| m.unsigned_abs()).max().unwrap_or(0)
}

/// What a verifier holds of a release.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ManifestRoot {
    pub root: Digest,
    pub tiles: u64,
}

/// The tiles of a release and the tree over them. About 300 bytes a tile.
pub struct Manifest {
    entries: Vec<TileEntry>,
    tree: MerkleTree,
}

/// Which commitments [`Manifest::build`] makes for each tile.
#[derive(Clone, Copy, Debug, Default)]
pub struct TileCommitments {
    pub whir: bool,
    pub zoda: Option<ZodaSecurityTarget>,
}

impl Manifest {
    /// Read `matrices` tile by tile and commit. Matrices are kept in increasing [`MatrixId`] order
    /// and must have distinct names.
    pub fn build(
        source: &impl BlockSource,
        matrices: &[MatrixShape],
        with: TileCommitments,
    ) -> Result<Self, SumcheckVerifyError> {
        Self::build_inner(source, matrices, with, false)
    }

    /// Commit each tile for both authenticated recovery and Ext5 weight opening.
    /// The sampling target is a verifier choice, independent of the roots.
    pub fn build_fp_zoda(source: &impl BlockSource, matrices: &[MatrixShape]) -> Result<Self, SumcheckVerifyError> {
        Self::build_inner(source, matrices, TileCommitments::default(), true)
    }

    fn build_inner(
        source: &impl BlockSource, matrices: &[MatrixShape], with: TileCommitments, prime: bool,
    ) -> Result<Self, SumcheckVerifyError> {
        let mut ms = matrices.to_vec();
        ms.sort_by_key(|m| m.id);
        if ms.is_empty() || ms.iter().any(|m| !m.valid()) || ms.windows(2).any(|w| w[0].id == w[1].id) {
            return Err(shape("manifest matrices"));
        }
        let mut entries = Vec::new();
        for m in &ms {
            for i in 0..m.tiles() {
                let (start, rows) = m.tile(i);
                let raw = source.read_rows(m, start, rows)?;
                let w = PackedFourRussiansTernary::from_ptq1_0_blocks(rows, m.cols, &raw)?;
                let scales = w.group_scales_fp().expect("PTQ1_0 has scales");
                entries.push(TileEntry {
                    matrix: *m,
                    tile: i as u32,
                    blocks_digest: blocks_digest(&raw),
                    scale_digest: commit_fp_matrix(b"dww/4r-scales/v1", rows, m.cols / PTQ1_0_BLOCK_ELEMS, scales),
                    scale_max: scale_max(&w),
                    fp_zoda: if prime { Some(fp_zoda_tile(m, &w)?.commitment()) } else { None },
                    whir_root: if with.whir { Some(commit_tile(m, &w)?.0.root) } else { None },
                    zoda: with.zoda.map(|t| zoda_commit(&raw, t).map(|(c, _)| c)).transpose()?,
                });
            }
        }
        let mut leaves: Vec<Digest> = entries.iter().map(TileEntry::leaf).collect();
        leaves.resize(entries.len().next_power_of_two(), leaf_hash(PAD_DOMAIN));
        Ok(Self { entries, tree: MerkleTree::new(leaves) })
    }

    pub fn root(&self) -> ManifestRoot {
        ManifestRoot { root: self.tree.root(), tiles: self.entries.len() as u64 }
    }

    pub fn entries(&self) -> &[TileEntry] {
        &self.entries
    }

    /// Index of the first tile of `id`, and its shape.
    pub fn find(&self, id: MatrixId) -> Option<(usize, MatrixShape)> {
        let at = self.entries.partition_point(|e| e.matrix.id < id);
        self.entries.get(at).filter(|e| e.matrix.id == id).map(|e| (at, e.matrix))
    }
}

/// The ZODA plan of a tile of `bytes` bytes: rate 1/4 each way, near-square, eight bytes a cell.
pub fn zoda_plan(bytes: usize, target: ZodaSecurityTarget) -> Result<TensorZodaPlan, SumcheckVerifyError> {
    TensorZodaPlan::for_word_table(log2_ceil(bytes.div_ceil(8)).max(2), 2, target)
        .map_err(|e| shape(format!("ZODA plan: {e:?}")))
}

/// Commit a tile's bytes (zero-padded to the plan's size).
pub fn zoda_commit(
    raw: &[u8],
    target: ZodaSecurityTarget,
) -> Result<(ZodaCommitment, ZodaProverState), SumcheckVerifyError> {
    let plan = zoda_plan(raw.len(), target)?;
    let mut words = vec![GF2_64::ZERO; plan.total_data_words()];
    for (w, c) in words.iter_mut().zip(raw.chunks(8)) {
        let mut b = [0u8; 8];
        b[..c.len()].copy_from_slice(c);
        *w = GF2_64(u64::from_le_bytes(b));
    }
    commit_zoda(&plan, &words).map_err(|e| shape(format!("ZODA commit: {e:?}")))
}

/// The last tile is zero-padded. When one tile covers the entire matrix,
/// only actual row variables enter the projection.
pub fn fp_zoda_plan(m: &MatrixShape) -> Result<FpTensorZoda, SumcheckVerifyError> {
    if !m.valid() { return Err(shape("Fp ZODA tile shape")); }
    FpTensorZoda::new(m.tile_vars().min(log2_ceil(m.rows)), log2_ceil(m.cols))
        .map_err(|_| shape("Fp ZODA dimensions"))
}

/// Build the DA serving state for one tile. Recovery yields the padded
/// effective weights, from which the original PTQ encoding need not be unique.
pub fn fp_zoda_tile(m: &MatrixShape, w: &PackedFourRussiansTernary) -> Result<fp_zoda::State, SumcheckVerifyError> {
    let plan = fp_zoda_plan(m)?;
    if w.rows() > m.rows.min(m.tile_rows) || w.cols() != m.cols {
        return Err(shape("Fp ZODA source tile"));
    }
    let k = log2_ceil(m.cols);
    let mut data = vec![Fp::ZERO; 1 << (k + m.tile_vars().min(log2_ceil(m.rows)))];
    fill_effective_weights(&mut data, w, k);
    plan.commit(data).map_err(|_| shape("Fp ZODA commitment"))
}

/// Variables of a tile's WHIR table: columns low, then rows, zero-extended to the smallest schedule.
fn whir_vars(m: &MatrixShape) -> usize {
    (log2_ceil(m.cols) + m.tile_vars()).max(MIN_WHIR_TABLE_VARS)
}

fn commit_tile(m: &MatrixShape, w: &PackedFourRussiansTernary) -> Result<(Commitment, ProverState), SumcheckVerifyError> {
    let vars = whir_vars(m);
    let params = whir_params(vars, false)?;
    let mut table = vec![Fp::ZERO; 1 << vars];
    fill_effective_weights(&mut table, w, log2_ceil(m.cols));
    // A transparent commitment draws no randomness; the generator is never read.
    Ok(dsig_whir::commit(&params, &table, &mut XofRng::from_seed([0; 32])))
}

/// How the verifier checks a tile's value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TileAuth {
    /// It reads the tile's bytes, checks their digest and recomputes the value.
    Bytes,
    /// A WHIR opening against the tile's root.
    Whir,
    /// Authenticate the same Ext5 claim from a prime-field tensor sample.
    FpZoda(fp_zoda::Target),
}

/// One projection of the forward pass: `t_tok` rows of `x` (`cols` wide) and of `y` (`rows` wide).
#[derive(Clone, Copy, Debug)]
pub struct Projection<'a> {
    pub id: MatrixId,
    pub t_tok: usize,
    pub x: &'a [Fp],
    pub y: &'a [Fp],
}

/// The proof of one projection. The activations are the verifier's inputs and are not repeated.
#[derive(Clone, Debug, PartialEq)]
pub struct SegmentProof {
    pub round_polys: Vec<(B61Ext5, B61Ext5, B61Ext5)>,
    pub eval_x: B61Ext5,
    /// `W_i~(lo, r_k)` of each tile.
    pub tile_evals: Vec<B61Ext5>,
    /// Index of the matrix's first tile in the manifest, its tiles, and their Merkle siblings.
    pub first: u64,
    pub entries: Vec<TileEntry>,
    pub siblings: Vec<Digest>,
    /// One opening per tile with [`TileAuth::Whir`], none with [`TileAuth::Bytes`].
    pub openings: Vec<WhirProof>,
    /// One sample per tile exactly for [`TileAuth::FpZoda`].
    pub fp_samples: Vec<fp_zoda::Opening>,
}

impl SegmentProof {
    pub fn proof_bytes(&self) -> usize {
        120 * self.round_polys.len()
            + 40 * (1 + self.tile_evals.len())
            + 8
            + self.entries.iter().map(TileEntry::wire_bytes).sum::<usize>()
            + self.siblings.iter().map(|s| s.len()).sum::<usize>()
            + self.fp_samples.iter().map(fp_zoda::Opening::byte_len).sum::<usize>()
            + self.openings.iter().map(|o| o.to_bytes().len()).sum::<usize>()
            + 16
    }
}

fn absorb_segment(tr: &mut FourRussiansTranscript, root: &ManifestRoot, auth: TileAuth, m: &MatrixShape, p: &Projection<'_>) {
    tr.absorb_bytes(b"domain", SEGMENT_DOMAIN);
    tr.absorb_bytes(b"manifest", &root.root);
    tr.absorb_u64(b"tiles", root.tiles);
    tr.absorb_u64(b"auth", match auth {
        TileAuth::Bytes => 0,
        TileAuth::Whir => 1,
        TileAuth::FpZoda(t) => t.samples() as u64,
    });
    for v in [m.id.layer as usize, m.id.slot as usize, m.id.expert as usize, m.rows, m.cols, m.tile_rows, p.t_tok] {
        tr.absorb_u64(b"segment", v as u64);
    }
    tr.absorb_bytes(b"x_commit", &commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, p.t_tok, m.cols, p.x));
    tr.absorb_bytes(b"y_commit", &commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, p.t_tok, m.rows, p.y));
}

fn check_activations(m: &MatrixShape, p: &Projection<'_>) -> Result<(), SumcheckVerifyError> {
    if p.id != m.id || p.t_tok == 0 || p.t_tok > super::whir::MAX_PREFILL_TOKENS
        || p.x.len() != p.t_tok * m.cols || p.y.len() != p.t_tok * m.rows
    {
        return Err(shape(format!("projection on {:?}", m.id)));
    }
    Ok(())
}

fn dot(a: &[B61Ext5], b: &[B61Ext5]) -> B61Ext5 {
    a.iter().zip(b).fold(B61Ext5::ZERO, |s, (&x, &y)| s + x * y)
}

/// Prove one projection, holding one tile of its matrix at a time. A false `y` yields a proof the
/// verifier rejects.
pub fn prove_segment(
    tr: &mut FourRussiansTranscript,
    manifest: &Manifest,
    source: &impl BlockSource,
    p: &Projection<'_>,
    auth: TileAuth,
) -> Result<SegmentProof, SumcheckVerifyError> {
    let (first, m) = manifest.find(p.id).ok_or_else(|| shape(format!("no matrix {:?}", p.id)))?;
    check_activations(&m, p)?;
    let entries = manifest.entries[first..first + m.tiles()].to_vec();
    if auth == TileAuth::Whir && entries.iter().any(|e| e.whir_root.is_none()) {
        return Err(shape("manifest has no WHIR roots"));
    }
    absorb_segment(tr, &manifest.root(), auth, &m, p);
    let (log_t, log_n, log_k) = (log2_ceil(p.t_tok), log2_ceil(m.rows), log2_ceil(m.cols));
    let r_t = tr.challenge_vec(b"r_t", log_t);
    let r_n = tr.challenge_vec(b"r_n", log_n);
    let a = m.tile_vars().min(log_n);
    let (eq_lo, eq_hi) = (eq_evals(&r_n[..a]), eq_evals(&r_n[a..]));

    let load = |i: usize| -> Result<PackedFourRussiansTernary, SumcheckVerifyError> {
        let (start, rows) = m.tile(i);
        PackedFourRussiansTernary::from_ptq1_0_blocks(rows, m.cols, &source.read_rows(&m, start, rows)?)
    };
    let mut g = vec![B61Ext5::ZERO; 1 << log_k];
    let mut tile_g = Vec::with_capacity(entries.len());
    for i in 0..entries.len() {
        let gi = eval_w_mle_four_russians(&load(i)?, &eq_lo);
        for (s, &v) in g.iter_mut().zip(&gi) {
            *s = *s + eq_hi[i] * v;
        }
        tile_g.push(gi);
    }
    let f = bind_x_rows(p.x, p.t_tok, m.cols, &r_t);
    let (round_polys, r_k, eval_x, _) = prove_inner_sumcheck(tr, f, g, log_k);
    let eq_k = eq_evals(&r_k);
    let tile_evals: Vec<B61Ext5> = tile_g.iter().map(|gi| dot(gi, &eq_k)).collect();
    tr.absorb_ext5(b"eval_x", eval_x);
    for &v in &tile_evals {
        tr.absorb_ext5(b"tile", v);
    }

    let mut openings = Vec::new();
    if auth == TileAuth::Whir {
        let params = whir_params(whir_vars(&m), false)?;
        for (i, e) in entries.iter().enumerate() {
            let (c, state) = commit_tile(&m, &load(i)?)?;
            if Some(c.root) != e.whir_root {
                return Err(SumcheckVerifyError::WeightCommitmentMismatch);
            }
            let claim = (tile_point(&m, &r_n[..a], &r_k), tile_evals[i]);
            let mut wt = chained_whir_transcript(tr, WHIR_TILE_TR);
            openings.push(
                dsig_whir::open(&params, state, &[claim], &mut wt)
                    .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?,
            );
            tr.absorb_bytes(b"whir_tile_done", &wt.challenge_bytes32());
        }
    }
    let mut fp_samples = Vec::new();
    if let TileAuth::FpZoda(target) = auth {
        for (i, e) in entries.iter().enumerate() {
            let root = e.fp_zoda.ok_or_else(|| shape("no Fp ZODA commitment"))?;
            let state = fp_zoda_tile(&m, &load(i)?)?;
            if state.commitment() != root { return Err(SumcheckVerifyError::WeightCommitmentMismatch); }
            let mut zt = chained_whir_transcript(tr, FP_ZODA_TR);
            let (sample, value) = state.open(&mut zt, target, &r_n[..a], &r_k)
                .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?;
            if value != tile_evals[i] { return Err(SumcheckVerifyError::WeightOpeningMismatch); }
            fp_samples.push(sample);
            tr.absorb_bytes(b"fp_zoda_done", &zt.challenge_bytes32());
        }
    }
    let idx: Vec<usize> = (first..first + entries.len()).collect();
    let siblings = manifest.tree.open(&idx);
    Ok(SegmentProof { round_polys, eval_x, tile_evals, first: first as u64, entries, siblings, openings, fp_samples })
}

fn tile_point(m: &MatrixShape, lo: &[B61Ext5], r_k: &[B61Ext5]) -> Vec<B61Ext5> {
    let mut z = r_k.to_vec();
    z.extend_from_slice(lo);
    z.resize(whir_vars(m), B61Ext5::ZERO);
    z
}

fn verify_rounds(
    tr: &mut FourRussiansTranscript, m: &MatrixShape, p: &Projection<'_>,
    rounds: &[(B61Ext5, B61Ext5, B61Ext5)],
) -> Result<(Vec<B61Ext5>, Vec<B61Ext5>, B61Ext5, B61Ext5), SumcheckVerifyError> {
    let (log_t, log_n, log_k) = (log2_ceil(p.t_tok), log2_ceil(m.rows), log2_ceil(m.cols));
    if rounds.len() != log_k {
        return Err(shape("sumcheck rounds"));
    }
    let r_t = tr.challenge_vec(b"r_t", log_t);
    let r_n = tr.challenge_vec(b"r_n", log_n);
    let mut claim = eval_y_mle(p.y, p.t_tok, m.rows, &r_t, &r_n);
    let mut r_k = Vec::with_capacity(log_k);
    for (round, &(q0, q1, q2)) in rounds.iter().enumerate() {
        if q0 + q1 != claim {
            return Err(if round == 0 {
                SumcheckVerifyError::InitialClaimMismatch
            } else {
                SumcheckVerifyError::RoundSumMismatch { round }
            });
        }
        tr.absorb_ext5(b"q0", q0);
        tr.absorb_ext5(b"q1", q1);
        tr.absorb_ext5(b"q2", q2);
        let r = tr.challenge_ext5(b"r_k");
        claim = eval_deg2_at(q0, q1, q2, r);
        r_k.push(r);
    }
    let eval_x = eval_x_mle(p.x, p.t_tok, m.cols, &r_t, &r_k);
    Ok((r_n, r_k, claim, eval_x))
}

/// Verify one projection against the release `root`. `source` is read only with [`TileAuth::Bytes`],
/// one tile at a time.
pub fn verify_segment(
    tr: &mut FourRussiansTranscript,
    root: &ManifestRoot,
    source: Option<&impl BlockSource>,
    p: &Projection<'_>,
    auth: TileAuth,
    proof: &SegmentProof,
) -> Result<(), SumcheckVerifyError> {
    let m = proof.entries.first().ok_or_else(|| shape("no tiles"))?.matrix;
    if !m.valid() {
        return Err(shape("matrix shape"));
    }
    check_activations(&m, p)?;
    // The tiles are those of the named matrix, in order, and are in the release.
    let n = m.tiles();
    let in_order = proof.entries.iter().enumerate().all(|(i, e)| e.matrix == m && e.tile as usize == i);
    if proof.entries.len() != n || !in_order || proof.tile_evals.len() != n
        || proof.fp_samples.len() != if matches!(auth, TileAuth::FpZoda(_)) { n } else { 0 }
        || proof.openings.len() != if auth == TileAuth::Whir { n } else { 0 }
        || proof.first.checked_add(n as u64).is_none_or(|end| end > root.tiles) || root.tiles > 1 << 32
    {
        return Err(shape("tiles of the segment"));
    }
    let height = log2_ceil(root.tiles as usize);
    let leaves: Vec<(usize, Digest)> =
        proof.entries.iter().enumerate().map(|(i, e)| (proof.first as usize + i, e.leaf())).collect();
    if root_from_opening(height, &leaves, &proof.siblings) != Some(root.root) {
        return Err(SumcheckVerifyError::WeightCommitmentMismatch);
    }

    absorb_segment(tr, root, auth, &m, p);
    let (r_n, r_k, claim, eval_x) = verify_rounds(tr, &m, p, &proof.round_polys)?;
    let log_n = r_n.len();
    let a = m.tile_vars().min(log_n);
    let (eq_lo, eq_hi) = (eq_evals(&r_n[..a]), eq_evals(&r_n[a..]));
    if claim != proof.eval_x * dot(&eq_hi, &proof.tile_evals) {
        return Err(SumcheckVerifyError::FinalEvaluationMismatch);
    }
    if proof.eval_x != eval_x {
        return Err(SumcheckVerifyError::ActivationOpeningMismatch);
    }
    tr.absorb_ext5(b"eval_x", proof.eval_x);
    for &v in &proof.tile_evals {
        tr.absorb_ext5(b"tile", v);
    }

    match auth {
        TileAuth::Bytes => {
            let source = source.ok_or_else(|| shape("no source for the tile bytes"))?;
            let eq_k = eq_evals(&r_k);
            for (i, e) in proof.entries.iter().enumerate() {
                let (start, rows) = m.tile(i);
                let raw = source.read_rows(&m, start, rows)?;
                if blocks_digest(&raw) != e.blocks_digest {
                    return Err(SumcheckVerifyError::WeightCommitmentMismatch);
                }
                let w = PackedFourRussiansTernary::from_ptq1_0_blocks(rows, m.cols, &raw)?;
                if scale_max(&w) != e.scale_max {
                    return Err(SumcheckVerifyError::WeightCommitmentMismatch);
                }
                if dot(&eval_w_mle_four_russians(&w, &eq_lo), &eq_k) != proof.tile_evals[i] {
                    return Err(SumcheckVerifyError::WeightOpeningMismatch);
                }
            }
        }
        TileAuth::FpZoda(target) => {
            let plan = fp_zoda_plan(&m)?;
            for ((e, sample), &claim) in proof.entries.iter().zip(&proof.fp_samples).zip(&proof.tile_evals) {
                let root = e.fp_zoda.ok_or_else(|| shape("no Fp ZODA commitment"))?;
                let mut zt = chained_whir_transcript(tr, FP_ZODA_TR);
                let value = plan.verify(&mut zt, &root, target, &r_n[..a], &r_k, sample)
                    .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?;
                if value != claim { return Err(SumcheckVerifyError::WeightOpeningMismatch); }
                tr.absorb_bytes(b"fp_zoda_done", &zt.challenge_bytes32());
            }
        }
        TileAuth::Whir => {
            let params = whir_params(whir_vars(&m), false)?;
            for ((e, o), &v) in proof.entries.iter().zip(&proof.openings).zip(&proof.tile_evals) {
                let c = Commitment { root: e.whir_root.ok_or_else(|| shape("no WHIR root"))?, tree_nonce: None };
                let mut wt = chained_whir_transcript(tr, WHIR_TILE_TR);
                dsig_whir::verify(&params, &c, &[(tile_point(&m, &r_n[..a], &r_k), v)], o, &mut wt)
                    .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?;
                tr.absorb_bytes(b"whir_tile_done", &wt.challenge_bytes32());
            }
        }
    }
    Ok(())
}

// =================================================================================================
// Mixture-of-experts blocks
// =================================================================================================

/// The experts of one token, increasing, and the lowest-ranked of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Route {
    pub experts: Vec<u32>,
    pub threshold: u32,
}

/// The `k` largest logits, ties to the smaller index.
pub fn select_top_k(logits: &[i64], k: usize) -> Option<Route> {
    if k == 0 || k > logits.len() || logits.len() > DENSE as usize {
        return None;
    }
    let mut order: Vec<u32> = (0..logits.len() as u32).collect();
    order.sort_unstable_by_key(|&e| (std::cmp::Reverse(logits[e as usize]), e));
    let threshold = order[k - 1];
    let mut experts = order[..k].to_vec();
    experts.sort_unstable();
    Some(Route { experts, threshold })
}

/// Whether `route` is the top `k` of `logits`: `k` distinct experts with the threshold among them, and
/// one nonnegative slack per expert (`threshold_characterizes_topK`).
pub fn check_top_k(logits: &[i64], k: usize, route: &Route) -> bool {
    let (n, s, t) = (logits.len(), &route.experts, route.threshold);
    if k == 0 || s.len() != k || s.windows(2).any(|w| w[0] >= w[1]) || s[k - 1] as usize >= n || !s.contains(&t) {
        return false;
    }
    let gt = i128::from(logits[t as usize]);
    let mut members = s.iter().peekable();
    logits.iter().enumerate().all(|(e, &g)| {
        let inside = members.next_if(|&&m| m as usize == e).is_some();
        let (d, i) = (i128::from(g) - gt, e as i128 - i128::from(t));
        (if inside { d * n as i128 - i } else { -d * n as i128 + i - 1 }) >= 0
    })
}

/// A block of `t_tok` tokens entering a routed layer. `router` names the `E x d` router matrix;
/// expert `e` holds the matrices `(layer, slot, e)` for `slot` in `slots`, all reading `x`.
#[derive(Clone, Copy, Debug)]
pub struct MoeBlock<'a> {
    pub router: MatrixId,
    pub slots: &'a [u32],
    pub experts: usize,
    pub k: usize,
    pub t_tok: usize,
    pub x: &'a [Fp],
    /// Router output, `t_tok x experts`.
    pub logits: &'a [Fp],
}

/// The output of one expert matrix on the tokens routed to it, in token order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpertOutput {
    pub id: MatrixId,
    pub y: Vec<Fp>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct MoeProof {
    pub router: SegmentProof,
    pub routes: Vec<Route>,
    /// For each routed expert in increasing order, one proof per slot.
    pub segments: Vec<SegmentProof>,
}

impl MoeProof {
    pub fn proof_bytes(&self) -> usize {
        self.router.proof_bytes()
            + self.routes.iter().map(|r| 4 * r.experts.len() + 4).sum::<usize>()
            + self.segments.iter().map(SegmentProof::proof_bytes).sum::<usize>()
    }
}

impl MoeBlock<'_> {
    fn width(&self) -> usize {
        self.x.len() / self.t_tok.max(1)
    }

    fn check(&self) -> Result<(), SumcheckVerifyError> {
        let d = self.width();
        let distinct = self.slots.iter().enumerate().all(|(i, s)| !self.slots[..i].contains(s));
        if self.t_tok == 0 || self.t_tok > super::whir::MAX_PREFILL_TOKENS || self.x.len() != self.t_tok * d
            || self.t_tok.checked_mul(self.experts) != Some(self.logits.len())
            || self.k == 0 || self.k > self.experts || self.experts >= DENSE as usize || self.slots.is_empty()
            || !distinct || self.router.expert != DENSE
        {
            return Err(shape("mixture-of-experts block"));
        }
        Ok(())
    }

    /// The logits are integers, not residues: `|x W^T| <= max |x| max |M| d` is below `p / 2`.
    fn check_no_wrap(&self, router: &SegmentProof) -> Result<(), SumcheckVerifyError> {
        self.check_scale_bound(router.entries.iter().map(|e| e.scale_max).max().unwrap_or(0))
    }

    fn check_scale_bound(&self, m: u64) -> Result<(), SumcheckVerifyError> {
        let x = self.x.iter().map(|&v| fp_to_centered_i64(v).unsigned_abs()).max().unwrap_or(0);
        match u128::from(x).checked_mul(u128::from(m)).and_then(|v| v.checked_mul(self.width() as u128)) {
            Some(v) if v < 1 << 59 => Ok(()),
            _ => Err(shape("router input too large for integer logits")),
        }
    }

    fn logits_of(&self, t: usize) -> Vec<i64> {
        self.logits[t * self.experts..(t + 1) * self.experts].iter().map(|&v| fp_to_centered_i64(v)).collect()
    }

    /// The routes the logits give.
    pub fn routes(&self) -> Option<Vec<Route>> {
        (0..self.t_tok).map(|t| select_top_k(&self.logits_of(t), self.k)).collect()
    }

    /// Every matrix the routes use, with the rows of `x` its expert reads.
    pub fn expert_inputs(&self, routes: &[Route]) -> Vec<(MatrixId, usize, Vec<Fp>)> {
        let d = self.width();
        let mut used: Vec<u32> = routes.iter().flat_map(|r| r.experts.iter().copied()).collect();
        used.sort_unstable();
        used.dedup();
        let mut out = Vec::with_capacity(used.len() * self.slots.len());
        for e in used {
            let toks: Vec<usize> = (0..self.t_tok).filter(|&t| routes[t].experts.contains(&e)).collect();
            let x: Vec<Fp> = toks.iter().flat_map(|&t| self.x[t * d..(t + 1) * d].iter().copied()).collect();
            for &slot in self.slots {
                out.push((MatrixId { layer: self.router.layer, slot, expert: e }, toks.len(), x.clone()));
            }
        }
        out
    }

    fn router_projection(&self) -> Projection<'_> {
        Projection { id: self.router, t_tok: self.t_tok, x: self.x, y: self.logits }
    }

    fn absorb(&self, tr: &mut FourRussiansTranscript, routes: &[Route]) {
        tr.absorb_bytes(b"domain", MOE_DOMAIN);
        tr.absorb_u64(b"experts", self.experts as u64);
        tr.absorb_u64(b"k", self.k as u64);
        for &s in self.slots {
            tr.absorb_u64(b"slot", u64::from(s));
        }
        for r in routes {
            let b: Vec<u8> = r.experts.iter().chain([&r.threshold]).flat_map(|e| e.to_le_bytes()).collect();
            tr.absorb_bytes(b"route", &b);
        }
    }
}

/// Prove the router and the routed experts. `outputs` are in the order of
/// [`MoeBlock::expert_inputs`].
pub fn prove_moe(
    tr: &mut FourRussiansTranscript,
    manifest: &Manifest,
    source: &impl BlockSource,
    block: &MoeBlock<'_>,
    routes: Vec<Route>,
    outputs: &[ExpertOutput],
    auth: TileAuth,
) -> Result<MoeProof, SumcheckVerifyError> {
    block.check()?;
    if routes.len() != block.t_tok {
        return Err(shape("one route per token"));
    }
    block.absorb(tr, &routes);
    let router = prove_segment(tr, manifest, source, &block.router_projection(), auth)?;
    block.check_no_wrap(&router)?;
    let inputs = block.expert_inputs(&routes);
    if inputs.len() != outputs.len() {
        return Err(shape("expert outputs"));
    }
    let segments = inputs
        .iter()
        .zip(outputs)
        .map(|((id, t_tok, x), o)| {
            let p = Projection { id: *id, t_tok: *t_tok, x, y: &o.y };
            prove_segment(tr, manifest, source, &p, auth)
        })
        .collect::<Result<_, _>>()?;
    Ok(MoeProof { router, routes, segments })
}

/// Verify a routed block: the logits are the router's, each token's experts are the top `k` of its
/// logits, and the outputs are those experts' on the tokens routed to them.
pub fn verify_moe(
    tr: &mut FourRussiansTranscript,
    root: &ManifestRoot,
    source: Option<&impl BlockSource>,
    block: &MoeBlock<'_>,
    outputs: &[ExpertOutput],
    auth: TileAuth,
    proof: &MoeProof,
) -> Result<(), SumcheckVerifyError> {
    block.check()?;
    if proof.routes.len() != block.t_tok {
        return Err(shape("one route per token"));
    }
    if let Some(t) = (0..block.t_tok).find(|&t| !check_top_k(&block.logits_of(t), block.k, &proof.routes[t])) {
        return Err(shape(format!("token {t} is not routed to its top {}", block.k)));
    }
    block.absorb(tr, &proof.routes);
    verify_segment(tr, root, source, &block.router_projection(), auth, &proof.router)?;
    block.check_no_wrap(&proof.router)?;
    let inputs = block.expert_inputs(&proof.routes);
    if inputs.len() != outputs.len() || inputs.len() != proof.segments.len() {
        return Err(shape("expert outputs"));
    }
    for (((id, t_tok, x), o), s) in inputs.iter().zip(outputs).zip(&proof.segments) {
        if o.id != *id {
            return Err(shape("expert output order"));
        }
        verify_segment(tr, root, source, &Projection { id: *id, t_tok: *t_tok, x, y: &o.y }, auth, s)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;

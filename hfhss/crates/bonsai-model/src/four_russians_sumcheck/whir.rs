// SPDX-License-Identifier: AGPL-3.0-or-later
//! `T`-token batched Four-Russians matmul sumchecks over one joint `dsig-whir` weight checkpoint.
//!
//! The per-matrix [`super::prove_matmul_sumcheck`] path spends almost all of a `T = 1` proof in
//! the norm-bound `OuterLab71` opening of its weight matrix; the sumcheck itself is a few
//! milliseconds. This module moves the weight commitment to a different place and amortizes it:
//!
//! 1. [`WhirModelCheckpoint`] lays every projection matrix of a checkpoint release (exact dyadic
//!    effective weights `W[r, k] = T[r, k] * M[r, k / 128]`, `M = f16 * 2^24`, or the bare trits of
//!    an unscaled matrix) into ONE multilinear table over `Fp61` ([`TableLayout`]: each matrix in
//!    a power-of-two slot aligned to its own size) and commits it once with transparent
//!    (deterministic, non-zero-knowledge) `dsig-whir` at the `Standard128` shipped schedule. Anyone
//!    holding the weights recomputes the same [`WhirCheckpointPublic`].
//! 2. [`prove_batched_prefill_four_russians_whir`] proves a block of projections
//!    `Y_p = X_p W_{i_p}^T` (`T_p` tokens each) with one Thaler sumcheck per projection over the
//!    inner dimension, `Y~(r_t, r_n) = sum_k X~(r_t, k) W~(r_n, k)`, binding `W` with the hoisted
//!    `3^4 = 81` LUT kernel ([`super::eval_w_mle_four_russians`]). Every projection, whatever its
//!    `T_p`, leaves one weight claim `W_i~(r_n, r_k)`; all of them are opened together by a single
//!    WHIR opening of the checkpoint ([`WeightAuth::WhirCheckpoint`]). With
//!    [`WeightAuth::OpenWeight`] there is no weight opening at all: an auditor holding the packed
//!    weights evaluates each claim itself
//!    ([`verify_batched_prefill_four_russians_open_weight`]).
//! 3. Activations are either shipped and hashed ([`ActivationBinding::Opened`], chaining through
//!    [`super::ACTIVATION_COMMIT_DOMAIN`] like the per-matrix proof), or committed with
//!    zero-knowledge WHIR and opened only at the sumcheck points
//!    ([`ActivationBinding::WhirCommitted`]): the verifier then never sees `X` or `Y`, only the
//!    commitment and `2` claimed evaluations per projection. The sumcheck round messages are not
//!    masked, so this mode is succinct and hides the tables behind a hiding commitment, but the
//!    proof as a whole is not zero knowledge (each projection reveals `O(log K)` field elements
//!    of linear information about `X * W^T`).

use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript as DsigTranscript;
use dsig_whir::merkle::Digest as WhirDigest;
use dsig_whir::{Commitment, ProverState, WhirParams, WhirProof};

use super::{
    bind_x_rows, commit_fp_matrix, decode_4_trits, eq_evals, eval_deg2_at, eval_w_mle_four_russians,
    eval_w_mle_point, eval_x_mle, eval_y_mle, log2_ceil, turboshake256, B61Ext5, Fp,
    FourRussiansTranscript, PackedFourRussiansTernary, SumcheckVerifyError, ACTIVATION_COMMIT_DOMAIN,
    PTQ1_0_BLOCK_ELEMS,
};

/// Smallest table WHIR has a shipped schedule for in both modes.
pub const MIN_WHIR_TABLE_VARS: usize = 8;
/// Largest shipped WHIR schedule (`2^30` cells).
pub const MAX_WHIR_TABLE_VARS: usize = 30;
/// Largest token count of one projection.
pub const MAX_PREFILL_TOKENS: usize = 1 << 16;

const CHECKPOINT_DOMAIN: &[u8] = b"dww/4r-whir-checkpoint/v1";
const OPEN_WEIGHT_DOMAIN: &[u8] = b"dww/4r-open-weights/v1";
const BATCH_DOMAIN: &[u8] = b"dww/4r-batched-prefill/v1";
const WHIR_WEIGHTS_TR: &[u8] = b"dww/4r-whir-weights/v1";
const WHIR_ACTS_TR: &[u8] = b"dww/4r-whir-activations/v1";

// =================================================================================================
// Table layout: power-of-two slots aligned to their own size
// =================================================================================================

/// One `rows x cols` matrix in a [`TableLayout`]: cell `(r, c)` is table index
/// `offset + r * 2^col_vars + c`, and `offset` is a multiple of `2^(row_vars + col_vars)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableSlot {
    pub rows: usize,
    pub cols: usize,
    pub row_vars: usize,
    pub col_vars: usize,
    pub offset: usize,
}

impl TableSlot {
    pub fn vars(&self) -> usize {
        self.row_vars + self.col_vars
    }
}

/// Several matrices in one multilinear table of `2^num_vars` cells. Slots are placed largest
/// first, so each lands on a multiple of its own size and a claim on matrix `i` at `(r_row, r_col)`
/// is a claim on the table at [`TableLayout::point`] (the slot's high variables fixed to the bits
/// of `offset >> vars`). Cells outside every slot are zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableLayout {
    pub num_vars: usize,
    pub slots: Vec<TableSlot>,
}

impl TableLayout {
    /// The layout of `shapes` (`(rows, cols)` each), in the given order.
    pub fn plan(shapes: &[(usize, usize)]) -> Result<Self, SumcheckVerifyError> {
        if shapes.is_empty() || shapes.iter().any(|&(r, c)| r == 0 || c == 0) {
            return Err(SumcheckVerifyError::InvalidShape("table layout needs non-empty matrices".into()));
        }
        let mut slots: Vec<TableSlot> = shapes
            .iter()
            .map(|&(rows, cols)| TableSlot { rows, cols, row_vars: log2_ceil(rows), col_vars: log2_ceil(cols), offset: 0 })
            .collect();
        if slots.iter().any(|s| s.vars() > MAX_WHIR_TABLE_VARS) {
            return Err(SumcheckVerifyError::InvalidShape("matrix exceeds the largest WHIR table".into()));
        }
        let mut order: Vec<usize> = (0..slots.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(slots[i].vars()));
        let mut next = 0usize;
        for i in order {
            slots[i].offset = next;
            next += 1usize << slots[i].vars();
        }
        let num_vars = log2_ceil(next).max(MIN_WHIR_TABLE_VARS);
        if num_vars > MAX_WHIR_TABLE_VARS {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "joint table needs 2^{num_vars} cells (> 2^{MAX_WHIR_TABLE_VARS})"
            )));
        }
        Ok(Self { num_vars, slots })
    }

    /// The table point of matrix `slot` at row point `r_row` and column point `r_col`.
    pub fn point(&self, slot: usize, r_row: &[B61Ext5], r_col: &[B61Ext5]) -> Vec<B61Ext5> {
        let s = &self.slots[slot];
        assert!(r_row.len() == s.row_vars && r_col.len() == s.col_vars, "slot point arity");
        let mut pt = Vec::with_capacity(self.num_vars);
        pt.extend_from_slice(r_col);
        pt.extend_from_slice(r_row);
        let hi = s.offset >> s.vars();
        pt.extend((0..self.num_vars - s.vars()).map(|b| B61Ext5::from_u64(((hi >> b) & 1) as u64)));
        pt
    }

    /// Canonical bytes: `num_vars`, slot count, then `(rows, cols, offset)` per slot.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 + 24 * self.slots.len());
        out.extend_from_slice(&(self.num_vars as u64).to_le_bytes());
        out.extend_from_slice(&(self.slots.len() as u64).to_le_bytes());
        for s in &self.slots {
            out.extend_from_slice(&(s.rows as u64).to_le_bytes());
            out.extend_from_slice(&(s.cols as u64).to_le_bytes());
            out.extend_from_slice(&(s.offset as u64).to_le_bytes());
        }
        out
    }

    fn zero_table(&self) -> Vec<Fp> {
        vec![Fp::ZERO; 1usize << self.num_vars]
    }

    /// Copy a row-major `rows x cols` matrix into its slot.
    fn fill_dense(&self, table: &mut [Fp], slot: usize, data: &[Fp]) {
        let s = &self.slots[slot];
        debug_assert_eq!(data.len(), s.rows * s.cols);
        let stride = 1usize << s.col_vars;
        for (r, row) in data.chunks_exact(s.cols).enumerate() {
            let at = s.offset + r * stride;
            table[at..at + s.cols].copy_from_slice(row);
        }
    }
}

pub(super) fn whir_params(num_vars: usize, zk: bool) -> Result<WhirParams, SumcheckVerifyError> {
    WhirParams::new(num_vars, zk)
        .map_err(|e| SumcheckVerifyError::InvalidShape(format!("no shipped WHIR schedule for 2^{num_vars} (zk={zk}): {e:?}")))
}

// =================================================================================================
// Joint weight checkpoint
// =================================================================================================

/// What a weightless verifier holds of a checkpoint release: the layout of its matrices and the
/// root of the transparent WHIR commitment to their effective weights.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirCheckpointPublic {
    pub layout: TableLayout,
    pub root: WhirDigest,
}

impl WhirCheckpointPublic {
    /// `TurboSHAKE256(domain || layout || root)`: the 32-byte checkpoint identity proofs bind.
    pub fn digest(&self) -> [u8; 32] {
        let mut inp = Vec::with_capacity(CHECKPOINT_DOMAIN.len() + 64 + self.root.len());
        inp.extend_from_slice(CHECKPOINT_DOMAIN);
        inp.extend_from_slice(&self.layout.to_bytes());
        inp.extend_from_slice(&self.root);
        let mut out = [0u8; 32];
        turboshake256(&inp, 0x1F, &mut out);
        out
    }

    fn commitment(&self) -> Commitment {
        Commitment { root: self.root, tree_nonce: None }
    }
}

struct CommittedCheckpoint {
    public: WhirCheckpointPublic,
    params: WhirParams,
    state: ProverState,
}

/// The matrices of one checkpoint release, their joint [`TableLayout`], and (after
/// [`WhirModelCheckpoint::commit`]) the transparent WHIR commitment to their effective weights.
pub struct WhirModelCheckpoint {
    matrices: Vec<PackedFourRussiansTernary>,
    layout: TableLayout,
    open_weight_digest: [u8; 32],
    committed: Option<CommittedCheckpoint>,
}

impl std::fmt::Debug for WhirModelCheckpoint {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WhirModelCheckpoint")
            .field("matrices", &self.matrices.len())
            .field("layout", &self.layout)
            .field("committed", &self.committed.as_ref().map(|c| c.public.digest()))
            .finish()
    }
}

/// Hash of every matrix's shape, packed trit codes and group scales: what an open-weight
/// proof binds, recomputable by an auditor holding the weights without any commitment.
fn open_weight_digest(matrices: &[PackedFourRussiansTernary]) -> [u8; 32] {
    // Preserve the two-level transcript: the outer hash sees one 32-byte
    // digest per matrix. The inner hash reads the packed trits in place.
    let mut model = super::TurboShake256::new(0x1F);
    model.absorb(OPEN_WEIGHT_DOMAIN).absorb_u64(matrices.len() as u64);
    for m in matrices {
        let mut matrix = super::TurboShake256::new(0x1F);
        matrix.absorb_u64(m.rows as u64).absorb_u64(m.cols as u64).absorb(&m.packed);
        matrix.absorb(&[u8::from(m.group_scales_i64.is_some())]);
        if let Some(scales) = &m.group_scales_i64 {
            super::absorb_le_words(&mut matrix, scales, |v| v.to_le_bytes());
        }
        model.absorb(&matrix.digest32());
    }
    model.digest32()
}

#[cfg(test)]
mod streaming_tests {
    use super::*;
    use crate::four_russians_sumcheck::fp_from_i64;

    // Independent reference for the original, contiguous transcript.
    fn one_shot(bytes: &[u8]) -> [u8; 32] {
        let mut digest = [0; 32];
        turboshake256(bytes, 0x1F, &mut digest);
        digest
    }

    #[test]
    fn streaming_digest_field_matrix_matches_contiguous_bytes() {
        // 7/8/9 tag bytes + two shape words + 14 field elements give
        // 135/136/137 bytes. Repeat at subsequent rate and scratch boundaries.
        for tag in [b"matrix0".as_slice(), b"matrix01", b"matrix012", ACTIVATION_COMMIT_DOMAIN] {
            for len in [0, 1, 14, 31, 48, 116, 133, 135, 136, 137, 269, 271, 272, 273, 2048] {
                let data: Vec<_> = (0..len).map(|i| fp_from_i64(i as i64 * 137 - 511)).collect();
                for (rows, cols) in [(1, len), (len, 1)] {
                    let mut reference = tag.to_vec();
                    reference.extend((rows as u64).to_le_bytes());
                    reference.extend((cols as u64).to_le_bytes());
                    for value in &data {
                        reference.extend(value.value().to_le_bytes());
                    }
                    assert_eq!(commit_fp_matrix(tag, rows, cols, &data), one_shot(&reference));
                }
            }
        }
    }

    fn contiguous_weights(weights: &[PackedFourRussiansTernary]) -> [u8; 32] {
        let mut outer = OPEN_WEIGHT_DOMAIN.to_vec();
        outer.extend((weights.len() as u64).to_le_bytes());
        for m in weights {
            let mut bytes = (m.rows as u64).to_le_bytes().to_vec();
            bytes.extend((m.cols as u64).to_le_bytes());
            bytes.extend_from_slice(&m.packed);
            match &m.group_scales_i64 {
                None => bytes.push(0),
                Some(scales) => {
                    bytes.push(1);
                    for v in scales {
                        bytes.extend(v.to_le_bytes());
                    }
                }
            }
            outer.extend(one_shot(&bytes));
        }
        one_shot(&outer)
    }

    #[test]
    fn streaming_digest_open_weights_match_contiguous_bytes() {
        let mut matrices = Vec::new();
        // Four rows pack to one byte per column. With shape and flag,
        // these unscaled encodings straddle one and two full rate blocks.
        for cols in [118, 119, 120, 254, 255, 256] {
            let trits: Vec<_> = (0..4 * cols).map(|i| (i % 3) as i8 - 1).collect();
            matrices.push(PackedFourRussiansTernary::from_trits(4, cols, &trits).unwrap());
        }
        // Partial last strips, signed scales, exact 136-word chunks and tails.
        for (rows, cols) in [(3, 128), (17, 2048), (33, 2048), (65, 512)] {
            let trits: Vec<_> = (0..rows * cols).map(|i| ((i / 7) % 3) as i8 - 1).collect();
            let scales = (0..rows * (cols / 128)).map(|i| (i as i64 - 42) * 65536).collect();
            matrices.push(PackedFourRussiansTernary::from_trits_with_group128_scales(
                rows, cols, &trits, scales,
            ).unwrap());
        }
        for count in 0..=matrices.len() {
            assert_eq!(open_weight_digest(&matrices[..count]), contiguous_weights(&matrices[..count]));
        }
        matrices.reverse();
        assert_eq!(open_weight_digest(&matrices), contiguous_weights(&matrices));
    }
}

/// Write matrix `w`'s effective weights into its slot, one 4-row strip per task.
pub(super) fn fill_effective_weights(region: &mut [Fp], w: &PackedFourRussiansTernary, col_vars: usize) {
    let stride = 1usize << col_vars;
    let strip_cells = 4 * stride;
    let lut: [[i8; 4]; 81] = std::array::from_fn(|c| decode_4_trits(c as u8));
    let groups = w.cols / PTQ1_0_BLOCK_ELEMS;
    let fill_strip = |m: usize, chunk: &mut [Fp]| {
        let codes = &w.packed[m * w.cols..(m + 1) * w.cols];
        for (k, &code) in codes.iter().enumerate() {
            let trits = lut[code as usize];
            for (lane, &t) in trits.iter().enumerate() {
                let r = 4 * m + lane;
                if t == 0 || r >= w.rows || lane * stride >= chunk.len() {
                    continue;
                }
                let mag = match &w.group_scales_fp {
                    Some(sc) => sc[r * groups + k / PTQ1_0_BLOCK_ELEMS],
                    None => Fp::ONE,
                };
                chunk[lane * stride + k] = if t == 1 { mag } else { -mag };
            }
        }
    };
    let used = (w.rows * stride).min(region.len());
    let region = &mut region[..used];
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(64);
    let strips_per_task = w.strips.div_ceil(threads).max(1);
    std::thread::scope(|scope| {
        for (task, block) in region.chunks_mut(strips_per_task * strip_cells).enumerate() {
            let fill_strip = &fill_strip;
            scope.spawn(move || {
                for (j, chunk) in block.chunks_mut(strip_cells).enumerate() {
                    fill_strip(task * strips_per_task + j, chunk);
                }
            });
        }
    });
}

impl WhirModelCheckpoint {
    /// Lay out `matrices` (in order: matrix `i` is `matrix_idx = i`). Commits nothing yet.
    pub fn new(matrices: Vec<PackedFourRussiansTernary>) -> Result<Self, SumcheckVerifyError> {
        let shapes: Vec<(usize, usize)> = matrices.iter().map(|m| (m.rows, m.cols)).collect();
        let layout = TableLayout::plan(&shapes)?;
        let open_weight_digest = open_weight_digest(&matrices);
        Ok(Self { matrices, layout, open_weight_digest, committed: None })
    }

    pub fn layout(&self) -> &TableLayout {
        &self.layout
    }

    pub fn num_matrices(&self) -> usize {
        self.matrices.len()
    }

    pub fn matrix(&self, idx: usize) -> &PackedFourRussiansTernary {
        &self.matrices[idx]
    }

    /// The digest an [`WeightAuth::OpenWeight`] proof binds.
    pub fn open_weight_digest(&self) -> [u8; 32] {
        self.open_weight_digest
    }

    /// The joint table of effective weights (`2^num_vars` cells).
    pub fn effective_weight_table(&self) -> Vec<Fp> {
        let mut table = self.layout.zero_table();
        for (i, w) in self.matrices.iter().enumerate() {
            let s = self.layout.slots[i];
            fill_effective_weights(&mut table[s.offset..s.offset + (1usize << s.vars())], w, s.col_vars);
        }
        table
    }

    /// Commit the joint table once (transparent `Standard128` WHIR; deterministic, so anyone
    /// holding the weights reproduces the same root). Idempotent.
    pub fn commit(&mut self) -> Result<&WhirCheckpointPublic, SumcheckVerifyError> {
        if self.committed.is_none() {
            let params = whir_params(self.layout.num_vars, false)?;
            let table = self.effective_weight_table();
            // A transparent commitment draws no randomness; the generator is never read.
            let mut rng = XofRng::from_seed([0u8; 32]);
            let (commitment, state) = dsig_whir::commit(&params, &table, &mut rng);
            let public = WhirCheckpointPublic { layout: self.layout.clone(), root: commitment.root };
            self.committed = Some(CommittedCheckpoint { public, params, state });
        }
        Ok(&self.committed.as_ref().expect("committed").public)
    }

    pub fn public(&self) -> Option<&WhirCheckpointPublic> {
        self.committed.as_ref().map(|c| &c.public)
    }
}

// =================================================================================================
// Batched prefill proof
// =================================================================================================

/// How a batched proof authenticates its weight claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WeightAuth {
    /// One WHIR opening of the committed checkpoint covers every projection's `W~(r_n, r_k)`.
    WhirCheckpoint,
    /// No weight opening: the verifier holds the packed weights and evaluates each claim.
    OpenWeight,
}

/// How a batched proof binds its activations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActivationBinding {
    /// `X` and `Y` travel in the proof under [`ACTIVATION_COMMIT_DOMAIN`] hashes.
    Opened,
    /// `X` and `Y` of every projection are committed in one zero-knowledge WHIR table and opened
    /// only at the sumcheck points.
    WhirCommitted,
}

impl WeightAuth {
    fn tag(self) -> u64 {
        match self {
            WeightAuth::WhirCheckpoint => 1,
            WeightAuth::OpenWeight => 2,
        }
    }
}

impl ActivationBinding {
    fn tag(self) -> u64 {
        match self {
            ActivationBinding::Opened => 1,
            ActivationBinding::WhirCommitted => 2,
        }
    }
}

/// One projection of a prefill block: `Y = X W_{matrix_idx}^T` for `t_tok` tokens, `X` row-major
/// `t_tok x cols`, `Y` row-major `t_tok x rows`.
#[derive(Clone, Copy, Debug)]
pub struct PrefillProjection<'a> {
    pub matrix_idx: usize,
    pub t_tok: usize,
    pub x: &'a [Fp],
    pub y: &'a [Fp],
}

/// The sumcheck of one projection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchedProjectionProof {
    pub matrix_idx: usize,
    pub t_tok: usize,
    /// Claimed `Y~(r_t, r_n)`.
    pub claim_y: B61Ext5,
    /// `log2(K_pad)` rounds `(q(0), q(1), q(2))`.
    pub round_polys: Vec<(B61Ext5, B61Ext5, B61Ext5)>,
    /// Claimed `X~(r_t, r_k)`.
    pub eval_x: B61Ext5,
    /// Claimed `W~(r_n, r_k)`.
    pub eval_w: B61Ext5,
}

/// The activations of a block, per [`ActivationBinding`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActivationOpening {
    Opened { x: Vec<Vec<Fp>>, y: Vec<Vec<Fp>> },
    WhirCommitted { commitment: Commitment, proof: WhirProof },
}

/// A batched prefill proof: one sumcheck per projection, at most one WHIR opening of the
/// weight checkpoint, and the activation binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchedPrefillProof {
    pub weight_auth: WeightAuth,
    /// [`WhirCheckpointPublic::digest`] or [`WhirModelCheckpoint::open_weight_digest`].
    pub weight_binding: [u8; 32],
    pub projections: Vec<BatchedProjectionProof>,
    pub activations: ActivationOpening,
    /// Present exactly for [`WeightAuth::WhirCheckpoint`].
    pub weight_opening: Option<WhirProof>,
}

impl BatchedPrefillProof {
    pub fn activation_binding(&self) -> ActivationBinding {
        match self.activations {
            ActivationOpening::Opened { .. } => ActivationBinding::Opened,
            ActivationOpening::WhirCommitted { .. } => ActivationBinding::WhirCommitted,
        }
    }

    /// Bytes of the canonical encoding (counts as `u32`, extension elements `40 B`).
    pub fn proof_bytes(&self) -> usize {
        let proj: usize = self.projections.iter().map(|p| 16 + 40 * 3 + 4 + 120 * p.round_polys.len()).sum();
        let acts = match &self.activations {
            ActivationOpening::Opened { x, y } => {
                x.iter().chain(y.iter()).map(|v| 4 + 8 * v.len()).sum::<usize>()
            }
            ActivationOpening::WhirCommitted { commitment, proof } => {
                commitment.to_bytes().len() + proof.to_bytes().len()
            }
        };
        let weights = self.weight_opening.as_ref().map_or(1, |p| 1 + p.to_bytes().len());
        2 + 32 + 4 + proj + acts + weights
    }

    /// Bytes of the weight opening alone (`0` for open-weight proofs).
    pub fn weight_opening_bytes(&self) -> usize {
        self.weight_opening.as_ref().map_or(0, |p| p.to_bytes().len())
    }
}

fn whir_err_weights(_: dsig_whir::WhirError) -> SumcheckVerifyError {
    SumcheckVerifyError::WeightOpeningMismatch
}

fn whir_err_acts(_: dsig_whir::WhirError) -> SumcheckVerifyError {
    SumcheckVerifyError::ActivationOpeningMismatch
}

/// Activation table layout: slot `2p` is `X_p` (`t x cols`), slot `2p + 1` is `Y_p` (`t x rows`).
fn activation_layout(shapes: &[(usize, usize, usize)]) -> Result<TableLayout, SumcheckVerifyError> {
    let mut s = Vec::with_capacity(2 * shapes.len());
    for &(t, rows, cols) in shapes {
        s.push((t, cols));
        s.push((t, rows));
    }
    TableLayout::plan(&s)
}

fn absorb_header(
    tr: &mut FourRussiansTranscript,
    weight_auth: WeightAuth,
    weight_binding: &[u8; 32],
    binding: ActivationBinding,
    shapes: &[(usize, usize, usize, usize)],
) {
    tr.absorb_bytes(b"domain", BATCH_DOMAIN);
    tr.absorb_u64(b"weight_auth", weight_auth.tag());
    tr.absorb_bytes(b"weight_binding", weight_binding);
    tr.absorb_u64(b"activation_binding", binding.tag());
    tr.absorb_u64(b"projections", shapes.len() as u64);
    for &(idx, t, rows, cols) in shapes {
        tr.absorb_u64(b"matrix_idx", idx as u64);
        tr.absorb_u64(b"t_tok", t as u64);
        tr.absorb_u64(b"rows", rows as u64);
        tr.absorb_u64(b"cols", cols as u64);
    }
}

fn absorb_whir_commitment(tr: &mut FourRussiansTranscript, layout: &TableLayout, c: &Commitment) {
    tr.absorb_bytes(b"act_layout", &layout.to_bytes());
    tr.absorb_bytes(b"act_commitment", &c.to_bytes());
}

/// A WHIR transcript chained to the current state of the outer transcript.
pub(super) fn chained_whir_transcript(tr: &FourRussiansTranscript, domain: &[u8]) -> DsigTranscript {
    let mut t = DsigTranscript::new(domain);
    t.absorb(b"4r-state", &tr.digest());
    t
}

struct ProjectionChallenges {
    r_t: Vec<B61Ext5>,
    r_n: Vec<B61Ext5>,
    r_k: Vec<B61Ext5>,
}

/// One inner-dimension sumcheck over `f(k) = X~(r_t, k)`, `g(k) = W~(r_n, k)` (both `2^log_k`).
pub(super) fn prove_inner_sumcheck(
    tr: &mut FourRussiansTranscript,
    mut f: Vec<B61Ext5>,
    mut g: Vec<B61Ext5>,
    log_k: usize,
) -> (Vec<(B61Ext5, B61Ext5, B61Ext5)>, Vec<B61Ext5>, B61Ext5, B61Ext5) {
    let mut round_polys = Vec::with_capacity(log_k);
    let mut r_k = Vec::with_capacity(log_k);
    let mut len = f.len();
    for _ in 0..log_k {
        let half = len / 2;
        let (mut q0, mut q1, mut q2) = (B61Ext5::ZERO, B61Ext5::ZERO, B61Ext5::ZERO);
        for b in 0..half {
            let (f0, f1, g0, g1) = (f[2 * b], f[2 * b + 1], g[2 * b], g[2 * b + 1]);
            q0 = q0 + f0 * g0;
            q1 = q1 + f1 * g1;
            q2 = q2 + (f1 + f1 - f0) * (g1 + g1 - g0);
        }
        tr.absorb_ext5(b"q0", q0);
        tr.absorb_ext5(b"q1", q1);
        tr.absorb_ext5(b"q2", q2);
        let r = tr.challenge_ext5(b"r_k");
        round_polys.push((q0, q1, q2));
        r_k.push(r);
        for b in 0..half {
            f[b] = f[2 * b] + (f[2 * b + 1] - f[2 * b]) * r;
            g[b] = g[2 * b] + (g[2 * b + 1] - g[2 * b]) * r;
        }
        len = half;
    }
    (round_polys, r_k, f[0], g[0])
}

/// Prove a prefill block over `checkpoint` (see the module docs). With
/// [`WeightAuth::WhirCheckpoint`] the checkpoint must be committed. The prover does not check
/// that `Y = X W^T`: a false `Y` yields a proof the verifier rejects.
pub fn prove_batched_prefill_four_russians_whir(
    transcript: &mut FourRussiansTranscript,
    checkpoint: &WhirModelCheckpoint,
    projections: &[PrefillProjection<'_>],
    weight_auth: WeightAuth,
    activation_binding: ActivationBinding,
) -> Result<BatchedPrefillProof, SumcheckVerifyError> {
    if projections.is_empty() {
        return Err(SumcheckVerifyError::InvalidShape("empty prefill block".into()));
    }
    let mut shapes = Vec::with_capacity(projections.len());
    for p in projections {
        if p.matrix_idx >= checkpoint.num_matrices() {
            return Err(SumcheckVerifyError::InvalidShape(format!("no matrix {}", p.matrix_idx)));
        }
        let w = checkpoint.matrix(p.matrix_idx);
        if p.t_tok == 0
            || p.t_tok > MAX_PREFILL_TOKENS
            || p.x.len() != p.t_tok * w.cols
            || p.y.len() != p.t_tok * w.rows
        {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "projection on matrix {}: T={}, W={}x{}, X={}, Y={}",
                p.matrix_idx,
                p.t_tok,
                w.rows,
                w.cols,
                p.x.len(),
                p.y.len()
            )));
        }
        shapes.push((p.matrix_idx, p.t_tok, w.rows, w.cols));
    }
    let weight_binding = match weight_auth {
        WeightAuth::WhirCheckpoint => checkpoint
            .public()
            .ok_or_else(|| SumcheckVerifyError::InvalidShape("checkpoint is not committed".into()))?
            .digest(),
        WeightAuth::OpenWeight => checkpoint.open_weight_digest(),
    };
    absorb_header(transcript, weight_auth, &weight_binding, activation_binding, &shapes);

    // Activation binding, before any challenge.
    let mut act_state: Option<(TableLayout, WhirParams, ProverState)> = None;
    match activation_binding {
        ActivationBinding::Opened => {
            for (p, &(_, t, rows, cols)) in projections.iter().zip(&shapes) {
                transcript.absorb_bytes(b"x_commit", &commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, t, cols, p.x));
                transcript.absorb_bytes(b"y_commit", &commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, t, rows, p.y));
            }
        }
        ActivationBinding::WhirCommitted => {
            let dims: Vec<(usize, usize, usize)> = shapes.iter().map(|&(_, t, r, c)| (t, r, c)).collect();
            let layout = activation_layout(&dims)?;
            let mut table = layout.zero_table();
            for (i, p) in projections.iter().enumerate() {
                layout.fill_dense(&mut table, 2 * i, p.x);
                layout.fill_dense(&mut table, 2 * i + 1, p.y);
            }
            let params = whir_params(layout.num_vars, true)?;
            let mut rng = XofRng::from_os().map_err(|e| SumcheckVerifyError::InvalidShape(format!("OS entropy: {e}")))?;
            let (commitment, state) = dsig_whir::commit(&params, &table, &mut rng);
            absorb_whir_commitment(transcript, &layout, &commitment);
            act_state = Some((layout, params, state));
        }
    }

    let mut proofs = Vec::with_capacity(projections.len());
    let mut chals = Vec::with_capacity(projections.len());
    for (p, &(idx, t, rows, cols)) in projections.iter().zip(&shapes) {
        let w = checkpoint.matrix(idx);
        let (log_t, log_n, log_k) = (log2_ceil(t), log2_ceil(rows), log2_ceil(cols));
        let r_t = transcript.challenge_vec(b"r_t", log_t);
        let r_n = transcript.challenge_vec(b"r_n", log_n);
        let f = bind_x_rows(p.x, t, cols, &r_t);
        let mut g = eval_w_mle_four_russians(w, &eq_evals(&r_n));
        g.resize(1usize << log_k, B61Ext5::ZERO);
        let claim_y = eval_y_mle(p.y, t, rows, &r_t, &r_n);
        transcript.absorb_ext5(b"claim_y", claim_y);
        let (round_polys, r_k, eval_x, eval_w) = prove_inner_sumcheck(transcript, f, g, log_k);
        transcript.absorb_ext5(b"eval_x", eval_x);
        transcript.absorb_ext5(b"eval_w", eval_w);
        proofs.push(BatchedProjectionProof { matrix_idx: idx, t_tok: t, claim_y, round_polys, eval_x, eval_w });
        chals.push(ProjectionChallenges { r_t, r_n, r_k });
    }

    // One WHIR opening for every weight claim of the block.
    let weight_opening = match weight_auth {
        WeightAuth::OpenWeight => None,
        WeightAuth::WhirCheckpoint => {
            let cp = checkpoint.committed.as_ref().expect("checked above");
            let claims: Vec<(Vec<B61Ext5>, B61Ext5)> = proofs
                .iter()
                .zip(&chals)
                .map(|(pp, c)| (cp.public.layout.point(pp.matrix_idx, &c.r_n, &c.r_k), pp.eval_w))
                .collect();
            let state = cp.state.try_clone_transparent().expect("checkpoint commitment is transparent");
            let mut wt = chained_whir_transcript(transcript, WHIR_WEIGHTS_TR);
            let pf = dsig_whir::open(&cp.params, state, &claims, &mut wt).map_err(whir_err_weights)?;
            transcript.absorb_bytes(b"whir_weights_done", &wt.challenge_bytes32());
            Some(pf)
        }
    };

    let activations = match act_state {
        None => ActivationOpening::Opened {
            x: projections.iter().map(|p| p.x.to_vec()).collect(),
            y: projections.iter().map(|p| p.y.to_vec()).collect(),
        },
        Some((layout, params, state)) => {
            let claims = activation_claims(&layout, &proofs, &chals);
            let commitment = *state.commitment();
            let mut at = chained_whir_transcript(transcript, WHIR_ACTS_TR);
            let proof = dsig_whir::open(&params, state, &claims, &mut at).map_err(whir_err_acts)?;
            transcript.absorb_bytes(b"whir_acts_done", &at.challenge_bytes32());
            ActivationOpening::WhirCommitted { commitment, proof }
        }
    };

    Ok(BatchedPrefillProof { weight_auth, weight_binding, projections: proofs, activations, weight_opening })
}

fn activation_claims(
    layout: &TableLayout,
    proofs: &[BatchedProjectionProof],
    chals: &[ProjectionChallenges],
) -> Vec<(Vec<B61Ext5>, B61Ext5)> {
    let mut claims = Vec::with_capacity(2 * proofs.len());
    for (i, (pp, c)) in proofs.iter().zip(chals).enumerate() {
        claims.push((layout.point(2 * i, &c.r_t, &c.r_k), pp.eval_x));
        claims.push((layout.point(2 * i + 1, &c.r_t, &c.r_n), pp.claim_y));
    }
    claims
}

enum WeightVerifier<'a> {
    Checkpoint(&'a WhirCheckpointPublic),
    OpenWeight(&'a WhirModelCheckpoint),
}

impl WeightVerifier<'_> {
    fn shape(&self, idx: usize) -> Option<(usize, usize)> {
        match self {
            WeightVerifier::Checkpoint(p) => p.layout.slots.get(idx).map(|s| (s.rows, s.cols)),
            WeightVerifier::OpenWeight(c) => (idx < c.num_matrices()).then(|| (c.matrix(idx).rows, c.matrix(idx).cols)),
        }
    }
}

/// Weightless verification (Gear 3): every weight claim is checked by one WHIR opening against
/// the published checkpoint `public`.
pub fn verify_batched_prefill_four_russians_whir(
    transcript: &mut FourRussiansTranscript,
    proof: &BatchedPrefillProof,
    public: &WhirCheckpointPublic,
) -> Result<(), SumcheckVerifyError> {
    verify_batched(transcript, proof, WeightVerifier::Checkpoint(public))
}

/// Open-weight verification (Gear 2): the auditor holds the packed weights and evaluates every
/// claim `W~(r_n, r_k)` with the Four-Russians kernel; the proof carries no weight opening.
pub fn verify_batched_prefill_four_russians_open_weight(
    transcript: &mut FourRussiansTranscript,
    proof: &BatchedPrefillProof,
    weights: &WhirModelCheckpoint,
) -> Result<(), SumcheckVerifyError> {
    verify_batched(transcript, proof, WeightVerifier::OpenWeight(weights))
}

fn verify_batched(
    transcript: &mut FourRussiansTranscript,
    proof: &BatchedPrefillProof,
    wv: WeightVerifier<'_>,
) -> Result<(), SumcheckVerifyError> {
    let shape_err = |why: &str| SumcheckVerifyError::InvalidShape(why.into());
    let (auth, expected_binding) = match &wv {
        WeightVerifier::Checkpoint(p) => (WeightAuth::WhirCheckpoint, p.digest()),
        WeightVerifier::OpenWeight(c) => (WeightAuth::OpenWeight, c.open_weight_digest()),
    };
    if proof.weight_auth != auth || proof.weight_opening.is_some() != (auth == WeightAuth::WhirCheckpoint) {
        return Err(shape_err("weight authentication mode"));
    }
    if proof.weight_binding != expected_binding {
        return Err(SumcheckVerifyError::WeightCommitmentMismatch);
    }
    if proof.projections.is_empty() || proof.projections.len() > dsig_whir::schedule::MAX_CLAIMS / 2 {
        return Err(shape_err("projection count"));
    }
    let mut shapes = Vec::with_capacity(proof.projections.len());
    for pp in &proof.projections {
        let (rows, cols) = wv.shape(pp.matrix_idx).ok_or_else(|| shape_err("unknown matrix"))?;
        if pp.t_tok == 0 || pp.t_tok > MAX_PREFILL_TOKENS || pp.round_polys.len() != log2_ceil(cols) {
            return Err(shape_err("projection shape"));
        }
        shapes.push((pp.matrix_idx, pp.t_tok, rows, cols));
    }
    let binding = proof.activation_binding();
    absorb_header(transcript, auth, &proof.weight_binding, binding, &shapes);

    let act_layout = match &proof.activations {
        ActivationOpening::Opened { x, y } => {
            if x.len() != shapes.len() || y.len() != shapes.len() {
                return Err(shape_err("activation count"));
            }
            for (i, &(_, t, rows, cols)) in shapes.iter().enumerate() {
                if x[i].len() != t * cols || y[i].len() != t * rows {
                    return Err(shape_err("activation length"));
                }
                transcript.absorb_bytes(b"x_commit", &commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, t, cols, &x[i]));
                transcript.absorb_bytes(b"y_commit", &commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, t, rows, &y[i]));
            }
            None
        }
        ActivationOpening::WhirCommitted { commitment, .. } => {
            let dims: Vec<(usize, usize, usize)> = shapes.iter().map(|&(_, t, r, c)| (t, r, c)).collect();
            let layout = activation_layout(&dims)?;
            absorb_whir_commitment(transcript, &layout, commitment);
            Some(layout)
        }
    };

    let mut chals = Vec::with_capacity(shapes.len());
    for (i, (pp, &(idx, t, rows, cols))) in proof.projections.iter().zip(&shapes).enumerate() {
        let r_t = transcript.challenge_vec(b"r_t", log2_ceil(t));
        let r_n = transcript.challenge_vec(b"r_n", log2_ceil(rows));
        if let ActivationOpening::Opened { y, .. } = &proof.activations {
            if pp.claim_y != eval_y_mle(&y[i], t, rows, &r_t, &r_n) {
                return Err(SumcheckVerifyError::InitialClaimMismatch);
            }
        }
        transcript.absorb_ext5(b"claim_y", pp.claim_y);
        let mut claim = pp.claim_y;
        let mut r_k = Vec::with_capacity(pp.round_polys.len());
        for (round, &(q0, q1, q2)) in pp.round_polys.iter().enumerate() {
            if q0 + q1 != claim {
                return Err(SumcheckVerifyError::RoundSumMismatch { round });
            }
            transcript.absorb_ext5(b"q0", q0);
            transcript.absorb_ext5(b"q1", q1);
            transcript.absorb_ext5(b"q2", q2);
            let r = transcript.challenge_ext5(b"r_k");
            claim = eval_deg2_at(q0, q1, q2, r);
            r_k.push(r);
        }
        transcript.absorb_ext5(b"eval_x", pp.eval_x);
        transcript.absorb_ext5(b"eval_w", pp.eval_w);
        if claim != pp.eval_x * pp.eval_w {
            return Err(SumcheckVerifyError::FinalEvaluationMismatch);
        }
        if let ActivationOpening::Opened { x, .. } = &proof.activations {
            if pp.eval_x != eval_x_mle(&x[i], t, cols, &r_t, &r_k) {
                return Err(SumcheckVerifyError::ActivationOpeningMismatch);
            }
        }
        if let WeightVerifier::OpenWeight(c) = &wv {
            if pp.eval_w != eval_w_mle_point(c.matrix(idx), &r_n, &r_k) {
                return Err(SumcheckVerifyError::WeightOpeningMismatch);
            }
        }
        chals.push(ProjectionChallenges { r_t, r_n, r_k });
    }

    if let (WeightVerifier::Checkpoint(public), Some(wp)) = (&wv, &proof.weight_opening) {
        let params = whir_params(public.layout.num_vars, false)?;
        let claims: Vec<(Vec<B61Ext5>, B61Ext5)> = proof
            .projections
            .iter()
            .zip(&chals)
            .map(|(pp, c)| (public.layout.point(pp.matrix_idx, &c.r_n, &c.r_k), pp.eval_w))
            .collect();
        let mut wt = chained_whir_transcript(transcript, WHIR_WEIGHTS_TR);
        dsig_whir::verify(&params, &public.commitment(), &claims, wp, &mut wt).map_err(whir_err_weights)?;
        transcript.absorb_bytes(b"whir_weights_done", &wt.challenge_bytes32());
    }

    if let (Some(layout), ActivationOpening::WhirCommitted { commitment, proof: ap }) = (&act_layout, &proof.activations) {
        let params = whir_params(layout.num_vars, true)?;
        let claims = activation_claims(layout, &proof.projections, &chals);
        let mut at = chained_whir_transcript(transcript, WHIR_ACTS_TR);
        dsig_whir::verify(&params, commitment, &claims, ap, &mut at).map_err(whir_err_acts)?;
        transcript.absorb_bytes(b"whir_acts_done", &at.challenge_bytes32());
    }
    Ok(())
}

#[cfg(test)]
mod tests;

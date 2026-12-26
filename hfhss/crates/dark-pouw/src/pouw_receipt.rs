// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact `hfhss -> dreggference` audit receipt bridge for `Ternary-Bonsai-2.5-27B`.
//!
//! # Honest Scope
//!
//! During inference, `Ternary-Bonsai-2.5-27B` verifies 100% of its 401 routed matmuls off-chain
//! via pre-decrypt `Settled` (`p61 * M61` / `M31` Freivalds), three-custodian `Ext2` `MAC2`
//! checks, and `PTQ1_0`-bound `WinningTileProof`s. The receipt below is checked off-chain by
//! [`BonsaiAuditReceipt::verify`]. No Solana program verifies a `DPWT` tile, a `PTJ1` / `PTC1`
//! column verdict or an `ErasureReceipt`: `dreggference-col-dispute` is the `Dispute58` court for
//! `StreamReinsPIRe-PTQ1` products, a different statement.
//!
//! This module carries a session's eight commitments
//! `(model_ptq1_root, prompt_commitment, response_commitment, winning_tile_digest,
//! settled_digest, mac2_root, erasure_receipt_digest, col_dispute_job_digest)` as a
//! [`BonsaiAuditStatement`] that [`BonsaiAuditReceipt::verify`] **recomputes from the artifacts** (it is never
//! trusted as shipped), and binds the sub-artifacts to each other and to the Solana dispute job
//! `(claimant, source_job)` through one carried [`SettledStatement`]. Exactly these links are checked:
//! - settled <-> verifier: `settled_statement_digest(settled) == exp.settled_digest` (the digest of the
//!   verifier's own verify-before-decrypt `Settled` token), relation `Q5Lift`, `a_abs_max = H5`;
//! - settled <-> `DPWT` tile <-> job: `settled.context == bonsai_audit_settle_context(tile.header.root,
//!   claimant, source_job, prompt_commitment)`: the settlement was run for this tile's job root and this job;
//! - settled <-> `PTJ1` column opening: `(settled.m, settled.k, settled.n) == (m, k, n)` and
//!   `settled.output_digest == q5_lift_dispute_digest(m, k, n, row_tree_root, output_tree_root)`, i.e. the
//!   opened row tree and output tree are the very `B_c` rows and `Y5 mod Q5` the settlement checked;
//! - `PTJ1` <-> model: every column tile opening and the `DPWT` `PTQ1_0` opening authenticate under
//!   `model_ptq1_root`, and the `DPWT` `(k, n)` equals the opening's;
//! - `PTJ1` job <-> session: `col_dispute_job_digest` absorbs `(claimant, source_job, prompt_commitment,
//!   response_commitment)`; the receipt-level `PTJ1` exports use the carried `(claimant, source_job)`;
//! - erasure <-> verifier: the attested receipt verifies under the pinned custodians, `prev_commits`, scope.
//!
//! Not linked here (verifier-pinned values only): `mac2_root`; the content behind `prompt_commitment` /
//! `response_commitment`; `settled.w_digest` vs `model_ptq1_root` (two encodings of `W` with no shared
//! opening); and the `DPWT` job tree's `A` planes vs `B_c`, which rest on the settler having derived the
//! context from that tile's job root.
//!
//! Emitted byte-exact wire artifacts (no outer SNARK wraps them):
//! 1. Byte-exact `dreggference-wire` `DPWT` (`WinningTileProof` + `Ptq1WeightOpening`) bytes.
//! 2. Byte-exact `dreggference-wire` `ErasureReceipt` (`17 + 224 N B` algebraic core + `17 + 427 N B`
//!    `prev_commits`-chained, N-of-N strict Ed448 custodian-attested receipt; `689 B` / `1,298 B` at `N = 3`).
//! 3. Byte-exact **`PTJ1`** (`198 B` job, `136 B` ix-0 args
//!    `root || n || m || row_tree_root || claimant || source_job`, `32 B` ix-1 `output_tree_root`, `1,205 B`
//!    `PTC1` cache holding the `1,160 B` `40`-tile `K = 5120` column opening, and ix-4 `resolve`
//!    witness `row_i40 || claimed || row_path || output_path`).

use crate::bonsai_ternary_pouw::{
    q5_lift_dispute_digest, q5_output_leaves, q5_row_leaves, H5, Q5,
};
use crate::field::{Prime, PRIMES18};
use crate::pouw::{DigestMode, Dims, Header};
use crate::proof_freivalds::{Settled, SettledRelation, SettledStatement, WinningTileProof};
use crate::vulkan_miner::{PTQ1_BLOCK_BYTES, TILE};
use crate::weight_binding::{
    ptq1_block_leaf_hash, verify_winning_tile_ptq1, Ptq1WeightOpening, Ptq1WeightTree,
    RegisteredPtq1Weight,
};
use crate::xof::{ds, merkle_verify, Digest, Ts};
use dark_pcg_custody::erasure_attestation::{
    erasure_receipt_bytes, erasure_receipt_core_bytes, CustodianPk, ErasureReceipt, ErasureReject, ErasureScope,
};

use hfhss_wire::erasure::{erasure_attestation_digest, DecodedAttestation};

pub use hfhss_wire::col_dispute::sha256_matrix::{
    build_col_dispute_matrix_tree, col_dispute_matrix_node, col_dispute_matrix_root,
    col_dispute_output_leaf, col_dispute_row_leaf, encode_bc_row_i40,
};
pub use hfhss_wire::col_dispute::{
    col_dispute_cache_size, col_dispute_cache_size_ext, col_dispute_tree_depth, decode_signed_i40,
    dot_ptq1_column_mod_q5, valid_col_dispute_dims, BONSAI_K5120_CACHE_SIZE,
    BONSAI_K5120_COL_BYTES, COL_DISPUTE_CACHE_HEADER, COL_DISPUTE_CACHE_TAG,
    COL_DISPUTE_IX0_ARGS_LEN, COL_DISPUTE_IX0_ARGS_LEN_EXT, COL_DISPUTE_IX1_ARGS_LEN,
    COL_DISPUTE_IX2_ARGS_LEN, COL_DISPUTE_JOB_SIZE, COL_DISPUTE_JOB_SIZE_EXT, COL_DISPUTE_JOB_TAG,
    COL_DISPUTE_MAX_K, COL_DISPUTE_MAX_N, COL_DISPUTE_NODE_DOMAIN, COL_DISPUTE_OUTPUT_DOMAIN,
    COL_DISPUTE_ROW_DOMAIN, COL_DISPUTE_SBF_GROUPS, COL_DISPUTE_SBF_K, COL_DISPUTE_WIDTHS,
    COL_GROUP_BYTES,
};
pub use hfhss_wire::pouw::TILE_BUNDLE_MAGIC;

const DS_AUDIT: u8 = 0x31;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuditReceiptError {
    MalformedWire(&'static str),
    StatementMismatch,
    ModelRootMismatch,
    TileHeaderMismatch,
    PowTargetMismatch,
    DisputeCoordinateMismatch,
    WinningTileRejected,
    WinningTileDigestMismatch,
    SettledDigestMismatch,
    ErasureDigestMismatch,
    ColDisputeJobDigestMismatch,
    ErasureRejected(ErasureReject),
    RowOutOfI40Range,
    RowTreeProofMismatch,
    OutputTreeProofMismatch,
    ColumnTileAuthFailed(usize),
    ColumnSliceMismatch(usize),
    ForgedColumnDot { claimed: u64, actual: u64 },
    UnsupportedSbfDimensions { k: u32, n: u32, m: u32 },
    /// The receipt's `(claimant, source_job)` is not the verifier's dispute job.
    JobBindingMismatch,
    /// The carried settlement is not a `Q5Lift` over `|B_c| <= H5`.
    SettledRelationMismatch,
    /// The carried settlement's `(m, k, n)` differs from the `PTJ1` opening / `DPWT` tile.
    SettledShapeMismatch,
    /// The carried settlement was not run under this tile's job root and this `(claimant, source_job, prompt)`.
    SettledContextMismatch,
    /// The carried settlement's output commitment is not the opened `(row_tree_root, output_tree_root)`.
    SettledOutputMismatch,
}

/// Settlement context an audited session must pass to `settle_q5_lift`: binds the `DPWT` tile's job root,
/// the Solana dispute job `(claimant, source_job)` and the prompt commitment (all fixed before the product
/// is computed; the response commitment is produced after decryption and is bound by the statement).
pub fn bonsai_audit_settle_context(
    tile_job_root: &Digest,
    claimant: &[u8; 32],
    source_job: &[u8; 32],
    prompt_commitment: &Digest,
) -> Digest {
    let mut h = Ts::new(DS_AUDIT);
    h.absorb(b"hfhss/bonsai-audit/settle-context/v1")
        .absorb(tile_job_root)
        .absorb(claimant)
        .absorb(source_job)
        .absorb(prompt_commitment);
    h.digest()
}

/// Deterministic commitment to one verified [`SettledStatement`] (every field, including `output_digest`).
pub fn settled_statement_digest(st: &SettledStatement) -> Digest {
    let rel = match st.relation {
        SettledRelation::IntegerGemm => 0u8,
        SettledRelation::Q5Lift => 1u8,
        SettledRelation::GemmModP61 => 2u8,
        SettledRelation::GemmModM31 => 3u8,
    };
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"hfhss/bonsai-audit/settled/v2")
        .absorb(&[rel])
        .absorb_u64(st.m as u64)
        .absorb_u64(st.k as u64)
        .absorb_u64(st.n as u64)
        .absorb_u64(st.a_abs_max)
        .absorb(&st.a_digest)
        .absorb(&st.w_digest)
        .absorb(&st.output_digest)
        .absorb(&st.context);
    h.digest()
}

/// Every cross-artifact link of the carried settlement (shared by [`BonsaiAuditReceipt::build`] and
/// [`BonsaiAuditReceipt::verify`]): `Q5Lift` relation, shape equal to the opening, context derived from the
/// tile job root and job, output commitment equal to the opened `PTJ1` roots.
fn check_settled_binding(
    st: &SettledStatement,
    tile_job_root: &Digest,
    claimant: &[u8; 32],
    source_job: &[u8; 32],
    prompt_commitment: &Digest,
    scp: &SingleColumnPtq1Proof,
) -> Result<(), AuditReceiptError> {
    if st.relation != SettledRelation::Q5Lift || st.a_abs_max != H5 {
        return Err(AuditReceiptError::SettledRelationMismatch);
    }
    if (st.m, st.k, st.n) != (scp.m as usize, scp.k as usize, scp.n as usize) {
        return Err(AuditReceiptError::SettledShapeMismatch);
    }
    if st.context != bonsai_audit_settle_context(tile_job_root, claimant, source_job, prompt_commitment) {
        return Err(AuditReceiptError::SettledContextMismatch);
    }
    if st.output_digest != q5_lift_dispute_digest(st.m, st.k, st.n, &scp.row_tree_root, &scp.output_tree_root) {
        return Err(AuditReceiptError::SettledOutputMismatch);
    }
    Ok(())
}

/// Deterministic digest of a serialized `DPWT` tile dispute bundle.
pub fn winning_tile_bundle_digest(dpwt_bytes: &[u8]) -> Digest {
    let mut h = Ts::new(DS_AUDIT);
    h.absorb(b"hfhss/bonsai-audit/tile/v1")
        .absorb_u64(dpwt_bytes.len() as u64)
        .absorb(dpwt_bytes);
    h.digest()
}

/// Deterministic digest of an attested [`ErasureReceipt`]: the attestation digest the custodians
/// signed (binds the settlement `scope`, realm, target, `prev_commits`, `commits`, and the full
/// `17 + 224 N` byte algebraic core).
pub fn erasure_receipt_digest(rc: &ErasureReceipt, scope: &ErasureScope) -> Digest {
    rc.attestation_digest(scope)
}

/// Session-level Bonsai-27B audit statement binding all eight cryptographic commitments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BonsaiAuditStatement {
    pub model_ptq1_root: Digest,
    pub prompt_commitment: Digest,
    pub response_commitment: Digest,
    pub winning_tile_digest: Digest,
    pub settled_digest: Digest,
    pub mac2_root: Digest,
    pub erasure_receipt_digest: Digest,
    pub col_dispute_job_digest: Digest,
}

impl BonsaiAuditStatement {
    pub const WIRE_BYTES: usize = 8 * 32;

    pub fn to_bytes(&self) -> [u8; Self::WIRE_BYTES] {
        let mut out = [0u8; Self::WIRE_BYTES];
        out[0..32].copy_from_slice(&self.model_ptq1_root);
        out[32..64].copy_from_slice(&self.prompt_commitment);
        out[64..96].copy_from_slice(&self.response_commitment);
        out[96..128].copy_from_slice(&self.winning_tile_digest);
        out[128..160].copy_from_slice(&self.settled_digest);
        out[160..192].copy_from_slice(&self.mac2_root);
        out[192..224].copy_from_slice(&self.erasure_receipt_digest);
        out[224..256].copy_from_slice(&self.col_dispute_job_digest);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::WIRE_BYTES {
            return None;
        }
        Some(Self {
            model_ptq1_root: b[0..32].try_into().ok()?,
            prompt_commitment: b[32..64].try_into().ok()?,
            response_commitment: b[64..96].try_into().ok()?,
            winning_tile_digest: b[96..128].try_into().ok()?,
            settled_digest: b[128..160].try_into().ok()?,
            mac2_root: b[160..192].try_into().ok()?,
            erasure_receipt_digest: b[192..224].try_into().ok()?,
            col_dispute_job_digest: b[224..256].try_into().ok()?,
        })
    }

    /// Canonical domain-separated transcript digest binding every field of the statement.
    pub fn transcript_digest(&self) -> Digest {
        let mut h = Ts::new(DS_AUDIT);
        h.absorb(b"hfhss/bonsai-audit/statement/v2").absorb(&self.to_bytes());
        h.digest()
    }
}

// ---------------------------------------------------------------------------------------------------------
// 1. Exact `dreggference-wire` DPWT (`TileDisputeBundle`) binary codec
// ---------------------------------------------------------------------------------------------------------

/// Decoded `PTQ1_0` tile dispute bundle matching `dreggference-wire::pouw::TileDisputeBundle`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedPtq1TileBundle {
    pub header: Header,
    pub dims: Dims,
    pub num_primes: u8,
    pub digest_mode: DigestMode,
    pub target: u64,
    pub proof: WinningTileProof,
    pub opening: Ptq1WeightOpening,
}

/// Serialize `(Header, Dims, WinningTileProof, Ptq1WeightOpening)` into the exact `DPWT` binary
/// wire format via the single authoritative `hfhss_wire::pouw::TileDisputeBundle`.
#[allow(clippy::too_many_arguments)]
pub fn encode_tile_dispute_bundle_ptq1(
    header: &Header,
    dims: &Dims,
    num_primes: u8,
    digest_mode: DigestMode,
    target: u64,
    pf: &WinningTileProof,
    opening: &Ptq1WeightOpening,
) -> Result<Vec<u8>, AuditReceiptError> {
    if num_primes == 0 || num_primes as usize > PRIMES18.len() {
        return Err(AuditReceiptError::MalformedWire("invalid num_primes"));
    }
    let dm = match digest_mode {
        DigestMode::TurboShake256 => hfhss_wire::pouw::DigestMode::TurboShake256,
        DigestMode::NhUniversalTurboShake => hfhss_wire::pouw::DigestMode::NhUniversalTurboShake,
        DigestMode::ArxFold => {
            return Err(AuditReceiptError::MalformedWire("ArxFold not valid on dreggference-wire"));
        }
    };
    if pf.a_path.len() > u8::MAX as usize
        || pf.b_path.len() > u8::MAX as usize
        || opening.path.len() > u8::MAX as usize
    {
        return Err(AuditReceiptError::MalformedWire("merkle path too deep"));
    }
    let bundle = hfhss_wire::pouw::TileDisputeBundle {
        header: *header,
        dims: *dims,
        num_primes,
        digest_mode: dm,
        target,
        proof: Some(pf.clone()),
        opening: hfhss_wire::pouw::TileOpeningKind::Ptq1(opening.clone()),
    };
    Ok(bundle.to_bytes())
}

/// Parse a `DPWT` `PTQ1_0` tile dispute bundle emitted by [`encode_tile_dispute_bundle_ptq1`].
pub fn decode_tile_dispute_bundle_ptq1(bytes: &[u8]) -> Option<DecodedPtq1TileBundle> {
    let b = hfhss_wire::pouw::TileDisputeBundle::from_bytes(bytes)?;
    let proof = b.proof?;
    let hfhss_wire::pouw::TileOpeningKind::Ptq1(opening) = b.opening else {
        return None;
    };
    let digest_mode = match b.digest_mode {
        hfhss_wire::pouw::DigestMode::TurboShake256 => DigestMode::TurboShake256,
        hfhss_wire::pouw::DigestMode::NhUniversalTurboShake => DigestMode::NhUniversalTurboShake,
    };
    Some(DecodedPtq1TileBundle {
        header: b.header,
        dims: b.dims,
        num_primes: b.num_primes,
        digest_mode,
        target: b.target,
        proof,
        opening,
    })
}

// ---------------------------------------------------------------------------------------------------------
// 2. Exact `dreggference-col-dispute` `PTJ1` / `PTC1` Single-Column `PTQ1_0` Opening
//    (generalized across all Bonsai-27B shapes: K in {5120, 6144, 10240, 17408}, N <= 248,320)
// ---------------------------------------------------------------------------------------------------------

/// Single-column `PTQ1_0` dispute proof (`1,160 B` column payload at `K = 5120`), authenticated
/// against a canonical [`Ptq1WeightTree`] root and byte-exact with `dreggference-col-dispute`
/// **`PTJ1`** (`198 B` job, `136 B` ix-0, `32 B` ix-1, `1,205 B` `PTC1` cache, ix-4 witness).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleColumnPtq1Proof {
    pub model_ptq1_root: Digest,
    pub k: u32,
    pub n: u32,
    /// Number of ciphertext rows `M` committed in `row_tree_root` and `output_tree_root`.
    pub m: u32,
    pub col_j: u32,
    pub row_t: u32,
    /// Root of the `M`-leaf `dreggference/Bc-i40/v1` input-row SHA-256 Merkle tree (ix-0).
    pub row_tree_root: Digest,
    /// Sibling hashes opening `row_t` to `row_tree_root` (`tree_depth(m)` hashes).
    pub row_merkle_path: Vec<Digest>,
    /// Root of the `M * N`-leaf `dreggference/Yq5/v1` output-matrix SHA-256 Merkle tree (ix-1).
    pub output_tree_root: Digest,
    /// Sibling hashes opening `(row_t, col_j)` to `output_tree_root` (`tree_depth(m * n)` hashes).
    pub output_merkle_path: Vec<Digest>,
    /// Claimed output value `Y5[row_t, col_j] mod Q5` committed at leaf `row_t * n + col_j`.
    pub claimed_dot_mod_q5: u64,
    /// Compact single-column opening: `(K / 128) * 29` bytes (`1,160 B = 1.13 KiB` at `K = 5120`).
    pub column_bytes: Vec<u8>,
    /// Full `128 x 128` tile Merkle openings authenticating every `29 B` slice of `column_bytes`
    /// against `model_ptq1_root` (matching `dreggference-col-dispute` instruction 3).
    pub tile_openings: Vec<Ptq1WeightOpening>,
}

impl SingleColumnPtq1Proof {
    /// Open column `col_j` of `tree` against row `row_t` of an `m x k` centered ciphertext matrix
    /// `bc_rows` and an `m x n` claimed output matrix `y5_mod_q5` (each entry in `[0, Q5)`).
    pub fn open(
        tree: &Ptq1WeightTree,
        bc_rows: &[i64],
        y5_mod_q5: &[u64],
        m: usize,
        col_j: usize,
        row_t: u32,
    ) -> Result<Self, AuditReceiptError> {
        let (k, n) = (tree.record.k, tree.record.n);
        if m == 0
            || k == 0
            || n == 0
            || k % TILE != 0
            || n % TILE != 0
            || col_j >= n
            || (row_t as usize) >= m
            || bc_rows.len() != m * k
            || y5_mod_q5.len() != m * n
        {
            return Err(AuditReceiptError::MalformedWire("invalid PTJ1 column opening dims"));
        }
        let row_leaves = q5_row_leaves(bc_rows, m, k).ok_or(AuditReceiptError::RowOutOfI40Range)?;
        let (row_tree_root, row_merkle_path) = build_col_dispute_matrix_tree(&row_leaves, row_t as usize)
            .ok_or(AuditReceiptError::MalformedWire("empty row tree"))?;

        let out_leaves =
            q5_output_leaves(y5_mod_q5, m, n).ok_or(AuditReceiptError::MalformedWire("output cell >= Q5"))?;
        let cell_idx = (row_t as usize) * n + col_j;
        let (output_tree_root, output_merkle_path) = build_col_dispute_matrix_tree(&out_leaves, cell_idx)
            .ok_or(AuditReceiptError::MalformedWire("empty output tree"))?;
        let claimed_dot_mod_q5 = y5_mod_q5[cell_idx];

        let column_bytes = tree.extract_column_bytes(col_j);
        let groups = k / TILE;
        let bj = col_j / TILE;
        let tile_openings = (0..groups).map(|bl| tree.open_tile(bl, bj)).collect();
        Ok(Self {
            model_ptq1_root: tree.record.root,
            k: k as u32,
            n: n as u32,
            m: m as u32,
            col_j: col_j as u32,
            row_t,
            row_tree_root,
            row_merkle_path,
            output_tree_root,
            output_merkle_path,
            claimed_dot_mod_q5,
            column_bytes,
            tile_openings,
        })
    }

    /// Deterministic statement digest binding the `PTJ1` job parameters, roots and coordinate to the Solana
    /// dispute job `(claimant, source_job)` and the session's `(prompt_commitment, response_commitment)`, so
    /// one opening cannot be presented for another job sharing the same row root.
    pub fn job_statement_digest(
        &self,
        claimant: &[u8; 32],
        source_job: &[u8; 32],
        prompt_commitment: &Digest,
        response_commitment: &Digest,
    ) -> Digest {
        let mut h = Ts::new(DS_AUDIT);
        h.absorb(b"hfhss/bonsai-audit/ptj1-job/v2")
            .absorb(&COL_DISPUTE_JOB_TAG)
            .absorb(&self.model_ptq1_root)
            .absorb_u64(self.k as u64)
            .absorb_u64(self.n as u64)
            .absorb_u64(self.m as u64)
            .absorb_u64(self.col_j as u64)
            .absorb_u64(self.row_t as u64)
            .absorb(&self.row_tree_root)
            .absorb(&self.output_tree_root)
            .absorb_u64(self.claimed_dot_mod_q5)
            .absorb(claimant)
            .absorb(source_job)
            .absorb(prompt_commitment)
            .absorb(response_commitment);
        h.digest()
    }

    /// Compact single-column payload (`1,160 B = 1.13 KiB` at `K = 5120`).
    pub fn column_data_bytes(&self) -> &[u8] {
        &self.column_bytes
    }

    /// Enforce any valid full-model Bonsai-27B SBF geometry (`K` multiple of `128`, `K <= 32,768`,
    /// covering `{5120, 6144, 10240, 17408}`, and `N` multiple of `128`, `N <= 248,320`).
    pub fn check_sbf_general_shape(&self) -> Result<(), AuditReceiptError> {
        let (k, n) = (self.k as usize, self.n as usize);
        let groups = k / TILE;
        if !valid_col_dispute_dims(k, n)
            || self.m == 0
            || self.col_j >= self.n
            || self.row_t >= self.m
            || self.column_bytes.len() != groups * COL_GROUP_BYTES
            || self.tile_openings.len() != groups
        {
            return Err(AuditReceiptError::UnsupportedSbfDimensions {
                k: self.k,
                n: self.n,
                m: self.m,
            });
        }
        Ok(())
    }

    /// Enforce legacy fixed `K = 5120` geometry (`GROUPS = 40`, `198 B` `PTJ1`, `1,205 B` `PTC1`).
    pub fn check_sbf_deployed_shape(&self) -> Result<(), AuditReceiptError> {
        self.check_sbf_general_shape()?;
        if self.k as usize != COL_DISPUTE_SBF_K {
            return Err(AuditReceiptError::UnsupportedSbfDimensions {
                k: self.k,
                n: self.n,
                m: self.m,
            });
        }
        Ok(())
    }

    /// Generalized `PTC1` cache account bytes (`45 + (K/128) * 29 B`), byte-exact with
    /// `dreggference-col-dispute` across all Bonsai-27B shapes (`K in {5120, 6144, 10240, 17408}`, `N <= 248,320`).
    pub fn to_col_dispute_cache_bytes_ext(&self) -> Result<Vec<u8>, AuditReceiptError> {
        self.check_sbf_general_shape()?;
        let groups = (self.k as usize) / TILE;
        let mut out = Vec::with_capacity(col_dispute_cache_size_ext(self.k as usize));
        out.extend_from_slice(&COL_DISPUTE_CACHE_TAG);
        out.extend_from_slice(&self.model_ptq1_root);
        out.extend_from_slice(&self.n.to_le_bytes());
        out.extend_from_slice(&self.col_j.to_le_bytes());
        // `loaded` is the on-chain `u8` group counter; `check_sbf_general_shape` caps `K` at
        // `COL_DISPUTE_MAX_K = 255 * 128`, and the conversion is checked rather than truncated.
        out.push(u8::try_from(groups).map_err(|_| AuditReceiptError::UnsupportedSbfDimensions {
            k: self.k,
            n: self.n,
            m: self.m,
        })?);
        out.extend_from_slice(&self.column_bytes);
        Ok(out)
    }

    /// Generalized 141-byte ix-0/ix-6 instruction (`0u8 || ix0_args_136 || k: u32 LE`) for wide `K != 5120`.
    pub fn to_col_dispute_job_ix0_instruction_ext(
        &self,
        claimant: &[u8; 32],
        source_job: &[u8; 32],
    ) -> Result<[u8; 1 + COL_DISPUTE_IX0_ARGS_LEN_EXT], AuditReceiptError> {
        self.check_sbf_general_shape()?;
        let mut out = [0u8; 1 + COL_DISPUTE_IX0_ARGS_LEN_EXT];
        out[0] = 0u8;
        out[1..33].copy_from_slice(&self.model_ptq1_root);
        out[33..37].copy_from_slice(&self.n.to_le_bytes());
        out[37..41].copy_from_slice(&self.m.to_le_bytes());
        out[41..73].copy_from_slice(&self.row_tree_root);
        out[73..105].copy_from_slice(claimant);
        out[105..137].copy_from_slice(source_job);
        out[137..141].copy_from_slice(&self.k.to_le_bytes());
        Ok(out)
    }

    /// Standard 41-byte ix-2 instruction (`2u8 || root || n || col_j`); account size `45 + (K/128)*29` selects `K`.
    pub fn to_col_dispute_cache_ix2_instruction_ext(
        &self,
    ) -> Result<[u8; 1 + COL_DISPUTE_IX2_ARGS_LEN], AuditReceiptError> {
        self.check_sbf_general_shape()?;
        let mut out = [0u8; 1 + COL_DISPUTE_IX2_ARGS_LEN];
        out[0] = 2u8;
        out[1..33].copy_from_slice(&self.model_ptq1_root);
        out[33..37].copy_from_slice(&self.n.to_le_bytes());
        out[37..41].copy_from_slice(&self.col_j.to_le_bytes());
        Ok(out)
    }

    /// Generalized `PTJ1` `202 B` job account bytes (`198 B` prefix || `k: u32 LE`).
    pub fn to_col_dispute_job_account_bytes_ext(
        &self,
        claimant: &[u8; 32],
        source_job: &[u8; 32],
        actual_dot: Option<u64>,
    ) -> Result<[u8; COL_DISPUTE_JOB_SIZE_EXT], AuditReceiptError> {
        self.check_sbf_general_shape()?;
        let mut out = [0u8; COL_DISPUTE_JOB_SIZE_EXT];
        out[0..4].copy_from_slice(&COL_DISPUTE_JOB_TAG);
        out[4..36].copy_from_slice(&self.model_ptq1_root);
        out[36..40].copy_from_slice(&self.n.to_le_bytes());
        out[40..44].copy_from_slice(&self.m.to_le_bytes());
        out[44..76].copy_from_slice(&self.row_tree_root);
        out[76..108].copy_from_slice(claimant);
        out[108..140].copy_from_slice(&self.output_tree_root);
        out[166..198].copy_from_slice(source_job);
        out[198..202].copy_from_slice(&self.k.to_le_bytes());
        match actual_dot {
            None => {
                out[140] = 1;
                out[141] = 0;
            }
            Some(actual) => {
                out[140] = 2;
                out[141] = if actual == self.claimed_dot_mod_q5 { 2 } else { 3 };
                out[142..146].copy_from_slice(&self.row_t.to_le_bytes());
                out[146..150].copy_from_slice(&self.col_j.to_le_bytes());
                out[150..158].copy_from_slice(&self.claimed_dot_mod_q5.to_le_bytes());
                out[158..166].copy_from_slice(&actual.to_le_bytes());
            }
        }
        Ok(out)
    }

    /// Concatenated ix-3 tile witness stream across all `K / 128` groups (generalized for arbitrary `K`).
    pub fn all_tile_witness_bytes_ext(&self) -> Result<Vec<u8>, AuditReceiptError> {
        self.check_sbf_general_shape()?;
        let groups = (self.k as usize) / TILE;
        let mut out = Vec::new();
        for bl in 0..groups {
            let w = self
                .tile_witness_bytes(bl)
                .ok_or(AuditReceiptError::ColumnTileAuthFailed(bl))?;
            out.extend_from_slice(&w);
        }
        Ok(out)
    }

    /// Generalized ix-4 resolve witness (`5 * K` B row_i40 || claimed || row_path || output_path).
    pub fn to_col_dispute_resolve_witness_ext(&self, bc_row: &[i64]) -> Result<Vec<u8>, AuditReceiptError> {
        self.check_sbf_general_shape()?;
        if bc_row.len() != self.k as usize {
            return Err(AuditReceiptError::MalformedWire("bc_row length mismatch"));
        }
        let row_i40 = encode_bc_row_i40(bc_row).ok_or(AuditReceiptError::RowOutOfI40Range)?;
        let mut out = Vec::with_capacity(
            row_i40.len() + 8 + 32 * (self.row_merkle_path.len() + self.output_merkle_path.len()),
        );
        out.extend_from_slice(&row_i40);
        out.extend_from_slice(&self.claimed_dot_mod_q5.to_le_bytes());
        for sib in &self.row_merkle_path {
            out.extend_from_slice(sib);
        }
        for sib in &self.output_merkle_path {
            out.extend_from_slice(sib);
        }
        Ok(out)
    }

    /// Exact `PTC1` cache account bytes (`45 + 40 * 29 = 1,205 B`) matching
    /// `dreggference-col-dispute` (`K = 5120`) after all `40` tile authentications complete.
    pub fn to_col_dispute_cache_bytes(&self) -> Result<Vec<u8>, AuditReceiptError> {
        self.check_sbf_deployed_shape()?;
        let mut out = Vec::with_capacity(BONSAI_K5120_CACHE_SIZE);
        out.extend_from_slice(&COL_DISPUTE_CACHE_TAG);
        out.extend_from_slice(&self.model_ptq1_root);
        out.extend_from_slice(&self.n.to_le_bytes());
        out.extend_from_slice(&self.col_j.to_le_bytes());
        out.push(COL_DISPUTE_SBF_GROUPS as u8);
        out.extend_from_slice(&self.column_bytes);
        Ok(out)
    }

    /// Exact 136-byte instruction-0 `PTJ1` job-init argument payload for `dreggference-col-dispute`:
    /// `root (32) || n (4) || m (4) || row_tree_root (32) || claimant (32) || source_job (32)`.
    pub fn to_col_dispute_job_ix0_args(
        &self,
        claimant: &[u8; 32],
        source_job: &[u8; 32],
    ) -> Result<[u8; COL_DISPUTE_IX0_ARGS_LEN], AuditReceiptError> {
        self.check_sbf_deployed_shape()?;
        let mut out = [0u8; COL_DISPUTE_IX0_ARGS_LEN];
        out[0..32].copy_from_slice(&self.model_ptq1_root);
        out[32..36].copy_from_slice(&self.n.to_le_bytes());
        out[36..40].copy_from_slice(&self.m.to_le_bytes());
        out[40..72].copy_from_slice(&self.row_tree_root);
        out[72..104].copy_from_slice(claimant);
        out[104..136].copy_from_slice(source_job);
        Ok(out)
    }

    /// Exact 137-byte instruction-0 data (`0u8 || ix0_args`) for `dreggference-col-dispute`.
    pub fn to_col_dispute_job_ix0_instruction(
        &self,
        claimant: &[u8; 32],
        source_job: &[u8; 32],
    ) -> Result<[u8; 1 + COL_DISPUTE_IX0_ARGS_LEN], AuditReceiptError> {
        let args = self.to_col_dispute_job_ix0_args(claimant, source_job)?;
        let mut out = [0u8; 1 + COL_DISPUTE_IX0_ARGS_LEN];
        out[0] = 0u8;
        out[1..].copy_from_slice(&args);
        Ok(out)
    }

    /// Exact 33-byte instruction-1 data (`1u8 || output_tree_root`) for `dreggference-col-dispute`.
    pub fn to_col_dispute_claim_ix1_instruction(
        &self,
    ) -> Result<[u8; 1 + COL_DISPUTE_IX1_ARGS_LEN], AuditReceiptError> {
        self.check_sbf_deployed_shape()?;
        let mut out = [0u8; 1 + COL_DISPUTE_IX1_ARGS_LEN];
        out[0] = 1u8;
        out[1..].copy_from_slice(&self.output_tree_root);
        Ok(out)
    }

    /// Exact 41-byte instruction-2 data (`2u8 || root || n || col_j`) for `dreggference-col-dispute`.
    pub fn to_col_dispute_cache_ix2_instruction(
        &self,
    ) -> Result<[u8; 1 + COL_DISPUTE_IX2_ARGS_LEN], AuditReceiptError> {
        self.check_sbf_deployed_shape()?;
        let mut out = [0u8; 1 + COL_DISPUTE_IX2_ARGS_LEN];
        out[0] = 2u8;
        out[1..33].copy_from_slice(&self.model_ptq1_root);
        out[33..37].copy_from_slice(&self.n.to_le_bytes());
        out[37..41].copy_from_slice(&self.col_j.to_le_bytes());
        Ok(out)
    }

    /// Exact 198-byte `PTJ1` job account state matching `dreggference-col-dispute` (`JOB_SIZE = 198`).
    ///
    /// When `actual_dot` is `None`, returns the post-ix-1 committed state (`status = 1, verdict = 0`).
    /// When `actual_dot` is `Some(actual)`, returns the post-ix-4 final resolved state
    /// (`honest => status = 2, verdict = 2`; `fraud => status = 2, verdict = 3`).
    pub fn to_col_dispute_job_account_bytes(
        &self,
        claimant: &[u8; 32],
        source_job: &[u8; 32],
        actual_dot: Option<u64>,
    ) -> Result<[u8; COL_DISPUTE_JOB_SIZE], AuditReceiptError> {
        let ix0_args = self.to_col_dispute_job_ix0_args(claimant, source_job)?;
        let mut out = [0u8; COL_DISPUTE_JOB_SIZE];
        out[0..4].copy_from_slice(&COL_DISPUTE_JOB_TAG);
        out[4..108].copy_from_slice(&ix0_args[..104]);
        out[166..198].copy_from_slice(source_job);
        out[108..140].copy_from_slice(&self.output_tree_root);
        match actual_dot {
            None => {
                out[140] = 1;
                out[141] = 0;
            }
            Some(actual) => {
                out[140] = 2;
                out[141] = if actual == self.claimed_dot_mod_q5 { 2 } else { 3 };
                out[142..146].copy_from_slice(&self.row_t.to_le_bytes());
                out[146..150].copy_from_slice(&self.col_j.to_le_bytes());
                out[150..158].copy_from_slice(&self.claimed_dot_mod_q5.to_le_bytes());
                out[158..166].copy_from_slice(&actual.to_le_bytes());
            }
        }
        Ok(out)
    }

    /// Exact witness bytes for `dreggference-col-dispute` instruction 3 (`authenticate_next`)
    /// at group `bl`: `tile_blocks (3584 B) || tile_q (128 B) || merkle_path (32 * depth B)`.
    pub fn tile_witness_bytes(&self, bl: usize) -> Option<Vec<u8>> {
        let op = self.tile_openings.get(bl)?;
        let mut out = Vec::with_capacity(op.blocks.len() + op.q.len() + 32 * op.path.len());
        out.extend_from_slice(&op.blocks);
        for &qv in &op.q {
            out.push(qv as u8);
        }
        for sib in &op.path {
            out.extend_from_slice(sib);
        }
        Some(out)
    }

    /// Concatenated ix-3 tile witness stream across all `40` groups of `K = 5120`.
    pub fn all_tile_witness_bytes(&self) -> Result<Vec<u8>, AuditReceiptError> {
        self.check_sbf_deployed_shape()?;
        let mut out = Vec::new();
        for bl in 0..COL_DISPUTE_SBF_GROUPS {
            let w = self
                .tile_witness_bytes(bl)
                .ok_or(AuditReceiptError::ColumnTileAuthFailed(bl))?;
            out.extend_from_slice(&w);
        }
        Ok(out)
    }

    /// Exact witness bytes for `dreggference-col-dispute` instruction 4 (`resolve`):
    /// `row_i40 (5 * 5120 B) || claimed_dot_mod_q5 (8 B LE) || row_merkle_path || output_merkle_path`.
    pub fn to_col_dispute_resolve_witness(&self, bc_row: &[i64]) -> Result<Vec<u8>, AuditReceiptError> {
        self.check_sbf_deployed_shape()?;
        if bc_row.len() != COL_DISPUTE_SBF_K {
            return Err(AuditReceiptError::MalformedWire("bc_row length mismatch"));
        }
        let row_i40 = encode_bc_row_i40(bc_row).ok_or(AuditReceiptError::RowOutOfI40Range)?;
        let mut out = Vec::with_capacity(
            row_i40.len() + 8 + 32 * (self.row_merkle_path.len() + self.output_merkle_path.len()),
        );
        out.extend_from_slice(&row_i40);
        out.extend_from_slice(&self.claimed_dot_mod_q5.to_le_bytes());
        for sib in &self.row_merkle_path {
            out.extend_from_slice(sib);
        }
        for sib in &self.output_merkle_path {
            out.extend_from_slice(sib);
        }
        Ok(out)
    }

    /// Compact serialized header + `1.13 KiB` column bytes (excluding full tile witnesses),
    /// useful when the `PTC1` column cache has already been authenticated on-chain.
    pub fn to_compact_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(124 + self.column_bytes.len());
        out.extend_from_slice(b"SCP2");
        out.extend_from_slice(&self.model_ptq1_root);
        out.extend_from_slice(&self.k.to_le_bytes());
        out.extend_from_slice(&self.n.to_le_bytes());
        out.extend_from_slice(&self.m.to_le_bytes());
        out.extend_from_slice(&self.col_j.to_le_bytes());
        out.extend_from_slice(&self.row_t.to_le_bytes());
        out.extend_from_slice(&self.row_tree_root);
        out.extend_from_slice(&self.output_tree_root);
        out.extend_from_slice(&self.claimed_dot_mod_q5.to_le_bytes());
        out.extend_from_slice(&self.column_bytes);
        out
    }

    /// Verify every `PTQ1_0` tile Merkle opening against `expected_model_root`, verify column slice
    /// extraction, verify both `PTJ1` SHA-256 matrix Merkle paths (`row_tree_root` and
    /// `output_tree_root`), and verify the exact `Q5` dot product.
    pub fn verify(&self, expected_model_root: &Digest, bc_row: &[i64]) -> Result<(), AuditReceiptError> {
        if self.model_ptq1_root != *expected_model_root {
            return Err(AuditReceiptError::ModelRootMismatch);
        }
        let (k, n, m, j, t) = (
            self.k as usize,
            self.n as usize,
            self.m as usize,
            self.col_j as usize,
            self.row_t as usize,
        );
        if m == 0 || k == 0 || n == 0 || k % TILE != 0 || n % TILE != 0 || j >= n || t >= m || bc_row.len() != k {
            return Err(AuditReceiptError::MalformedWire("invalid PTJ1 column proof dims"));
        }
        if self.claimed_dot_mod_q5 >= Q5 {
            return Err(AuditReceiptError::MalformedWire("claimed dot >= Q5"));
        }
        let groups = k / TILE;
        if self.column_bytes.len() != groups * COL_GROUP_BYTES || self.tile_openings.len() != groups {
            return Err(AuditReceiptError::MalformedWire("column proof length mismatch"));
        }
        if self.row_merkle_path.len() != col_dispute_tree_depth(m as u64) {
            return Err(AuditReceiptError::RowTreeProofMismatch);
        }
        if self.output_merkle_path.len() != col_dispute_tree_depth((m as u64) * (n as u64)) {
            return Err(AuditReceiptError::OutputTreeProofMismatch);
        }
        let bj = j / TILE;
        let col = j % TILE;
        let tile_cols = n / TILE;
        let expected_model_depth = (groups * tile_cols)
            .checked_next_power_of_two()
            .ok_or(AuditReceiptError::MalformedWire("model tree size overflow"))?
            .trailing_zeros() as usize;
        for (bl, op) in self.tile_openings.iter().enumerate() {
            if op.blocks.len() != TILE * PTQ1_BLOCK_BYTES
                || op.q.len() != TILE
                || op.path.len() != expected_model_depth
            {
                return Err(AuditReceiptError::ColumnTileAuthFailed(bl));
            }
            let leaf = ptq1_block_leaf_hash(bl, bj, &op.blocks, &op.q);
            if !merkle_verify(expected_model_root, leaf, bl * tile_cols + bj, &op.path, groups * tile_cols) {
                return Err(AuditReceiptError::ColumnTileAuthFailed(bl));
            }
            let slice = &self.column_bytes[bl * COL_GROUP_BYTES..(bl + 1) * COL_GROUP_BYTES];
            let expected_blk = &op.blocks[col * PTQ1_BLOCK_BYTES..(col + 1) * PTQ1_BLOCK_BYTES];
            let expected_q = op.q[col] as u8;
            if &slice[..PTQ1_BLOCK_BYTES] != expected_blk || slice[PTQ1_BLOCK_BYTES] != expected_q {
                return Err(AuditReceiptError::ColumnSliceMismatch(bl));
            }
        }
        let row_i40 = encode_bc_row_i40(bc_row).ok_or(AuditReceiptError::RowOutOfI40Range)?;
        let row_leaf = col_dispute_row_leaf(self.row_t, &row_i40);
        if col_dispute_matrix_root(row_leaf, self.row_t as u64, &self.row_merkle_path) != self.row_tree_root {
            return Err(AuditReceiptError::RowTreeProofMismatch);
        }
        let out_leaf = col_dispute_output_leaf(self.row_t, self.col_j, self.claimed_dot_mod_q5);
        let cell_idx = (self.row_t as u64) * (self.n as u64) + (self.col_j as u64);
        if col_dispute_matrix_root(out_leaf, cell_idx, &self.output_merkle_path) != self.output_tree_root {
            return Err(AuditReceiptError::OutputTreeProofMismatch);
        }
        let actual = dot_ptq1_column_mod_q5(&row_i40, &self.column_bytes);
        if actual != self.claimed_dot_mod_q5 {
            return Err(AuditReceiptError::ForgedColumnDot {
                claimed: self.claimed_dot_mod_q5,
                actual,
            });
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------------------
// 3. Unified Honest `BonsaiAuditReceipt` (Zero Lattice-Crypto Theater)
// ---------------------------------------------------------------------------------------------------------

/// Verifier-owned session & dispute expectations enforced by [`BonsaiAuditReceipt::verify`]. Every field is
/// something the verifier knows without the receipt: the registered model root, the session's prompt /
/// response / `MAC2` commitments, the digest of its own `Settled` token, the Solana dispute job, the `DPWT`
/// chain randomness and target, the challenged coordinate and the pinned custodians. The receipt's
/// [`BonsaiAuditStatement`], tile job root, and `PTJ1` row / output roots are derived and cross-checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditVerifyExpectation {
    pub model_ptq1_root: Digest,
    pub prompt_commitment: Digest,
    pub response_commitment: Digest,
    pub mac2_root: Digest,
    /// [`settled_statement_digest`] of the verifier's own verify-before-decrypt `Settled` token.
    pub settled_digest: Digest,
    /// Solana dispute job the receipt must be bound to.
    pub claimant: [u8; 32],
    pub source_job: [u8; 32],
    /// `DPWT` chain randomness `(sigma, eta)`; the job root is derived via the settlement context.
    pub expected_tile_sigma: Digest,
    pub expected_tile_eta: u64,
    pub expected_pow_target: u64,
    pub expected_row_t: u32,
    pub expected_col_j: u32,
    /// Pinned Ed448 keys of the `N` custodians, in custodian order.
    pub expected_custodians: Vec<CustodianPk>,
    /// Realm state commitments of the `N` custodians before the erasure.
    pub expected_prev_commits: Vec<[u8; 32]>,
    /// Settlement program and job the custodians attested the erasure for.
    pub erasure_scope: ErasureScope,
}

/// Self-contained, directly verified Bonsai-27B audit receipt bridging `hfhss` inference sessions
/// to `dreggference` Solana SBF verifiers (`DPWT`, `17 + 427 N B` attested `ErasureReceipt`, `PTJ1` /
/// `PTC1` single-column `PTQ1_0` dispute witness), bound together by the carried [`SettledStatement`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BonsaiAuditReceipt {
    pub statement: BonsaiAuditStatement,
    /// Solana dispute job this receipt is bound to (absorbed by the settlement context and the `PTJ1` digest).
    pub claimant: [u8; 32],
    pub source_job: [u8; 32],
    /// Public statement of the `Q5Lift` settlement of the audited matmul (from the session's `Settled` token).
    pub settled: SettledStatement,
    /// Exact `dreggference-wire::pouw::TileDisputeBundle` (`DPWT`) bytes.
    pub tile_dispute_bundle_bytes: Vec<u8>,
    /// Exact `17 + 224 N B` algebraic core bytes matching `dreggference-wire::erasure::ErasureReceipt`.
    pub erasure_core_bytes: Vec<u8>,
    /// Full `17 + 427 N B` `prev_commits`-chained, N-of-N strict Ed448 custodian-attested [`ErasureReceipt`].
    pub erasure_attested_bytes: Vec<u8>,
    /// Byte-exact `dreggference-col-dispute` `PTJ1` / `PTC1` (`1,160 B` column cache at `K = 5120`).
    pub single_column_proof: SingleColumnPtq1Proof,
}

impl BonsaiAuditReceipt {
    /// Assemble a complete [`BonsaiAuditReceipt`] from real session artifacts. `settled` is the session's
    /// `Q5Lift` token: its `Y5` becomes the `PTJ1` output tree, its `m` the dispute row count, and it must have
    /// been settled under [`bonsai_audit_settle_context`]`(header.root, claimant, source_job, prompt)` over
    /// exactly `bc_rows` (checked here, fail-closed).
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        tree: &Ptq1WeightTree,
        header: &Header,
        dims: &Dims,
        num_primes: u8,
        digest_mode: DigestMode,
        target: u64,
        winning_tile: &WinningTileProof,
        settled: &Settled<Vec<i64>>,
        claimant: [u8; 32],
        source_job: [u8; 32],
        prompt_commitment: Digest,
        response_commitment: Digest,
        mac2_root: Digest,
        erasure_receipt: &ErasureReceipt,
        erasure_scope: &ErasureScope,
        bc_rows: &[i64],
        dispute_col_j: usize,
        dispute_row_t: u32,
    ) -> Result<Self, AuditReceiptError> {
        let st = *settled.statement();
        let opening = tree.open(winning_tile);
        let tile_dispute_bundle_bytes =
            encode_tile_dispute_bundle_ptq1(header, dims, num_primes, digest_mode, target, winning_tile, &opening)?;
        let erasure_attested_bytes = erasure_receipt.to_bytes();
        let core_len = erasure_receipt_core_bytes(erasure_receipt.custodians());
        let erasure_core_bytes = erasure_attested_bytes[..core_len].to_vec();
        debug_assert_eq!(erasure_attested_bytes.len(), erasure_receipt_bytes(erasure_receipt.custodians()));
        let y5_mod_q5: Vec<u64> = settled.value().iter().map(|&v| v.rem_euclid(Q5 as i64) as u64).collect();
        let single_column_proof =
            SingleColumnPtq1Proof::open(tree, bc_rows, &y5_mod_q5, st.m, dispute_col_j, dispute_row_t)?;
        check_settled_binding(&st, &header.root, &claimant, &source_job, &prompt_commitment, &single_column_proof)?;

        let statement = BonsaiAuditStatement {
            model_ptq1_root: tree.record.root,
            prompt_commitment,
            response_commitment,
            winning_tile_digest: winning_tile_bundle_digest(&tile_dispute_bundle_bytes),
            settled_digest: settled_statement_digest(&st),
            mac2_root,
            erasure_receipt_digest: erasure_attestation_digest(
                erasure_scope,
                erasure_receipt.realm,
                erasure_receipt.target,
                &erasure_receipt.prev_commits,
                &erasure_receipt.commits,
                &erasure_core_bytes,
            ),
            col_dispute_job_digest: single_column_proof.job_statement_digest(
                &claimant,
                &source_job,
                &prompt_commitment,
                &response_commitment,
            ),
        };

        Ok(Self {
            statement,
            claimant,
            source_job,
            settled: st,
            tile_dispute_bundle_bytes,
            erasure_core_bytes,
            erasure_attested_bytes,
            single_column_proof,
        })
    }

    /// Fail-closed verification against a verifier-owned [`AuditVerifyExpectation`]; every statement field is
    /// recomputed from the artifacts and the verifier's own values, never accepted as shipped:
    /// 1. `(claimant, source_job)`, model root and the prompt / response / `MAC2` commitments equal the
    ///    verifier's.
    /// 2. The carried settlement hashes to `exp.settled_digest` (and the statement's `settled_digest`).
    /// 3. `DPWT` bytes hash to `winning_tile_digest`, decode, carry the verifier's `(sigma, eta)` and target, a
    ///    job root from which the settlement context derives, `(k, n)` equal to the opening's, and pass full
    ///    `verify_winning_tile_ptq1` against the model root.
    /// 4. The attested `ErasureReceipt` matches its core, hashes (under the verifier's scope) to
    ///    `erasure_receipt_digest`, and passes `prev_commits` + N-of-N strict Ed448 verification.
    /// 5. The `PTJ1` opening is at the challenged coordinate, its job digest (absorbing the dispute job and
    ///    session commitments) equals `col_dispute_job_digest`, its row / output roots are the settlement's
    ///    output commitment, its tiles authenticate under the model root, and `dot(bc_row, col_j) mod Q5` holds.
    pub fn verify(
        &self,
        exp: &AuditVerifyExpectation,
        dispute_bc_row: &[i64],
    ) -> Result<(), AuditReceiptError> {
        let scp = &self.single_column_proof;
        // 1. Job and session commitments.
        if self.claimant != exp.claimant || self.source_job != exp.source_job {
            return Err(AuditReceiptError::JobBindingMismatch);
        }
        let model_root = &exp.model_ptq1_root;
        if self.statement.model_ptq1_root != *model_root || scp.model_ptq1_root != *model_root {
            return Err(AuditReceiptError::ModelRootMismatch);
        }
        if self.statement.prompt_commitment != exp.prompt_commitment
            || self.statement.response_commitment != exp.response_commitment
            || self.statement.mac2_root != exp.mac2_root
        {
            return Err(AuditReceiptError::StatementMismatch);
        }

        // 2. The carried settlement is the verifier's.
        let settled_digest = settled_statement_digest(&self.settled);
        if settled_digest != exp.settled_digest || self.statement.settled_digest != settled_digest {
            return Err(AuditReceiptError::SettledDigestMismatch);
        }

        // 3. DPWT WinningTileProof + Ptq1WeightOpening; job root bound through the settlement context.
        let winning_tile_digest = winning_tile_bundle_digest(&self.tile_dispute_bundle_bytes);
        if winning_tile_digest != self.statement.winning_tile_digest {
            return Err(AuditReceiptError::WinningTileDigestMismatch);
        }
        let bundle = decode_tile_dispute_bundle_ptq1(&self.tile_dispute_bundle_bytes)
            .ok_or(AuditReceiptError::MalformedWire("invalid DPWT bundle"))?;
        if bundle.header.sigma != exp.expected_tile_sigma || bundle.header.eta != exp.expected_tile_eta {
            return Err(AuditReceiptError::TileHeaderMismatch);
        }
        if bundle.target != exp.expected_pow_target {
            return Err(AuditReceiptError::PowTargetMismatch);
        }
        if bundle.dims.k != scp.k as usize || bundle.dims.n != scp.n as usize {
            return Err(AuditReceiptError::DisputeCoordinateMismatch);
        }
        check_settled_binding(
            &self.settled,
            &bundle.header.root,
            &self.claimant,
            &self.source_job,
            &exp.prompt_commitment,
            scp,
        )?;
        let primes: Vec<Prime> = PRIMES18[..bundle.num_primes as usize].iter().map(|&p| Prime::new(p)).collect();
        let reg = RegisteredPtq1Weight {
            k: bundle.dims.k,
            n: bundle.dims.n,
            root: *model_root,
        };
        if !verify_winning_tile_ptq1(
            &bundle.header,
            &bundle.dims,
            &primes,
            &bundle.proof,
            bundle.digest_mode,
            bundle.target,
            &reg,
            &bundle.opening,
        ) {
            return Err(AuditReceiptError::WinningTileRejected);
        }

        // 4. Attested ErasureReceipt + algebraic core parity.
        let rc = DecodedAttestation::decode(&self.erasure_attested_bytes, &exp.erasure_scope)
            .map_err(|_| AuditReceiptError::MalformedWire("invalid attested ErasureReceipt"))?;
        if self.erasure_core_bytes.as_slice() != rc.core_bytes() {
            return Err(AuditReceiptError::MalformedWire("erasure core mismatch"));
        }
        let erasure_digest = rc.digest();
        if erasure_digest != self.statement.erasure_receipt_digest {
            return Err(AuditReceiptError::ErasureDigestMismatch);
        }
        rc.verify(&exp.expected_custodians, &exp.expected_prev_commits)
            .map_err(AuditReceiptError::ErasureRejected)?;

        // 5. PTJ1 / PTC1 single-column opening: coordinate, job digest, then tiles + paths + exact dot.
        if scp.row_t != exp.expected_row_t || scp.col_j != exp.expected_col_j {
            return Err(AuditReceiptError::DisputeCoordinateMismatch);
        }
        let job_digest = scp.job_statement_digest(
            &self.claimant,
            &self.source_job,
            &exp.prompt_commitment,
            &exp.response_commitment,
        );
        if job_digest != self.statement.col_dispute_job_digest {
            return Err(AuditReceiptError::ColDisputeJobDigestMismatch);
        }
        scp.verify(model_root, dispute_bc_row)?;

        // Every field is now pinned by a recomputation; the shipped statement must be exactly that one.
        let recomputed = BonsaiAuditStatement {
            model_ptq1_root: *model_root,
            prompt_commitment: exp.prompt_commitment,
            response_commitment: exp.response_commitment,
            winning_tile_digest,
            settled_digest,
            mac2_root: exp.mac2_root,
            erasure_receipt_digest: erasure_digest,
            col_dispute_job_digest: job_digest,
        };
        if self.statement != recomputed || self.statement.transcript_digest() != recomputed.transcript_digest() {
            return Err(AuditReceiptError::StatementMismatch);
        }
        Ok(())
    }

    /// `PTJ1` ix-0 instruction for this receipt's bound `(claimant, source_job)`: the `137 B` legacy form at
    /// `K = 5120`, the `141 B` wide form otherwise.
    pub fn col_dispute_job_ix0_instruction(&self) -> Result<Vec<u8>, AuditReceiptError> {
        let scp = &self.single_column_proof;
        if scp.k as usize == COL_DISPUTE_SBF_K {
            Ok(scp.to_col_dispute_job_ix0_instruction(&self.claimant, &self.source_job)?.to_vec())
        } else {
            Ok(scp.to_col_dispute_job_ix0_instruction_ext(&self.claimant, &self.source_job)?.to_vec())
        }
    }

    /// `PTJ1` job account bytes for this receipt's bound `(claimant, source_job)` (`198 B` at `K = 5120`,
    /// `202 B` otherwise); `actual_dot` as in [`SingleColumnPtq1Proof::to_col_dispute_job_account_bytes`].
    pub fn col_dispute_job_account_bytes(&self, actual_dot: Option<u64>) -> Result<Vec<u8>, AuditReceiptError> {
        let scp = &self.single_column_proof;
        if scp.k as usize == COL_DISPUTE_SBF_K {
            Ok(scp.to_col_dispute_job_account_bytes(&self.claimant, &self.source_job, actual_dot)?.to_vec())
        } else {
            Ok(scp.to_col_dispute_job_account_bytes_ext(&self.claimant, &self.source_job, actual_dot)?.to_vec())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_ternary_pouw::{
        lift_quotient, primes5, settle_q5_lift, Crt5, IntWeight, H5, PRIMES5,
    };
    use crate::pouw::{Job, TranscriptMode};
    use crate::proof_freivalds::prove_winning_tile;
    use crate::vulkan_miner::{mine_plane_ptq1_cpu, prepare_plane, Ptq1Weight};
    use dark_pcg_custody::entropy::OsEntropy;
    use dark_pcg_custody::erasure_attestation::{
        IngestPayload, PlasticCustodian, PlasticOwner, DK,
    };

    struct TestSession {
        receipt: BonsaiAuditReceipt,
        expectation: AuditVerifyExpectation,
        ptree: Ptq1WeightTree,
        bc_rows: Vec<i64>,
        y5_mod_q5: Vec<u64>,
        t_tok: usize,
        bc_row: Vec<i64>,
    }

    /// Per-session knobs: two variants are two different Solana jobs over the same registered model and the
    /// same `DPWT` chain randomness, differing in activations, dispute job and custodian mesh.
    struct SessionVariant {
        bc_seed: u64,
        claimant: [u8; 32],
        source_job: [u8; 32],
    }

    const VARIANT_A: SessionVariant =
        SessionVariant { bc_seed: 0x51a7_9b3c_d00d_42f1, claimant: [0xA5; 32], source_job: [0x6B; 32] };
    const VARIANT_B: SessionVariant =
        SessionVariant { bc_seed: 0x0b0b_7e57_c0de_9a11, claimant: [0x5A; 32], source_job: [0xB6; 32] };

    fn build_real_k5120_session() -> TestSession {
        build_k5120_session(&VARIANT_A)
    }

    fn build_k5120_session(v: &SessionVariant) -> TestSession {
        // Real Bonsai-27B inner dimension K = 5120 (40 PTQ1_0 groups -> 1,160 B = 1.13 KiB single column!),
        // N = 256 (2 tile cols), M = 16 (batch-aware TM=16 decode tile), 5 Q5 planes.
        let (m, k, n, r) = (16usize, 5120usize, 256usize, TILE);
        let dims = Dims { m, k, n, r };
        let primes = primes5();

        let mut wst = 0x51a7_9b3c_d00d_42f1u64;
        let mut next_w = || {
            wst = wst.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            wst
        };

        // Structurally admissible dense ternary PTQ1_0 weights with non-trivial group scales (same model for
        // every variant: a fixed seed).
        let groups = k / TILE;
        let mut codes_nk = vec![0i8; n * k];
        let mut scales = vec![0f32; n * groups];
        for col in 0..n {
            for bl in 0..groups {
                scales[col * groups + bl] = 0.7 + ((next_w() >> 33) % 60) as f32 * 0.01;
                for e in 0..TILE {
                    codes_nk[col * k + bl * TILE + e] = ((next_w() >> 33) % 3) as i8 - 1;
                }
            }
        }
        let iw = IntWeight::from_ternary("bonsai_k5120_audit", &codes_nk, &scales, n, k, 12);
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).expect("valid PTQ1_0");
        let ptree = Ptq1WeightTree::commit(&ptq);

        // Centered Q5 ciphertext B_c (T = 4 rows inside M = 16 tile) and its 5 residue planes.
        let mut st = v.bc_seed;
        let mut next = || {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };
        let t_tok = 4usize;
        let bc: Vec<i64> = (0..t_tok * k)
            .map(|_| {
                let raw = (next() % Q5) as i64;
                if raw > H5 as i64 { raw - Q5 as i64 } else { raw }
            })
            .collect();
        let a_planes: Vec<Vec<u8>> = primes
            .iter()
            .map(|f| {
                let mut plane = vec![0u8; m * k];
                for idx in 0..t_tok * k {
                    plane[idx] = f.from_i64(bc[idx]) as u8;
                }
                plane
            })
            .collect();
        let b_planes: Vec<Vec<u8>> = primes.iter().map(|f| ptq.residue_plane(f)).collect();

        // Commit job & mine plane 0 on PTQ1_0 CPU miner for a real WinningTileProof.
        let job = Job::commit(dims, primes.clone(), a_planes.clone(), b_planes);
        let header = Header { sigma: [0x3Cu8; 32], eta: 7, root: job.root() };
        let ops = prepare_plane(&a_planes[0], &header, 0, &dims, &primes[0]);
        let (_, stats) = mine_plane_ptq1_cpu(
            &ops,
            &ptq,
            &dims,
            TranscriptMode::ProductTile,
            DigestMode::TurboShake256,
            u64::MAX,
            true,
        );
        let (bi, bl, bj, su, sv) = stats.best_at;
        let winning_tile = prove_winning_tile(
            &job,
            &header,
            0,
            bi as usize,
            bl as usize,
            bj as usize,
            su as usize,
            sv as usize,
        );

        // Exact Q5 product Y5 and quotient lift Z_wrap.
        let mut y_planes: Vec<Vec<u32>> = Vec::with_capacity(5);
        for (t, f) in primes.iter().enumerate() {
            let mut y_t = vec![0u32; t_tok * n];
            for row in 0..t_tok {
                for col in 0..n {
                    let mut acc = 0u64;
                    for kk in 0..k {
                        acc += a_planes[t][row * k + kk] as u64 * job.b[t][kk * n + col] as u64;
                    }
                    y_t[row * n + col] = (acc % f.p as u64) as u32;
                }
            }
            y_planes.push(y_t);
        }
        let crt = Crt5::new();
        let y5: Vec<i64> = (0..t_tok * n)
            .map(|idx| {
                let res: [u32; 5] = std::array::from_fn(|t| y_planes[t][idx]);
                crt.reconstruct_centered(&res)
            })
            .collect();
        let y5_mod_q5: Vec<u64> = y5.iter().map(|&v| v.rem_euclid(Q5 as i64) as u64).collect();
        let z_wrap = lift_quotient(&bc, t_tok, &iw, &y5);

        // Verify-before-decrypt settlement under the audit context (tile job root + dispute job + prompt).
        let prompt_commitment = [0x12u8; 32];
        let response_commitment = [0x34u8; 32];
        let mac2_root = [0x56u8; 32];
        let settle_ctx = bonsai_audit_settle_context(&header.root, &v.claimant, &v.source_job, &prompt_commitment);
        let settled = settle_q5_lift(&bc, &iw, &y5, &z_wrap, t_tok, &settle_ctx).expect("honest Q5 lift settles");

        // Live 3-custodian UnixStream mesh producing a real prev_commits-chained Ed448 ErasureReceipt.
        let mut rng = OsEntropy::open().unwrap();
        let mut tag = [0u8; 8];
        rng.fill(&mut tag);
        let hex: String = tag.iter().map(|b| format!("{b:02x}")).collect();
        let dir = std::env::temp_dir().join(format!("pouw-rcpt-{}-{hex}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let threads: Vec<_> = (0..3)
            .map(|id| {
                let d = dir.clone();
                std::thread::spawn(move || PlasticCustodian::start(id, &d)?.serve())
            })
            .collect();
        let mut owner = PlasticOwner::connect(&dir).unwrap();
        owner.setup(1).unwrap();
        let x1: Vec<i64> = (0..DK).map(|i| ((i * 7 + 3) % 41) as i64 - 20).collect();
        let t1: Vec<i64> = (0..DK).map(|i| ((i * 11 + 5) % 41) as i64 - 20).collect();
        owner.ingest(1, 1, &IngestPayload::honest(&x1, &t1)).unwrap().verdict.unwrap();
        let prev_commits = owner.realm_state_commits(1).unwrap();
        let custodians = owner.custodian_pks();
        // dreggference settles `realm == target == job_id`; realm 1, episode 1 is job 1.
        let erasure_scope = ErasureScope { program: [0x43; 32], job_id: 1 };
        let erasure_receipt = owner.revoke_episode(1, 1, &erasure_scope).unwrap().receipt;
        owner.shutdown().unwrap();
        for th in threads {
            th.join().unwrap().unwrap();
        }
        for i in 0..3 {
            let _ = std::fs::remove_file(dir.join(format!("pm-peer{i}.sock")));
            let _ = std::fs::remove_file(dir.join(format!("pm-owner{i}.sock")));
        }
        let _ = std::fs::remove_dir(&dir);

        let dispute_row_t = 1u32;
        let dispute_col_j = 137usize;
        let bc_row = bc[dispute_row_t as usize * k..(dispute_row_t as usize + 1) * k].to_vec();

        let receipt = BonsaiAuditReceipt::build(
            &ptree,
            &header,
            &dims,
            PRIMES5.len() as u8,
            DigestMode::TurboShake256,
            u64::MAX,
            &winning_tile,
            &settled,
            v.claimant,
            v.source_job,
            prompt_commitment,
            response_commitment,
            mac2_root,
            &erasure_receipt,
            &erasure_scope,
            &bc,
            dispute_col_j,
            dispute_row_t,
        )
        .expect("build BonsaiAuditReceipt");

        assert_eq!(receipt.erasure_core_bytes, erasure_receipt.to_core_bytes());
        assert_eq!(receipt.erasure_attested_bytes, erasure_receipt.to_bytes());
        assert_eq!(receipt.statement.erasure_receipt_digest, erasure_receipt_digest(&erasure_receipt, &erasure_scope));
        let y5_cell = y5_mod_q5[dispute_row_t as usize * n + dispute_col_j];
        assert_eq!(receipt.single_column_proof.claimed_dot_mod_q5, y5_cell);

        // The verifier's expectation is built only from values it holds independently of the receipt: the
        // registered model root, the session commitments, its own Settled token, the dispute job, the chain
        // randomness, the challenge, and the custodian mesh. Nothing is copied out of `receipt`.
        let expectation = AuditVerifyExpectation {
            model_ptq1_root: ptree.record.root,
            prompt_commitment,
            response_commitment,
            mac2_root,
            settled_digest: settled_statement_digest(settled.statement()),
            claimant: v.claimant,
            source_job: v.source_job,
            expected_tile_sigma: [0x3Cu8; 32],
            expected_tile_eta: 7,
            expected_pow_target: u64::MAX,
            expected_row_t: dispute_row_t,
            expected_col_j: dispute_col_j as u32,
            expected_custodians: custodians.to_vec(),
            expected_prev_commits: prev_commits.to_vec(),
            erasure_scope,
        };
        TestSession {
            receipt,
            expectation,
            ptree,
            bc_rows: bc,
            y5_mod_q5,
            t_tok,
            bc_row,
        }
    }

    /// Exact mirror of `dreggference-col-dispute/src/lib.rs` state transitions (ix-0..ix-4)
    /// executing directly over raw exported instruction and witness byte buffers.
    fn execute_ptj1_sbf_machine(
        ix0: &[u8],
        ix1: &[u8],
        ix2: &[u8],
        tile_stream: &[u8],
        resolve_witness: &[u8],
        row_t: u32,
        claimant: &[u8; 32],
    ) -> Result<([u8; COL_DISPUTE_JOB_SIZE], Vec<u8>), &'static str> {
        // ix-0: init PTJ1 job (198 B) from 1 + 136 B instruction.
        if ix0.len() != 1 + COL_DISPUTE_IX0_ARGS_LEN || ix0[0] != 0 {
            return Err("bad ix0");
        }
        let args0 = &ix0[1..];
        let n = u32::from_le_bytes(args0[32..36].try_into().unwrap()) as usize;
        let m = u32::from_le_bytes(args0[36..40].try_into().unwrap()) as usize;
        if n == 0 || n % TILE != 0 || m == 0 {
            return Err("bad dims");
        }
        let mut job = [0u8; COL_DISPUTE_JOB_SIZE];
        job[0..4].copy_from_slice(&COL_DISPUTE_JOB_TAG);
        job[4..108].copy_from_slice(&args0[..104]);
        job[166..198].copy_from_slice(&args0[104..]);

        // ix-1: claimant posts 32 B output_tree_root.
        if ix1.len() != 1 + COL_DISPUTE_IX1_ARGS_LEN || ix1[0] != 1 {
            return Err("bad ix1");
        }
        if &job[76..108] != claimant || job[140] != 0 {
            return Err("bad claimant");
        }
        job[108..140].copy_from_slice(&ix1[1..33]);
        job[140] = 1;

        // ix-2: init PTC1 column cache (1,205 B) from 1 + 40 B instruction.
        if ix2.len() != 1 + COL_DISPUTE_IX2_ARGS_LEN || ix2[0] != 2 {
            return Err("bad ix2");
        }
        let mut cache = vec![0u8; BONSAI_K5120_CACHE_SIZE];
        cache[0..4].copy_from_slice(&COL_DISPUTE_CACHE_TAG);
        cache[4..44].copy_from_slice(&ix2[1..41]);
        let j = u32::from_le_bytes(cache[40..44].try_into().unwrap()) as usize;
        if j >= n {
            return Err("bad j");
        }

        // ix-3: authenticate all 40 groups of K = 5120 into the 1,160 B column cache.
        let groups = 5120 / TILE;
        let tile_cols = n / TILE;
        let depth = (groups * tile_cols).next_power_of_two().trailing_zeros() as usize;
        let tile_bytes = TILE * COL_GROUP_BYTES;
        let stride = tile_bytes + 32 * depth;
        if tile_stream.len() != groups * stride {
            return Err("bad tile_stream len");
        }
        let bj = j / TILE;
        let col = j % TILE;
        for bl in 0..groups {
            let chunk = &tile_stream[bl * stride..(bl + 1) * stride];
            let (tile, path_bytes) = chunk.split_at(tile_bytes);
            let mut ts = Ts::new(0x10);
            ts.absorb(b"P")
                .absorb(&(bl as u32).to_le_bytes())
                .absorb(&(bj as u32).to_le_bytes())
                .absorb(tile);
            let mut h = ts.digest();
            let mut idx = bl * tile_cols + bj;
            for sib in path_bytes.chunks_exact(32) {
                let mut hn = Ts::new(0x11);
                if idx & 1 == 0 {
                    hn.absorb(&h).absorb(sib);
                } else {
                    hn.absorb(sib).absorb(&h);
                }
                h = hn.digest();
                idx >>= 1;
            }
            if h != cache[4..36] {
                return Err("tile merkle mismatch");
            }
            let at = 45 + bl * COL_GROUP_BYTES;
            cache[at..at + PTQ1_BLOCK_BYTES]
                .copy_from_slice(&tile[col * PTQ1_BLOCK_BYTES..(col + 1) * PTQ1_BLOCK_BYTES]);
            cache[at + PTQ1_BLOCK_BYTES] = tile[TILE * PTQ1_BLOCK_BYTES + col];
            cache[44] += 1;
        }

        // ix-4: resolve(job, cache, resolve_witness, row_t).
        if job[140] != 1 || &cache[4..40] != &job[4..40] || cache[44] as usize != groups || (row_t as usize) >= m {
            return Err("bad resolve header");
        }
        let row_depth = col_dispute_tree_depth(m as u64);
        let out_depth = col_dispute_tree_depth((m as u64) * (n as u64));
        let expected_len = 5 * 5120 + 8 + 32 * (row_depth + out_depth);
        if resolve_witness.len() != expected_len {
            return Err("bad resolve witness len");
        }
        let (row_i40, tail) = resolve_witness.split_at(5 * 5120);
        let (claimed_bytes, paths) = tail.split_at(8);
        let (row_path_bytes, out_path_bytes) = paths.split_at(32 * row_depth);
        let row_path: Vec<Digest> = row_path_bytes
            .chunks_exact(32)
            .map(|c| c.try_into().unwrap())
            .collect();
        let out_path: Vec<Digest> = out_path_bytes
            .chunks_exact(32)
            .map(|c| c.try_into().unwrap())
            .collect();

        let row_leaf = col_dispute_row_leaf(row_t, row_i40);
        if col_dispute_matrix_root(row_leaf, row_t as u64, &row_path) != job[44..76] {
            return Err("row tree mismatch");
        }
        let claimed = u64::from_le_bytes(claimed_bytes.try_into().unwrap());
        let out_leaf = col_dispute_output_leaf(row_t, j as u32, claimed);
        if col_dispute_matrix_root(out_leaf, (row_t as u64) * (n as u64) + j as u64, &out_path)
            != job[108..140]
        {
            return Err("output tree mismatch");
        }
        let actual = dot_ptq1_column_mod_q5(row_i40, &cache[45..]);
        job[140] = 2;
        if actual == claimed {
            job[141] = 2;
        } else {
            job[141] = 3;
        }
        job[142..146].copy_from_slice(&row_t.to_le_bytes());
        job[146..150].copy_from_slice(&(j as u32).to_le_bytes());
        job[150..158].copy_from_slice(&claimed.to_le_bytes());
        job[158..166].copy_from_slice(&actual.to_le_bytes());
        Ok((job, cache))
    }

    #[test]
    fn bonsai_k5120_end_to_end_audit_receipt_and_ptj1_parity() {
        let s = build_real_k5120_session();
        let scp = &s.receipt.single_column_proof;
        assert_eq!(scp.column_data_bytes().len(), BONSAI_K5120_COL_BYTES);
        assert_eq!(scp.column_data_bytes().len(), 1_160);
        let expected_cache = scp.to_col_dispute_cache_bytes().expect("K=5120 cache bytes");
        assert_eq!(expected_cache.len(), BONSAI_K5120_CACHE_SIZE);
        assert_eq!(expected_cache.len(), 1_205);
        assert_eq!(s.receipt.erasure_core_bytes.len(), erasure_receipt_core_bytes(3));
        assert_eq!(s.receipt.erasure_attested_bytes.len(), erasure_receipt_bytes(3));
        assert_eq!((erasure_receipt_core_bytes(3), erasure_receipt_bytes(3)), (689, 1_298));
        assert_eq!(s.receipt.verify(&s.expectation, &s.bc_row), Ok(()));

        // Cross-format verification against exact dreggference-col-dispute PTJ1 (198 B) / PTC1 (1,205 B) machine!
        let claimant = [0xA5u8; 32];
        let source_job = [0x6Bu8; 32];
        assert_eq!((s.receipt.claimant, s.receipt.source_job), (claimant, source_job));
        let ix0 = scp.to_col_dispute_job_ix0_instruction(&claimant, &source_job).unwrap();
        // The receipt-level export uses the bound job, byte-identical to the explicit form.
        assert_eq!(s.receipt.col_dispute_job_ix0_instruction().unwrap(), ix0.to_vec());
        let ix1 = scp.to_col_dispute_claim_ix1_instruction().unwrap();
        let ix2 = scp.to_col_dispute_cache_ix2_instruction().unwrap();
        let tiles = scp.all_tile_witness_bytes().unwrap();
        let resolve_w = scp.to_col_dispute_resolve_witness(&s.bc_row).unwrap();
        assert_eq!(ix0.len(), 137);
        assert_eq!(ix1.len(), 33);
        assert_eq!(ix2.len(), 41);

        let (job, cache) =
            execute_ptj1_sbf_machine(&ix0, &ix1, &ix2, &tiles, &resolve_w, scp.row_t, &claimant)
                .expect("honest PTJ1 dispute resolves");
        assert_eq!(&job[..4], &COL_DISPUTE_JOB_TAG);
        assert_eq!(job.len(), COL_DISPUTE_JOB_SIZE);
        assert_eq!(&job[166..198], &source_job);
        assert_eq!(job[140], 2); // status = resolved (final)
        assert_eq!(job[141], 2); // verdict = honest worker exonerated
        assert_eq!(cache, expected_cache);
        assert_eq!(
            job,
            scp.to_col_dispute_job_account_bytes(&claimant, &source_job, Some(scp.claimed_dot_mod_q5))
                .unwrap()
        );

        // Forged output matrix (+1 mod Q5 at disputed coordinate): PTJ1 machine MUST slash (status=2, verdict=3)!
        let mut forged_y5 = s.y5_mod_q5.clone();
        let cell_idx = (scp.row_t as usize) * (scp.n as usize) + (scp.col_j as usize);
        let honest_dot = forged_y5[cell_idx];
        let forged_dot = (honest_dot + 1) % Q5;
        forged_y5[cell_idx] = forged_dot;
        let forged_scp = SingleColumnPtq1Proof::open(
            &s.ptree,
            &s.bc_rows,
            &forged_y5,
            s.t_tok,
            scp.col_j as usize,
            scp.row_t,
        )
        .expect("build forged-claim PTJ1 proof");
        let (forged_job, _) = execute_ptj1_sbf_machine(
            &forged_scp.to_col_dispute_job_ix0_instruction(&claimant, &source_job).unwrap(),
            &forged_scp.to_col_dispute_claim_ix1_instruction().unwrap(),
            &forged_scp.to_col_dispute_cache_ix2_instruction().unwrap(),
            &forged_scp.all_tile_witness_bytes().unwrap(),
            &forged_scp.to_col_dispute_resolve_witness(&s.bc_row).unwrap(),
            forged_scp.row_t,
            &claimant,
        )
        .expect("forged PTJ1 dispute executes and emits slash verdict");
        assert_eq!(forged_job[140], 2); // status = slashed
        assert_eq!(forged_job[141], 3); // verdict = fraud
        assert_eq!(u64::from_le_bytes(forged_job[150..158].try_into().unwrap()), forged_dot);
        assert_eq!(u64::from_le_bytes(forged_job[158..166].try_into().unwrap()), honest_dot);
        assert_eq!(
            forged_job,
            forged_scp
                .to_col_dispute_job_account_bytes(&claimant, &source_job, Some(honest_dot))
                .unwrap()
        );

        // Deployed SBF shape guard rejects non-5120 K on legacy 198 B methods, while generalized
        // 202 B PTJ1 / 50+groups*29 PTC1 methods accept all Bonsai-27B K in {5120, 6144, 10240, 17408}!
        let mut wrong_k = scp.clone();
        wrong_k.k = 256;
        assert!(matches!(
            wrong_k.to_col_dispute_job_ix0_args(&claimant, &source_job),
            Err(AuditReceiptError::UnsupportedSbfDimensions { k: 256, .. })
        ));
    }

    #[test]
    fn generalized_ptj1_ptc1_supports_all_bonsai27b_k_shapes_and_lm_head_n() {
        // Verify shape validation covers every Bonsai-27B inner dim K and lm_head N = 248,320.
        for k in [5120usize, 6144, 10240, 17408] {
            for n in [128usize, 5120, 17408, 34816, 248_320] {
                assert!(valid_col_dispute_dims(k, n), "K={k}, N={n} must be valid");
                assert!(hfhss_wire::col_dispute::ptq1_model_tree_depth(k, n).is_some());
            }
        }
        assert!(!valid_col_dispute_dims(5120, 248_320 + 128));
        assert!(!valid_col_dispute_dims(5000, 128));

        // Execute full end-to-end PTJ1 (202 B) + PTC1 (50 + groups*29 B) dispute verification
        // through the shared #![no_std] hfhss_wire::col_dispute engine across K in {6144, 10240, 17408}.
        let mut st = 0x9182_7364_55aa_cc11u64;
        let mut next = || {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };
        for k in [6144usize, 10240, 17408] {
            let n = 128usize;
            let groups = k / TILE;
            let mut w_int = vec![0i8; k * n];
            for col in 0..n {
                for bl in 0..groups {
                    let q = ((next() >> 33) % 7 + 1) as i8;
                    for e in 0..TILE {
                        let trit = ((next() >> 33) % 3) as i8 - 1;
                        w_int[(bl * TILE + e) * n + col] = trit * q;
                    }
                }
            }
            let ptq = Ptq1Weight::from_int_weight(&w_int, k, n).unwrap();
            let ptree = Ptq1WeightTree::commit(&ptq);
            let m = 2usize;
            let bc: Vec<i64> = (0..m * k)
                .map(|_| {
                    let raw = (next() % Q5) as i64;
                    if raw > H5 as i64 { raw - Q5 as i64 } else { raw }
                })
                .collect();
            let mut y5_mod_q5 = vec![0u64; m * n];
            for row in 0..m {
                for col in 0..n {
                    let mut sum = 0i128;
                    for kk in 0..k {
                        sum += bc[row * k + kk] as i128 * w_int[kk * n + col] as i128;
                    }
                    y5_mod_q5[row * n + col] = sum.rem_euclid(Q5 as i128) as u64;
                }
            }
            let row_t = 1u32;
            let col_j = 37usize;
            let scp = SingleColumnPtq1Proof::open(&ptree, &bc, &y5_mod_q5, m, col_j, row_t).unwrap();
            let bc_row = &bc[row_t as usize * k..(row_t as usize + 1) * k];
            assert_eq!(scp.verify(&ptree.record.root, bc_row), Ok(()));

            let claimant = [0x22u8; 32];
            let source_job = [0x33u8; 32];
            let mut job = scp.to_col_dispute_job_account_bytes_ext(&claimant, &source_job, None).unwrap();
            assert_eq!(job.len(), COL_DISPUTE_JOB_SIZE_EXT);
            let mut cache = vec![0u8; col_dispute_cache_size_ext(k)];
            let ix2 = scp.to_col_dispute_cache_ix2_instruction_ext().unwrap();
            cache[0..4].copy_from_slice(&COL_DISPUTE_CACHE_TAG);
            cache[4..44].copy_from_slice(&ix2[1..41]);
            let tile_stream = scp.all_tile_witness_bytes_ext().unwrap();
            let depth = hfhss_wire::col_dispute::ptq1_model_tree_depth(k, n).unwrap();
            let stride = hfhss_wire::col_dispute::TILE_BYTES + 32 * depth;
            for bl in 0..groups {
                hfhss_wire::col_dispute::authenticate_ptc1_next(&mut cache, &tile_stream, bl * stride)
                    .expect("authenticate generalized PTC1 tile");
            }
            assert_eq!(cache, scp.to_col_dispute_cache_bytes_ext().unwrap());
            let witness = scp.to_col_dispute_resolve_witness_ext(bc_row).unwrap();
            hfhss_wire::col_dispute::resolve_ptj1_with(
                &mut job,
                &cache,
                &witness,
                row_t,
                col_dispute_row_leaf,
                |t, j, c| col_dispute_output_leaf(t, j, u64::from_le_bytes(*c)),
                col_dispute_matrix_node,
            )
            .expect("generalized PTJ1 resolves");
            assert_eq!((job[140], job[141]), (2, 2), "K={k} honest final verdict");
            let resolved_snapshot = job;
            assert_eq!(
                hfhss_wire::col_dispute::resolve_ptj1_with(
                    &mut job,
                    &cache,
                    &witness,
                    row_t,
                    col_dispute_row_leaf,
                    |t, j, c| col_dispute_output_leaf(t, j, u64::from_le_bytes(*c)),
                    col_dispute_matrix_node,
                ),
                Err(0),
                "re-resolving an exonerated PTJ1 job must fail closed"
            );
            assert_eq!(job, resolved_snapshot);
        }
    }

    #[test]
    fn attestation_checks_core_digest_and_signature_in_order() {
        let s = build_real_k5120_session();
        let mut receipt = s.receipt.clone();
        *receipt.erasure_attested_bytes.last_mut().unwrap() ^= 1;
        receipt.statement.erasure_receipt_digest[0] ^= 1;
        receipt.erasure_core_bytes[0] ^= 1;
        let check = |r: &BonsaiAuditReceipt| r.verify(&s.expectation, &s.bc_row);
        assert_eq!(check(&receipt), Err(AuditReceiptError::MalformedWire("erasure core mismatch")));
        receipt.erasure_core_bytes[0] ^= 1;
        assert_eq!(check(&receipt), Err(AuditReceiptError::ErasureDigestMismatch));
        receipt.statement.erasure_receipt_digest[0] ^= 1;
        assert_eq!(check(&receipt), Err(AuditReceiptError::ErasureRejected(ErasureReject::InvalidSignature)));
        receipt.erasure_attested_bytes.pop();
        assert_eq!(check(&receipt), Err(AuditReceiptError::MalformedWire("invalid attested ErasureReceipt")));

        // A matching statement digest for another scope still needs custodian signatures for that scope.
        let mut changed = s.expectation.clone();
        changed.erasure_scope.job_id += 1;
        let mut receipt = s.receipt;
        let rc = ErasureReceipt::try_from_bytes(&receipt.erasure_attested_bytes).unwrap();
        receipt.statement.erasure_receipt_digest = erasure_receipt_digest(&rc, &changed.erasure_scope);
        assert_eq!(receipt.verify(&changed, &s.bc_row), Err(AuditReceiptError::ErasureRejected(ErasureReject::InvalidSignature)));
    }

    #[test]
    fn rejects_corrupted_settled_digest_and_mismatched_verifier_expectation() {
        let s = build_real_k5120_session();
        assert_eq!(s.receipt.verify(&s.expectation, &s.bc_row), Ok(()));

        // 1. A verifier whose own Settled token differs fails closed.
        let mut wrong_settled = s.expectation.clone();
        wrong_settled.settled_digest[0] ^= 1;
        assert_eq!(s.receipt.verify(&wrong_settled, &s.bc_row), Err(AuditReceiptError::SettledDigestMismatch));

        // 2. Relaxed PoW target mismatch against verifier expectation fails closed.
        let mut strict_target = s.expectation.clone();
        strict_target.expected_pow_target = 1;
        assert_eq!(s.receipt.verify(&strict_target, &s.bc_row), Err(AuditReceiptError::PowTargetMismatch));

        // 3. Other chain randomness (sigma / eta) fails closed.
        let mut wrong_sigma = s.expectation.clone();
        wrong_sigma.expected_tile_sigma[0] ^= 0xFF;
        assert_eq!(s.receipt.verify(&wrong_sigma, &s.bc_row), Err(AuditReceiptError::TileHeaderMismatch));
        let mut wrong_eta = s.expectation.clone();
        wrong_eta.expected_tile_eta += 1;
        assert_eq!(s.receipt.verify(&wrong_eta, &s.bc_row), Err(AuditReceiptError::TileHeaderMismatch));

        // 4. Unchallenged dispute coordinate `(row_t, col_j)` fails closed.
        let mut wrong_coord = s.expectation.clone();
        wrong_coord.expected_col_j = (wrong_coord.expected_col_j + 1) % s.receipt.single_column_proof.n;
        assert_eq!(s.receipt.verify(&wrong_coord, &s.bc_row), Err(AuditReceiptError::DisputeCoordinateMismatch));

        // 5. Other session commitments (response / MAC2) fail closed.
        let mut wrong_resp = s.expectation.clone();
        wrong_resp.response_commitment[3] ^= 1;
        assert_eq!(s.receipt.verify(&wrong_resp, &s.bc_row), Err(AuditReceiptError::StatementMismatch));
        let mut wrong_mac = s.expectation.clone();
        wrong_mac.mac2_root[3] ^= 1;
        assert_eq!(s.receipt.verify(&wrong_mac, &s.bc_row), Err(AuditReceiptError::StatementMismatch));

        // 6. A receipt whose shipped response commitment is re-pointed (verifier following it) is caught by
        //    the PTJ1 job digest, which absorbed the original response commitment.
        let mut resp_rcpt = s.receipt.clone();
        resp_rcpt.statement.response_commitment[3] ^= 1;
        assert_eq!(resp_rcpt.verify(&wrong_resp, &s.bc_row), Err(AuditReceiptError::ColDisputeJobDigestMismatch));
    }

    /// Each of the four sub-artifacts lifted from another job's receipt is rejected, even when the attacker also
    /// rewrites the matching statement digest so only the cross-artifact bindings can catch it; and a receipt
    /// cannot be re-pointed at another `(claimant, source_job)`.
    #[test]
    fn rejects_cross_job_artifact_swaps_and_job_rebinding() {
        let a = build_k5120_session(&VARIANT_A);
        let b = build_k5120_session(&VARIANT_B);
        assert_eq!(a.receipt.verify(&a.expectation, &a.bc_row), Ok(()));
        assert_eq!(b.receipt.verify(&b.expectation, &b.bc_row), Ok(()));
        assert_eq!(a.expectation.model_ptq1_root, b.expectation.model_ptq1_root, "same registered model");

        // Tile: B's DPWT (same model, same sigma/eta, other job root) with the statement digest patched.
        let mut tile = a.receipt.clone();
        tile.tile_dispute_bundle_bytes = b.receipt.tile_dispute_bundle_bytes.clone();
        tile.statement.winning_tile_digest = b.receipt.statement.winning_tile_digest;
        assert_eq!(tile.verify(&a.expectation, &a.bc_row), Err(AuditReceiptError::SettledContextMismatch));

        // Erasure receipt: B's attested receipt (other custodian mesh) with the statement digest patched.
        let mut erasure = a.receipt.clone();
        erasure.erasure_attested_bytes = b.receipt.erasure_attested_bytes.clone();
        erasure.erasure_core_bytes = b.receipt.erasure_core_bytes.clone();
        erasure.statement.erasure_receipt_digest = b.receipt.statement.erasure_receipt_digest;
        assert!(matches!(
            erasure.verify(&a.expectation, &a.bc_row),
            Err(AuditReceiptError::ErasureRejected(_))
        ));

        // Column opening: B's PTJ1 opening (other rows/output) with the job digest recomputed for A's job.
        let mut column = a.receipt.clone();
        column.single_column_proof = b.receipt.single_column_proof.clone();
        column.statement.col_dispute_job_digest = column.single_column_proof.job_statement_digest(
            &a.expectation.claimant,
            &a.expectation.source_job,
            &a.expectation.prompt_commitment,
            &a.expectation.response_commitment,
        );
        assert_eq!(column.verify(&a.expectation, &b.bc_row), Err(AuditReceiptError::SettledOutputMismatch));

        // Settled: B's settlement with the statement digest patched is not the verifier's token.
        let mut settled = a.receipt.clone();
        settled.settled = b.receipt.settled;
        settled.statement.settled_digest = b.receipt.statement.settled_digest;
        assert_eq!(settled.verify(&a.expectation, &a.bc_row), Err(AuditReceiptError::SettledDigestMismatch));
        // ... and even a verifier misled into pinning B's token rejects it: B's settlement context names B's
        // tile job root and B's dispute job, not A's tile.
        let mut misled = a.expectation.clone();
        misled.settled_digest = b.expectation.settled_digest;
        assert_eq!(settled.verify(&misled, &a.bc_row), Err(AuditReceiptError::SettledContextMismatch));

        // Changing the claimant / source job on the receipt alone: not the verifier's job.
        let mut claimant = a.receipt.clone();
        claimant.claimant[0] ^= 1;
        assert_eq!(claimant.verify(&a.expectation, &a.bc_row), Err(AuditReceiptError::JobBindingMismatch));
        let mut source = a.receipt.clone();
        source.source_job[31] ^= 1;
        assert_eq!(source.verify(&a.expectation, &a.bc_row), Err(AuditReceiptError::JobBindingMismatch));

        // Porting A's artifacts to job X (verifier of X, receipt re-pointed, PTJ1 digest recomputed for X):
        // A's settlement context names A's job, so the port fails.
        for (dc, ds) in [(1u8, 0u8), (0, 1)] {
            let mut port = a.receipt.clone();
            port.claimant[0] ^= dc;
            port.source_job[0] ^= ds;
            port.statement.col_dispute_job_digest = port.single_column_proof.job_statement_digest(
                &port.claimant,
                &port.source_job,
                &a.expectation.prompt_commitment,
                &a.expectation.response_commitment,
            );
            let mut exp_x = a.expectation.clone();
            exp_x.claimant = port.claimant;
            exp_x.source_job = port.source_job;
            assert_eq!(port.verify(&exp_x, &a.bc_row), Err(AuditReceiptError::SettledContextMismatch));
            // Without recomputing, the PTJ1 job digest (which absorbed A's job) also refuses the port.
            assert_ne!(
                a.receipt.single_column_proof.job_statement_digest(
                    &port.claimant,
                    &port.source_job,
                    &a.expectation.prompt_commitment,
                    &a.expectation.response_commitment,
                ),
                a.receipt.statement.col_dispute_job_digest
            );
        }
    }

    /// `PTC1` `loaded` is the on-chain `u8` group counter: `K = 32,768` (256 groups) is refused by the shape
    /// gate instead of wrapping to `0`, while `K = 32,640` (255 groups) and `K = 128` (1 group) encode exactly.
    #[test]
    fn ptc1_group_count_is_checked_not_wrapped() {
        let (k, n, m) = (128usize, 128usize, 1usize);
        let w_int: Vec<i8> = (0..k * n).map(|i| ((i * 7 + 1) % 3) as i8 - 1).collect();
        let ptq = Ptq1Weight::from_int_weight(&w_int, k, n).unwrap();
        let ptree = Ptq1WeightTree::commit(&ptq);
        let bc: Vec<i64> = (0..m * k).map(|i| (i as i64 % 17) - 8).collect();
        let y5: Vec<u64> = (0..m * n)
            .map(|col| {
                let s: i128 = (0..k).map(|kk| bc[kk] as i128 * w_int[kk * n + col] as i128).sum();
                s.rem_euclid(Q5 as i128) as u64
            })
            .collect();
        let scp = SingleColumnPtq1Proof::open(&ptree, &bc, &y5, m, 5, 0).unwrap();
        let one = scp.to_col_dispute_cache_bytes_ext().unwrap();
        assert_eq!(one[COL_DISPUTE_CACHE_HEADER - 1], 1);

        let widen = |groups: usize| {
            let mut w = scp.clone();
            w.k = (groups * TILE) as u32;
            w.column_bytes = scp.column_bytes.repeat(groups);
            w.tile_openings = vec![scp.tile_openings[0].clone(); groups];
            w
        };
        let max = widen(255).to_col_dispute_cache_bytes_ext().expect("K = 32,640 is the widest PTC1");
        assert_eq!(max[COL_DISPUTE_CACHE_HEADER - 1], 255);
        assert_eq!(max.len(), col_dispute_cache_size_ext(255 * TILE));
        assert_eq!(
            widen(256).to_col_dispute_cache_bytes_ext(),
            Err(AuditReceiptError::UnsupportedSbfDimensions { k: 32_768, n: n as u32, m: m as u32 })
        );
        assert!(!valid_col_dispute_dims(32_768, n));
    }

    #[test]
    fn rejects_forged_column_dot_and_forged_ptj1_paths() {
        let s = build_real_k5120_session();
        let job_digest = |scp: &SingleColumnPtq1Proof| {
            scp.job_statement_digest(
                &s.expectation.claimant,
                &s.expectation.source_job,
                &s.expectation.prompt_commitment,
                &s.expectation.response_commitment,
            )
        };

        // 1. Mutating claimed_dot without updating output_tree_root rejects on output Merkle proof.
        let mut forged = s.receipt.clone();
        forged.single_column_proof.claimed_dot_mod_q5 = (forged.single_column_proof.claimed_dot_mod_q5 + 1) % Q5;
        forged.statement.col_dispute_job_digest = job_digest(&forged.single_column_proof);
        assert_eq!(forged.verify(&s.expectation, &s.bc_row), Err(AuditReceiptError::OutputTreeProofMismatch));

        // 2. Re-committing a forged output value into output_tree_root no longer matches the settled output
        //    commitment; the stand-alone PTJ1 opening still fails the exact Q5 dot check.
        let mut forged_y5 = s.y5_mod_q5.clone();
        let scp = &s.receipt.single_column_proof;
        let idx = (scp.row_t as usize) * (scp.n as usize) + (scp.col_j as usize);
        forged_y5[idx] = (forged_y5[idx] + 1) % Q5;
        let forged_scp =
            SingleColumnPtq1Proof::open(&s.ptree, &s.bc_rows, &forged_y5, s.t_tok, scp.col_j as usize, scp.row_t)
                .unwrap();
        assert!(matches!(
            forged_scp.verify(&s.expectation.model_ptq1_root, &s.bc_row),
            Err(AuditReceiptError::ForgedColumnDot { .. })
        ));
        let mut forged_rcpt = s.receipt.clone();
        forged_rcpt.statement.col_dispute_job_digest = job_digest(&forged_scp);
        forged_rcpt.single_column_proof = forged_scp;
        assert_eq!(forged_rcpt.verify(&s.expectation, &s.bc_row), Err(AuditReceiptError::SettledOutputMismatch));

        // 3. Flipping a row Merkle path byte rejects on row tree verification.
        let mut bad_row_path = s.receipt.clone();
        bad_row_path.single_column_proof.row_merkle_path[0][0] ^= 1;
        assert_eq!(bad_row_path.verify(&s.expectation, &s.bc_row), Err(AuditReceiptError::RowTreeProofMismatch));

        // 4. Truncating model PTQ1 tile Merkle path rejects on exact path-depth check.
        let mut bad_tile_depth = s.receipt.clone();
        bad_tile_depth.single_column_proof.tile_openings[0].path.pop();
        assert_eq!(
            bad_tile_depth.verify(&s.expectation, &s.bc_row),
            Err(AuditReceiptError::ColumnTileAuthFailed(0))
        );

        // 5. A different disputed row (honest bytes, other row) fails the row tree.
        let other_row = s.bc_rows[2 * scp.k as usize..3 * scp.k as usize].to_vec();
        assert_eq!(s.receipt.verify(&s.expectation, &other_row), Err(AuditReceiptError::RowTreeProofMismatch));
    }

    #[test]
    fn rejects_mismatched_model_root() {
        let s = build_real_k5120_session();
        let mut wrong_exp = s.expectation.clone();
        wrong_exp.model_ptq1_root[31] ^= 0x80;
        assert_eq!(s.receipt.verify(&wrong_exp, &s.bc_row), Err(AuditReceiptError::ModelRootMismatch));
        // Even if attacker overwrites both model roots to match a spoofed expectation, the DPWT PTQ1_0 Merkle
        // opening rejects.
        let mut spoofed = s.receipt.clone();
        spoofed.statement.model_ptq1_root = wrong_exp.model_ptq1_root;
        spoofed.single_column_proof.model_ptq1_root = wrong_exp.model_ptq1_root;
        assert_eq!(spoofed.verify(&wrong_exp, &s.bc_row), Err(AuditReceiptError::WinningTileRejected));
    }
}

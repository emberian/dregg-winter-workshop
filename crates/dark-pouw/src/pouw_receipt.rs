// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Exact `hfhss -> dreggference` audit receipt bridge for `Ternary-Bonsai-2.5-27B`.
//!
//! # Honest Scope
//!
//! During inference, `Ternary-Bonsai-2.5-27B` verifies 100% of its 401 routed matmuls off-chain
//! via pre-decrypt `Settled` (`p61 * M61` / `M31` Freivalds), three-custodian `Ext2` `MAC2`
//! checks, and `PTQ1_0`-bound `WinningTileProof`s, while `dreggference` verifies `< 64 KiB`
//! `Ring71 + OuterLab` proofs, `DPWT` tile disputes, `dreggference-col-dispute` single-column
//! `PTQ1_0` verdicts, and `ErasureReceipt`s natively on Solana SBF.
//!
//! This module binds a session's seven commitments
//! `(model_ptq1_root, prompt_commitment, response_commitment, winning_tile_digest,
//! settled_digest, mac2_root, erasure_receipt_digest)` into a deterministic [`BonsaiAuditStatement`]
//! and emits:
//! 1. Byte-exact `dreggference-wire` `DPWT` (`WinningTileProof` + `Ptq1WeightOpening`) bytes.
//! 2. Byte-exact `dreggference-wire` `ErasureReceipt` (`688 B` algebraic core + `1,072 B`
//!    `prev_commits`-chained, 3-of-3 Ed25519 custodian-attested receipt).
//! 3. Byte-exact `dreggference-col-dispute` [`SingleColumnPtq1Proof`] (`1,160 B = 1.13 KiB`
//!    single-column `K = 5120` cache authenticated against [`Ptq1WeightTree`] + `signed_i40`
//!    `Q5` dot-product verdict).
//! 4. Under feature `outer_lab_receipt` (enabled by default via `dsig-v2` public git rev
//!    `23f1f45`), a `< 64 KiB` `Ring71 + OuterLab` `OLAB` proof buffer whose `(crs_seed, lane_seed)`
//!    are cryptographically derived from `BonsaiAuditStatement::transcript_digest()`.

use crate::bonsai_ternary_pouw::Q5;
use crate::field::{Prime, PRIMES18};
use crate::pouw::{DigestMode, Dims, Header};
use crate::proof_freivalds::{SettledRelation, SettledStatement, WinningTileProof};
use crate::vulkan_miner::{ptq1_0_trit, PTQ1_BLOCK_BYTES, TILE};
use crate::weight_binding::{
    ptq1_block_leaf_hash, verify_winning_tile_ptq1, Ptq1WeightOpening, Ptq1WeightTree, RegisteredPtq1Weight,
};
use crate::xof::{ds, merkle_verify, Digest, Ts};
use dark_pcg_custody::verifiable_unlearn::{
    ErasureReceipt, ErasureReject, ERASURE_RECEIPT_BYTES, ERASURE_RECEIPT_CORE_BYTES,
};
use sha2::{Digest as Sha2Digest, Sha256};

#[cfg(feature = "outer_lab_receipt")]
use dsig_field::rng::XofRng;
#[cfg(feature = "outer_lab_receipt")]
use dsig_field::transcript::Transcript;
#[cfg(feature = "outer_lab_receipt")]
use dsig_lattice_pcs::outer_lab::{
    prove_outer_lab, verify_outer_lab, OuterLabCrs, OuterLabPlan, OuterLabProof, OuterRoundPlan,
};
#[cfg(feature = "outer_lab_receipt")]
use dsig_lattice_pcs::ring71::{dot71, Ring71Coeff, Ring71Ntt, DEG71, RING71_WIRE_BYTES};

/// Magic prefix matching `dreggference-wire::pouw::TILE_BUNDLE_MAGIC`.
pub const TILE_BUNDLE_MAGIC: [u8; 4] = *b"DPWT";
/// Magic prefix matching `dreggference-wire::outer_lab::OLAB_STMT_MAGIC`.
pub const OLAB_STMT_MAGIC: [u8; 4] = *b"OLAB";
/// Account tag matching `dreggference-col-dispute::CACHE`.
pub const COL_DISPUTE_CACHE_TAG: [u8; 4] = *b"PTC1";
/// Account tag matching `dreggference-col-dispute::CASE`.
pub const COL_DISPUTE_CASE_TAG: [u8; 4] = *b"PTD1";
/// Row commitment domain matching `dreggference-col-dispute::ROW_DOMAIN`.
pub const COL_DISPUTE_ROW_DOMAIN: &[u8] = b"dreggference/Bc-i40/v1";
/// Protocol label embedded in the `OuterLabStatement` (`<= 64 B`).
pub const BONSAI_AUDIT_OLAB_PROTOCOL: &[u8] = b"dreggference/bonsai27b-audit/v1";
/// Hard Solana SBF proof buffer ceiling (`64 KiB`).
pub const MAX_OUTER_LAB_RECEIPT_BYTES: usize = 65_536;
/// Bytes per `K = 128` group in a single-column `PTQ1_0` opening (`28 B` trits + `1 B` scale).
pub const COL_GROUP_BYTES: usize = PTQ1_BLOCK_BYTES + 1;
/// Exact single-column opening payload for Bonsai `K = 5120` (`40 * 29 = 1,160 B = 1.13 KiB`).
pub const BONSAI_K5120_COL_BYTES: usize = (5120 / TILE) * COL_GROUP_BYTES;

const DS_AUDIT: u8 = 0x31;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuditReceiptError {
    MalformedWire(&'static str),
    ModelRootMismatch,
    WinningTileRejected,
    WinningTileDigestMismatch,
    SettledDigestMismatch,
    ErasureDigestMismatch,
    ErasureRejected(ErasureReject),
    RowOutOfI40Range,
    RowCommitmentMismatch,
    ColumnTileAuthFailed(usize),
    ColumnSliceMismatch(usize),
    ForgedColumnDot { claimed: u64, actual: u64 },
    OuterLabProofTooLarge(usize),
    OuterLabStatementMismatch,
    OuterLabPlanRejected,
    OuterLabProveFailed(&'static str),
    OuterLabVerifyFailed(&'static str),
}

/// Deterministic commitment to one verified [`SettledStatement`].
pub fn settled_statement_digest(st: &SettledStatement) -> Digest {
    let rel = match st.relation {
        SettledRelation::IntegerGemm => 0u8,
        SettledRelation::Q5Lift => 1u8,
        SettledRelation::GemmModP61 => 2u8,
    };
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"hfhss/bonsai-audit/settled/v1")
        .absorb(&[rel])
        .absorb_u64(st.m as u64)
        .absorb_u64(st.k as u64)
        .absorb_u64(st.n as u64)
        .absorb_u64(st.a_abs_max)
        .absorb(&st.a_digest)
        .absorb(&st.w_digest)
        .absorb(&st.context);
    h.digest()
}

/// Deterministic digest of a serialized `DPWT` tile dispute bundle.
pub fn winning_tile_bundle_digest(dpwt_bytes: &[u8]) -> Digest {
    let mut h = Ts::new(DS_AUDIT);
    h.absorb(b"hfhss/bonsai-audit/tile/v1")
        .absorb_u64(dpwt_bytes.len() as u64)
        .absorb(dpwt_bytes);
    h.digest()
}

/// Deterministic digest of an attested [`ErasureReceipt`] (binds realm, target, `prev_commits`,
/// `commits`, and the full `688 B` algebraic core).
pub fn erasure_receipt_digest(rc: &ErasureReceipt) -> Digest {
    rc.attestation_digest()
}

/// Session-level Bonsai-27B audit statement binding all seven cryptographic commitments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BonsaiAuditStatement {
    pub model_ptq1_root: Digest,
    pub prompt_commitment: Digest,
    pub response_commitment: Digest,
    pub winning_tile_digest: Digest,
    pub settled_digest: Digest,
    pub mac2_root: Digest,
    pub erasure_receipt_digest: Digest,
}

impl BonsaiAuditStatement {
    pub const WIRE_BYTES: usize = 7 * 32;

    pub fn to_bytes(&self) -> [u8; Self::WIRE_BYTES] {
        let mut out = [0u8; Self::WIRE_BYTES];
        out[0..32].copy_from_slice(&self.model_ptq1_root);
        out[32..64].copy_from_slice(&self.prompt_commitment);
        out[64..96].copy_from_slice(&self.response_commitment);
        out[96..128].copy_from_slice(&self.winning_tile_digest);
        out[128..160].copy_from_slice(&self.settled_digest);
        out[160..192].copy_from_slice(&self.mac2_root);
        out[192..224].copy_from_slice(&self.erasure_receipt_digest);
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
        })
    }

    /// Canonical domain-separated transcript digest binding every field of the statement.
    pub fn transcript_digest(&self) -> Digest {
        let mut h = Ts::new(DS_AUDIT);
        h.absorb(b"hfhss/bonsai-audit/statement/v1").absorb(&self.to_bytes());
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
/// wire format accepted by `dreggference-wire::pouw::TileDisputeBundle::from_bytes`.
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
    let dm_byte = match digest_mode {
        DigestMode::TurboShake256 => 0u8,
        DigestMode::NhUniversalTurboShake => 2u8,
        DigestMode::ArxFold => return Err(AuditReceiptError::MalformedWire("ArxFold not valid on dreggference-wire")),
    };
    let mut out = Vec::with_capacity(512 + pf.a_strip.len() + pf.b_strip.len() + opening.blocks.len());
    out.extend_from_slice(&TILE_BUNDLE_MAGIC);
    out.extend_from_slice(&header.sigma);
    out.extend_from_slice(&header.eta.to_le_bytes());
    out.extend_from_slice(&header.root);
    out.extend_from_slice(&(dims.m as u32).to_le_bytes());
    out.extend_from_slice(&(dims.k as u32).to_le_bytes());
    out.extend_from_slice(&(dims.n as u32).to_le_bytes());
    out.extend_from_slice(&(dims.r as u32).to_le_bytes());
    out.push(num_primes);
    out.push(dm_byte);
    out.extend_from_slice(&target.to_le_bytes());
    // has_proof = 1
    out.push(1u8);
    out.extend_from_slice(&pf.t.to_le_bytes());
    out.extend_from_slice(&pf.i.to_le_bytes());
    out.extend_from_slice(&pf.l.to_le_bytes());
    out.extend_from_slice(&pf.j.to_le_bytes());
    out.push(pf.su);
    out.push(pf.sv);
    out.extend_from_slice(&pf.m_sub);
    out.extend_from_slice(&(pf.a_strip.len() as u32).to_le_bytes());
    out.extend_from_slice(&pf.a_strip);
    out.extend_from_slice(&(pf.b_strip.len() as u32).to_le_bytes());
    out.extend_from_slice(&pf.b_strip);
    out.push(u8::try_from(pf.a_path.len()).map_err(|_| AuditReceiptError::MalformedWire("a_path too deep"))?);
    for d in &pf.a_path {
        out.extend_from_slice(d);
    }
    out.push(u8::try_from(pf.b_path.len()).map_err(|_| AuditReceiptError::MalformedWire("b_path too deep"))?);
    for d in &pf.b_path {
        out.extend_from_slice(d);
    }
    // TileOpeningKind::Ptq1 = 0
    out.push(0u8);
    out.extend_from_slice(&(opening.blocks.len() as u32).to_le_bytes());
    out.extend_from_slice(&opening.blocks);
    out.extend_from_slice(&(opening.q.len() as u32).to_le_bytes());
    for &qv in &opening.q {
        out.push(qv as u8);
    }
    out.push(u8::try_from(opening.path.len()).map_err(|_| AuditReceiptError::MalformedWire("opening path too deep"))?);
    for d in &opening.path {
        out.extend_from_slice(d);
    }
    Ok(out)
}

fn take_slice<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if cur.len() < n {
        return None;
    }
    let (h, t) = cur.split_at(n);
    *cur = t;
    Some(h)
}

/// Parse a `DPWT` `PTQ1_0` tile dispute bundle emitted by [`encode_tile_dispute_bundle_ptq1`].
pub fn decode_tile_dispute_bundle_ptq1(bytes: &[u8]) -> Option<DecodedPtq1TileBundle> {
    let mut cur = bytes;
    if take_slice(&mut cur, 4)? != TILE_BUNDLE_MAGIC {
        return None;
    }
    let sigma: Digest = take_slice(&mut cur, 32)?.try_into().ok()?;
    let eta = u64::from_le_bytes(take_slice(&mut cur, 8)?.try_into().ok()?);
    let root: Digest = take_slice(&mut cur, 32)?.try_into().ok()?;
    let m = u32::from_le_bytes(take_slice(&mut cur, 4)?.try_into().ok()?) as usize;
    let k = u32::from_le_bytes(take_slice(&mut cur, 4)?.try_into().ok()?) as usize;
    let n = u32::from_le_bytes(take_slice(&mut cur, 4)?.try_into().ok()?) as usize;
    let r = u32::from_le_bytes(take_slice(&mut cur, 4)?.try_into().ok()?) as usize;
    let num_primes = take_slice(&mut cur, 1)?[0];
    if num_primes == 0 || num_primes as usize > PRIMES18.len() {
        return None;
    }
    let digest_mode = match take_slice(&mut cur, 1)?[0] {
        0 => DigestMode::TurboShake256,
        2 => DigestMode::NhUniversalTurboShake,
        _ => return None,
    };
    let target = u64::from_le_bytes(take_slice(&mut cur, 8)?.try_into().ok()?);
    if take_slice(&mut cur, 1)?[0] != 1 {
        return None;
    }
    let t = u16::from_le_bytes(take_slice(&mut cur, 2)?.try_into().ok()?);
    let i = u16::from_le_bytes(take_slice(&mut cur, 2)?.try_into().ok()?);
    let l = u16::from_le_bytes(take_slice(&mut cur, 2)?.try_into().ok()?);
    let j = u16::from_le_bytes(take_slice(&mut cur, 2)?.try_into().ok()?);
    let su = take_slice(&mut cur, 1)?[0];
    let sv = take_slice(&mut cur, 1)?[0];
    let m_sub: [u8; 256] = take_slice(&mut cur, 256)?.try_into().ok()?;
    let al = u32::from_le_bytes(take_slice(&mut cur, 4)?.try_into().ok()?) as usize;
    let a_strip = take_slice(&mut cur, al)?.to_vec();
    let bl = u32::from_le_bytes(take_slice(&mut cur, 4)?.try_into().ok()?) as usize;
    let b_strip = take_slice(&mut cur, bl)?.to_vec();
    let apn = take_slice(&mut cur, 1)?[0] as usize;
    let mut a_path = Vec::with_capacity(apn);
    for _ in 0..apn {
        a_path.push(take_slice(&mut cur, 32)?.try_into().ok()?);
    }
    let bpn = take_slice(&mut cur, 1)?[0] as usize;
    let mut b_path = Vec::with_capacity(bpn);
    for _ in 0..bpn {
        b_path.push(take_slice(&mut cur, 32)?.try_into().ok()?);
    }
    if take_slice(&mut cur, 1)?[0] != 0 {
        return None;
    }
    let obl = u32::from_le_bytes(take_slice(&mut cur, 4)?.try_into().ok()?) as usize;
    let blocks = take_slice(&mut cur, obl)?.to_vec();
    let oql = u32::from_le_bytes(take_slice(&mut cur, 4)?.try_into().ok()?) as usize;
    let q: Vec<i8> = take_slice(&mut cur, oql)?.iter().map(|&b| b as i8).collect();
    let opn = take_slice(&mut cur, 1)?[0] as usize;
    let mut path = Vec::with_capacity(opn);
    for _ in 0..opn {
        path.push(take_slice(&mut cur, 32)?.try_into().ok()?);
    }
    if !cur.is_empty() {
        return None;
    }
    Some(DecodedPtq1TileBundle {
        header: Header { sigma, eta, root },
        dims: Dims { m, k, n, r },
        num_primes,
        digest_mode,
        target,
        proof: WinningTileProof { t, i, l, j, su, sv, m_sub, a_strip, b_strip, a_path, b_path },
        opening: Ptq1WeightOpening { blocks, q, path },
    })
}

// ---------------------------------------------------------------------------------------------------------
// 2. Exact `dreggference-col-dispute` Single-Column `PTQ1_0` Opening (`1,160 B` at `K = 5120`)
// ---------------------------------------------------------------------------------------------------------

/// Encode a centered `Q5` ciphertext row (`|v| < 2^39`) into `dreggference-col-dispute` 5-byte
/// signed little-endian `i40` format (`5 * K` bytes).
pub fn encode_bc_row_i40(row: &[i64]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(row.len() * 5);
    for &v in row {
        if !(-(1i64 << 39)..(1i64 << 39)).contains(&v) {
            return None;
        }
        let le = v.to_le_bytes();
        out.extend_from_slice(&le[..5]);
    }
    Some(out)
}

#[inline(always)]
fn decode_signed_i40(b: &[u8]) -> i64 {
    (b[0] as i64)
        | ((b[1] as i64) << 8)
        | ((b[2] as i64) << 16)
        | ((b[3] as i64) << 24)
        | ((b[4] as i8 as i64) << 32)
}

/// SHA-256 row commitment matching `dreggference-col-dispute`:
/// `SHA-256("dreggference/Bc-i40/v1" || u32_le(row_t) || row_i40)`.
pub fn col_dispute_row_commitment(row_t: u32, row_i40: &[u8]) -> Digest {
    let mut hasher = Sha256::new();
    hasher.update(COL_DISPUTE_ROW_DOMAIN);
    hasher.update(row_t.to_le_bytes());
    hasher.update(row_i40);
    hasher.finalize().into()
}

/// Exact single-column `PTQ1_0` dot product modulo `Q5` matching `dreggference-col-dispute::dot`.
pub fn dot_ptq1_column_mod_q5(row_i40: &[u8], column_bytes: &[u8]) -> u64 {
    let groups = column_bytes.len() / COL_GROUP_BYTES;
    debug_assert_eq!(column_bytes.len(), groups * COL_GROUP_BYTES);
    debug_assert_eq!(row_i40.len(), groups * TILE * 5);
    let mut total = 0i64;
    for (r, block) in row_i40.chunks_exact(5 * TILE).zip(column_bytes.chunks_exact(COL_GROUP_BYTES)) {
        let mut acc = 0i64;
        for (e, value) in r.chunks_exact(5).enumerate() {
            let trit = ptq1_0_trit(&block[..PTQ1_BLOCK_BYTES], e) as i64;
            acc += trit * decode_signed_i40(value);
        }
        total += acc * i64::from(block[PTQ1_BLOCK_BYTES] as i8);
    }
    total.rem_euclid(Q5 as i64) as u64
}

/// Single-column `PTQ1_0` dispute proof (`1,160 B` column payload at `K = 5120`), authenticated
/// against a canonical [`Ptq1WeightTree`] root and byte-exact with `dreggference-col-dispute`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleColumnPtq1Proof {
    pub model_ptq1_root: Digest,
    pub k: u32,
    pub n: u32,
    pub col_j: u32,
    pub row_t: u32,
    pub row_commitment: Digest,
    pub claimed_dot_mod_q5: u64,
    /// Compact single-column opening: `(K / 128) * 29` bytes (`1,160 B = 1.13 KiB` at `K = 5120`).
    pub column_bytes: Vec<u8>,
    /// Full `128 x 128` tile Merkle openings authenticating every `29 B` slice of `column_bytes`
    /// against `model_ptq1_root` (matching `dreggference-col-dispute` instruction 3).
    pub tile_openings: Vec<Ptq1WeightOpening>,
}

impl SingleColumnPtq1Proof {
    /// Open column `col_j` of `tree` against row `row_t` (`bc_row` of length `K`).
    pub fn open(
        tree: &Ptq1WeightTree,
        col_j: usize,
        row_t: u32,
        bc_row: &[i64],
    ) -> Result<Self, AuditReceiptError> {
        let (k, n) = (tree.record.k, tree.record.n);
        if k == 0 || n == 0 || k % TILE != 0 || n % TILE != 0 || col_j >= n || bc_row.len() != k {
            return Err(AuditReceiptError::MalformedWire("invalid column opening dims"));
        }
        let row_i40 = encode_bc_row_i40(bc_row).ok_or(AuditReceiptError::RowOutOfI40Range)?;
        let row_commitment = col_dispute_row_commitment(row_t, &row_i40);
        let column_bytes = tree.extract_column_bytes(col_j);
        let claimed_dot_mod_q5 = dot_ptq1_column_mod_q5(&row_i40, &column_bytes);
        let groups = k / TILE;
        let bj = col_j / TILE;
        let tile_openings = (0..groups).map(|bl| tree.open_tile(bl, bj)).collect();
        Ok(Self {
            model_ptq1_root: tree.record.root,
            k: k as u32,
            n: n as u32,
            col_j: col_j as u32,
            row_t,
            row_commitment,
            claimed_dot_mod_q5,
            column_bytes,
            tile_openings,
        })
    }

    /// Compact single-column payload (`1,160 B = 1.13 KiB` at `K = 5120`).
    pub fn column_data_bytes(&self) -> &[u8] {
        &self.column_bytes
    }

    /// Exact `PTC1` cache account bytes (`45 + (K / 128) * 29 = 1,205 B` at `K = 5120`) matching
    /// `dreggference-col-dispute` after all `GROUPS` tile authentications complete.
    pub fn to_col_dispute_cache_bytes(&self) -> Vec<u8> {
        let groups = (self.k as usize) / TILE;
        let mut out = Vec::with_capacity(45 + self.column_bytes.len());
        out.extend_from_slice(&COL_DISPUTE_CACHE_TAG);
        out.extend_from_slice(&self.model_ptq1_root);
        out.extend_from_slice(&self.n.to_le_bytes());
        out.extend_from_slice(&self.col_j.to_le_bytes());
        out.push(groups as u8);
        out.extend_from_slice(&self.column_bytes);
        out
    }

    /// Exact 108-byte instruction-0 `CASE` statement payload for `dreggference-col-dispute`:
    /// `root (32) || n (4) || j (4) || t (4) || row_commitment (32) || claimant (32)`.
    pub fn to_col_dispute_case_args(&self, claimant: &[u8; 32]) -> [u8; 108] {
        let mut out = [0u8; 108];
        out[0..32].copy_from_slice(&self.model_ptq1_root);
        out[32..36].copy_from_slice(&self.n.to_le_bytes());
        out[36..40].copy_from_slice(&self.col_j.to_le_bytes());
        out[40..44].copy_from_slice(&self.row_t.to_le_bytes());
        out[44..76].copy_from_slice(&self.row_commitment);
        out[76..108].copy_from_slice(claimant);
        out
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

    /// Compact serialized header + `1.1 KB` column bytes (excluding full tile witnesses),
    /// useful when the `PTC1` column cache has already been authenticated on-chain.
    pub fn to_compact_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(88 + self.column_bytes.len());
        out.extend_from_slice(b"SCP1");
        out.extend_from_slice(&self.model_ptq1_root);
        out.extend_from_slice(&self.k.to_le_bytes());
        out.extend_from_slice(&self.n.to_le_bytes());
        out.extend_from_slice(&self.col_j.to_le_bytes());
        out.extend_from_slice(&self.row_t.to_le_bytes());
        out.extend_from_slice(&self.row_commitment);
        out.extend_from_slice(&self.claimed_dot_mod_q5.to_le_bytes());
        out.extend_from_slice(&self.column_bytes);
        out
    }

    /// Verify every tile Merkle opening against `expected_model_root`, verify column slice
    /// extraction, verify the `SHA-256` `i40` row commitment, and verify the exact `Q5` dot product.
    pub fn verify(&self, expected_model_root: &Digest, bc_row: &[i64]) -> Result<(), AuditReceiptError> {
        if self.model_ptq1_root != *expected_model_root {
            return Err(AuditReceiptError::ModelRootMismatch);
        }
        let (k, n, j) = (self.k as usize, self.n as usize, self.col_j as usize);
        if k == 0 || n == 0 || k % TILE != 0 || n % TILE != 0 || j >= n || bc_row.len() != k {
            return Err(AuditReceiptError::MalformedWire("invalid column proof dims"));
        }
        if self.claimed_dot_mod_q5 >= Q5 {
            return Err(AuditReceiptError::MalformedWire("claimed dot >= Q5"));
        }
        let groups = k / TILE;
        if self.column_bytes.len() != groups * COL_GROUP_BYTES || self.tile_openings.len() != groups {
            return Err(AuditReceiptError::MalformedWire("column proof length mismatch"));
        }
        let bj = j / TILE;
        let col = j % TILE;
        let tile_cols = n / TILE;
        for (bl, op) in self.tile_openings.iter().enumerate() {
            if op.blocks.len() != TILE * PTQ1_BLOCK_BYTES || op.q.len() != TILE {
                return Err(AuditReceiptError::ColumnTileAuthFailed(bl));
            }
            let leaf = ptq1_block_leaf_hash(bl, bj, &op.blocks, &op.q);
            if !merkle_verify(expected_model_root, leaf, bl * tile_cols + bj, &op.path) {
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
        if col_dispute_row_commitment(self.row_t, &row_i40) != self.row_commitment {
            return Err(AuditReceiptError::RowCommitmentMismatch);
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
// 3. `< 64 KiB` `Ring71 + OuterLab` Bonsai Audit Proof (`dsig-v2 @ 23f1f45`, `dreggference-wire` `OLAB`)
// ---------------------------------------------------------------------------------------------------------

/// Deterministically derive `(crs_seed, lane_seed)` from a [`BonsaiAuditStatement`].
pub fn derive_audit_olab_seeds(stmt: &BonsaiAuditStatement) -> ([u8; 32], [u8; 32]) {
    let d = stmt.transcript_digest();
    let mut hc = Ts::new(DS_AUDIT);
    hc.absorb(b"hfhss/bonsai-audit/olab-crs/v1").absorb(&d);
    let mut hl = Ts::new(DS_AUDIT);
    hl.absorb(b"hfhss/bonsai-audit/olab-lane/v1").absorb(&d);
    (hc.digest(), hl.digest())
}

/// Build the canonical witness payload bytes committed inside the `Ring71 + OuterLab` proof.
pub fn assemble_audit_witness_payload(
    stmt: &BonsaiAuditStatement,
    pf: &WinningTileProof,
    col_proof: &SingleColumnPtq1Proof,
    erasure_core_bytes: &[u8],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(
        BonsaiAuditStatement::WIRE_BYTES
            + pf.m_sub.len()
            + pf.a_strip.len()
            + pf.b_strip.len()
            + col_proof.column_bytes.len()
            + erasure_core_bytes.len(),
    );
    out.extend_from_slice(&stmt.to_bytes());
    out.extend_from_slice(&pf.m_sub);
    out.extend_from_slice(&pf.a_strip);
    out.extend_from_slice(&pf.b_strip);
    out.extend_from_slice(&col_proof.column_bytes);
    out.extend_from_slice(erasure_core_bytes);
    out
}

#[cfg(feature = "outer_lab_receipt")]
fn encode_payload_as_ring71_witness(payload: &[u8]) -> (Vec<Ring71Coeff>, u128) {
    // Balanced 2-bit limbs: each byte -> 4 signed limbs in {-1, 0, 1, 2} (max limb^2 = 4).
    let n_coeffs = payload.len() * 4;
    let n0 = n_coeffs.div_ceil(DEG71).max(16);
    let mut witness = Vec::with_capacity(n0);
    let mut norm_sq = 0u128;
    let mut limb_idx = 0usize;
    for _ in 0..n0 {
        let mut coeffs = [0i64; DEG71];
        for slot in &mut coeffs {
            let byte_idx = limb_idx / 4;
            let shift = (limb_idx % 4) * 2;
            let val = if byte_idx < payload.len() {
                (((payload[byte_idx] >> shift) & 0x03) as i64) - 1
            } else {
                0
            };
            *slot = val;
            norm_sq += (val * val) as u128;
            limb_idx += 1;
        }
        witness.push(Ring71Coeff::from_signed(&coeffs));
    }
    // Use the exact honest squared norm (at least 1) with tight headroom for JL.
    let in_bound_sq = norm_sq.max(1);
    (witness, in_bound_sq)
}

#[cfg(feature = "outer_lab_receipt")]
fn write_olab_plan(plan: &OuterLabPlan, out: &mut Vec<u8>) {
    out.extend_from_slice(&(plan.n0 as u32).to_le_bytes());
    out.extend_from_slice(&plan.in_bound_sq.to_le_bytes());
    out.push(plan.rounds.len() as u8);
    for rp in &plan.rounds {
        out.extend_from_slice(&(rp.n_in as u32).to_le_bytes());
        out.extend_from_slice(&(rp.arity as u32).to_le_bytes());
        out.extend_from_slice(&(rp.bw as u32).to_le_bytes());
        out.extend_from_slice(&(rp.rank_a as u32).to_le_bytes());
        out.push(rp.commit_t as u8);
        out.push(rp.commit_h as u8);
        out.extend_from_slice(&(rp.rank_o as u32).to_le_bytes());
        out.extend_from_slice(&rp.digit_bits.to_le_bytes());
        out.extend_from_slice(&(rp.digits as u32).to_le_bytes());
        out.extend_from_slice(&rp.in_bound_sq.to_le_bytes());
        out.extend_from_slice(&rp.out_bound_sq.to_le_bytes());
        out.extend_from_slice(&rp.beta_a_sq.to_le_bytes());
        out.extend_from_slice(&rp.beta_o_sq.to_le_bytes());
    }
}

#[cfg(feature = "outer_lab_receipt")]
fn read_olab_plan(cur: &mut &[u8]) -> Option<OuterLabPlan> {
    let n0 = u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?) as usize;
    let in_bound_sq = u128::from_le_bytes(take_slice(cur, 16)?.try_into().ok()?);
    let n_rounds = take_slice(cur, 1)?[0] as usize;
    if n_rounds == 0 || n_rounds > 8 {
        return None;
    }
    let mut rounds = Vec::with_capacity(n_rounds);
    for _ in 0..n_rounds {
        let n_in = u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?) as usize;
        let arity = u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?) as usize;
        let bw = u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?) as usize;
        let rank_a = u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?) as usize;
        let commit_t = take_slice(cur, 1)?[0] != 0;
        let commit_h = take_slice(cur, 1)?[0] != 0;
        let rank_o = u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?) as usize;
        let digit_bits = u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?);
        let digits = u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?) as usize;
        let r_in = u128::from_le_bytes(take_slice(cur, 16)?.try_into().ok()?);
        let r_out = u128::from_le_bytes(take_slice(cur, 16)?.try_into().ok()?);
        let beta_a_sq = u128::from_le_bytes(take_slice(cur, 16)?.try_into().ok()?);
        let beta_o_sq = u128::from_le_bytes(take_slice(cur, 16)?.try_into().ok()?);
        rounds.push(OuterRoundPlan {
            n_in,
            arity,
            bw,
            rank_a,
            commit_t,
            commit_h,
            rank_o,
            digit_bits,
            digits,
            in_bound_sq: r_in,
            out_bound_sq: r_out,
            beta_a_sq,
            beta_o_sq,
        });
    }
    let candidate = OuterLabPlan { n0, in_bound_sq, rounds };
    // Enforce that the plan matches the canonical delta_0 <= 1.0045 schedule for (n0, in_bound_sq).
    let canonical = OuterLabPlan::build(n0, in_bound_sq)?;
    (candidate == canonical).then_some(candidate)
}

#[cfg(feature = "outer_lab_receipt")]
fn expand_ring71_lane(lane_seed: [u8; 32], n0: usize) -> Vec<Ring71Ntt> {
    let mut rng = XofRng::from_seed(lane_seed);
    (0..n0)
        .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt())
        .collect()
}

/// Produce a `< 64 KiB` `Ring71 + OuterLab` `OLAB` proof buffer byte-exact with
/// `dreggference-wire::outer_lab::OuterLabStatement::pack_with_proof` (Solana SBF verifier).
#[cfg(feature = "outer_lab_receipt")]
pub fn prove_bonsai_audit_outer_lab(
    stmt: &BonsaiAuditStatement,
    witness_payload: &[u8],
) -> Result<Vec<u8>, AuditReceiptError> {
    let (crs_seed, lane_seed) = derive_audit_olab_seeds(stmt);
    let (witness, in_bound_sq) = encode_payload_as_ring71_witness(witness_payload);
    let n0 = witness.len();
    let plan = OuterLabPlan::build(n0, in_bound_sq).ok_or(AuditReceiptError::OuterLabPlanRejected)?;
    let crs = OuterLabCrs::setup(&plan, crs_seed);
    let lane = expand_ring71_lane(lane_seed, n0);
    let witness_ntt: Vec<Ring71Ntt> = witness.iter().map(Ring71Coeff::to_ntt).collect();
    let rhs = dot71(&lane, &witness_ntt);

    let mut tr = Transcript::new(BONSAI_AUDIT_OLAB_PROTOCOL);
    let proof = prove_outer_lab(&crs, &plan, &mut tr, witness, lane, rhs)
        .map_err(|_| AuditReceiptError::OuterLabProveFailed("prove_outer_lab failed"))?;
    let raw_proof = proof.to_bytes();

    // Pack exact `dreggference-wire` OLAB header || raw proof bytes.
    let mut buf = Vec::with_capacity(
        4 + 32 + 32 + 2 + BONSAI_AUDIT_OLAB_PROTOCOL.len() + RING71_WIRE_BYTES + 256 + raw_proof.len(),
    );
    buf.extend_from_slice(&OLAB_STMT_MAGIC);
    buf.extend_from_slice(&crs_seed);
    buf.extend_from_slice(&lane_seed);
    buf.extend_from_slice(&(BONSAI_AUDIT_OLAB_PROTOCOL.len() as u16).to_le_bytes());
    buf.extend_from_slice(BONSAI_AUDIT_OLAB_PROTOCOL);
    buf.extend_from_slice(&rhs.to_wire_bytes());
    write_olab_plan(&plan, &mut buf);
    buf.extend_from_slice(&raw_proof);

    if buf.len() >= MAX_OUTER_LAB_RECEIPT_BYTES {
        return Err(AuditReceiptError::OuterLabProofTooLarge(buf.len()));
    }
    Ok(buf)
}

/// Verify a `< 64 KiB` `OLAB` proof buffer against a [`BonsaiAuditStatement`].
#[cfg(feature = "outer_lab_receipt")]
pub fn verify_bonsai_audit_outer_lab(
    stmt: &BonsaiAuditStatement,
    olab_proof_buffer: &[u8],
) -> Result<(), AuditReceiptError> {
    if olab_proof_buffer.len() >= MAX_OUTER_LAB_RECEIPT_BYTES {
        return Err(AuditReceiptError::OuterLabProofTooLarge(olab_proof_buffer.len()));
    }
    let mut cur = olab_proof_buffer;
    if take_slice(&mut cur, 4).ok_or(AuditReceiptError::MalformedWire("OLAB magic"))? != OLAB_STMT_MAGIC {
        return Err(AuditReceiptError::MalformedWire("OLAB magic"));
    }
    let crs_seed: [u8; 32] = take_slice(&mut cur, 32)
        .ok_or(AuditReceiptError::MalformedWire("crs_seed"))?
        .try_into()
        .unwrap();
    let lane_seed: [u8; 32] = take_slice(&mut cur, 32)
        .ok_or(AuditReceiptError::MalformedWire("lane_seed"))?
        .try_into()
        .unwrap();
    let proto_len = u16::from_le_bytes(
        take_slice(&mut cur, 2)
            .ok_or(AuditReceiptError::MalformedWire("proto_len"))?
            .try_into()
            .unwrap(),
    ) as usize;
    let protocol = take_slice(&mut cur, proto_len).ok_or(AuditReceiptError::MalformedWire("protocol"))?;
    let rhs_bytes: &[u8; RING71_WIRE_BYTES] = take_slice(&mut cur, RING71_WIRE_BYTES)
        .ok_or(AuditReceiptError::MalformedWire("rhs"))?
        .try_into()
        .unwrap();
    let rhs = Ring71Coeff::from_wire_bytes(rhs_bytes).ok_or(AuditReceiptError::MalformedWire("non-canonical rhs"))?;
    let plan = read_olab_plan(&mut cur).ok_or(AuditReceiptError::OuterLabPlanRejected)?;

    // Re-derive statement-bound seeds and reject any mismatch (prevents unbound proof replay).
    let (expected_crs, expected_lane) = derive_audit_olab_seeds(stmt);
    if protocol != BONSAI_AUDIT_OLAB_PROTOCOL || crs_seed != expected_crs || lane_seed != expected_lane {
        return Err(AuditReceiptError::OuterLabStatementMismatch);
    }
    let proof = OuterLabProof::from_bytes(&plan, cur)
        .ok_or(AuditReceiptError::MalformedWire("invalid OuterLabProof bytes"))?;
    let crs = OuterLabCrs::setup(&plan, crs_seed);
    let lane = expand_ring71_lane(lane_seed, plan.n0);
    let mut tr = Transcript::new(protocol);
    verify_outer_lab(&crs, &plan, &mut tr, lane, rhs, &proof)
        .map_err(|_| AuditReceiptError::OuterLabVerifyFailed("verify_outer_lab rejected"))
}

// ---------------------------------------------------------------------------------------------------------
// 4. Unified `BonsaiAuditReceipt`
// ---------------------------------------------------------------------------------------------------------

/// Self-contained Bonsai-27B audit receipt bridging `hfhss` inference sessions to `dreggference`
/// Solana SBF verifiers (`DPWT`, `ErasureReceipt`, `dreggference-col-dispute`, and `< 64 KiB` `OLAB`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BonsaiAuditReceipt {
    pub statement: BonsaiAuditStatement,
    /// Exact `dreggference-wire::pouw::TileDisputeBundle` (`DPWT`) bytes.
    pub tile_dispute_bundle_bytes: Vec<u8>,
    /// Exact `688 B` algebraic core bytes matching `dreggference-wire::erasure::ErasureReceipt`.
    pub erasure_core_bytes: Vec<u8>,
    /// Full `1,072 B` `prev_commits`-chained, 3-of-3 Ed25519 custodian-attested [`ErasureReceipt`].
    pub erasure_attested_bytes: Vec<u8>,
    /// Single-column `PTQ1_0` opening (`1,160 B` at `K = 5120`) matching `dreggference-col-dispute`.
    pub single_column_proof: SingleColumnPtq1Proof,
    /// `< 64 KiB` `Ring71 + OuterLab` `OLAB` proof buffer verifiable on Solana SBF.
    #[cfg(feature = "outer_lab_receipt")]
    pub outer_lab_proof_buffer: Vec<u8>,
}

impl BonsaiAuditReceipt {
    /// Assemble and prove a complete [`BonsaiAuditReceipt`] from real session artifacts.
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        tree: &Ptq1WeightTree,
        header: &Header,
        dims: &Dims,
        num_primes: u8,
        digest_mode: DigestMode,
        target: u64,
        winning_tile: &WinningTileProof,
        settled_statement: &SettledStatement,
        prompt_commitment: Digest,
        response_commitment: Digest,
        mac2_root: Digest,
        erasure_receipt: &ErasureReceipt,
        dispute_col_j: usize,
        dispute_row_t: u32,
        dispute_bc_row: &[i64],
    ) -> Result<Self, AuditReceiptError> {
        let opening = tree.open(winning_tile);
        let tile_dispute_bundle_bytes =
            encode_tile_dispute_bundle_ptq1(header, dims, num_primes, digest_mode, target, winning_tile, &opening)?;
        let erasure_core_bytes = erasure_receipt.to_core_bytes();
        let erasure_attested_bytes = erasure_receipt.to_bytes();
        debug_assert_eq!(erasure_core_bytes.len(), ERASURE_RECEIPT_CORE_BYTES);
        debug_assert_eq!(erasure_attested_bytes.len(), ERASURE_RECEIPT_BYTES);
        let single_column_proof = SingleColumnPtq1Proof::open(tree, dispute_col_j, dispute_row_t, dispute_bc_row)?;

        let statement = BonsaiAuditStatement {
            model_ptq1_root: tree.record.root,
            prompt_commitment,
            response_commitment,
            winning_tile_digest: winning_tile_bundle_digest(&tile_dispute_bundle_bytes),
            settled_digest: settled_statement_digest(settled_statement),
            mac2_root,
            erasure_receipt_digest: erasure_receipt_digest(erasure_receipt),
        };

        #[cfg(feature = "outer_lab_receipt")]
        let outer_lab_proof_buffer = {
            let payload =
                assemble_audit_witness_payload(&statement, winning_tile, &single_column_proof, &erasure_core_bytes);
            prove_bonsai_audit_outer_lab(&statement, &payload)?
        };

        Ok(Self {
            statement,
            tile_dispute_bundle_bytes,
            erasure_core_bytes,
            erasure_attested_bytes,
            single_column_proof,
            #[cfg(feature = "outer_lab_receipt")]
            outer_lab_proof_buffer,
        })
    }

    /// Fail-closed verification of every layer in the audit receipt:
    /// 1. Statement model root & settled statement digest match expected session commitments.
    /// 2. `DPWT` tile dispute bundle decodes, hashes to `winning_tile_digest`, and passes full
    ///    `verify_winning_tile_ptq1` (Merkle + `GL_128` noise + `block_admissible` ranks).
    /// 3. Attested `ErasureReceipt` (`1,072 B`) matches `688 B` core, hashes to
    ///    `erasure_receipt_digest`, and passes `prev_commits` + 3-of-3 strict Ed25519 verification.
    /// 4. `SingleColumnPtq1Proof` authenticates every `PTQ1_0` tile against `expected_model_root`
    ///    and verifies exact `dot(bc_row, col_j) mod Q5`.
    /// 5. `< 64 KiB` `Ring71 + OuterLab` `OLAB` proof verifies against the statement-derived
    ///    `(crs_seed, lane_seed)`.
    pub fn verify(
        &self,
        expected_model_root: &Digest,
        expected_settled_digest: &Digest,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
        dispute_bc_row: &[i64],
    ) -> Result<(), AuditReceiptError> {
        if self.statement.model_ptq1_root != *expected_model_root {
            return Err(AuditReceiptError::ModelRootMismatch);
        }
        if self.statement.settled_digest != *expected_settled_digest {
            return Err(AuditReceiptError::SettledDigestMismatch);
        }

        // 1. Verify DPWT WinningTileProof + Ptq1WeightOpening.
        if winning_tile_bundle_digest(&self.tile_dispute_bundle_bytes) != self.statement.winning_tile_digest {
            return Err(AuditReceiptError::WinningTileDigestMismatch);
        }
        let bundle = decode_tile_dispute_bundle_ptq1(&self.tile_dispute_bundle_bytes)
            .ok_or(AuditReceiptError::MalformedWire("invalid DPWT bundle"))?;
        let primes: Vec<Prime> = PRIMES18[..bundle.num_primes as usize].iter().map(|&p| Prime::new(p)).collect();
        let reg = RegisteredPtq1Weight {
            k: bundle.dims.k,
            n: bundle.dims.n,
            root: *expected_model_root,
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

        // 2. Verify attested ErasureReceipt + 688 B core parity.
        let rc = ErasureReceipt::from_bytes(&self.erasure_attested_bytes)
            .ok_or(AuditReceiptError::MalformedWire("invalid attested ErasureReceipt"))?;
        if self.erasure_core_bytes != rc.to_core_bytes() {
            return Err(AuditReceiptError::MalformedWire("688 B erasure core mismatch"));
        }
        if erasure_receipt_digest(&rc) != self.statement.erasure_receipt_digest {
            return Err(AuditReceiptError::ErasureDigestMismatch);
        }
        rc.verify(expected_custodians, expected_prev_commits)
            .map_err(AuditReceiptError::ErasureRejected)?;

        // 3. Verify 1.1 KB single-column PTQ1_0 opening + Q5 dot product.
        self.single_column_proof.verify(expected_model_root, dispute_bc_row)?;

        // 4. Verify < 64 KiB Ring71 + OuterLab proof bound to the statement transcript.
        #[cfg(feature = "outer_lab_receipt")]
        verify_bonsai_audit_outer_lab(&self.statement, &self.outer_lab_proof_buffer)?;

        Ok(())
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
    use dark_pcg_custody::verifiable_unlearn::{
        IngestPayload, PlasticCustodian, PlasticOwner, DK,
    };

    struct TestSession {
        receipt: BonsaiAuditReceipt,
        model_root: Digest,
        settled_digest: Digest,
        custodians: [[u8; 32]; 3],
        prev_commits: [[u8; 32]; 3],
        bc_row: Vec<i64>,
    }

    fn build_real_k5120_session() -> TestSession {
        // Real Bonsai-27B inner dimension K = 5120 (40 PTQ1_0 groups -> 1,160 B = 1.13 KiB single column!),
        // N = 256 (2 tile cols), M = 16 (batch-aware TM=16 decode tile), 5 Q5 planes.
        let (m, k, n, r) = (16usize, 5120usize, 256usize, TILE);
        let dims = Dims { m, k, n, r };
        let primes = primes5();

        let mut st = 0x51a7_9b3c_d00d_42f1u64;
        let mut next = || {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };

        // Structurally admissible dense ternary PTQ1_0 weights with non-trivial group scales.
        let groups = k / TILE;
        let mut codes_nk = vec![0i8; n * k];
        let mut scales = vec![0f32; n * groups];
        for col in 0..n {
            for bl in 0..groups {
                scales[col * groups + bl] = 0.7 + ((next() >> 33) % 60) as f32 * 0.01;
                for e in 0..TILE {
                    codes_nk[col * k + bl * TILE + e] = ((next() >> 33) % 3) as i8 - 1;
                }
            }
        }
        let iw = IntWeight::from_ternary("bonsai_k5120_audit", &codes_nk, &scales, n, k, 12);
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).expect("valid PTQ1_0");
        let ptree = Ptq1WeightTree::commit(&ptq);

        // Centered Q5 ciphertext B_c (T = 4 rows inside M = 16 tile) and its 5 residue planes.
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

        // Exact Q5 product Y5 and quotient lift Z_wrap, settled via verify-before-decrypt settle_q5_lift.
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
        let z_wrap = lift_quotient(&bc, t_tok, &iw, &y5);
        let settled = settle_q5_lift(&bc, &iw, &y5, &z_wrap, t_tok, &header.root)
            .expect("honest Q5 lift settles");
        let settled_statement = *settled.statement();

        // Live 3-custodian UnixStream mesh producing a real prev_commits-chained Ed25519 ErasureReceipt.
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
        let erasure_receipt = owner.revoke_episode(1, 1).unwrap().receipt;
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
        let prompt_commitment = [0x12u8; 32];
        let response_commitment = [0x34u8; 32];
        let mac2_root = [0x56u8; 32];

        let receipt = BonsaiAuditReceipt::build(
            &ptree,
            &header,
            &dims,
            PRIMES5.len() as u8,
            DigestMode::TurboShake256,
            u64::MAX,
            &winning_tile,
            &settled_statement,
            prompt_commitment,
            response_commitment,
            mac2_root,
            &erasure_receipt,
            dispute_col_j,
            dispute_row_t,
            &bc_row,
        )
        .expect("build BonsaiAuditReceipt");

        // Sanity-check the single-column dot matches Y5[row_t, col_j] mod Q5!
        let y5_mod_q5 = y5[dispute_row_t as usize * n + dispute_col_j].rem_euclid(Q5 as i64) as u64;
        assert_eq!(receipt.single_column_proof.claimed_dot_mod_q5, y5_mod_q5);

        TestSession {
            receipt,
            model_root: ptree.record.root,
            settled_digest: settled_statement_digest(&settled_statement),
            custodians,
            prev_commits,
            bc_row,
        }
    }

    #[test]
    fn bonsai_k5120_end_to_end_audit_receipt_under_64kib() {
        let s = build_real_k5120_session();
        assert_eq!(s.receipt.single_column_proof.column_data_bytes().len(), BONSAI_K5120_COL_BYTES);
        assert_eq!(s.receipt.single_column_proof.column_data_bytes().len(), 1_160);
        assert_eq!(s.receipt.single_column_proof.to_col_dispute_cache_bytes().len(), 1_205);
        assert_eq!(s.receipt.erasure_core_bytes.len(), ERASURE_RECEIPT_CORE_BYTES);
        assert_eq!(s.receipt.erasure_attested_bytes.len(), ERASURE_RECEIPT_BYTES);
        #[cfg(feature = "outer_lab_receipt")]
        {
            assert!(
                s.receipt.outer_lab_proof_buffer.len() < MAX_OUTER_LAB_RECEIPT_BYTES,
                "OuterLab proof buffer {} bytes >= 64 KiB",
                s.receipt.outer_lab_proof_buffer.len()
            );
            assert_eq!(&s.receipt.outer_lab_proof_buffer[..4], &OLAB_STMT_MAGIC);
        }
        assert_eq!(
            s.receipt.verify(&s.model_root, &s.settled_digest, &s.custodians, &s.prev_commits, &s.bc_row),
            Ok(())
        );
    }

    #[test]
    fn rejects_corrupted_settled_digest() {
        let s = build_real_k5120_session();
        // Case A: corrupted expected settled_digest fails statement check.
        let mut wrong_expected = s.settled_digest;
        wrong_expected[0] ^= 1;
        assert_eq!(
            s.receipt.verify(&s.model_root, &wrong_expected, &s.custodians, &s.prev_commits, &s.bc_row),
            Err(AuditReceiptError::SettledDigestMismatch)
        );
        // Case B: attacker mutates statement.settled_digest to match a different settlement without re-proving OuterLab.
        #[cfg(feature = "outer_lab_receipt")]
        {
            let mut mutated = s.receipt.clone();
            mutated.statement.settled_digest = wrong_expected;
            assert_eq!(
                mutated.verify(&s.model_root, &wrong_expected, &s.custodians, &s.prev_commits, &s.bc_row),
                Err(AuditReceiptError::OuterLabStatementMismatch)
            );
        }
    }

    #[test]
    fn rejects_forged_column_dot() {
        let s = build_real_k5120_session();
        let mut forged = s.receipt.clone();
        forged.single_column_proof.claimed_dot_mod_q5 =
            (forged.single_column_proof.claimed_dot_mod_q5 + 1) % Q5;
        assert!(matches!(
            forged.verify(&s.model_root, &s.settled_digest, &s.custodians, &s.prev_commits, &s.bc_row),
            Err(AuditReceiptError::ForgedColumnDot { .. })
        ));
    }

    #[test]
    fn rejects_mismatched_model_root() {
        let s = build_real_k5120_session();
        let mut wrong_root = s.model_root;
        wrong_root[31] ^= 0x80;
        assert_eq!(
            s.receipt.verify(&wrong_root, &s.settled_digest, &s.custodians, &s.prev_commits, &s.bc_row),
            Err(AuditReceiptError::ModelRootMismatch)
        );
        // Even if attacker overwrites statement.model_ptq1_root, DPWT PTQ1_0 Merkle opening rejects!
        let mut spoofed = s.receipt.clone();
        spoofed.statement.model_ptq1_root = wrong_root;
        assert_eq!(
            spoofed.verify(&wrong_root, &s.settled_digest, &s.custodians, &s.prev_commits, &s.bc_row),
            Err(AuditReceiptError::WinningTileRejected)
        );
    }

    #[cfg(feature = "outer_lab_receipt")]
    #[test]
    fn rejects_corrupted_outer_lab_proof_byte() {
        let s = build_real_k5120_session();
        let mut bad = s.receipt.clone();
        let last = bad.outer_lab_proof_buffer.len() - 1;
        bad.outer_lab_proof_buffer[last] ^= 1;
        assert!(bad
            .verify(&s.model_root, &s.settled_digest, &s.custodians, &s.prev_commits, &s.bc_row)
            .is_err());
    }
}

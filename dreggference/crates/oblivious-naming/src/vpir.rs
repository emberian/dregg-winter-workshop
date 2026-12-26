// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pillar III — Actively Secure 2-Phase Cyclotomic `vPIR` (`ePrint 2026/2804` × `BsgsSubringEngine`)
//! & `6×+` Compact Decoupled Row Format.
//!
//! 1. **Compact Decoupled Row Format (`6×`–`15×` PIR matrix diet)**:
//!    - [`CompactGapItem`] (`108 B`: `slot_idx: u64` + `lo: Digest50` + `hi: Digest50`, dropping
//!      redundant per-item `1,600 B` 32-level Merkle sibling paths because the matrix itself is
//!      bound to `dir_state_commit` via [`VpirEpochSketch`]).
//!    - [`CompactRecordHeaderRow`] (`340 B` fixed width), decoupling large capability payloads
//!      and optional `1,568 B` `ScopedPublic` `ML-KEM-1024` ciphertexts into content-addressed
//!      [`CapabilityBlobStore`] chunks keyed by `blob_digest: [u8; 32]` so one large record never
//!      pads all `N` rows of the PIR matrix.
//!
//! 2. **Pre-Decrypt Active Integrity Verification ([`verify_vpir_active_response`])**:
//!    - Verifies `tau >= 3` (`3 * 58 = 174 >= 128`-bit soundness over `Q_STREAM`) shift-equivariant
//!      ring-linear projections `<rho_l, b*_t> == <W rho_l, B_t> + <c_{0,l}, U^{-t} ksk> mod Q_STREAM`
//!      using **only public ciphertext inputs** `(sketch, client_ksk, query_ct, resp)` — never
//!      `client_sk` and never `target_idx` — **strictly before** `BsgsSubringSession::decrypt_unchecked_slice`!
//!    - An active mirror corrupting a single targeted row `j*` of its matrix is caught *before*
//!      decryption (`sk_reads == 0`) regardless of whether the client queried `j*` or `k != j*`.

use core::cmp::Ordering;
use std::collections::BTreeMap;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    BsgsPrestagedMasks, BsgsPublicMask, BsgsSubringBatchQuery, BsgsSubringConfig,
    BsgsSubringKskUpload, BsgsSubringLayerParams, BsgsSubringResponse, BsgsSubringServerLayer,
    BsgsSubringSession, StreamReject, Q_STREAM,
};
use dark_pouw::xof::{Digest as PouwDigest, SeedSource};
use dsig_field::keccak::{cmp_digest50, DIGEST_BYTES};
use dsig_realcrypto::mlkem1024::{CT_BYTES as MLKEM1024_CT_BYTES, DK_BYTES as MLKEM1024_DK_BYTES};
use dsig_sheetpan::sorted_gap_nft::{Digest50, GapLeaf, SortedGapTree};

use crate::living::{LivingPrincipalRecord, NameLocator, SealedLivingRecord};
use crate::{
    bucket_of_name_key, ct_eq_32, decode_pir_row_bytes, encode_rows_to_int_weight,
    name_controller, overlapping_buckets, tshake32, tshake_into, EpochPirMirror, NamingError,
    NamingRecord, NamingScopeMode, ObliviousDirectory, SealedNamingRecord,
    NAMING_AEAD_NONCE_BYTES, NAMING_AEAD_TAG_BYTES, SEALED_RECORD_WIRE_BYTES,
};

/// Exact wire size of [`CompactGapItem`] (`8 + 50 + 50 = 108 B`, `0` per-item Merkle path bloat).
pub const COMPACT_GAP_ITEM_BYTES: usize = 8 + 2 * DIGEST_BYTES;
const _: () = assert!(COMPACT_GAP_ITEM_BYTES == 108);

/// Inline encrypted payload capacity inside [`CompactRecordHeaderRow`] (`142 B`).
pub const COMPACT_INLINE_CT_BYTES: usize = 142;

/// Exact fixed width of [`CompactRecordHeaderRow`] (`340 B`):
/// `1 (present) + 1 (mode_tag) + 2 (flags) + 8 (slot_idx) + 50 (name_key) + 8 (record_seq)
///  + 8 (lease_expiry) + 32 (owner_principal_commit) + 32 (blob_digest) + 24 (aead_nonce)
///  + 32 (aead_tag) + 142 (inline_aead_ct) = 340 B`.
pub const COMPACT_RECORD_ROW_BYTES: usize = 1
    + 1
    + 2
    + 8
    + DIGEST_BYTES
    + 8
    + 8
    + 32
    + 32
    + NAMING_AEAD_NONCE_BYTES
    + NAMING_AEAD_TAG_BYTES
    + COMPACT_INLINE_CT_BYTES;
const _: () = assert!(COMPACT_RECORD_ROW_BYTES == 340);

/// Number of independent Fiat–Shamir `F_{Q_STREAM}` linear probes (`3 * 58 = 174 >= 128` bits).
pub const VPIR_ACTIVE_PROBES: usize = 3;

/// `flags` bit 0: external encrypted blob stored in [`CapabilityBlobStore`] under `blob_digest`.
pub const ROW_FLAG_HAS_BLOB: u16 = 1 << 0;
/// `flags` bit 1: external blob also carries a `1,568 B` `ScopedPublic` `ML-KEM-1024` encapsulation.
pub const ROW_FLAG_HAS_READER_KEM: u16 = 1 << 1;
/// `flags` bit 2: payload is a v2 [`LivingPrincipalRecord`] (`SealedLivingRecord`), else v1 `SealedNamingRecord`.
pub const ROW_FLAG_LIVING_RECORD: u16 = 1 << 2;

const BLOB_DIGEST_TAG: &[u8] = b"DRGVPIR/BLOB/v2";
const SKETCH_PROBE_TAG: &[u8] = b"DRGVPIR/SKETCH/v2";
const EPOCH_COMMIT_TAG: &[u8] = b"DRGVPIR/EPOCH-COMMIT/v2";

// ------------------------------------------------------------------------------------------------
// 1. Compact Decoupled Row Types & Content-Addressed `CapabilityBlobStore`
// ------------------------------------------------------------------------------------------------

/// Compact `108 B` Phase-1 gap-bucket item (zero redundant 32-level `1,600 B` Merkle paths).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactGapItem {
    pub slot_idx: u64,
    pub leaf: GapLeaf,
}

impl CompactGapItem {
    pub fn encode_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.slot_idx.to_le_bytes());
        out.extend_from_slice(&self.leaf.lo);
        out.extend_from_slice(&self.leaf.hi);
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, NamingError> {
        if bytes.len() != COMPACT_GAP_ITEM_BYTES {
            return Err(NamingError::PirDecodeFailed("bad CompactGapItem length"));
        }
        let slot_idx = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
        let mut lo = [0u8; DIGEST_BYTES];
        lo.copy_from_slice(&bytes[8..8 + DIGEST_BYTES]);
        let mut hi = [0u8; DIGEST_BYTES];
        hi.copy_from_slice(&bytes[8 + DIGEST_BYTES..COMPACT_GAP_ITEM_BYTES]);
        Ok(Self {
            slot_idx,
            leaf: GapLeaf { lo, hi },
        })
    }
}

/// Fixed-width `340 B` Phase-2 record header row decoupling large capability & `ML-KEM-1024` blobs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactRecordHeaderRow {
    pub present: u8,
    pub mode_tag: u8,
    pub flags: u16,
    pub slot_idx: u64,
    pub name_key: Digest50,
    pub record_seq: u64,
    pub lease_expiry: u64,
    pub owner_principal_commit: [u8; 32],
    pub blob_digest: [u8; 32],
    pub aead_nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    pub aead_tag: [u8; NAMING_AEAD_TAG_BYTES],
    pub inline_aead_ct: [u8; COMPACT_INLINE_CT_BYTES],
}

impl CompactRecordHeaderRow {
    pub const fn empty() -> Self {
        Self {
            present: 0,
            mode_tag: 0,
            flags: 0,
            slot_idx: 0,
            name_key: [0u8; DIGEST_BYTES],
            record_seq: 0,
            lease_expiry: 0,
            owner_principal_commit: [0u8; 32],
            blob_digest: [0u8; 32],
            aead_nonce: [0u8; NAMING_AEAD_NONCE_BYTES],
            aead_tag: [0u8; NAMING_AEAD_TAG_BYTES],
            inline_aead_ct: [0u8; COMPACT_INLINE_CT_BYTES],
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(COMPACT_RECORD_ROW_BYTES);
        out.push(self.present);
        out.push(self.mode_tag);
        out.extend_from_slice(&self.flags.to_le_bytes());
        out.extend_from_slice(&self.slot_idx.to_le_bytes());
        out.extend_from_slice(&self.name_key);
        out.extend_from_slice(&self.record_seq.to_le_bytes());
        out.extend_from_slice(&self.lease_expiry.to_le_bytes());
        out.extend_from_slice(&self.owner_principal_commit);
        out.extend_from_slice(&self.blob_digest);
        out.extend_from_slice(&self.aead_nonce);
        out.extend_from_slice(&self.aead_tag);
        out.extend_from_slice(&self.inline_aead_ct);
        debug_assert_eq!(out.len(), COMPACT_RECORD_ROW_BYTES);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, NamingError> {
        if bytes.len() != COMPACT_RECORD_ROW_BYTES {
            return Err(NamingError::PirDecodeFailed(
                "bad CompactRecordHeaderRow length",
            ));
        }
        let mut p = 0usize;
        let present = bytes[p];
        p += 1;
        let mode_tag = bytes[p];
        p += 1;
        let flags = u16::from_le_bytes(bytes[p..p + 2].try_into().unwrap());
        p += 2;
        let slot_idx = u64::from_le_bytes(bytes[p..p + 8].try_into().unwrap());
        p += 8;
        let mut name_key = [0u8; DIGEST_BYTES];
        name_key.copy_from_slice(&bytes[p..p + DIGEST_BYTES]);
        p += DIGEST_BYTES;
        let record_seq = u64::from_le_bytes(bytes[p..p + 8].try_into().unwrap());
        p += 8;
        let lease_expiry = u64::from_le_bytes(bytes[p..p + 8].try_into().unwrap());
        p += 8;
        let mut owner_principal_commit = [0u8; 32];
        owner_principal_commit.copy_from_slice(&bytes[p..p + 32]);
        p += 32;
        let mut blob_digest = [0u8; 32];
        blob_digest.copy_from_slice(&bytes[p..p + 32]);
        p += 32;
        let mut aead_nonce = [0u8; NAMING_AEAD_NONCE_BYTES];
        aead_nonce.copy_from_slice(&bytes[p..p + NAMING_AEAD_NONCE_BYTES]);
        p += NAMING_AEAD_NONCE_BYTES;
        let mut aead_tag = [0u8; NAMING_AEAD_TAG_BYTES];
        aead_tag.copy_from_slice(&bytes[p..p + NAMING_AEAD_TAG_BYTES]);
        p += NAMING_AEAD_TAG_BYTES;
        let mut inline_aead_ct = [0u8; COMPACT_INLINE_CT_BYTES];
        inline_aead_ct.copy_from_slice(&bytes[p..p + COMPACT_INLINE_CT_BYTES]);
        Ok(Self {
            present,
            mode_tag,
            flags,
            slot_idx,
            name_key,
            record_seq,
            lease_expiry,
            owner_principal_commit,
            blob_digest,
            aead_nonce,
            aead_tag,
            inline_aead_ct,
        })
    }
}

/// Content-addressed DA capability blob store decoupling optional `ML-KEM-1024` reader
/// encapsulations and large capability descriptors from the `340 B` fixed-width PIR matrix.
#[derive(Clone, Debug, Default)]
pub struct CapabilityBlobStore {
    blobs: BTreeMap<[u8; 32], Vec<u8>>,
}

impl CapabilityBlobStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.blobs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.blobs.is_empty()
    }

    pub fn compute_digest(payload: &[u8]) -> [u8; 32] {
        tshake32(&[
            BLOB_DIGEST_TAG,
            &(payload.len() as u64).to_le_bytes(),
            payload,
        ])
    }

    /// Insert `payload` and return its content-addressed `32 B` `blob_digest`.
    pub fn put(&mut self, payload: Vec<u8>) -> [u8; 32] {
        let digest = Self::compute_digest(&payload);
        self.blobs.insert(digest, payload);
        digest
    }

    /// Fetch `blob_digest` and re-verify its cryptographic content hash (defeating lying DA mirrors).
    pub fn get_verified(&self, expected_digest: &[u8; 32]) -> Result<&[u8], NamingError> {
        let bytes = self
            .blobs
            .get(expected_digest)
            .ok_or_else(|| NamingError::LyingMirror("missing capability blob in DA store".into()))?;
        let actual = Self::compute_digest(bytes);
        if !ct_eq_32(&actual, expected_digest) {
            return Err(NamingError::LyingMirror(
                "capability blob content digest mismatch".into(),
            ));
        }
        Ok(bytes.as_slice())
    }
}

/// Build compact `108 B`-item Phase-1 gap-bucket rows (`0` Merkle sibling paths).
pub fn compact_gap_bucket_rows(tree: &SortedGapTree, bits: u8) -> Result<Vec<Vec<u8>>, NamingError> {
    if bits == 0 || bits > 16 {
        return Err(NamingError::PirConfig("bucket_bits must be in 1..=16"));
    }
    let mut rows = vec![vec![0u8; 4]; 1usize << bits];
    for (index, &leaf) in tree.live_leaves().iter().enumerate() {
        let item = CompactGapItem {
            slot_idx: index as u64,
            leaf,
        };
        for bucket in overlapping_buckets(&leaf, bits)? {
            item.encode_into(&mut rows[bucket]);
        }
    }
    let padded = rows
        .iter()
        .map(Vec::len)
        .max()
        .unwrap_or(4)
        .max(4 + COMPACT_GAP_ITEM_BYTES);
    for row in &mut rows {
        let count = u32::try_from((row.len() - 4) / COMPACT_GAP_ITEM_BYTES)
            .map_err(|_| NamingError::PirConfig("too many entries in compact gap bucket"))?;
        row[..4].copy_from_slice(&count.to_le_bytes());
        row.resize(padded, 0);
    }
    Ok(rows)
}

/// Build compact fixed-width `340 B` Phase-2 record rows from an [`ObliviousDirectory`], storing
/// ciphertexts and any `1,568 B` `ScopedPublic` `ML-KEM-1024` encapsulation in [`CapabilityBlobStore`].
pub fn compact_record_rows_from_directory(
    dir: &ObliviousDirectory,
    blob_store: &mut CapabilityBlobStore,
) -> Vec<Vec<u8>> {
    let total_slots = dir.gap_tree().next_free_idx().max(2);
    let mut rows = Vec::with_capacity(total_slots as usize);
    for slot in 0..total_slots {
        let Some(entry) = dir.entry_at_slot(slot) else {
            rows.push(CompactRecordHeaderRow::empty().to_bytes());
            continue;
        };
        let mut flags = ROW_FLAG_HAS_BLOB;
        let mut blob_bytes = entry.sealed_record.to_bytes();
        if let Some(kem_ct) = dir.scoped_public_kem_ct(slot) {
            flags |= ROW_FLAG_HAS_READER_KEM;
            blob_bytes.extend_from_slice(kem_ct);
        }
        let blob_digest = blob_store.put(blob_bytes);
        let mut inline_aead_ct = [0u8; COMPACT_INLINE_CT_BYTES];
        // Store controller commitment in `[0..32]` so scoped principal checks remain intact!
        inline_aead_ct[0..32].copy_from_slice(&entry.controller);
        inline_aead_ct[32..64].copy_from_slice(&entry.sealed_record.ct_digest());

        let hdr = CompactRecordHeaderRow {
            present: 1,
            mode_tag: if entry.controller != [0u8; 32] { 0 } else { 2 },
            flags,
            slot_idx: entry.slot_idx,
            name_key: entry.name_key,
            record_seq: entry.record_seq,
            lease_expiry: entry.lease_era,
            owner_principal_commit: entry.owner_auth_root,
            blob_digest,
            aead_nonce: entry.sealed_record.nonce,
            aead_tag: entry.sealed_record.tag,
            inline_aead_ct,
        };
        rows.push(hdr.to_bytes());
    }
    rows
}

/// Pack a [`SealedLivingRecord`] into a `340 B` [`CompactRecordHeaderRow`]: inline if its
/// padded ciphertext is `<= 128 B`, or spilling into [`CapabilityBlobStore`] otherwise so
/// PIR rows never exceed `340 B`!
#[allow(clippy::too_many_arguments)]
pub fn pack_living_record_header_row(
    slot_idx: u64,
    mode_tag: u8,
    name_key: Digest50,
    record_seq: u64,
    lease_expiry: u64,
    owner_principal_commit: [u8; 32],
    sealed: &SealedLivingRecord,
    blob_store: &mut CapabilityBlobStore,
) -> CompactRecordHeaderRow {
    let mut flags = ROW_FLAG_LIVING_RECORD;
    let mut inline_aead_ct = [0u8; COMPACT_INLINE_CT_BYTES];
    let blob_digest = if 4 + sealed.ciphertext.len() <= COMPACT_INLINE_CT_BYTES {
        inline_aead_ct[0..4].copy_from_slice(&(sealed.ciphertext.len() as u32).to_le_bytes());
        inline_aead_ct[4..4 + sealed.ciphertext.len()].copy_from_slice(&sealed.ciphertext);
        [0u8; 32]
    } else {
        flags |= ROW_FLAG_HAS_BLOB;
        blob_store.put(sealed.ciphertext.clone())
    };
    CompactRecordHeaderRow {
        present: 1,
        mode_tag,
        flags,
        slot_idx,
        name_key,
        record_seq,
        lease_expiry,
        owner_principal_commit,
        blob_digest,
        aead_nonce: sealed.nonce,
        aead_tag: sealed.tag,
        inline_aead_ct,
    }
}

/// Reconstruct and open a [`LivingPrincipalRecord`] from a verified [`CompactRecordHeaderRow`]
/// and [`CapabilityBlobStore`].
pub fn open_living_record_from_header_row(
    hdr: &CompactRecordHeaderRow,
    blob_store: &CapabilityBlobStore,
    k_enc: &[u8; 32],
    directory_scope: &[u8; 32],
) -> Result<LivingPrincipalRecord, NamingError> {
    if hdr.present != 1 || (hdr.flags & ROW_FLAG_LIVING_RECORD) == 0 {
        return Err(NamingError::MalformedRecord(
            "header row is not an active LivingPrincipalRecord",
        ));
    }
    let ciphertext = if (hdr.flags & ROW_FLAG_HAS_BLOB) != 0 {
        blob_store.get_verified(&hdr.blob_digest)?.to_vec()
    } else {
        let len = u32::from_le_bytes(hdr.inline_aead_ct[0..4].try_into().unwrap()) as usize;
        if 4 + len > COMPACT_INLINE_CT_BYTES {
            return Err(NamingError::MalformedRecord("inline LivingPrincipalRecord length overflow"));
        }
        hdr.inline_aead_ct[4..4 + len].to_vec()
    };
    let sealed = SealedLivingRecord {
        nonce: hdr.aead_nonce,
        tag: hdr.aead_tag,
        ciphertext,
    };
    sealed.open(
        k_enc,
        directory_scope,
        &hdr.name_key,
        &hdr.owner_principal_commit,
        hdr.record_seq,
        hdr.lease_expiry,
    )
}

// ------------------------------------------------------------------------------------------------
// 2. Active Pre-Decrypt Ring-Linear Sketch (`VpirEpochSketch` & `verify_vpir_active_response`)
// ------------------------------------------------------------------------------------------------

#[inline]
fn add_q(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q_STREAM { s - Q_STREAM } else { s }
}

#[inline]
fn sub_q(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { Q_STREAM - (b - a) }
}

#[inline]
fn dot_q_u64(a: &[u64], b: &[u64]) -> u64 {
    debug_assert_eq!(a.len(), b.len());
    let q = Q_STREAM as u128;
    let mut acc = 0u128;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc = (acc + (x as u128) * (y as u128)) % q;
    }
    acc as u64
}

#[inline]
fn dot_q_signed_i64(u: &[u64], b_in: &[i64]) -> u64 {
    debug_assert_eq!(u.len(), b_in.len());
    let q = Q_STREAM as i128;
    let mut acc = 0i128;
    for (&uv, &bv) in u.iter().zip(b_in.iter()) {
        let b_mod = (bv as i128).rem_euclid(q);
        acc = (acc + (uv as i128) * b_mod) % q;
    }
    acc as u64
}

/// Exact subring shift-adjoint inner product `<c0, U^{-t} ksk> mod Q_STREAM` (`U = X^{d_feat}` in `Z_q[X]/(X^n + 1)`).
#[inline]
fn dot_q_subring_shift_inv(c0: &[u64], ksk: &[u64], d_feat: usize, t: usize) -> u64 {
    let n = c0.len();
    let shift = t * d_feat;
    let split = n - shift;
    let pos = dot_q_u64(&c0[..split], &ksk[shift..]);
    let neg = dot_q_u64(&c0[split..], &ksk[..shift]);
    sub_q(pos, neg)
}

/// Deterministically expand `tau` independent non-zero Fiat–Shamir projection vectors
/// `rho_l in (F_{Q_STREAM})^{n_cols}` from `(dir_state_commit, crs, layer_digest)`.
pub fn derive_vpir_fiat_shamir_probes(
    dir_state_commit: &Digest50,
    crs: &PouwDigest,
    layer_digest: &PouwDigest,
    n_cols: usize,
    tau: usize,
) -> Vec<Vec<u64>> {
    let mut probes = Vec::with_capacity(tau);
    for pt in 0..tau {
        let mut raw = vec![0u8; n_cols * 16];
        tshake_into(
            &[
                SKETCH_PROBE_TAG,
                dir_state_commit,
                crs,
                layer_digest,
                &(pt as u64).to_le_bytes(),
            ],
            &mut raw,
        );
        let mut rho = Vec::with_capacity(n_cols);
        for j in 0..n_cols {
            let lo = u64::from_le_bytes(raw[16 * j..16 * j + 8].try_into().unwrap()) as u128;
            let hi = u64::from_le_bytes(raw[16 * j + 8..16 * j + 16].try_into().unwrap()) as u128;
            let mut v = ((lo | (hi << 64)) % (Q_STREAM as u128)) as u64;
            if v == 0 {
                v = 1;
            }
            rho.push(v);
        }
        probes.push(rho);
    }
    probes
}

fn compute_scan_image_mod_q(w: &IntWeight, rho: &[u64]) -> Vec<u64> {
    let q = Q_STREAM as i128;
    let mut u = vec![0u64; w.k];
    for i in 0..w.k {
        let row = &w.w[i * w.n..(i + 1) * w.n];
        let mut sum = 0i128;
        for j in 0..w.n {
            let wv = (row[j] as i128).rem_euclid(q);
            sum = (sum + wv * (rho[j] as i128)) % q;
        }
        u[i] = sum as u64;
    }
    u
}

/// Public epoch-authenticated active `vPIR` sketch binding a `BsgsSubringServerLayer` matrix `W`
/// and public mask `A_pub` to `dir_state_commit` with `tau >= 3` (`>= 174`-bit) projections.
#[derive(Clone, Debug)]
pub struct VpirEpochSketch {
    pub dir_state_commit: Digest50,
    pub layer_params: BsgsSubringLayerParams,
    pub public_mask: BsgsPublicMask,
    pub row_bytes: usize,
    /// `tau` Fiat–Shamir column projections `rho[pt][j]` (`n_cols` residues each).
    pub rho: Vec<Vec<u64>>,
    /// Authenticated matrix-projection products `u[pt][i] = (W * rho[pt])[i] mod Q_STREAM`.
    pub u_scan: Vec<Vec<u64>>,
    /// Shift-equivariant row-0 BSGS packing adjoint `c0[pt][poly_idx][c] = ((H'_0)^T rho[pt])`.
    pub c0_adjoint: Vec<Vec<Vec<u64>>>,
}

impl VpirEpochSketch {
    /// Build a deterministic `>= 128`-bit (`174`-bit at `tau = 3`) active `vPIR` epoch sketch.
    pub fn build(
        dir_state_commit: Digest50,
        layer: &BsgsSubringServerLayer,
        public_mask: BsgsPublicMask,
        weight: &IntWeight,
        row_bytes: usize,
        tau: usize,
    ) -> Result<Self, NamingError> {
        if tau < VPIR_ACTIVE_PROBES {
            return Err(NamingError::PirConfig(
                "VpirEpochSketch requires tau >= 3 probes (>= 128-bit soundness)",
            ));
        }
        let lp = layer.public;
        let rho = derive_vpir_fiat_shamir_probes(
            &dir_state_commit,
            &lp.seed,
            &lp.digest(),
            lp.n_cols,
            tau,
        );
        let built = layer.build_sketch_with_probes(weight, rho.clone())?;
        let c0_adjoint = built.row0_adjoint();
        let u_scan: Vec<Vec<u64>> = rho
            .iter()
            .map(|r| compute_scan_image_mod_q(weight, r))
            .collect();

        Ok(Self {
            dir_state_commit,
            layer_params: lp,
            public_mask,
            row_bytes,
            rho,
            u_scan,
            c0_adjoint,
        })
    }

    pub fn soundness_bits(&self) -> u32 {
        // Each independent F_{Q_STREAM} probe has error <= 1 / Q_STREAM < 2^-57.
        (self.rho.len() as u32) * 57
    }
}

/// **Pillar III Pre-Decrypt Active Integrity Verifier (`verify_vpir_active_response`):**
///
/// Verifies `resp` against `sketch` using **ONLY public ciphertext inputs**
/// `(sketch, client_ksk, query_ct, resp)` — **ZERO** access to `client_sk` or `target_idx`!
///
/// Must be called strictly before `BsgsSubringSession::decrypt_unchecked_slice`. Rejects any
/// deviation `b*_t != B_t * W + H'_0(U^{-t} ksk) mod Q_STREAM` with soundness `>= 1 - 2^-171`
/// in constant-time bitwise-OR accumulation without retiring the public epoch sketch.
pub fn verify_vpir_active_response(
    sketch: &VpirEpochSketch,
    client_ksk: &BsgsSubringKskUpload,
    query_ct: &BsgsSubringBatchQuery,
    resp: &BsgsSubringResponse,
) -> Result<(), NamingError> {
    let lp = &sketch.layer_params;
    let cfg = &lp.config;
    let tau = sketch.rho.len();
    let t_slots = cfg.t_slots();

    if tau < VPIR_ACTIVE_PROBES
        || lp.check_ranges().is_err()
        || !client_ksk.is_canonical(cfg)
        || query_ct.layer != lp.layer
        || query_ct.k != lp.k
        || query_ct.active_rows == 0
        || query_ct.row_offset >= t_slots
        || query_ct.active_rows > t_slots - query_ct.row_offset
        || query_ct.b_packed.len() != query_ct.active_rows * lp.k
        || query_ct.b_packed.iter().any(|&v| v.unsigned_abs() > Q_STREAM / 2)
        || resp.row_offset != query_ct.row_offset
        || resp.active_rows != query_ct.active_rows
        || resp.n_cols != lp.n_cols
        || resp.b_star.len() != query_ct.active_rows * lp.n_cols
        || resp.b_star.iter().any(|&v| v >= Q_STREAM)
    {
        return Err(NamingError::PirSketchRejected(StreamReject::Shape));
    }

    let mask_dig = sketch
        .public_mask
        .digest(cfg, &lp.seed, lp.layer, &lp.w_digest);
    if mask_dig != lp.mask_digest || !sketch.public_mask.is_canonical(cfg.n, lp.out_blocks) {
        return Err(NamingError::PirSketchRejected(StreamReject::MaskPublic));
    }

    let mut diff = 0u64;
    for dr in 0..query_ct.active_rows {
        let t = query_ct.row_offset + dr;
        let b_star_row = &resp.b_star[dr * lp.n_cols..(dr + 1) * lp.n_cols];
        let b_in_row = &query_ct.b_packed[dr * lp.k..(dr + 1) * lp.k];

        for pt in 0..tau {
            let lhs = dot_q_u64(&sketch.rho[pt], b_star_row);
            let mut rhs = dot_q_signed_i64(&sketch.u_scan[pt], b_in_row);
            for (pidx, ksk_poly) in client_ksk.polys().enumerate() {
                let shift_dot =
                    dot_q_subring_shift_inv(&sketch.c0_adjoint[pt][pidx], ksk_poly, cfg.d_feat, t);
                rhs = add_q(rhs, shift_dot);
            }
            diff |= lhs ^ rhs;
        }
    }

    if std::hint::black_box(diff) != 0 {
        return Err(NamingError::PirSketchRejected(StreamReject::Direct));
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------------
// 3. `VpirCompactMirror` & `VpirActiveClient` (2-Phase Constant-Traffic Active `vPIR`)
// ------------------------------------------------------------------------------------------------

/// Compact 2-phase `vPIR` mirror serving `108 B` gap items and `340 B` fixed-width record headers.
pub struct VpirCompactMirror {
    pub config: BsgsSubringConfig,
    pub crs: PouwDigest,
    pub dir_state_commit: Digest50,
    pub directory_scope: [u8; 32],
    pub next_free_idx: u64,
    pub bucket_bits: u8,
    pub gap_weight: IntWeight,
    pub gap_layer: BsgsSubringServerLayer,
    pub gap_sketch: VpirEpochSketch,
    pub record_weight: IntWeight,
    pub record_layer: BsgsSubringServerLayer,
    pub record_sketch: VpirEpochSketch,
    pub blob_store: CapabilityBlobStore,
}

impl VpirCompactMirror {
    /// Compile an [`ObliviousDirectory`] into a compact decoupled 2-phase active `vPIR` mirror.
    pub fn compile_from_directory_for_testing(
        dir: &ObliviousDirectory,
        config: BsgsSubringConfig,
        bucket_bits: u8,
        crs: PouwDigest,
    ) -> Result<Self, NamingError> {
        let root = dir.directory_root();
        let dir_state_commit = crate::tshake50(&[
            EPOCH_COMMIT_TAG,
            &root.root_digest,
            &root.gap_root,
            &root.record_root,
        ]);
        let mut blob_store = CapabilityBlobStore::new();
        let gap_rows = compact_gap_bucket_rows(dir.gap_tree(), bucket_bits)?;
        let rec_rows = compact_record_rows_from_directory(dir, &mut blob_store);

        let (gap_weight, gap_row_bytes) =
            encode_rows_to_int_weight("vpir-compact-gap-buckets", &gap_rows)?;
        let (record_weight, rec_row_bytes) =
            encode_rows_to_int_weight("vpir-compact-record-headers", &rec_rows)?;
        debug_assert_eq!(rec_row_bytes, COMPACT_RECORD_ROW_BYTES);

        let (gap_layer, gap_mask) = BsgsSubringServerLayer::setup(
            &config,
            &crs,
            EpochPirMirror::LAYER_GAP_BUCKETS,
            &gap_weight,
        )?;
        let (record_layer, rec_mask) = BsgsSubringServerLayer::setup(
            &config,
            &crs,
            EpochPirMirror::LAYER_SLOT_RECORDS,
            &record_weight,
        )?;

        let gap_sketch = VpirEpochSketch::build(
            dir_state_commit,
            &gap_layer,
            gap_mask,
            &gap_weight,
            gap_row_bytes,
            VPIR_ACTIVE_PROBES,
        )?;
        let record_sketch = VpirEpochSketch::build(
            dir_state_commit,
            &record_layer,
            rec_mask,
            &record_weight,
            rec_row_bytes,
            VPIR_ACTIVE_PROBES,
        )?;

        Ok(Self {
            config,
            crs,
            dir_state_commit,
            directory_scope: dir.directory_scope(),
            next_free_idx: root.next_free_idx,
            bucket_bits,
            gap_weight,
            gap_layer,
            gap_sketch,
            record_weight,
            record_layer,
            record_sketch,
            blob_store,
        })
    }

    pub fn prestage_client(
        &self,
        client: &VpirActiveClient,
    ) -> Result<(BsgsPrestagedMasks, BsgsPrestagedMasks), NamingError> {
        let g = self.gap_layer.prestage_ksk(client.session.ksk())?;
        let r = self.record_layer.prestage_ksk(client.session.ksk())?;
        Ok((g, r))
    }

    /// Total `IntWeight` matrix symbol bytes (`k * n`) for Phase-2 compact record headers.
    pub fn record_matrix_bytes(&self) -> usize {
        self.record_weight.w.len()
    }

    /// Total `IntWeight` matrix symbol bytes (`k * n`) for Phase-1 compact gap buckets.
    pub fn gap_matrix_bytes(&self) -> usize {
        self.gap_weight.w.len()
    }
}

/// Verified outcome of a 2-phase active `vPIR` lookup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VpirLookupOutcome {
    Found {
        slot_idx: u64,
        name_key: Digest50,
        owner_auth_root: [u8; 32],
        record: NamingRecord,
    },
    NotFound {
        slot_idx: u64,
        enclosing_gap: GapLeaf,
    },
}

/// Client session running [`verify_vpir_active_response`] strictly BEFORE decryption on every phase.
pub struct VpirActiveClient {
    pub session: BsgsSubringSession,
    next_gap_slot: usize,
    next_record_slot: usize,
}

impl VpirActiveClient {
    pub fn new_for_testing(
        config: BsgsSubringConfig,
        crs: PouwDigest,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        let session = BsgsSubringSession::new(&config, &crs, entropy)?;
        Ok(Self {
            session,
            next_gap_slot: 0,
            next_record_slot: 0,
        })
    }

    /// Number of destination-secret (`v`) reads executed so far (`0` whenever pre-decrypt check rejects!).
    pub fn sk_reads(&self) -> u64 {
        self.session.sk_reads()
    }

    /// Execute a single Phase-2 slot query against `(record_sketch, responder)` with strict
    /// pre-decrypt verification BEFORE `decrypt_unchecked_slice`.
    pub fn query_and_verify_record_header(
        &mut self,
        record_sketch: &VpirEpochSketch,
        target_slot: usize,
        respond_fn: impl FnOnce(&BsgsSubringBatchQuery) -> Result<BsgsSubringResponse, NamingError>,
    ) -> Result<CompactRecordHeaderRow, NamingError> {
        let lp = &record_sketch.layer_params;
        if target_slot >= lp.k {
            return Err(NamingError::LyingMirror(
                "target_slot exceeds record table height".into(),
            ));
        }
        let mut x = vec![0i8; lp.k];
        x[target_slot] = 1;
        let t_slot = self.next_record_slot;
        self.next_record_slot += 1;
        let (q_rec, pend_rec) = self.session.query_slice(lp, &x, t_slot, 1)?;
        let resp_rec = respond_fn(&q_rec)?;

        // STRICT PRE-DECRYPT CHECK: takes ONLY public `(record_sketch, ksk, q_rec, resp_rec)`!
        verify_vpir_active_response(record_sketch, self.session.ksk(), &q_rec, &resp_rec)?;

        // Reached ONLY if `resp_rec == M * q_rec` passed 174-bit verification!
        let clear = self
            .session
            .decrypt_unchecked_slice(pend_rec, lp, &resp_rec, &record_sketch.public_mask)
            .map_err(NamingError::PirSketchRejected)?;
        let bytes = decode_pir_row_bytes(&clear, record_sketch.row_bytes)?;
        CompactRecordHeaderRow::from_bytes(&bytes)
    }

    /// Full 2-phase constant-traffic active `vPIR` lookup across all 4 [`NamingScopeMode`]s.
    #[allow(clippy::too_many_arguments)]
    pub fn lookup_mode(
        &mut self,
        mirror: &VpirCompactMirror,
        prestaged_gap: &BsgsPrestagedMasks,
        prestaged_rec: &BsgsPrestagedMasks,
        mode: &NamingScopeMode,
        scoped_public_reader: Option<&[u8; MLKEM1024_DK_BYTES]>,
    ) -> Result<VpirLookupOutcome, NamingError> {
        let name_key = mode.derive_name_key()?;
        let bucket_idx = bucket_of_name_key(&name_key, mirror.bucket_bits)?;

        // Phase 1: Gap-bucket query + strict pre-decrypt verification.
        let lp_gap = &mirror.gap_sketch.layer_params;
        let mut x_gap = vec![0i8; lp_gap.k];
        x_gap[bucket_idx] = 1;
        let t_gap = self.next_gap_slot;
        self.next_gap_slot += 1;
        let (q_gap, pend_gap) = self.session.query_slice(lp_gap, &x_gap, t_gap, 1)?;
        let resp_gap = mirror
            .gap_layer
            .respond_slice(&mirror.gap_weight, &q_gap, prestaged_gap)?;

        verify_vpir_active_response(&mirror.gap_sketch, self.session.ksk(), &q_gap, &resp_gap)?;

        let clear_gap = self
            .session
            .decrypt_unchecked_slice(pend_gap, lp_gap, &resp_gap, &mirror.gap_sketch.public_mask)
            .map_err(NamingError::PirSketchRejected)?;
        let gap_bytes = decode_pir_row_bytes(&clear_gap, mirror.gap_sketch.row_bytes)?;
        let phase1 = parse_compact_gap_bucket(&gap_bytes, mirror.next_free_idx, &name_key)?;

        // Phase 2: ALWAYS query Phase-2 record header table (dummy slot 0 on miss).
        let target_slot = match &phase1 {
            CompactPhase1::Hit(item) => item.slot_idx as usize,
            CompactPhase1::Miss { .. } => 0usize,
        };
        let hdr = self.query_and_verify_record_header(&mirror.record_sketch, target_slot, |q| {
            mirror
                .record_layer
                .respond_slice(&mirror.record_weight, q, prestaged_rec)
                .map_err(NamingError::from)
        })?;

        match phase1 {
            CompactPhase1::Miss { slot_idx, gap } => Ok(VpirLookupOutcome::NotFound {
                slot_idx,
                enclosing_gap: gap,
            }),
            CompactPhase1::Hit(gap_item) => {
                if hdr.present != 1 || hdr.slot_idx != gap_item.slot_idx || hdr.name_key != name_key
                {
                    return Err(NamingError::LyingMirror(
                        "compact record header mismatch on hit slot".into(),
                    ));
                }
                let blob = mirror.blob_store.get_verified(&hdr.blob_digest)?;
                let has_kem = (hdr.flags & ROW_FLAG_HAS_READER_KEM) != 0;
                let expected_blob_len =
                    SEALED_RECORD_WIRE_BYTES + if has_kem { MLKEM1024_CT_BYTES } else { 0 };
                if blob.len() != expected_blob_len {
                    return Err(NamingError::LyingMirror("bad capability blob wire length".into()));
                }
                let sealed = SealedNamingRecord::from_bytes(&blob[..SEALED_RECORD_WIRE_BYTES])?;
                let mut expected_ct_dig = [0u8; 32];
                expected_ct_dig.copy_from_slice(&hdr.inline_aead_ct[32..64]);
                if !ct_eq_32(&sealed.ct_digest(), &expected_ct_dig)
                    || sealed.nonce != hdr.aead_nonce
                    || !ct_eq_32(&sealed.tag, &hdr.aead_tag)
                {
                    return Err(NamingError::CiphertextDigestMismatch);
                }
                let record = match mode {
                    NamingScopeMode::ScopedSecret { secret_salt, label } => sealed
                        .open_for_scoped_secret(
                            secret_salt,
                            label,
                            &mirror.directory_scope,
                            &hdr.owner_principal_commit,
                            hdr.lease_expiry,
                            hdr.record_seq,
                        )?,
                    NamingScopeMode::ScopedPublic { owner_root, label } => {
                        let dk = scoped_public_reader.ok_or(NamingError::AeadAuthFailed)?;
                        let kem_ct: &[u8; MLKEM1024_CT_BYTES] = blob[SEALED_RECORD_WIRE_BYTES..]
                            .try_into()
                            .map_err(|_| {
                                NamingError::LyingMirror("missing ScopedPublic KEM ct".into())
                            })?;
                        sealed.open_with_reader_dk(
                            owner_root,
                            label,
                            &mirror.directory_scope,
                            &hdr.owner_principal_commit,
                            hdr.lease_expiry,
                            hdr.record_seq,
                            dk,
                            kem_ct,
                        )?
                    }
                    NamingScopeMode::WebAttested { domain } => sealed.open_for_web_domain(
                        domain,
                        &mirror.directory_scope,
                        &hdr.owner_principal_commit,
                        hdr.lease_expiry,
                        hdr.record_seq,
                    )?,
                    NamingScopeMode::GlobalHandle { handle } => sealed.open(
                        handle,
                        &mirror.directory_scope,
                        &hdr.owner_principal_commit,
                        hdr.lease_expiry,
                        hdr.record_seq,
                    )?,
                };

                let mut controller = [0u8; 32];
                controller.copy_from_slice(&hdr.inline_aead_ct[0..32]);
                let want_ctrl = if mode.namespace().names_a_principal() {
                    name_controller(&mirror.directory_scope, &name_key, &record.owner_cap_commit)
                } else {
                    [0u8; 32]
                };
                if !ct_eq_32(&want_ctrl, &controller) {
                    return Err(NamingError::ControllerMismatch);
                }

                Ok(VpirLookupOutcome::Found {
                    slot_idx: hdr.slot_idx,
                    name_key,
                    owner_auth_root: hdr.owner_principal_commit,
                    record,
                })
            }
        }
    }
}

enum CompactPhase1 {
    Hit(CompactGapItem),
    Miss { slot_idx: u64, gap: GapLeaf },
}

fn parse_compact_gap_bucket(
    bucket_bytes: &[u8],
    next_free_idx: u64,
    name_key: &Digest50,
) -> Result<CompactPhase1, NamingError> {
    if bucket_bytes.len() < 4 {
        return Err(NamingError::LyingMirror("truncated compact gap bucket".into()));
    }
    let count = u32::from_le_bytes(bucket_bytes[0..4].try_into().unwrap()) as usize;
    if count == 0 || 4 + count * COMPACT_GAP_ITEM_BYTES > bucket_bytes.len() {
        return Err(NamingError::LyingMirror(
            "invalid compact gap bucket count".into(),
        ));
    }
    for i in 0..count {
        let start = 4 + i * COMPACT_GAP_ITEM_BYTES;
        let item = CompactGapItem::decode(&bucket_bytes[start..start + COMPACT_GAP_ITEM_BYTES])?;
        if !item.leaf.is_live() || item.slot_idx >= next_free_idx {
            continue;
        }
        if item.leaf.lo == *name_key {
            return Ok(CompactPhase1::Hit(item));
        }
        if cmp_digest50(&item.leaf.lo, name_key) == Ordering::Less
            && cmp_digest50(name_key, &item.leaf.hi) == Ordering::Less
        {
            return Ok(CompactPhase1::Miss {
                slot_idx: item.slot_idx,
                gap: item.leaf,
            });
        }
    }
    Err(NamingError::LyingMirror(
        "compact bucket contained neither key nor covering gap".into(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::living::{LivingPrincipalRecord, RoutedCapSlot};
    use crate::{derive_owner_auth_root, gap_bucket_rows, record_rows};
    use dregg_onion::hornet::AffineSurbMode;
    use panzk_passkey::prf_custody::FaceIdPrfCustody;
    use std::time::Instant;

    fn make_test_custody(tag: u8) -> (FaceIdPrfCustody, [u8; 32]) {
        let mut prf = [0u8; 32];
        prf[0] = tag;
        prf[31] = tag.wrapping_mul(13).wrapping_add(7);
        let c = FaceIdPrfCustody::from_prf_secret(prf).unwrap();
        let owner = derive_owner_auth_root(c.sk_spend(), &[tag; 32]);
        (c, owner)
    }

    fn make_test_naming_record(c: &FaceIdPrfCustody, tag: u8) -> NamingRecord {
        NamingRecord {
            ek_mlkem1024: *c.mlkem1024_encapsulation_key(),
            pk_prf: c.pk_prf(),
            onion_intro_surb: vec![],
            onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: [tag; 32],
            lease_era: 250,
            record_seq: 0,
            solana2: None,
        }
    }

    #[test]
    fn compact_vpir_honest_roundtrip_and_exceeds_6x_matrix_diet_over_legacy_rows() {
        let scope = tshake32(&[b"TEST/VPIR-COMPACT-DIET"]);
        // Depth-16 directory (realistic 65,536-slot tree; legacy rows carry 16 * 50 = 800 B Merkle paths
        // + 2,114 B entry + 1,568 B global KEM padding = 4,483 B vs 340 B = 13.18x diet!).
        let mut dir = ObliviousDirectory::new(scope, 16, 16).unwrap();

        let (c1, own1) = make_test_custody(1);
        let (c2, own2) = make_test_custody(2);
        let reader = dsig_realcrypto::mlkem1024::MlKem1024DecapsKey::keygen_from_seed(
            &[0x55; 32], &[0x56; 32],
        );
        let rec1 = make_test_naming_record(&c1, 0xA1);
        let rec2 = make_test_naming_record(&c2, 0xB2);

        let mode_secret = NamingScopeMode::ScopedSecret {
            secret_salt: [0x44; 32],
            label: "alice-drop".to_string(),
        };
        dir.register_scoped_secret(&[0x44; 32], "alice-drop", own1, &rec1, [0x01; 32])
            .unwrap();

        // One `ScopedPublic` entry triggers `+1,568 B` global row padding in legacy `record_rows`,
        // whereas `CompactRecordHeaderRow` isolates the `1,568 B` KEM ciphertext in `CapabilityBlobStore`!
        let mode_pub = NamingScopeMode::ScopedPublic {
            owner_root: [0x77; 32],
            label: "ops-vault".to_string(),
        };
        dir.register_scoped_public(
            &[0x77; 32],
            "ops-vault",
            own2,
            reader.encapsulation_key(),
            &rec2,
            [0x02; 32],
        )
        .unwrap();
        dir.finalize_epoch(10).unwrap();

        // Measure legacy vs compact row and IntWeight matrix bytes.
        let legacy_rec_rows = record_rows(&dir);
        let (legacy_rec_weight, legacy_rec_row_bytes) =
            encode_rows_to_int_weight("legacy-rec", &legacy_rec_rows).unwrap();
        let legacy_gap_rows = gap_bucket_rows(dir.gap_tree(), 3).unwrap();
        let (legacy_gap_weight, legacy_gap_row_bytes) =
            encode_rows_to_int_weight("legacy-gap", &legacy_gap_rows).unwrap();

        let cfg = BsgsSubringConfig::everyday80();
        let crs = tshake32(&[b"TEST/VPIR-CRS"]);
        let t0 = Instant::now();
        let mirror =
            VpirCompactMirror::compile_from_directory_for_testing(&dir, cfg, 3, crs).unwrap();
        let compile_ms = t0.elapsed().as_secs_f64() * 1_000.0;

        assert_eq!(mirror.record_sketch.row_bytes, COMPACT_RECORD_ROW_BYTES);
        assert!(mirror.record_sketch.soundness_bits() >= 128);
        assert!(
            mirror.record_matrix_bytes() * 6 <= legacy_rec_weight.w.len(),
            "expected >= 6x matrix byte reduction: compact={} B vs legacy={} B",
            mirror.record_matrix_bytes(),
            legacy_rec_weight.w.len()
        );
        assert!(
            mirror.gap_matrix_bytes() * 6 <= legacy_gap_weight.w.len(),
            "expected >= 6x gap matrix reduction: compact={} B vs legacy={} B",
            mirror.gap_matrix_bytes(),
            legacy_gap_weight.w.len()
        );

        let entropy = SeedSource::FixedForBenchmark(b"vpir-honest-client");
        let mut client = VpirActiveClient::new_for_testing(cfg, crs, &entropy).unwrap();
        let (pre_gap, pre_rec) = mirror.prestage_client(&client).unwrap();

        let q0 = Instant::now();
        // 1. Hit on `ScopedSecret`.
        let out_secret = client
            .lookup_mode(&mirror, &pre_gap, &pre_rec, &mode_secret, None)
            .unwrap();
        let lookup_ms = q0.elapsed().as_secs_f64() * 1_000.0;
        match out_secret {
            VpirLookupOutcome::Found { record, .. } => assert_eq!(record, rec1),
            VpirLookupOutcome::NotFound { .. } => panic!("expected hit on ScopedSecret"),
        }

        // 2. Hit on `ScopedPublic` (fetching decoupled `1,568 B` ML-KEM-1024 ct from `CapabilityBlobStore`).
        let reader_dk = reader.to_bytes();
        let out_pub = client
            .lookup_mode(&mirror, &pre_gap, &pre_rec, &mode_pub, Some(&reader_dk))
            .unwrap();
        match out_pub {
            VpirLookupOutcome::Found { record, .. } => assert_eq!(record, rec2),
            VpirLookupOutcome::NotFound { .. } => panic!("expected hit on ScopedPublic"),
        }

        // 3. Miss on unregistered handle (constant-traffic 2-phase lookup returning enclosing gap).
        let mode_miss = NamingScopeMode::GlobalHandle {
            handle: "unregistered-name".to_string(),
        };
        let miss_key = mode_miss.derive_name_key().unwrap();
        let out_miss = client
            .lookup_mode(&mirror, &pre_gap, &pre_rec, &mode_miss, None)
            .unwrap();
        match out_miss {
            VpirLookupOutcome::NotFound { enclosing_gap, .. } => {
                assert_eq!(cmp_digest50(&enclosing_gap.lo, &miss_key), Ordering::Less);
                assert_eq!(cmp_digest50(&miss_key, &enclosing_gap.hi), Ordering::Less);
            }
            VpirLookupOutcome::Found { .. } => panic!("expected GapNonExistence on miss"),
        }

        // Also verify inline vs spilled `LivingPrincipalRecord` packing into `340 B` `CompactRecordHeaderRow`.
        let mut store = CapabilityBlobStore::new();
        let loc = NameLocator::ScopedSecret {
            salt256: [0x31; 32],
            path: "cap/inline".to_string(),
        };
        let (nk, k_enc) = loc.derive_zero_committee_keys().unwrap();
        let small_lpr = LivingPrincipalRecord {
            record_seq: 1,
            principal_pin: [0x55; 32],
            edge_label: Some("Tiny".to_string()),
            slots: vec![],
        };
        let sealed_small = SealedLivingRecord::seal_with_nonce(
            &k_enc,
            &scope,
            &nk,
            &small_lpr.principal_pin,
            99,
            &small_lpr,
            [0x07; 24],
        )
        .unwrap();
        let hdr_inline = pack_living_record_header_row(
            1,
            0,
            nk,
            1,
            99,
            small_lpr.principal_pin,
            &sealed_small,
            &mut store,
        );
        assert_eq!(hdr_inline.flags & ROW_FLAG_HAS_BLOB, 0);
        assert_eq!(store.len(), 0);
        assert_eq!(
            open_living_record_from_header_row(&hdr_inline, &store, &k_enc, &scope).unwrap(),
            small_lpr
        );

        let rich_lpr = LivingPrincipalRecord {
            record_seq: 2,
            principal_pin: [0x55; 32],
            edge_label: Some("RichMultiSlot".to_string()),
            slots: vec![
                RoutedCapSlot::ShieldedPay {
                    mlkem1024_ek_digest: [1; 32],
                    fmd_detect_tag: [2; 32],
                    pool_home: [3; 32],
                },
                RoutedCapSlot::AnonymousGuardianSchedule {
                    commitment_bytes: [4; 56],
                },
            ],
        };
        let sealed_rich = SealedLivingRecord::seal_with_nonce(
            &k_enc,
            &scope,
            &nk,
            &rich_lpr.principal_pin,
            120,
            &rich_lpr,
            [0x08; 24],
        )
        .unwrap();
        let hdr_spilled = pack_living_record_header_row(
            1,
            0,
            nk,
            2,
            120,
            rich_lpr.principal_pin,
            &sealed_rich,
            &mut store,
        );
        assert_ne!(hdr_spilled.flags & ROW_FLAG_HAS_BLOB, 0);
        assert_eq!(hdr_spilled.to_bytes().len(), COMPACT_RECORD_ROW_BYTES);
        assert_eq!(
            open_living_record_from_header_row(&hdr_spilled, &store, &k_enc, &scope).unwrap(),
            rich_lpr
        );

        println!(
            "vpir compact metrics: record_row={}B (legacy={}B, {:.2}x), gap_row={}B (legacy={}B, {:.2}x), compile={:.2}ms, 2phase_lookup={:.2}ms",
            COMPACT_RECORD_ROW_BYTES,
            legacy_rec_row_bytes,
            legacy_rec_row_bytes as f64 / COMPACT_RECORD_ROW_BYTES as f64,
            mirror.gap_sketch.row_bytes,
            legacy_gap_row_bytes,
            legacy_gap_row_bytes as f64 / mirror.gap_sketch.row_bytes as f64,
            compile_ms,
            lookup_ms
        );
    }

    #[test]
    fn active_mirror_corrupting_single_targeted_row_caught_pre_decrypt_on_both_target_and_other_row()
    {
        let scope = tshake32(&[b"TEST/VPIR-SELECTIVE-FAILURE"]);
        let mut dir = ObliviousDirectory::new(scope, 8, 16).unwrap();
        for idx in 1u8..=4 {
            let (c, own) = make_test_custody(idx);
            let rec = make_test_naming_record(&c, idx + 0x20);
            dir.register_scoped_secret(
                &[idx; 32],
                &format!("handle-{idx}"),
                own,
                &rec,
                [idx + 0x80; 32],
            )
            .unwrap();
        }
        dir.finalize_epoch(5).unwrap();

        let cfg = BsgsSubringConfig::everyday80();
        let crs = tshake32(&[b"TEST/VPIR-ACTIVE-CRS"]);
        let mirror =
            VpirCompactMirror::compile_from_directory_for_testing(&dir, cfg, 2, crs).unwrap();

        // Active mirror attack: corrupt ONLY targeted row `j_star = 2` in `corrupted_weight`
        // (leaving row `0`, `1`, `3`, `4` 100% identical to the honest epoch matrix!).
        let j_star = 2usize;
        let k_other = 1usize;
        assert_ne!(j_star, k_other);

        let mut corrupted_weight = mirror.record_weight.clone();
        let col_to_flip = 5usize;
        let idx_cell = j_star * corrupted_weight.n + col_to_flip;
        corrupted_weight.w[idx_cell] = if corrupted_weight.w[idx_cell] < 60 {
            corrupted_weight.w[idx_cell] + 1
        } else {
            corrupted_weight.w[idx_cell] - 1
        };

        // Client A queries the targeted corrupted row `j_star = 2`.
        let mut client_target = VpirActiveClient::new_for_testing(
            cfg,
            crs,
            &SeedSource::FixedForBenchmark(b"client-queries-j-star"),
        )
        .unwrap();
        let (_, pre_rec_target) = mirror.prestage_client(&client_target).unwrap();
        assert_eq!(client_target.sk_reads(), 0);

        let res_on_j_star =
            client_target.query_and_verify_record_header(&mirror.record_sketch, j_star, |q| {
                mirror
                    .record_layer
                    .respond_slice(&corrupted_weight, q, &pre_rec_target)
                    .map_err(NamingError::from)
            });
        assert_eq!(
            res_on_j_star,
            Err(NamingError::PirSketchRejected(StreamReject::Direct))
        );
        // Decryption key `v` was NEVER touched (`sk_reads == 0`)!
        assert_eq!(client_target.sk_reads(), 0);

        // Client B queries an UNCORRUPTED row `k_other = 1` (`k_other != j_star`)!
        // Under passive post-decrypt Merkle PIR, Client B would SUCCEED while Client A ABORTED,
        // leaking a 1-bit selective-failure oracle. Under active pre-decrypt vPIR, because RLWE
        // ciphertext coordinate `B_t[j_star]` is non-zero mod `Q_STREAM` regardless of `k_other`,
        // `verify_vpir_active_response` ALSO catches and rejects the response BEFORE decryption!
        let mut client_other = VpirActiveClient::new_for_testing(
            cfg,
            crs,
            &SeedSource::FixedForBenchmark(b"client-queries-k-other"),
        )
        .unwrap();
        let (_, pre_rec_other) = mirror.prestage_client(&client_other).unwrap();
        assert_eq!(client_other.sk_reads(), 0);

        let res_on_k_other =
            client_other.query_and_verify_record_header(&mirror.record_sketch, k_other, |q| {
                mirror
                    .record_layer
                    .respond_slice(&corrupted_weight, q, &pre_rec_other)
                    .map_err(NamingError::from)
            });
        assert_eq!(
            res_on_k_other,
            Err(NamingError::PirSketchRejected(StreamReject::Direct))
        );
        assert_eq!(client_other.sk_reads(), 0);

        // Even if the active mirror recompiles a brand-new `BsgsSubringServerLayer` for
        // `corrupted_weight` and prestages the client's KSK on that tampered layer,
        // `verify_vpir_active_response` against the pinned `mirror.record_sketch` STILL rejects
        // BEFORE decryption on BOTH `j_star` and `k_other`!
        let (recompiled_bad_layer, _) = BsgsSubringServerLayer::setup(
            &cfg,
            &crs,
            EpochPirMirror::LAYER_SLOT_RECORDS,
            &corrupted_weight,
        )
        .unwrap();
        let pre_recompiled_other = recompiled_bad_layer
            .prestage_ksk(client_other.session.ksk())
            .unwrap();
        let res_recompiled_other =
            client_other.query_and_verify_record_header(&mirror.record_sketch, k_other, |q| {
                recompiled_bad_layer
                    .respond_slice(&corrupted_weight, q, &pre_recompiled_other)
                    .map_err(NamingError::from)
            });
        assert_eq!(
            res_recompiled_other,
            Err(NamingError::PirSketchRejected(StreamReject::Direct))
        );
        assert_eq!(client_other.sk_reads(), 0);
    }
}

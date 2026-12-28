// SPDX-License-Identifier: AGPL-3.0-or-later
//! Active lookups in a compact directory. The publisher distributes one canonical
//! encrypted snapshot. Both parties compile its three tables independently. Only
//! the client computes the private projections and retains the authentication paths.
//!
//! Setup reads all sidecars, once. The local index lets us issue the entire lookup
//! before receiving a single reply. No request names a key, slot or blob digest.
use core::cmp::Ordering;
use std::collections::BTreeMap;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    BsgsPrestagedMasks, BsgsPublicMask, BsgsSubringBatchQuery, BsgsSubringConfig, BsgsSubringKskUpload, BsgsSubringLayerParams,
    BsgsSubringPending, BsgsSubringResponse, BsgsSubringServerLayer, BsgsSubringSession, BsgsSubringSketch,
};
use dark_pouw::xof::SeedSource;
use dsig_field::keccak::{cmp_digest50, hash_leaf, DIGEST_BYTES};
use dsig_realcrypto::mlkem1024::{CT_BYTES as MLKEM1024_CT_BYTES, DK_BYTES as MLKEM1024_DK_BYTES};
use dsig_sheetpan::sorted_gap_nft::{merkle_root_from_path, Digest50, GapLeaf, SortedGapTree, KEY_MAX, KEY_MIN};
use zeroize::Zeroizing;

use crate::living::{LivingPrincipalRecord, NameLocator, SealedLivingRecord, MAX_LIVING_RECORD_BYTES};
use crate::remote::{bucket_bits, matrix_of, CONFIG};
use crate::toprf::{RateToken, RateTokenAdmission, ToprfPublicParams, ToprfSeat};
use crate::{
    bucket_of_name_key, ct_eq_32, decode_pir_row_bytes, encode_rows_to_int_weight, name_controller,
    overlapping_buckets, tshake32, tshake50, DirectoryRoot, EpochPirMirror, NamingError, NamingRecord, NamingScopeMode,
    ObliviousDirectory, SealedDirectoryEntry, SealedNamingRecord, SlotRecordMerkleTree, NAMING_AEAD_NONCE_BYTES,
    NAMING_AEAD_TAG_BYTES, SEALED_RECORD_WIRE_BYTES,
};

const BAD: NamingError = NamingError::PirDecodeFailed("invalid compact directory");
const BLOB_LAYER: u64 = 2;
const MAX_MATRIX: usize = 64 << 20;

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

/// Q_STREAM is slightly below 2^58. Four independent field probes give
/// 3 * 2^40 / Q_STREAM^4 < 2^-134 across three replies per lookup.
pub const VPIR_ACTIVE_PROBES: usize = 4;

/// `flags` bit 0: external encrypted blob stored in [`CapabilityBlobStore`] under `blob_digest`.
pub const ROW_FLAG_HAS_BLOB: u16 = 1 << 0;
/// `flags` bit 1: external blob also carries a `1,568 B` `ScopedPublic` `ML-KEM-1024` encapsulation.
pub const ROW_FLAG_HAS_READER_KEM: u16 = 1 << 1;
/// `flags` bit 2: payload is a v2 [`LivingPrincipalRecord`] (`SealedLivingRecord`), else v1 `SealedNamingRecord`.
pub const ROW_FLAG_LIVING_RECORD: u16 = 1 << 2;

const BLOB_DIGEST_TAG: &[u8] = b"DRGVPIR/BLOB/v2";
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
        if cmp_digest50(&lo, &hi) != Ordering::Less {
            return Err(BAD);
        }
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
            return Err(NamingError::PirDecodeFailed("bad CompactRecordHeaderRow length"));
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
        let row = Self {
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
        };
        row.check_header()?;
        Ok(row)
    }

    fn check_header(&self) -> Result<(), NamingError> {
        if *self == Self::empty() {
            return Ok(());
        }
        if self.present != 1 || self.mode_tag > 3 || self.name_key == KEY_MIN || self.name_key == KEY_MAX {
            return Err(BAD);
        }
        if self.flags & ROW_FLAG_LIVING_RECORD != 0 && (self.record_seq == 0 || self.owner_principal_commit == [0; 32])
        {
            return Err(BAD);
        }
        let a = &self.inline_aead_ct;
        let valid = match self.flags {
            ROW_FLAG_LIVING_RECORD => {
                let n = u32::from_le_bytes(a[..4].try_into().unwrap()) as usize;
                self.blob_digest == [0; 32] && matches!(n, 64 | 128) && a[4 + n..].iter().all(|&x| x == 0)
            }
            flags if flags == ROW_FLAG_LIVING_RECORD | ROW_FLAG_HAS_BLOB => {
                self.blob_digest != [0; 32] && a.iter().all(|&x| x == 0)
            }
            flags if flags == ROW_FLAG_HAS_BLOB || flags == ROW_FLAG_HAS_BLOB | ROW_FLAG_HAS_READER_KEM => {
                let mode = if flags & ROW_FLAG_HAS_READER_KEM != 0 {
                    1
                } else if a[..32] == [0; 32] {
                    2
                } else {
                    0
                };
                self.mode_tag == mode
                    && (mode == 2 || a[..32] != [0; 32])
                    && self.blob_digest != [0; 32]
                    && a[64..].iter().all(|&x| x == 0)
            }
            _ => false,
        };
        valid.then_some(()).ok_or(BAD)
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
        tshake32(&[BLOB_DIGEST_TAG, &(payload.len() as u64).to_le_bytes(), payload])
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

/// How many gaps each bucket holds. A gap is counted in every bucket it overlaps.
fn gap_bucket_counts(tree: &SortedGapTree, bits: u8) -> Result<Vec<u32>, NamingError> {
    if bits == 0 || bits > 16 {
        return Err(NamingError::PirConfig("bucket_bits must be in 1..=16"));
    }
    let mut counts = vec![0u32; 1usize << bits];
    for leaf in tree.live_leaves() {
        for i in overlapping_buckets(leaf, bits)? {
            counts[i] = counts[i].checked_add(1).ok_or(BAD)?;
        }
    }
    Ok(counts)
}

fn gap_bucket_bytes(count: u32) -> Result<usize, NamingError> {
    (count as usize)
        .checked_mul(COMPACT_GAP_ITEM_BYTES)
        .and_then(|n| n.checked_add(4))
        .ok_or(BAD)
}

/// The Phase-1 gap buckets: a count and that many `108 B` items each, with
/// no Merkle paths and no padding. [`Packed`] lays them into rows.
pub fn compact_gap_buckets(tree: &SortedGapTree, bits: u8) -> Result<Vec<Vec<u8>>, NamingError> {
    // Count before replicating, and size the table from the counts alone.
    let counts = gap_bucket_counts(tree, bits)?;
    let lens = counts.iter().map(|&n| gap_bucket_bytes(n)).collect::<Result<Vec<_>, _>>()?;
    packed_shape(lens.iter().copied())?;
    let mut buckets: Vec<_> = counts
        .iter()
        .zip(&lens)
        .map(|(n, &len)| {
            let mut bucket = Vec::with_capacity(len);
            bucket.extend(n.to_le_bytes());
            bucket
        })
        .collect();
    for (index, &leaf) in tree.live_leaves().iter().enumerate() {
        let item = CompactGapItem {
            slot_idx: index as u64,
            leaf,
        };
        for bucket in overlapping_buckets(&leaf, bits)? {
            item.encode_into(&mut buckets[bucket]);
        }
    }
    Ok(buckets)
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
            // Unscoped v1 entries carry no public namespace discriminator.
            // They can be authenticated as opaque records but never queried by a v1 label.
            mode_tag: if flags & ROW_FLAG_HAS_READER_KEM != 0 {
                1
            } else if entry.controller != [0; 32] {
                0
            } else {
                2
            },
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
fn pack_living_record_header_row(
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

/// The scope input to the living-record AEAD is an associated-data digest.
/// The signed slot stays fixed across lease expiry. Dense Merkle positions
/// start at one after the gap sentinel and can change between snapshots.
fn record_scope(scope: &[u8; 32], mode: u8, slot: u64, key: &Digest50) -> [u8; 32] {
    tshake32(&[b"DRGVPIR/AD/v3", scope, &[mode], &slot.to_le_bytes(), key])
}

/// Seal a compact record with its final slot and namespace. Moving a record
/// to another wire position requires a new seal.
#[allow(clippy::too_many_arguments)]
pub fn seal_living_record(
    key: &[u8; 32],
    scope: &[u8; 32],
    name: &Digest50,
    mode: u8,
    slot: u64,
    expiry: u64,
    record: &LivingPrincipalRecord,
    nonce: [u8; NAMING_AEAD_NONCE_BYTES],
) -> Result<Vec<u8>, NamingError> {
    let sealed = SealedLivingRecord::seal_with_nonce(
        key,
        &record_scope(scope, mode, slot, name),
        name,
        &record.principal_pin,
        expiry,
        record,
        nonce,
    )?;
    let mut store = CapabilityBlobStore::new();
    let hdr = pack_living_record_header_row(
        slot,
        mode,
        *name,
        record.record_seq,
        expiry,
        record.principal_pin,
        &sealed,
        &mut store,
    );
    hdr.check_header()?;
    let mut out = hdr.to_bytes();
    if hdr.flags & ROW_FLAG_HAS_BLOB != 0 {
        out.extend(sealed.ciphertext);
    }
    Ok(out)
}

impl CompactRecordHeaderRow {
    fn ciphertext<'a>(&'a self, blob: &'a [u8]) -> Result<&'a [u8], NamingError> {
        self.check_header()?;
        if self.present != 1 {
            return Err(BAD);
        }
        if self.flags & ROW_FLAG_HAS_BLOB == 0 {
            if !blob.is_empty() {
                return Err(BAD);
            }
            let n = u32::from_le_bytes(self.inline_aead_ct[..4].try_into().unwrap()) as usize;
            return Ok(&self.inline_aead_ct[4..4 + n]);
        }
        if blob.len() > MAX_LIVING_RECORD_BYTES + 64
            || !ct_eq_32(&CapabilityBlobStore::compute_digest(blob), &self.blob_digest)
        {
            return Err(NamingError::CiphertextDigestMismatch);
        }
        if self.flags & ROW_FLAG_LIVING_RECORD != 0 {
            if blob.len() <= 128 || blob.len() % 64 != 0 {
                return Err(BAD);
            }
        } else {
            let extra = if self.flags & ROW_FLAG_HAS_READER_KEM != 0 {
                MLKEM1024_CT_BYTES
            } else {
                0
            };
            if blob.len() != SEALED_RECORD_WIRE_BYTES + extra {
                return Err(BAD);
            }
        }
        Ok(blob)
    }

    fn legacy_entry(&self, blob: &[u8]) -> Result<SealedDirectoryEntry, NamingError> {
        if self.flags & ROW_FLAG_LIVING_RECORD != 0 {
            return Err(BAD);
        }
        let sealed =
            SealedNamingRecord::from_bytes(self.ciphertext(blob)?.get(..SEALED_RECORD_WIRE_BYTES).ok_or(BAD)?)?;
        if sealed.nonce != self.aead_nonce
            || !ct_eq_32(&sealed.tag, &self.aead_tag)
            || self.inline_aead_ct[32..64] != sealed.ct_digest()
        {
            return Err(NamingError::CiphertextDigestMismatch);
        }
        Ok(SealedDirectoryEntry {
            slot_idx: self.slot_idx,
            name_key: self.name_key,
            controller: self.inline_aead_ct[..32].try_into().unwrap(),
            owner_auth_root: self.owner_principal_commit,
            lease_era: self.lease_expiry,
            record_seq: self.record_seq,
            sealed_record: sealed,
        })
    }

    /// The directory account commits to the same bytes that the registrant
    /// signs. For an inline record the external slice must be empty.
    pub fn living_ciphertext_digest(&self, blob: &[u8]) -> Result<[u8; 32], NamingError> {
        if self.flags & ROW_FLAG_LIVING_RECORD == 0 {
            return Err(BAD);
        }
        self.ciphertext(blob)?;
        let mut wire = self.to_bytes();
        wire.extend(blob);
        Ok(crate::sha256(&wire))
    }

    /// Compute the actual native leaf for an existing directory. A living
    /// leaf commits to the complete header, including its sidecar digest.
    fn leaf(&self, slot: u64, blob: &[u8]) -> Result<(Digest50, [u8; 32]), NamingError> {
        let living = self.flags & ROW_FLAG_LIVING_RECORD != 0;
        if slot == 0 || (!living && self.slot_idx != slot) {
            return Err(BAD);
        }
        if !living {
            let entry = self.legacy_entry(blob)?;
            return Ok((entry.leaf_hash(), entry.sealed_record.ct_digest()));
        }
        let digest = self.living_ciphertext_digest(blob)?;
        let mut pre = b"DRGVPIR/LEAF/v3".to_vec();
        pre.extend(self.to_bytes());
        Ok((hash_leaf(&pre), digest))
    }

    pub fn open_living(
        &self,
        blob: &[u8],
        key: &[u8; 32],
        scope: &[u8; 32],
    ) -> Result<LivingPrincipalRecord, NamingError> {
        if self.flags & ROW_FLAG_LIVING_RECORD == 0 {
            return Err(BAD);
        }
        let sealed = SealedLivingRecord {
            nonce: self.aead_nonce,
            tag: self.aead_tag,
            ciphertext: self.ciphertext(blob)?.to_vec(),
        };
        let record = sealed.open(
            key,
            &record_scope(scope, self.mode_tag, self.slot_idx, &self.name_key),
            &self.name_key,
            &self.owner_principal_commit,
            self.record_seq,
            self.lease_expiry,
        )?;
        if !ct_eq_32(&record.principal_pin, &self.owner_principal_commit) {
            return Err(NamingError::PrincipalKeyMismatch);
        }
        Ok(record)
    }
}

/// Sparse depth-32 binary `TurboShake12` Merkle tree over 400-bit (`Digest50`) nodes,
/// using `hash_node` (`DOMAIN_NODE = 0x1B`) and a caller-supplied empty leaf hash.
/// Shared across `vpir::Index` and `oblivious_directory_account::Directory` so both
/// compute bit-identical `DRGDIR/STATE/v3` roots in `O(log N)` per edit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseTree400 {
    zero_hashes: [Digest50; 33],
    nodes: BTreeMap<(u8, u64), Digest50>,
}

impl SparseTree400 {
    pub fn new(empty_leaf: Digest50) -> Self {
        use dsig_field::keccak::hash_node;
        let mut zero_hashes = [KEY_MIN; 33];
        zero_hashes[0] = empty_leaf;
        for lvl in 0..32 {
            zero_hashes[lvl + 1] = hash_node(&zero_hashes[lvl], &zero_hashes[lvl]);
        }
        Self {
            zero_hashes,
            nodes: BTreeMap::new(),
        }
    }

    pub fn empty_leaf(&self) -> Digest50 {
        self.zero_hashes[0]
    }

    pub fn empty_root(&self) -> Digest50 {
        self.zero_hashes[32]
    }

    pub fn node(&self, level: u8, idx: u64) -> Digest50 {
        self.nodes
            .get(&(level, idx))
            .copied()
            .unwrap_or(self.zero_hashes[level as usize])
    }

    pub fn leaf(&self, idx: u64) -> Digest50 {
        self.node(0, idx)
    }

    pub fn root(&self) -> Digest50 {
        self.node(32, 0)
    }

    pub fn set_leaf(&mut self, mut idx: u64, mut cur: Digest50) {
        use dsig_field::keccak::hash_node;
        if cur == self.zero_hashes[0] {
            self.nodes.remove(&(0, idx));
        } else {
            self.nodes.insert((0, idx), cur);
        }
        for level in 0u8..32 {
            let sib = self.node(level, idx ^ 1);
            cur = if (idx & 1) == 1 {
                hash_node(&sib, &cur)
            } else {
                hash_node(&cur, &sib)
            };
            idx >>= 1;
            if cur == self.zero_hashes[(level + 1) as usize] {
                self.nodes.remove(&(level + 1, idx));
            } else {
                self.nodes.insert((level + 1, idx), cur);
            }
        }
    }

    pub fn merkle_path(&self, mut idx: u64) -> [Digest50; 32] {
        let mut out = [KEY_MIN; 32];
        for (level, slot) in out.iter_mut().enumerate() {
            *slot = self.node(level as u8, idx ^ 1);
            idx >>= 1;
        }
        out
    }
}

/// Canonical 50-byte record leaf for `DRGDIR/STATE/v3::record_root` (`176 B` -> 2 blocks).
#[allow(clippy::too_many_arguments)]
pub fn directory_entry_leaf(
    name_key: &Digest50,
    mode: u8,
    seq: u64,
    owner_pin: &[u8; 32],
    ct_digest: &[u8; 32],
    blob_digest: &[u8; 32],
    lease_expiry: u64,
) -> Digest50 {
    tshake50(&[
        b"DRGDIR/REC/v3",
        name_key,
        &[mode],
        &seq.to_le_bytes(),
        owner_pin,
        ct_digest,
        blob_digest,
        &lease_expiry.to_le_bytes(),
    ])
}

/// Lift a depth-`d` `SortedGapTree` root (`d <= 32`) to the canonical depth-32 `gap_root`.
pub fn lift_gap_root_to_depth32(mut root: Digest50, depth: usize) -> Digest50 {
    use dsig_field::keccak::hash_node;
    let mut zero = GapLeaf::EMPTY.hash();
    for lvl in 0..32 {
        if lvl >= depth {
            root = hash_node(&root, &zero);
        }
        zero = hash_node(&zero, &zero);
    }
    root
}

/// Canonical genesis `nullifier_root` for `DRGDIR/STATE/v3`: the root of the empty
/// 256-level `TurboShake12` sparse Merkle tree (`h(a, b) = TurboSHAKE256(a_32 || b_32, 0x1F, 32)`),
/// zero-padded to 50 bytes.
pub fn empty_nullifier_root() -> Digest50 {
    use std::sync::OnceLock;
    static EMPTY: OnceLock<Digest50> = OnceLock::new();
    *EMPTY.get_or_init(|| {
        let mut cur = [0u8; 32];
        let mut buf = [0u8; 64];
        for _ in 0..256 {
            buf[..32].copy_from_slice(&cur);
            buf[32..].copy_from_slice(&cur);
            dsig_field::keccak::turboshake256(&buf, 0x1f, &mut cur);
        }
        let mut out = [0u8; DIGEST_BYTES];
        out[..32].copy_from_slice(&cur);
        out
    })
}

/// Public inputs to the directory account besides the records and epoch.
/// The lease wheel commitment in `DRGDIR/STATE/v3` is zero; global handle expiry is
/// checked at read and update time against `current_slot`.
#[derive(Clone, Copy)]
pub struct EpochContext {
    pub queue_head: Digest50,
    pub toprf_key_commit: Digest50,
    pub batch_seq: u64,
}

/// The account commits to two histories which the live records alone
/// cannot reconstruct. These values are inputs to the trusted state pin.
#[derive(Clone, Copy)]
pub struct AccountHistory {
    pub nullifier_root: Digest50,
    pub receipts_root: Digest50,
    pub slot: u64,
    pub force_window: u64,
}

impl AccountHistory {
    fn empty(slot: u64, force_window: u64) -> Self {
        Self {
            nullifier_root: empty_nullifier_root(),
            receipts_root: KEY_MIN,
            slot,
            force_window,
        }
    }
}

/// The v3 account format shared with ObliviousDirectoryAccount.
pub const DIR_STATE_PREIMAGE_BYTES: usize = 15 + 7 * DIGEST_BYTES + 4 * 8;
pub type DirectoryPreimage = [u8; DIR_STATE_PREIMAGE_BYTES];

fn account_fields(raw: &DirectoryPreimage) -> Result<(EpochContext, u64, AccountHistory), NamingError> {
    let mut r = crate::wire::Reader(raw);
    if r.take(15) != Some(b"DRGDIR/STATE/v3".as_slice()) {
        return Err(BAD);
    }
    // The first three roots are checked by reconstruction.
    r.take(3 * DIGEST_BYTES).ok_or(BAD)?;
    let queue_head = r.fixed().ok_or(BAD)?;
    let toprf_key_commit = r.fixed().ok_or(BAD)?;
    let epoch = r.u64().ok_or(BAD)?;
    let batch_seq = r.u64().ok_or(BAD)?;
    let history = AccountHistory {
        nullifier_root: r.fixed().ok_or(BAD)?,
        receipts_root: r.fixed().ok_or(BAD)?,
        slot: r.u64().ok_or(BAD)?,
        force_window: r.u64().ok_or(BAD)?,
    };
    if !r.0.is_empty() || history.force_window == 0 {
        return Err(BAD);
    }
    Ok((
        EpochContext {
            queue_head,
            toprf_key_commit,
            batch_seq,
        },
        epoch,
        history,
    ))
}

/// Records in slot order, excluding the sentinel. Each entry is a header
/// followed by its exact sidecar. There are no server-supplied matrix
/// parameters, masks, projections, bucket assignments or padding to trust.
#[derive(Clone)]
pub struct VpirSnapshot {
    pub root: DirectoryRoot,
    pub context: EpochContext,
    pub entries: Vec<Vec<u8>>,
    // A v1 directory epoch counts finalized batches. A living directory's
    // epoch is the account's epoch, independent of its batch counter.
    account_epoch: u64,
    pub history: AccountHistory,
}

pub(crate) struct Index {
    gaps: SortedGapTree,
    /// The mirror's tree of records, and the one that the account commits to. Their leaves differ.
    records: SlotRecordMerkleTree,
    kept: SparseTree400,
    slots: BTreeMap<Digest50, usize>,
    headers: Vec<[u8; 32]>,
    pub(crate) preimage: DirectoryPreimage,
    pub(crate) state: Digest50,
}

pub(crate) fn split_entry(bytes: &[u8]) -> Result<(CompactRecordHeaderRow, &[u8]), NamingError> {
    let (header, blob) = bytes.split_at_checked(COMPACT_RECORD_ROW_BYTES).ok_or(BAD)?;
    Ok((CompactRecordHeaderRow::from_bytes(header)?, blob))
}

impl Index {
    fn build(
        depth: usize,
        epoch: u64,
        ctx: EpochContext,
        history: AccountHistory,
        entries: &[Vec<u8>],
    ) -> Result<Self, NamingError> {
        if history.force_window == 0 || !(4..=32).contains(&depth) || entries.len() as u64 >= (1u64 << depth) {
            return Err(BAD);
        }
        let mut gaps = SortedGapTree::new(depth)?;
        let mut records = SlotRecordMerkleTree::new(depth);
        let mut rec_tree = SparseTree400::new(KEY_MIN);
        let mut slots = BTreeMap::new();
        let mut headers = vec![tshake32(&[&CompactRecordHeaderRow::empty().to_bytes()])];
        let mut prev_slot = None;
        for (i, entry) in entries.iter().enumerate() {
            let (h, blob) = split_entry(entry)?;
            let (leaf, ct) = h.leaf(i as u64 + 1, blob)?;
            if h.flags & ROW_FLAG_LIVING_RECORD != 0 {
                if prev_slot.is_some_and(|p| h.slot_idx <= p) {
                    return Err(BAD);
                }
                prev_slot = Some(h.slot_idx);
            }
            if slots.insert(h.name_key, i + 1).is_some() {
                return Err(BAD);
            }
            records.set_leaf(i as u64 + 1, leaf);
            gaps.apply_batch(&[h.name_key])?;
            headers.push(tshake32(&[&entry[..COMPACT_RECORD_ROW_BYTES]]));
            // Translate only the account view. The Merkle and AEAD checks
            // above use the actual on-wire sequence and lease.
            let (seq, expiry) = if h.flags & ROW_FLAG_LIVING_RECORD == 0 {
                let seq = h.record_seq.checked_add(1).ok_or(NamingError::RecordSeqOverflow)?;
                let expiry = if h.mode_tag == 2 { u64::MAX } else { h.lease_expiry };
                (seq, expiry)
            } else {
                (h.record_seq, h.lease_expiry)
            };
            rec_tree.set_leaf(
                i as u64 + 1,
                directory_entry_leaf(
                    &h.name_key,
                    h.mode_tag,
                    seq,
                    &h.owner_principal_commit,
                    &ct,
                    &h.blob_digest,
                    expiry,
                ),
            );
        }
        let gap = lift_gap_root_to_depth32(gaps.root(), depth);
        let rec = rec_tree.root();
        let wheel = KEY_MIN;
        let parts: [&[u8]; 12] = [
            b"DRGDIR/STATE/v3",
            &gap,
            &rec,
            &wheel,
            &ctx.queue_head,
            &ctx.toprf_key_commit,
            &epoch.to_le_bytes(),
            &ctx.batch_seq.to_le_bytes(),
            &history.nullifier_root,
            &history.receipts_root,
            &history.slot.to_le_bytes(),
            &history.force_window.to_le_bytes(),
        ];
        let preimage: DirectoryPreimage = parts.concat().try_into().map_err(|_| BAD)?;
        let state = tshake50(&[&preimage]);
        Ok(Self {
            preimage,
            gaps,
            records,
            kept: rec_tree,
            slots,
            headers,
            state,
        })
    }
}

impl Index {
    /// The place of `key`: its gap with the siblings, and for a registered key the siblings of its record and the complete entry.
    /// Both trees use the dense insertion position.
    fn place_with(&self, entries: &[Vec<u8>], key: &Digest50, siblings: impl Fn(u64) -> Vec<Digest50>) -> Result<Vec<u8>, NamingError> {
        let hit = self.slots.get(key).copied();
        let slot = match hit {
            Some(i) => i as u64,
            None => self.gaps.find_containing_gap(key).ok_or(BAD)?.0,
        };
        let mut out = Vec::new();
        CompactGapItem { slot_idx: slot, leaf: self.gaps.leaf(slot) }.encode_into(&mut out);
        for sibling in self.gaps.merkle_path(slot) {
            out.extend(sibling);
        }
        if let Some(i) = hit {
            for sibling in siblings(slot) {
                out.extend(sibling);
            }
            out.extend(&entries[i - 1]);
        }
        Ok(out)
    }

    /// Under the roots of the account's state ([`opened`]), for a directory of living records.
    pub(crate) fn place(&self, entries: &[Vec<u8>], key: &Digest50) -> Result<Vec<u8>, NamingError> {
        self.place_with(entries, key, |slot| self.kept.merkle_path(slot).to_vec())
    }
}

/// What a place ([`crate::remote::active::Records::place`]) shows of `key` under the roots of the account state with this preimage: its complete entry, or that there is none.
pub fn opened<'a>(raw: &DirectoryPreimage, key: &Digest50, place: &'a [u8]) -> Result<Option<&'a [u8]>, NamingError> {
    account_fields(raw)?;
    let root = |i: usize| raw[15 + i * DIGEST_BYTES..15 + (i + 1) * DIGEST_BYTES].try_into().expect("a digest");
    // The account's leaf does not hash the header, and the digest of the sealed record that is in it does (`living_ciphertext_digest`).
    opened_under(32, &root(0), &root(1), key, place, |h, _, blob| {
        let sealed = h.living_ciphertext_digest(blob)?;
        Ok(directory_entry_leaf(&h.name_key, h.mode_tag, h.record_seq, &h.owner_principal_commit, &sealed, &h.blob_digest, h.lease_expiry))
    })
}

fn opened_under<'a>(
    depth: usize,
    gap_root: &Digest50,
    record_root: &Digest50,
    key: &Digest50,
    place: &'a [u8],
    leaf: impl Fn(&CompactRecordHeaderRow, u64, &[u8]) -> Result<Digest50, NamingError>,
) -> Result<Option<&'a [u8]>, NamingError> {
    let mut r = crate::wire::Reader(place);
    let item = CompactGapItem::decode(r.take(COMPACT_GAP_ITEM_BYTES).ok_or(BAD)?)?;
    let slot = item.slot_idx;
    let path = |r: &mut crate::wire::Reader<'_>| -> Result<Vec<Digest50>, NamingError> {
        (0..depth).map(|_| r.fixed().ok_or(BAD)).collect()
    };
    if *key == KEY_MIN || *key == KEY_MAX || slot >> depth != 0
        || cmp_digest50(&item.leaf.lo, key) == Ordering::Greater
        || cmp_digest50(key, &item.leaf.hi) != Ordering::Less
        || merkle_root_from_path(item.leaf.hash(), slot, &path(&mut r)?) != *gap_root
    {
        return Err(BAD);
    }
    if item.leaf.lo != *key {
        return r.0.is_empty().then_some(None).ok_or(BAD);
    }
    let siblings = path(&mut r)?;
    let (header, blob) = split_entry(r.0)?;
    if header.name_key != *key || header.flags & ROW_FLAG_LIVING_RECORD == 0
        || merkle_root_from_path(leaf(&header, slot, blob)?, slot, &siblings) != *record_root
    {
        return Err(BAD);
    }
    Ok(Some(r.0))
}

impl VpirSnapshot {
    /// Project the legacy directory with empty history roots. Use `from_v1_account`
    /// for a ledger with an ordered history. The native directory
    /// does not expire handles or rotate a committee. Each finalized epoch
    /// is one sealed batch. The caller supplies the account queue head.
    pub fn from_v1_directory(dir: &ObliviousDirectory, queue_head: Digest50) -> Result<Self, NamingError> {
        let context = EpochContext {
            queue_head,
            toprf_key_commit: KEY_MIN,
            batch_seq: dir.directory_root().epoch,
        };
        Self::from_directory(dir, context)
    }

    /// Project a legacy directory using the ordered history roots from a
    /// ledger opening. The legacy directory retains only a set of spent fees.
    pub fn from_v1_account(dir: &ObliviousDirectory, preimage: &DirectoryPreimage) -> Result<Self, NamingError> {
        let (ctx, _, history) = account_fields(preimage)?;
        let mut snapshot = Self::from_v1_directory(dir, ctx.queue_head)?;
        snapshot.history = history;
        if snapshot.account_preimage()? != *preimage {
            return Err(NamingError::StaleDirectory);
        }
        Ok(snapshot)
    }

    /// The exact bytes hashed by the directory account, after verifying both
    /// native Merkle roots and every compact record.
    pub fn account_preimage(&self) -> Result<DirectoryPreimage, NamingError> {
        Ok(self.rebuild(&self.root)?.preimage)
    }

    /// Publisher conversion. The account commitment also covers reader
    /// encapsulations which the legacy record Merkle tree does not include.
    pub fn from_directory(dir: &ObliviousDirectory, context: EpochContext) -> Result<Self, NamingError> {
        if dir.gap_tree().next_free_idx() != dir.registered_count() as u64 + 1 {
            return Err(BAD);
        }
        let mut store = CapabilityBlobStore::new();
        let rows = compact_record_rows_from_directory(dir, &mut store);
        let mut entries = Vec::new();
        for mut row in rows.into_iter().skip(1).take(dir.registered_count()) {
            let h = CompactRecordHeaderRow::from_bytes(&row)?;
            row.extend(store.get_verified(&h.blob_digest)?);
            entries.push(row);
        }
        Ok(Self {
            root: dir.directory_root(),
            account_epoch: 0,
            history: AccountHistory::empty(dir.current_slot(), dir.force_inclusion_window),
            context,
            entries,
        })
    }

    /// Construct the Merkle roots for a publisher's living-record snapshot.
    pub fn living(
        scope: [u8; 32],
        epoch: u64,
        context: EpochContext,
        entries: Vec<Vec<u8>>,
    ) -> Result<Self, NamingError> {
        Ok(Self::living_at(scope, epoch, context, AccountHistory::empty(0, 16), entries, None)?.0)
    }

    fn living_at(
        scope: [u8; 32],
        epoch: u64,
        context: EpochContext,
        history: AccountHistory,
        entries: Vec<Vec<u8>>,
        expected: Option<&DirectoryPreimage>,
    ) -> Result<(Self, Index), NamingError> {
        let (root, index) = living_index(scope, epoch, context, history, &entries, expected)?;
        Ok((
            Self {
                root,
                context,
                entries,
                account_epoch: epoch,
                history,
            },
            index,
        ))
    }

    /// Rebuild from the exact directory account preimage. The reader compares
    /// its hash with the certified pin before issuing a query.
    pub fn from_account(
        scope: [u8; 32],
        preimage: &DirectoryPreimage,
        entries: Vec<Vec<u8>>,
    ) -> Result<Self, NamingError> {
        Ok(Self::from_account_indexed(scope, preimage, entries)?.0)
    }

    /// [`Self::from_account`] with the index it was checked by, which opens
    /// the same snapshot to a reader or a server without a second build.
    pub(crate) fn from_account_indexed(
        scope: [u8; 32],
        preimage: &DirectoryPreimage,
        entries: Vec<Vec<u8>>,
    ) -> Result<(Self, Index), NamingError> {
        let (context, epoch, history) = account_fields(preimage)?;
        Self::living_at(scope, epoch, context, history, entries, Some(preimage))
    }

    /// The index of this snapshot under its own root.
    pub(crate) fn index(&self) -> Result<Index, NamingError> {
        self.rebuild(&self.root)
    }

    /// Publisher computation. A reader must obtain this value independently.
    pub fn dir_state_commit(&self) -> Result<Digest50, NamingError> {
        Ok(self.rebuild(&self.root)?.state)
    }

    fn rebuild(&self, trusted_root: &DirectoryRoot) -> Result<Index, NamingError> {
        if self.root != *trusted_root
            || DirectoryRoot::from_bytes(&self.root.to_bytes()) != Some(self.root)
            || self.entries.len() as u64 + 1 != self.root.next_free_idx
        {
            return Err(NamingError::StaleDirectory);
        }
        if self.history.slot != trusted_root.current_slot {
            return Err(NamingError::StaleDirectory);
        }
        let index = Index::build(
            self.root.depth,
            self.account_epoch,
            self.context,
            self.history,
            &self.entries,
        )?;
        if index.gaps.root() != self.root.gap_root || index.records.root() != self.root.record_root {
            return Err(NamingError::StaleDirectory);
        }
        Ok(index)
    }
}

/// Publisher-side index for short, individually authenticated answers.
/// The publisher learns the requested key when serving this API directly.
/// Private retrieval uses the three-table protocol instead.
pub struct Openings {
    snapshot: VpirSnapshot,
    index: Index,
}

impl VpirSnapshot {
    pub fn into_openings(self) -> Result<Openings, NamingError> {
        let index = self.index()?;
        if self.root.depth != 32 || self.account_epoch != self.root.epoch
            || self.entries.iter().any(|e| !split_entry(e).is_ok_and(|(h, _)| h.flags & ROW_FLAG_LIVING_RECORD != 0))
        {
            return Err(BAD);
        }
        Ok(Openings { snapshot: self, index })
    }
}

impl Openings {
    pub fn preimage(&self) -> &DirectoryPreimage {
        &self.index.preimage
    }

    pub fn answer(&self, key: &Digest50) -> Result<Vec<u8>, NamingError> {
        self.index.place_with(&self.snapshot.entries, key, |slot| self.index.records.merkle_path(slot).to_vec())
    }
}

/// A light client of the living account. Obtain BOTH pins from the same
/// certified account binding (node names::v2::Pins). The 397-byte v3
/// preimage commits to the chain folds, never to the Merkle roots alone.
pub struct ShortReader(DirectoryRoot);

impl ShortReader {
    pub fn new(raw: &DirectoryPreimage, state: &Digest50, root: &DirectoryRoot) -> Result<Self, NamingError> {
        let (_, epoch, history) = account_fields(raw)?;
        if tshake50(&[raw]) != *state || root.depth != 32 || !(1..=1u64 << 32).contains(&root.next_free_idx)
            || root.epoch != epoch
            || root.current_slot != history.slot || root.forced_queue_root != [0; 32]
            || DirectoryRoot::from_bytes(&root.to_bytes()) != Some(*root)
        {
            return Err(NamingError::StaleDirectory);
        }
        Ok(Self(*root))
    }

    pub fn verify<'a>(&self, key: &Digest50, answer: &'a [u8]) -> Result<Option<&'a [u8]>, NamingError> {
        opened_under(self.0.depth, &self.0.gap_root, &self.0.record_root, key, answer, |h, slot, blob| Ok(h.leaf(slot, blob)?.0))
    }
}

/// The compact root and index of living records under an account's fields.
fn living_index(
    scope: [u8; 32],
    epoch: u64,
    context: EpochContext,
    history: AccountHistory,
    entries: &[Vec<u8>],
    expected: Option<&DirectoryPreimage>,
) -> Result<(DirectoryRoot, Index), NamingError> {
    for e in entries {
        if split_entry(e)?.0.flags & ROW_FLAG_LIVING_RECORD == 0 {
            return Err(BAD);
        }
    }
    let index = Index::build(32, epoch, context, history, entries)?;
    if expected.is_some_and(|raw| *raw != index.preimage) {
        return Err(NamingError::StaleDirectory);
    }
    let root = DirectoryRoot::of_parts(
        scope,
        32,
        index.gaps.root(),
        index.gaps.next_free_idx(),
        index.records.root(),
        [0; 32],
        epoch,
        history.slot,
    );
    Ok((root, index))
}

/// What a publisher pins for the records of a certified account.
pub struct AccountShape {
    pub root: DirectoryRoot,
    /// The account commitment the records were rebuilt to.
    pub state: Digest50,
    pub toprf_key_commit: Digest50,
}

/// Check `entries` against the account `preimage` and that their three tables
/// fit, from one index and without compiling a table or copying a record.
pub fn account_shape(
    scope: [u8; 32],
    preimage: &DirectoryPreimage,
    entries: &[Vec<u8>],
) -> Result<AccountShape, NamingError> {
    let (context, epoch, history) = account_fields(preimage)?;
    let (root, index) = living_index(scope, epoch, context, history, entries, Some(preimage))?;
    table_shapes(entries, &index)?;
    Ok(AccountShape {
        root,
        state: index.state,
        toprf_key_commit: context.toprf_key_commit,
    })
}

fn check_size(k: usize, bytes: usize) -> Result<(), NamingError> {
    let n = bytes.checked_mul(8).ok_or(BAD)?.div_ceil(7);
    if n > (1 << 15) || k.checked_mul(n).ok_or(BAD)? > MAX_MATRIX {
        return Err(BAD);
    }
    Ok(())
}

/// Rows of a packed table that every lookup reads: the one where the item
/// begins and the next, the first row following the last. An item is no
/// wider than a row, so it lies within the two.
const SPAN_ROWS: usize = 2;

/// Rows read from the gap, header and sidecar tables by one lookup, whether
/// or not the key is registered and whatever its sidecar's length.
pub(crate) const READ_ROWS: [usize; 3] = [SPAN_ROWS, 1, SPAN_ROWS];

/// Lookups that one reader key serves at one snapshot.
pub const LOOKUPS_PER_KEY: usize = CONFIG.t_slots() / SPAN_ROWS;

/// Width and row count of a packed table: items of unequal length laid end
/// to end and cut into rows as wide as the longest. Each item adds its own
/// length to the matrix, whatever the longest one is.
fn packed_shape(lens: impl Iterator<Item = usize>) -> Result<(usize, usize), NamingError> {
    let (mut width, mut total) = (4usize, 0usize);
    for n in lens {
        width = width.max(n);
        total = total.checked_add(n).ok_or(BAD)?;
    }
    let rows = total.div_ceil(width).max(SPAN_ROWS);
    check_size(rows, width)?;
    Ok((width, rows))
}

struct Packed {
    rows: Vec<Vec<u8>>,
    /// Where each item begins in the stream, and its length.
    spans: Vec<(usize, usize)>,
}

impl Packed {
    fn new<'a>(items: impl Iterator<Item = &'a [u8]> + Clone) -> Result<Self, NamingError> {
        let (width, count) = packed_shape(items.clone().map(<[u8]>::len))?;
        let mut rows = vec![vec![0u8; width]; count];
        let mut spans = Vec::new();
        let mut at = 0usize;
        for mut item in items {
            // An empty item is read from the first rows, as any other is from its own.
            spans.push((if item.is_empty() { 0 } else { at }, item.len()));
            while !item.is_empty() {
                let (row, column) = (at / width, at % width);
                let n = item.len().min(width - column);
                rows[row][column..column + n].copy_from_slice(&item[..n]);
                item = &item[n..];
                at += n;
            }
        }
        Ok(Self { rows, spans })
    }
}

/// A record's sidecar as the third table holds it. Slot zero has none, so a
/// miss selects rows as a record without a sidecar does.
fn sidecars(entries: &[Vec<u8>]) -> impl Iterator<Item = &[u8]> + Clone {
    core::iter::once(&[][..]).chain(entries.iter().map(|e| &e[COMPACT_RECORD_ROW_BYTES..]))
}

fn header_rows(entries: &[Vec<u8>]) -> Result<usize, NamingError> {
    let count = (1 + entries.len()).max(2);
    check_size(count, COMPACT_RECORD_ROW_BYTES)?;
    Ok(count)
}

/// Whether the three tables of `entries` fit their matrices. `index` is the
/// one built from `entries`, so every entry has a whole header.
fn table_shapes(entries: &[Vec<u8>], index: &Index) -> Result<(), NamingError> {
    let counts = gap_bucket_counts(&index.gaps, bucket_bits(entries.len()))?;
    let lens = counts.iter().map(|&n| gap_bucket_bytes(n)).collect::<Result<Vec<_>, _>>()?;
    packed_shape(lens.into_iter())?;
    header_rows(entries)?;
    packed_shape(sidecars(entries).map(<[u8]>::len))?;
    Ok(())
}

struct Table {
    layer: BsgsSubringServerLayer,
    weight: IntWeight,
    mask: BsgsPublicMask,
    width: usize,
    /// Of a packed table: where each item lies. Empty for the header table.
    spans: Vec<(usize, usize)>,
}

impl Table {
    fn build(
        cfg: &BsgsSubringConfig,
        crs: &[u8; 32],
        id: u64,
        name: &str,
        rows: &[Vec<u8>],
        spans: Vec<(usize, usize)>,
    ) -> Result<Self, NamingError> {
        let (weight, width) = encode_rows_to_int_weight(name, rows)?;
        let (layer, mask) = BsgsSubringServerLayer::setup(cfg, crs, id, &weight)?;
        Ok(Self {
            layer,
            weight,
            mask,
            width,
            spans,
        })
    }

    fn private(self, entropy: &SeedSource<'_>) -> Result<VerifierTable, NamingError> {
        let sketch = self.layer.build_sketch(&self.weight, entropy, VPIR_ACTIVE_PROBES)?;
        Ok(VerifierTable {
            params: self.layer.public,
            mask: self.mask,
            width: self.width,
            spans: self.spans,
            sketch,
        })
    }
}

pub(crate) type Queries = [BsgsSubringBatchQuery; 3];
pub(crate) type Replies = [BsgsSubringResponse; 3];

/// The serving side has only the public layer data. It receives one key and
/// one encrypted selection per layer, even for an empty directory.
pub struct VpirCompactMirror {
    tables: [Table; 3],
}

impl VpirCompactMirror {
    pub fn compile(snapshot: &VpirSnapshot) -> Result<Self, NamingError> {
        Self::compile_indexed(snapshot, &snapshot.index()?)
    }

    /// `index` is the one built from `snapshot`.
    pub(crate) fn compile_indexed(snapshot: &VpirSnapshot, index: &Index) -> Result<Self, NamingError> {
        Self::build(snapshot, index, &CONFIG)
    }

    fn build(snapshot: &VpirSnapshot, index: &Index, cfg: &BsgsSubringConfig) -> Result<Self, NamingError> {
        let crs = matrix_of(&snapshot.root.directory_scope);
        let bits = bucket_bits(snapshot.entries.len());
        let buckets = compact_gap_buckets(&index.gaps, bits)?;
        let gaps = Packed::new(buckets.iter().map(Vec::as_slice))?;
        let mut headers = vec![vec![0; COMPACT_RECORD_ROW_BYTES]; header_rows(&snapshot.entries)?];
        for (i, e) in snapshot.entries.iter().enumerate() {
            headers[i + 1].copy_from_slice(&e[..COMPACT_RECORD_ROW_BYTES]);
        }
        let blobs = Packed::new(sidecars(&snapshot.entries))?;
        let gap = EpochPirMirror::LAYER_GAP_BUCKETS;
        let slot = EpochPirMirror::LAYER_SLOT_RECORDS;
        Ok(Self {
            tables: [
                Table::build(cfg, &crs, gap, "vpir-gaps", &gaps.rows, gaps.spans)?,
                Table::build(cfg, &crs, slot, "vpir-headers", &headers, vec![])?,
                Table::build(cfg, &crs, BLOB_LAYER, "vpir-blobs", &blobs.rows, blobs.spans)?,
            ],
        })
    }

    pub(crate) fn params(&self) -> [BsgsSubringLayerParams; 3] {
        self.tables.each_ref().map(|t| t.layer.public)
    }

    pub(crate) fn respond(&self, key: &BsgsSubringKskUpload, queries: &Queries) -> Result<Replies, NamingError> {
        self.respond_staged(&self.stage(key)?, queries)
    }

    pub(crate) fn stage(&self, key: &BsgsSubringKskUpload) -> Result<[BsgsPrestagedMasks; 3], NamingError> {
        let [gap, header, blob] = &self.tables;
        Ok([gap.layer.prestage_ksk(key)?, header.layer.prestage_ksk(key)?, blob.layer.prestage_ksk(key)?])
    }

    pub(crate) fn respond_staged(
        &self,
        masks: &[BsgsPrestagedMasks; 3],
        queries: &Queries,
    ) -> Result<Replies, NamingError> {
        let answer = |i: usize| -> Result<_, NamingError> {
            let t = &self.tables[i];
            if queries[i].active_rows != READ_ROWS[i] {
                return Err(BAD);
            }
            Ok(t.layer.respond_slice(&t.weight, &queries[i], &masks[i])?)
        };
        Ok([answer(0)?, answer(1)?, answer(2)?])
    }

    pub fn record_matrix_bytes(&self) -> usize {
        self.tables[1].weight.w.len()
    }
    pub fn gap_matrix_bytes(&self) -> usize {
        self.tables[0].weight.w.len()
    }
    pub fn sidecar_matrix_bytes(&self) -> usize {
        self.tables[2].weight.w.len()
    }
}

/// No serialization, debug representation, cloning or access to the
/// projections. BsgsSubringSketch erases its seed and projection buffers on drop.
struct VerifierTable {
    params: BsgsSubringLayerParams,
    mask: BsgsPublicMask,
    width: usize,
    spans: Vec<(usize, usize)>,
    sketch: BsgsSubringSketch,
}

impl VerifierTable {
    /// The first of the rows that hold item `i` of a packed table.
    fn row_of(&self, i: usize) -> Result<usize, NamingError> {
        Ok(self.spans.get(i).ok_or(BAD)?.0 / self.width)
    }

    /// Item `i` out of the rows read for it.
    fn item<'a>(&self, i: usize, rows: &'a [u8]) -> Result<&'a [u8], NamingError> {
        let &(at, len) = self.spans.get(i).ok_or(BAD)?;
        let start = at % self.width;
        rows.get(start..start + len).ok_or(BAD)
    }
}

pub struct VpirClientVerifierState {
    session: BsgsSubringSession,
    tables: [VerifierTable; 3],
    root: DirectoryRoot,
    context: EpochContext,
    index: Index,
    next: usize,
}

pub(crate) struct Pending {
    key: Digest50,
    bucket: usize,
    slot: usize,
    queries: [BsgsSubringPending; 3],
}

pub(crate) enum Verified {
    Missing(CompactGapItem),
    Row(CompactRecordHeaderRow, Vec<u8>),
}

impl VpirClientVerifierState {
    /// `index` is the one built from `snapshot`, and the caller has compared
    /// the snapshot's root and `index.state` with its pins.
    pub(crate) fn with_index(snapshot: &VpirSnapshot, index: Index, random: &[u8; 32]) -> Result<Self, NamingError> {
        // The WASM worker supplies fresh platform CSPRNG bytes. Drawn labels
        // separate the session from the sketches, which also absorb the layer.
        #[cfg(target_arch = "wasm32")]
        let entropy = SeedSource::Drawn(random);
        #[cfg(not(target_arch = "wasm32"))]
        let entropy = {
            let _ = random;
            SeedSource::OsEntropy
        };
        Self::assemble(snapshot, index, &CONFIG, &entropy)
    }

    fn setup(
        snapshot: &VpirSnapshot,
        trusted_root: &DirectoryRoot,
        trusted_dir_state_commit: &Digest50,
        cfg: &BsgsSubringConfig,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        let index = snapshot.rebuild(trusted_root)?;
        if index.state != *trusted_dir_state_commit {
            return Err(NamingError::StaleDirectory);
        }
        Self::assemble(snapshot, index, cfg, entropy)
    }

    fn assemble(
        snapshot: &VpirSnapshot,
        index: Index,
        cfg: &BsgsSubringConfig,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        let [gap, header, blob] = VpirCompactMirror::build(snapshot, &index, cfg)?.tables;
        let tables = [gap.private(entropy)?, header.private(entropy)?, blob.private(entropy)?];
        let session = BsgsSubringSession::new(cfg, &matrix_of(&snapshot.root.directory_scope), entropy)?;
        Ok(Self {
            root: snapshot.root,
            context: snapshot.context,
            session,
            tables,
            index,
            next: 0,
        })
    }

    pub(crate) fn ksk(&self) -> &BsgsSubringKskUpload {
        self.session.ksk()
    }
    pub(crate) fn params(&self) -> [BsgsSubringLayerParams; 3] {
        self.tables.each_ref().map(|t| t.params)
    }

    pub(crate) fn begin(&mut self, key: Digest50) -> Result<(Queries, Pending), NamingError> {
        if key == KEY_MIN || key == KEY_MAX {
            return Err(BAD);
        }
        let bucket = bucket_of_name_key(&key, bucket_bits(self.index.slots.len()))?;
        let slot = self.index.slots.get(&key).copied().unwrap_or(0);
        // Each table is asked for READ_ROWS consecutive rows from `row`, in
        // as many of its layer's time slots.
        let select = |i: usize, row: usize| -> Result<_, NamingError> {
            let (p, rows) = (&self.tables[i].params, READ_ROWS[i]);
            if row >= p.k || rows > p.k {
                return Err(BAD);
            }
            let mut x = vec![0i8; rows * p.k];
            for j in 0..rows {
                x[j * p.k + (row + j) % p.k] = 1;
            }
            Ok(self.session.query_slice(p, &x, rows * self.next, rows)?)
        };
        let (g, pg) = select(0, self.tables[0].row_of(bucket)?)?;
        let (r, pr) = select(1, slot)?;
        let (b, pb) = select(2, self.tables[2].row_of(slot)?)?;
        self.next += 1;
        Ok((
            [g, r, b],
            Pending {
                key,
                bucket,
                slot,
                queries: [pg, pr, pb],
            },
        ))
    }

    pub(crate) fn finish(&self, pending: Pending, replies: Replies) -> Result<Verified, NamingError> {
        let Pending {
            key,
            bucket,
            slot,
            queries: [pg, pr, pb],
        } = pending;
        let read = |i: usize, q| -> Result<Vec<u8>, NamingError> {
            let t = &self.tables[i];
            // The engine checks session identity, layer, mask, ciphertext
            // copied into q and this session's KSK before reading v.
            let clear = self
                .session
                .verify_and_decrypt_slice(q, &t.params, &replies[i], &t.mask, &t.sketch)
                .map_err(NamingError::PirSketchRejected)?;
            if clear.len() != READ_ROWS[i] * t.params.n_cols {
                return Err(BAD);
            }
            let used = (t.width * 8) % 7;
            let mut out = Vec::with_capacity(READ_ROWS[i] * t.width);
            for row in clear.chunks_exact(t.params.n_cols) {
                if used != 0 && (row.last().ok_or(BAD)? + 64) >> used != 0 {
                    return Err(BAD);
                }
                out.extend(decode_pir_row_bytes(row, t.width)?);
            }
            Ok(out)
        };
        let bucket_rows = read(0, pg)?;
        let header = read(1, pr)?;
        let blob_rows = read(2, pb)?;
        // The rest of the rows read belongs to other buckets and records.
        // The sketches have checked it against the reader's own tables.
        let item = open_gap(self.tables[0].item(bucket, &bucket_rows)?, &self.index.gaps, &self.root, &key)?;
        let h = CompactRecordHeaderRow::from_bytes(&header)?;
        let blob = self.tables[2].item(slot, &blob_rows)?;
        if tshake32(&[&header]) != self.index.headers[slot] {
            return Err(BAD);
        }
        if slot == 0 {
            if item.leaf.lo == key || h != CompactRecordHeaderRow::empty() || !blob.is_empty() {
                return Err(BAD);
            }
            return Ok(Verified::Missing(item));
        }
        if item.leaf.lo != key || item.slot_idx != slot as u64 || h.name_key != key {
            return Err(BAD);
        }
        let (leaf, _) = h.leaf(item.slot_idx, blob)?;
        let path = self.index.records.merkle_path(item.slot_idx);
        if merkle_root_from_path(leaf, item.slot_idx, &path) != self.root.record_root {
            return Err(BAD);
        }
        Ok(Verified::Row(h, blob.to_vec()))
    }
}

fn open_gap(
    bytes: &[u8],
    gaps: &SortedGapTree,
    root: &DirectoryRoot,
    key: &Digest50,
) -> Result<CompactGapItem, NamingError> {
    let count = u32::from_le_bytes(bytes.get(..4).ok_or(BAD)?.try_into().unwrap()) as usize;
    let len = count.checked_mul(COMPACT_GAP_ITEM_BYTES).ok_or(BAD)?;
    let (items, padding) = bytes[4..].split_at_checked(len).ok_or(BAD)?;
    if padding.iter().any(|&b| b != 0) {
        return Err(BAD);
    }
    let mut found = None;
    let mut last = None;
    for chunk in items.chunks_exact(COMPACT_GAP_ITEM_BYTES) {
        let item = CompactGapItem::decode(chunk)?;
        if item.slot_idx >= root.next_free_idx
            || last.is_some_and(|i| i >= item.slot_idx)
            || item.leaf != gaps.leaf(item.slot_idx)
        {
            return Err(BAD);
        }
        last = Some(item.slot_idx);
        if cmp_digest50(&item.leaf.lo, key) != Ordering::Greater && cmp_digest50(key, &item.leaf.hi) == Ordering::Less {
            if found.is_some() {
                return Err(BAD);
            }
            found = Some(item);
        }
    }
    let item = found.ok_or(BAD)?;
    if merkle_root_from_path(item.leaf.hash(), item.slot_idx, &gaps.merkle_path(item.slot_idx)) != root.gap_root {
        return Err(BAD);
    }
    Ok(item)
}

/// A client is tied to a single authenticated snapshot. Any error consumes
/// the session and all three sketches, including framing and AEAD errors.
pub struct VpirActiveClient {
    state: Option<VpirClientVerifierState>,
    reads: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum VpirLookupOutcome {
    Found {
        slot_idx: u64,
        name_key: Digest50,
        owner_auth_root: [u8; 32],
        record: NamingRecord,
    },
    Living {
        slot_idx: u64,
        name_key: Digest50,
        record: LivingPrincipalRecord,
    },
    NotFound {
        slot_idx: u64,
        enclosing_gap: GapLeaf,
    },
}

/// Credentials are selected before querying. Public names require the
/// committee pinned in the authenticated snapshot.
pub struct ToprfLookup<'a> {
    pub params: &'a ToprfPublicParams,
    pub seats: &'a [&'a ToprfSeat],
    pub admission: &'a mut RateTokenAdmission,
    pub token: RateToken,
}

impl VpirActiveClient {
    #[cfg(not(target_arch = "wasm32"))]
    pub fn new(
        snapshot: &VpirSnapshot,
        trusted_root: &DirectoryRoot,
        trusted_dir_state_commit: &Digest50,
    ) -> Result<Self, NamingError> {
        let state = VpirClientVerifierState::setup(
            snapshot,
            trusted_root,
            trusted_dir_state_commit,
            &CONFIG,
            &SeedSource::OsEntropy,
        )?;
        Ok(Self {
            state: Some(state),
            reads: 0,
        })
    }

    pub fn sk_reads(&self) -> u64 {
        self.reads
    }
    pub fn is_retired(&self) -> bool {
        self.state.is_none()
    }

    fn run(
        &mut self,
        root: &DirectoryRoot,
        commit: &Digest50,
        lookup: impl FnOnce(&mut VpirClientVerifierState) -> Result<VpirLookupOutcome, NamingError>,
    ) -> Result<VpirLookupOutcome, NamingError> {
        let mut state = self.state.take().ok_or(NamingError::StaleDirectory)?;
        if state.root != *root || state.index.state != *commit {
            return Err(NamingError::StaleDirectory);
        }
        let result = lookup(&mut state);
        self.reads = state.session.sk_reads();
        if result.is_ok() {
            self.state = Some(state);
        }
        result
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub fn lookup_mode(
        &mut self,
        mirror: &VpirCompactMirror,
        trusted_root: &DirectoryRoot,
        trusted_dir_state_commit: &Digest50,
        locator: &NameLocator,
        committee: Option<ToprfLookup<'_>>,
    ) -> Result<VpirLookupOutcome, NamingError> {
        self.run(trusted_root, trusted_dir_state_commit, |s| {
            let (name_key, k) = match (locator.requires_toprf(), committee) {
                (false, None) => locator.derive_zero_committee_keys()?,
                (true, Some(c)) => {
                    // Parameters are checked when they are built: here only that they are the pinned ones.
                    if *c.params.key_commit() != s.context.toprf_key_commit {
                        return Err(BAD);
                    }
                    let seed = Zeroizing::new(SeedSource::OsEntropy.draw(b"DRGVPIR/blind"));
                    locator.derive_keys_with_toprf(c.params, c.seats, c.admission, c.token, &seed)
                        .map_err(|_| NamingError::InvalidScopeMode("TOPRF evaluation failed"))?
                }
                _ => return Err(NamingError::InvalidScopeMode("wrong locator credentials")),
            };
            let (q, pending) = s.begin(name_key)?;
            match s.finish(pending, mirror.respond(s.ksk(), &q)?)? {
                Verified::Missing(item) => Ok(missing(item)),
                Verified::Row(h, blob) => {
                    if h.mode_tag != locator.mode_tag()
                        || h.lease_expiry < s.root.epoch
                        || (h.mode_tag == 2 && h.lease_expiry <= s.root.current_slot)
                        || matches!(locator, NameLocator::ScopedPublic {owner_root, ..} if *owner_root != h.owner_principal_commit)
                    {
                        return Err(BAD);
                    }
                    let record = h.open_living(&blob, &k, &s.root.directory_scope)?;
                    Ok(VpirLookupOutcome::Living { slot_idx: h.slot_idx, name_key, record })
                }
            }
        })
    }

    /// Read an existing scoped invoice. Its original sealing format predates
    /// slot AD, so the slot binding here is the native Merkle leaf. No v1
    /// public label can reach this compatibility reader. The relying party
    /// checks the returned lease against its payment era, which is distinct
    /// from the snapshot epoch.
    pub fn lookup_scoped(
        &mut self,
        mirror: &VpirCompactMirror,
        trusted_root: &DirectoryRoot,
        trusted_dir_state_commit: &Digest50,
        mode: &NamingScopeMode,
        reader: Option<&[u8; MLKEM1024_DK_BYTES]>,
    ) -> Result<VpirLookupOutcome, NamingError> {
        self.run(trusted_root, trusted_dir_state_commit, |s| {
            let name_key = match mode {
                NamingScopeMode::ScopedSecret { secret_salt, label } => {
                    crate::derive_scoped_secret_name_key(secret_salt, label)?
                }
                NamingScopeMode::ScopedPublic { owner_root, label } => {
                    crate::derive_scoped_public_name_key(owner_root, label)?
                }
                _ => return Err(NamingError::InvalidScopeMode("public locators require TOPRF")),
            };
            let (q, pending) = s.begin(name_key)?;
            let (h, blob) = match s.finish(pending, mirror.respond(s.ksk(), &q)?)? {
                Verified::Missing(item) => return Ok(missing(item)),
                Verified::Row(h, blob) => (h, blob),
            };
            let entry = h.legacy_entry(&blob)?;
            let scope = &trusted_root.directory_scope;
            let owner = &entry.owner_auth_root;
            let record = match mode {
                NamingScopeMode::ScopedSecret { secret_salt, label } if h.mode_tag == 0 => entry
                    .sealed_record
                    .open_for_scoped_secret(secret_salt, label, scope, owner, entry.lease_era, entry.record_seq)?,
                NamingScopeMode::ScopedPublic { owner_root, label } if h.mode_tag == 1 => {
                    entry.sealed_record.open_with_reader_dk(
                        owner_root,
                        label,
                        scope,
                        owner,
                        entry.lease_era,
                        entry.record_seq,
                        reader.ok_or(NamingError::AeadAuthFailed)?,
                        blob[SEALED_RECORD_WIRE_BYTES..].try_into().map_err(|_| BAD)?,
                    )?
                }
                _ => return Err(BAD),
            };
            if !ct_eq_32(
                &name_controller(scope, &name_key, &record.owner_cap_commit),
                &entry.controller,
            ) {
                return Err(NamingError::ControllerMismatch);
            }
            Ok(VpirLookupOutcome::Found {
                slot_idx: h.slot_idx,
                name_key,
                owner_auth_root: *owner,
                record,
            })
        })
    }
}

fn missing(item: CompactGapItem) -> VpirLookupOutcome {
    VpirLookupOutcome::NotFound {
        slot_idx: item.slot_idx,
        enclosing_gap: item.leaf,
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::living::RoutedCapSlot;
    use crate::toprf::ToprfCommitteeSetup;
    use dark_pouw::stream_reinspire::{StreamReject, Q_STREAM};

    use crate::{derive_owner_auth_root, gap_bucket_rows, record_rows};
    use dregg_onion::hornet::AffineSurbMode;
    use panzk_passkey::prf_custody::FaceIdPrfCustody;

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
    fn v1_account_projection_preserves_the_sealed_native_record() {
        let mut dir = ObliviousDirectory::new(SCOPE, 8, 16).unwrap();
        let (custody, owner) = make_test_custody(4);
        let mut record = make_test_naming_record(&custody, 5);
        record.lease_era = 0;
        let key = [17; 50];
        let sealed =
            SealedNamingRecord::seal_with_key_and_nonce(&key, &[2; 32], &SCOPE, &owner, &record, [3; 24]).unwrap();
        let slot = dir
            .insert_authenticated_entry(key, [0; 32], owner, 0, 0, sealed.clone(), [7; 32])
            .unwrap();
        let root = dir.finalize_epoch(5).unwrap();
        let snap = VpirSnapshot::from_v1_directory(&dir, [9; 50]).unwrap();
        let raw = snap.account_preimage().unwrap();
        assert_eq!(snap.root, root);
        assert_eq!(snap.dir_state_commit().unwrap(), tshake50(&[&raw]));
        let dig = CapabilityBlobStore::compute_digest(&sealed.to_bytes());
        let mut expected_rec = SparseTree400::new(KEY_MIN);
        expected_rec.set_leaf(
            1,
            directory_entry_leaf(&key, 2, 1, &owner, &sealed.ct_digest(), &dig, u64::MAX),
        );
        assert_eq!(&raw[15..65], &lift_gap_root_to_depth32(root.gap_root, root.depth));
        assert_eq!(&raw[65..115], &expected_rec.root());
        assert_eq!(&raw[115..165], &KEY_MIN);
        assert_eq!(&raw[165..215], &[9; 50]);
        assert_eq!(&raw[215..273], &[0; 58]);
        assert_eq!(&raw[273..281], &root.epoch.to_le_bytes());
        assert_eq!(&raw[381..389], &root.current_slot.to_le_bytes());
        assert_eq!(&raw[389..], &16u64.to_le_bytes());
        let mut account = raw;
        account[281..331].copy_from_slice(&[22; 50]);
        let imported = VpirSnapshot::from_v1_account(&dir, &account).unwrap();
        assert_eq!(imported.account_preimage().unwrap(), account);
        assert_ne!(imported.dir_state_commit().unwrap(), snap.dir_state_commit().unwrap());
        let (h, blob) = split_entry(&snap.entries[0]).unwrap();
        assert_eq!((h.record_seq, h.lease_expiry), (0, 0));
        assert_eq!(h.legacy_entry(blob).unwrap(), *dir.entry_at_slot(slot).unwrap());
    }

    #[test]
    fn scoped_records_open_only_with_the_committed_sidecars() {
        let scope = tshake32(&[b"TEST/VPIR-COMPACT-DIET"]);
        let mut dir = ObliviousDirectory::new(scope, 16, 16).unwrap();

        let (c1, own1) = make_test_custody(1);
        let (c2, own2) = make_test_custody(2);
        let reader = dsig_realcrypto::mlkem1024::MlKem1024DecapsKey::keygen_from_seed(&[0x55; 32], &[0x56; 32]);
        let rec1 = make_test_naming_record(&c1, 0xA1);
        let rec2 = make_test_naming_record(&c2, 0xB2);

        let mode_secret = NamingScopeMode::ScopedSecret {
            secret_salt: [0x44; 32],
            label: "alice-drop".to_string(),
        };
        dir.register_scoped_secret(&[0x44; 32], "alice-drop", own1, &rec1, [0x01; 32])
            .unwrap();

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

        let ctx = EpochContext {
            queue_head: KEY_MIN,
            toprf_key_commit: KEY_MIN,
            batch_seq: 0,
        };
        let s = VpirSnapshot::from_directory(&dir, ctx).unwrap();
        let state = s.dir_state_commit().unwrap();
        let (mirror, mut client) = pair(&s);
        // These ratios cover the first two tables only. Sidecars cost a third scan.
        let old_records = encode_rows_to_int_weight("records", &record_rows(&dir)).unwrap().0;
        let buckets = gap_bucket_rows(dir.gap_tree(), bucket_bits(dir.registered_count())).unwrap();
        let old_gaps = encode_rows_to_int_weight("gaps", &buckets).unwrap().0;
        assert!(mirror.record_matrix_bytes() * 6 <= old_records.w.len());
        assert!(mirror.gap_matrix_bytes() * 6 <= old_gaps.w.len());
        let first = client
            .lookup_scoped(&mirror, &s.root, &state, &mode_secret, None)
            .unwrap();
        assert!(matches!(first,VpirLookupOutcome::Found {record,..} if record == rec1));
        let second = client
            .lookup_scoped(&mirror, &s.root, &state, &mode_pub, Some(&reader.to_bytes()))
            .unwrap();
        assert!(matches!(second,VpirLookupOutcome::Found {record,..} if record == rec2));

        let mut changed = s.clone();
        let (header, blob) = changed.entries[1].split_at_mut(COMPACT_RECORD_ROW_BYTES);
        *blob.last_mut().unwrap() ^= 1;
        let mut h = CompactRecordHeaderRow::from_bytes(header).unwrap();
        h.blob_digest = CapabilityBlobStore::compute_digest(blob);
        header.copy_from_slice(&h.to_bytes());
        assert_ne!(changed.dir_state_commit().unwrap(), state);
        assert!(VpirActiveClient::new(&changed, &s.root, &state).is_err());
    }

    const SCOPE: [u8; 32] = [52; 32];

    fn locator(i: u8) -> NameLocator {
        NameLocator::ScopedSecret {
            salt256: [i; 32],
            path: "desk".into(),
        }
    }

    fn record(rich: bool) -> LivingPrincipalRecord {
        LivingPrincipalRecord {
            record_seq: 1,
            principal_pin: [3; 32],
            edge_label: None,
            slots: if rich {
                vec![RoutedCapSlot::ShieldedPay {
                    address: Box::new(crate::PaymentAddress([1; dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES])),
                    fmd_detect_tag: [5; 32],
                    pool_home: [8; 32],
                }]
            } else {
                vec![]
            },
        }
    }

    pub(crate) fn snapshot() -> VpirSnapshot {
        let entries = [1, 2].map(|i| {
            let (key, k) = locator(i).derive_zero_committee_keys().unwrap();
            seal_living_record(&k, &SCOPE, &key, 0, u64::from(i - 1), 7, &record(i == 2), [i; 24]).unwrap()
        });
        let ctx = EpochContext {
            queue_head: KEY_MIN,
            toprf_key_commit: KEY_MIN,
            batch_seq: 1,
        };
        VpirSnapshot::living(SCOPE, 2, ctx, entries.into()).unwrap()
    }

    #[test]
    fn short_openings_authenticate_gap_record_sidecar_and_account() {
        let s = snapshot();
        let served = s.clone().into_openings().unwrap();
        let raw = served.preimage();
        let pin = s.dir_state_commit().unwrap();
        let reader = ShortReader::new(raw, &pin, &s.root).unwrap();
        let mut wrong = *raw;
        wrong[17] ^= 1;
        assert!(ShortReader::new(&wrong, &pin, &s.root).is_err());
        for i in [0, 1, 2] {
            let key = locator(i + 1).derive_zero_committee_keys().unwrap().0;
            let answer = served.answer(&key).unwrap();
            let expected = s.entries.get(i as usize).map(Vec::as_slice);
            assert_eq!(reader.verify(&key, &answer).unwrap(), expected);
            for at in [0, 8, 108, 1707, answer.len() - 1] {
                let mut changed = answer.clone();
                changed[at] ^= 1;
                assert!(reader.verify(&key, &changed).is_err());
            }
            assert!(reader.verify(&key, &answer[1..]).is_err());
            let mut longer = answer;
            longer.push(0);
            assert!(reader.verify(&key, &longer).is_err());
        }
    }

    fn pair(s: &VpirSnapshot) -> (VpirCompactMirror, VpirActiveClient) {
        let cfg = BsgsSubringConfig::insecure_test(128, 16, 4, 4).unwrap();
        let state =
            VpirClientVerifierState::setup(s, &s.root, &s.dir_state_commit().unwrap(), &cfg, &SeedSource::OsEntropy)
                .unwrap();
        let mirror = VpirCompactMirror::build(s, &state.index, &cfg).unwrap();
        (
            mirror,
            VpirActiveClient {
                state: Some(state),
                reads: 0,
            },
        )
    }

    #[test]
    fn expiry_preserves_the_signed_slot_and_account_opening() {
        let mut s = snapshot();
        // Entry 0: a GlobalHandle whose lease (slot 5) has expired by current_slot = 6.
        // Under E4 read-time expiry, it remains in gap_tree, rec_tree, and s.entries so
        // slot indices never shift, while lookup refuses it once current_slot >= lease_expiry.
        let expired_global = {
            let mut key = [0u8; 50];
            key[49] = 9;
            let k = [0x44u8; 32];
            seal_living_record(&k, &SCOPE, &key, 2, 0, 5, &record(false), [9; 24]).unwrap()
        };
        let remaining = s.entries.pop().unwrap();
        let (h0, _) = split_entry(&expired_global).unwrap();
        let (h1, _) = split_entry(&remaining).unwrap();
        assert_eq!((h0.slot_idx, h1.slot_idx), (0, 1));
        let mut expected_gaps = SortedGapTree::new(32).unwrap();
        expected_gaps.apply_batch(&[h0.name_key, h1.name_key]).unwrap();
        let mut expected_recs = SparseTree400::new(KEY_MIN);
        expected_recs.set_leaf(
            1,
            directory_entry_leaf(
                &h0.name_key,
                2,
                1,
                &h0.owner_principal_commit,
                &crate::sha256(&expired_global),
                &h0.blob_digest,
                5,
            ),
        );
        expected_recs.set_leaf(
            2,
            directory_entry_leaf(
                &h1.name_key,
                0,
                1,
                &h1.owner_principal_commit,
                &crate::sha256(&remaining),
                &h1.blob_digest,
                7,
            ),
        );
        let mut raw = b"DRGDIR/STATE/v3".to_vec();
        raw.extend(expected_gaps.root());
        raw.extend(expected_recs.root());
        raw.extend(KEY_MIN);
        raw.extend([22; 50]);
        raw.extend(KEY_MIN);
        raw.extend(2u64.to_le_bytes());
        raw.extend(5u64.to_le_bytes());
        raw.extend([33; 50]);
        raw.extend([44; 50]);
        raw.extend(6u64.to_le_bytes());
        raw.extend(16u64.to_le_bytes());
        let mut preimage: DirectoryPreimage = raw.try_into().unwrap();
        let s = VpirSnapshot::from_account(SCOPE, &preimage, vec![expired_global, remaining]).unwrap();
        let server = crate::remote::active::RecordServer::from_account(SCOPE, &preimage, None, &s.entries).unwrap();
        let descriptor = &server.descriptor;
        let described = crate::remote::active::RecordServer::describe(SCOPE, &preimage, None, &s.entries).unwrap();
        assert_eq!((&described.descriptor, described.root, described.state), (descriptor, s.root, tshake50(&[&preimage])));
        let records = crate::remote::active::Records::read(descriptor, &crate::sha256(descriptor), &SCOPE).unwrap();
        assert_eq!(*records.root(), s.root);
        assert!(records.matches_account(&tshake50(&[&preimage])));
        assert_eq!(s.root.current_slot, 6);
        for i in [281, 331, 381, 389] {
            let mut altered = preimage;
            altered[i] ^= 1;
            assert!(!records.matches_account(&tshake50(&[&altered])));
            let fake = VpirSnapshot::from_account(SCOPE, &altered, s.entries.clone()).unwrap();
            assert!(VpirActiveClient::new(&fake, &s.root, &tshake50(&[&preimage])).is_err());
        }
        let (mirror, mut client) = pair(&s);
        let commit = tshake50(&[&preimage]);
        // Non-global record at slot_idx = 1 still resolves cleanly even though slot_idx = 0 expired.
        let got = client
            .lookup_mode(&mirror, &s.root, &commit, &locator(2), None)
            .unwrap();
        assert!(matches!(got,VpirLookupOutcome::Living {slot_idx: 1, record: r, ..} if r == record(true)));
        // Dropping the expired entry from the snapshot breaks the DRGDIR/STATE/v3 commitment check.
        assert!(VpirSnapshot::from_account(SCOPE, &preimage, vec![s.entries[1].clone()]).is_err());
        for i in [15, 65, 115] {
            preimage[i] ^= 1;
            assert!(VpirSnapshot::from_account(SCOPE, &preimage, s.entries.clone()).is_err());
            preimage[i] ^= 1;
        }
    }

    #[test]
    fn snapshot_roots_and_canonical_rows_before_query() {
        let s = snapshot();
        let commit = s.dir_state_commit().unwrap();
        assert_eq!(s.entries[0].len(), COMPACT_RECORD_ROW_BYTES);
        assert!(s.entries[1].len() > COMPACT_RECORD_ROW_BYTES);
        for (row, byte) in [(0, 0), (0, 1), (0, 2), (0, 4), (0, 12), (0, 339), (1, 110), (1, 340)] {
            let mut bad = s.clone();
            bad.entries[row][byte] ^= 1;
            assert!(VpirActiveClient::new(&bad, &s.root, &commit).is_err());
        }
        let mut changed = s.clone();
        changed.context.batch_seq += 1;
        assert!(VpirActiveClient::new(&changed, &s.root, &commit).is_err());
        for which in 0..2 {
            let r = &s.root;
            let forged = DirectoryRoot::of_parts(
                SCOPE,
                32,
                if which == 0 { KEY_MIN } else { r.gap_root },
                r.next_free_idx,
                if which == 1 { KEY_MIN } else { r.record_root },
                r.forced_queue_root,
                r.epoch,
                r.current_slot,
            );
            let bad = VpirSnapshot {
                root: forged,
                ..s.clone()
            };
            assert!(VpirActiveClient::new(&bad, &forged, &commit).is_err());
        }
        let (mut h, blob) = split_entry(&s.entries[0]).unwrap();
        let (_, k) = locator(1).derive_zero_committee_keys().unwrap();
        h.slot_idx += 1;
        assert_eq!(h.open_living(blob, &k, &SCOPE), Err(NamingError::AeadAuthFailed));
        let mut gap = vec![0; COMPACT_GAP_ITEM_BYTES];
        assert!(CompactGapItem::decode(&gap).is_err());
        gap[8] = 1;
        assert!(CompactGapItem::decode(&gap).is_err());
    }

    #[test]
    fn one_transcript_shape_and_private_verification_for_every_outcome() {
        let s = snapshot();
        let (mirror, mut client) = pair(&s);
        let commit = s.dir_state_commit().unwrap();
        let mut shape = None;
        for i in [3, 1, 2] {
            let (key, _) = locator(i).derive_zero_committee_keys().unwrap();
            let state = client.state.as_mut().unwrap();
            let (q, pending) = state.begin(key).unwrap();
            let a = mirror.respond(state.ksk(), &q).unwrap();
            let current = (
                q.each_ref().map(|q| (q.layer, q.active_rows, q.wire_bytes())),
                a.each_ref().map(|r| (r.active_rows, r.b_star.len())),
            );
            assert_eq!(*shape.get_or_insert(current), current);
            let got = state.finish(pending, a).unwrap();
            assert_eq!(matches!(got, Verified::Missing(_)), i == 3);
        }
        // Use a fresh test session to exercise the public wrapper too.
        let (mirror, mut client) = pair(&s);
        for i in [3, 1, 2] {
            let got = client
                .lookup_mode(&mirror, &s.root, &commit, &locator(i), None)
                .unwrap();
            match got {
                VpirLookupOutcome::Living { record: r, .. } => {
                    assert!(i < 3);
                    assert_eq!(r, record(i == 2));
                }
                VpirLookupOutcome::NotFound { .. } => assert_eq!(i, 3),
                _ => panic!("wrong record kind"),
            }
        }
        assert_eq!(client.sk_reads(), 9);
        assert!(client
            .lookup_mode(&mirror, &s.root, &KEY_MIN, &locator(1), None)
            .is_err());
        assert!(client.is_retired());
    }

    #[test]
    fn one_long_sidecar_adds_its_own_bytes_to_the_tables() {
        let cells = |(width, rows): (usize, usize)| rows * (width * 8).div_ceil(7);
        let (small, long, names) = (192usize, MAX_LIVING_RECORD_BYTES + 64, 100_000usize);
        let many = || core::iter::repeat(small).take(names);
        let before = packed_shape(many()).unwrap();
        let after = packed_shape(many().chain([long])).unwrap();
        assert_eq!((before.0, after.0), (small, long));
        // Rows of the longest sidecar's width for every record do not fit a matrix.
        assert!(check_size(names + 1, 4 + long).is_err());
        // Packed, the longest sidecar costs what it holds and less than two rows of slack.
        assert!(cells(after) <= cells(before) + 2 * cells((long, 1)));
        // The sidecar table is full by the bytes it holds, whatever the longest is:
        // as many records again fit beside one of 16 KB.
        assert!(packed_shape(many().chain(many()).chain([long])).is_ok());
        assert!(packed_shape(core::iter::repeat(long).take(4_000)).is_err());
        // A bucket of gaps is an item of the first table in the same way.
        let buckets = || core::iter::repeat(4 + COMPACT_GAP_ITEM_BYTES).take(1 << 16);
        let skewed = packed_shape(buckets().chain([4 + 200 * COMPACT_GAP_ITEM_BYTES])).unwrap();
        assert!(cells(skewed) <= cells(packed_shape(buckets()).unwrap()) + 2 * cells((skewed.0, 1)));

        // Three records: no sidecar, one slot, sixty-four slots. Every lookup, and a
        // miss, sends and receives the same frames and opens its own record.
        let wide = LivingPrincipalRecord {
            slots: (0..64)
                .map(|chain_id| RoutedCapSlot::ExternalChainVoucher {
                    chain_id,
                    scheme_tag: 1,
                    external_addr: [7; 32],
                    vk_digest: [9; 32],
                })
                .collect(),
            ..record(false)
        };
        let records = [record(false), record(true), wide];
        let entries: Vec<_> = (1..=3u8)
            .map(|i| {
                let (key, k) = locator(i).derive_zero_committee_keys().unwrap();
                let r = &records[usize::from(i) - 1];
                seal_living_record(&k, &SCOPE, &key, 0, u64::from(i - 1), 7, r, [i; 24]).unwrap()
            })
            .collect();
        let lens: Vec<_> = entries.iter().map(|e| e.len() - COMPACT_RECORD_ROW_BYTES).collect();
        let sidecar = |i: usize| lens[i];
        assert!(sidecar(0) == 0 && sidecar(1) > 1_584 && sidecar(2) > 4_000);
        let ctx = EpochContext {
            queue_head: KEY_MIN,
            toprf_key_commit: KEY_MIN,
            batch_seq: 1,
        };
        let s = VpirSnapshot::living(SCOPE, 2, ctx, entries).unwrap();
        let (mirror, mut client) = pair(&s);
        let state = client.state.as_ref().unwrap();
        let blobs = &state.tables[2];
        assert_eq!(blobs.width, sidecar(2));
        assert_eq!(blobs.spans, [(0, 0), (0, 0), (0, sidecar(1)), (sidecar(1), sidecar(2))]);
        assert_eq!(blobs.params.k, SPAN_ROWS);
        assert!(account_shape(SCOPE, &s.account_preimage().unwrap(), &s.entries).is_ok_and(|a| a.root == s.root));
        let mut shape = None;
        for i in [4u8, 3, 1, 2] {
            let (key, _) = locator(i).derive_zero_committee_keys().unwrap();
            let state = client.state.as_mut().unwrap();
            let (q, pending) = state.begin(key).unwrap();
            let a = mirror.respond(state.ksk(), &q).unwrap();
            let current = (
                q.each_ref().map(|q| (q.active_rows, q.wire_bytes())),
                a.each_ref().map(|r| (r.active_rows, r.b_star.len())),
            );
            assert_eq!(*shape.get_or_insert(current), current);
            assert_eq!(current.0.map(|q| q.0), READ_ROWS);
            match state.finish(pending, a).unwrap() {
                Verified::Missing(_) => assert_eq!(i, 4),
                Verified::Row(h, blob) => {
                    let (_, k) = locator(i).derive_zero_committee_keys().unwrap();
                    assert_eq!(blob.len(), sidecar(usize::from(i) - 1));
                    assert_eq!(h.open_living(&blob, &k, &SCOPE).unwrap(), records[usize::from(i) - 1]);
                }
            }
        }
        // The key's time slots are spent, two a lookup in the packed tables.
        let (key, _) = locator(1).derive_zero_committee_keys().unwrap();
        assert!(client.state.as_mut().unwrap().begin(key).is_err());
    }

    #[test]
    fn all_layers_reject_before_their_secret_read_and_retire_the_epoch() {
        let s = snapshot();
        let state = s.dir_state_commit().unwrap();
        let key = locator(2).derive_zero_committee_keys().unwrap().0;
        for layer in 0..3 {
            let (mirror, mut client) = pair(&s);
            let result = client.run(&s.root, &state, |v| {
                let (q, p) = v.begin(key)?;
                let mut replies = mirror.respond(v.ksk(), &q)?;
                replies[layer].b_star[0] = (replies[layer].b_star[0] + 1) % Q_STREAM;
                v.finish(p, replies)?;
                panic!("changed reply accepted")
            });
            assert_eq!(result, Err(NamingError::PirSketchRejected(StreamReject::Direct)));
            assert_eq!(client.sk_reads(), layer as u64);
            assert!(client.is_retired());
            assert!(client.lookup_mode(&mirror, &s.root, &state, &locator(2), None).is_err());
        }
        let (mirror, mut a) = pair(&s);
        let (_, b) = pair(&s);
        let first = a.state.as_mut().unwrap();
        let second = b.state.as_ref().unwrap();
        let (q, p) = first.begin(key).unwrap();
        let reply = mirror.respond(first.ksk(), &q).unwrap();
        assert!(matches!(
            second.finish(p, reply),
            Err(NamingError::PirSketchRejected(StreamReject::Shape))
        ));
        assert_eq!(second.session.sk_reads(), 0);
    }

    #[test]
    fn public_locators_use_the_pinned_committee_for_lookup_and_opening() {
        let setup = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[42; 32]).unwrap();
        let seats = [&setup.seats[0], &setup.seats[1]];
        let issuer = crate::toprf::RateIssuer::new([99; 32]);
        let mut admission = RateTokenAdmission::new(7, issuer.issuer_pin());
        let locators = [
            NameLocator::GlobalHandle { handle: "alice".into() },
            NameLocator::WebAttested {
                origin: "example.org".into(),
                handle: "alice".into(),
            },
        ];
        let mut entries = Vec::new();
        for (i, l) in locators.iter().enumerate() {
            let ticket = issuer.issue(7, &[0, 1], [i as u8 + 3; 32]).unwrap();
            let (key, k) = l
                .derive_keys_with_toprf(&setup.public, &seats, &mut admission, ticket, &[i as u8 + 1; 32])
                .unwrap();
            entries.push(
                seal_living_record(
                    &k,
                    &SCOPE,
                    &key,
                    l.mode_tag(),
                    i as u64,
                    10,
                    &record(false),
                    [i as u8; 24],
                )
                .unwrap(),
            );
        }
        let ctx = EpochContext {
            queue_head: KEY_MIN,
            toprf_key_commit: *setup.public.key_commit(),
            batch_seq: 0,
        };
        // Provisioning epoch 7 is committed by the committee, independently of the account clock.
        let s = VpirSnapshot::living(SCOPE, 3, ctx, entries).unwrap();
        let (mirror, mut client) = pair(&s);
        let state = s.dir_state_commit().unwrap();
        for (i, l) in locators.iter().enumerate() {
            let token = issuer.issue(7, &[0, 1], [i as u8 + 5; 32]).unwrap();
            let committee = ToprfLookup {
                params: &setup.public,
                seats: &seats,
                admission: &mut admission,
                token,
            };
            let got = client
                .lookup_mode(&mirror, &s.root, &state, l, Some(committee))
                .unwrap();
            assert!(matches!(got,VpirLookupOutcome::Living { slot_idx, .. } if slot_idx == i as u64));
        }
        assert!(client
            .lookup_mode(&mirror, &s.root, &state, &locators[0], None)
            .is_err());
    }
}

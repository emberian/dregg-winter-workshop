// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Unified protocol identity (`OperatorId`, `NodeDescriptor`, `ExecutionDomain`,
//! `TeeVendorTag`, role bitflags) and `alloc`-backed `EpochDirectory` with
//! deterministic BLAKE3 Merkle inclusion proofs and cohort diversity verification.

#[cfg(feature = "alloc")]
use alloc::collections::BTreeMap;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use crate::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use crate::error::IdError;
#[cfg(feature = "alloc")]
use crate::mlkem768;
use crate::x448::{X448Public, X448_LEN};

/// Role bitflag: streaming inference worker.
pub const ROLE_STREAM_WORKER: u16 = 1 << 0;
/// Role bitflag: droplet strip producer/relay.
pub const ROLE_DROPLET_STRIP: u16 = 1 << 1;
/// Role bitflag: share fountain holder.
pub const ROLE_FOUNTAIN_HOLDER: u16 = 1 << 2;
/// Role bitflag: share fountain king/aggregator.
pub const ROLE_FOUNTAIN_KING: u16 = 1 << 3;
/// Role bitflag: quorum custody shard.
pub const ROLE_QUORUM_SHARD: u16 = 1 << 4;
/// Role bitflag: onion circuit relay.
pub const ROLE_ONION_RELAY: u16 = 1 << 5;
/// Role bitflag: pool attester / verifier.
pub const ROLE_POOL_ATTESTER: u16 = 1 << 6;

/// Type alias for node role bitmask.
pub type NodeRole = u16;

/// Canonical 32-byte operator identity derived from `(Ed448VerifyingKey, pq_root)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OperatorId(pub [u8; 32]);

impl OperatorId {
    /// Domain separation prefix for `OperatorId::derive`.
    pub const DOMAIN_SEP: &'static [u8] = b"DRG-OP-ID-v1";

    /// Compute `BLAKE3("DRG-OP-ID-v1" || ed448_pk.0 || pq_root)`.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub fn derive(ed448_pk: &Ed448VerifyingKey, pq_root: &[u8; 32]) -> Self {
        let mut buf = [0u8; 12 + PUBLIC_KEY_LEN + 32];
        buf[..12].copy_from_slice(Self::DOMAIN_SEP);
        buf[12..12 + PUBLIC_KEY_LEN].copy_from_slice(&ed448_pk.0);
        buf[12 + PUBLIC_KEY_LEN..].copy_from_slice(pq_root);
        Self(*blake3::hash(&buf).as_bytes())
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Hardware TEE vendor tag for enclave execution domains.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TeeVendorTag {
    None = 0,
    AmdSevSnp = 1,
    IntelTdx = 2,
    AwsNitro = 3,
}

impl TeeVendorTag {
    #[inline]
    pub const fn from_u8(v: u8) -> Result<Self, IdError> {
        match v {
            0 => Ok(Self::None),
            1 => Ok(Self::AmdSevSnp),
            2 => Ok(Self::IntelTdx),
            3 => Ok(Self::AwsNitro),
            _ => Err(IdError::InvalidEncoding),
        }
    }
}

/// Diversity bucket key for `EpochDirectory::verify_cohort_diversity`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DomainBucket {
    BareMetalAsn(u32),
    EnclaveVendor(TeeVendorTag),
}

/// Execution domain metadata bound into every `NodeDescriptor`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExecutionDomain {
    BareMetal {
        asn: u32,
        operator_tag: [u8; 16],
    },
    Enclave {
        vendor: TeeVendorTag,
        measurement: [u8; 48],
        quote_digest: [u8; 32],
    },
}

impl ExecutionDomain {
    /// Fixed canonical wire length: 1-byte tag + 81-byte payload = 82 bytes.
    pub const WIRE_LEN: usize = 82;

    #[inline]
    pub const fn domain_bucket(&self) -> DomainBucket {
        match *self {
            Self::BareMetal { asn, .. } => DomainBucket::BareMetalAsn(asn),
            Self::Enclave { vendor, .. } => DomainBucket::EnclaveVendor(vendor),
        }
    }

    pub fn write_to(&self, dst: &mut [u8; Self::WIRE_LEN]) {
        dst.fill(0);
        match *self {
            Self::BareMetal { asn, operator_tag } => {
                dst[0] = 0;
                dst[1..5].copy_from_slice(&asn.to_le_bytes());
                dst[5..21].copy_from_slice(&operator_tag);
                // dst[21..82] remain strictly zero.
            }
            Self::Enclave {
                vendor,
                measurement,
                quote_digest,
            } => {
                dst[0] = 1;
                dst[1] = vendor as u8;
                dst[2..50].copy_from_slice(&measurement);
                dst[50..82].copy_from_slice(&quote_digest);
            }
        }
    }

    pub fn from_bytes(src: &[u8; Self::WIRE_LEN]) -> Result<Self, IdError> {
        match src[0] {
            0 => {
                // Canonical check: trailing padding bytes must be zero.
                if src[21..82].iter().any(|&b| b != 0) {
                    return Err(IdError::InvalidEncoding);
                }
                let asn = u32::from_le_bytes([src[1], src[2], src[3], src[4]]);
                let mut operator_tag = [0u8; 16];
                operator_tag.copy_from_slice(&src[5..21]);
                Ok(Self::BareMetal { asn, operator_tag })
            }
            1 => {
                let vendor = TeeVendorTag::from_u8(src[1])?;
                let mut measurement = [0u8; 48];
                measurement.copy_from_slice(&src[2..50]);
                let mut quote_digest = [0u8; 32];
                quote_digest.copy_from_slice(&src[50..82]);
                Ok(Self::Enclave {
                    vendor,
                    measurement,
                    quote_digest,
                })
            }
            _ => Err(IdError::InvalidEncoding),
        }
    }
}

/// Self-authenticated node identity descriptor bound to Ed448, X448, ML-KEM-768, PQ root,
/// execution domain, role flags, and epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeDescriptor {
    pub operator_id: OperatorId,
    pub ed448_pk: Ed448VerifyingKey,
    pub x448_pk: X448Public,
    pub mlkem768_ek_hash: [u8; 32],
    pub pq_root: [u8; 32],
    pub domain: ExecutionDomain,
    pub roles_mask: u16,
    pub epoch: u64,
    pub sig: Ed448Signature,
}

impl NodeDescriptor {
    /// Wire magic header (`b"DRGNODE1"`).
    pub const MAGIC: [u8; 8] = *b"DRGNODE1";
    /// Ed448 RFC 8032 context string (`b"DRGNODE1"`).
    pub const SIGN_CONTEXT: &'static [u8] = b"DRGNODE1";
    /// Length of the signed canonical body in bytes (`309 B`).
    pub const BODY_LEN: usize =
        8 + 32 + PUBLIC_KEY_LEN + X448_LEN + 32 + 32 + ExecutionDomain::WIRE_LEN + 2 + 8;
    /// Total fixed zero-alloc wire length (`423 B`).
    pub const WIRE_LEN: usize = Self::BODY_LEN + SIGNATURE_LEN;

    /// Serialize the 309-byte canonical signed body.
    pub fn signing_body(&self) -> [u8; Self::BODY_LEN] {
        let mut out = [0u8; Self::BODY_LEN];
        let mut o = 0usize;
        out[o..o + 8].copy_from_slice(&Self::MAGIC);
        o += 8;
        out[o..o + 32].copy_from_slice(&self.operator_id.0);
        o += 32;
        out[o..o + PUBLIC_KEY_LEN].copy_from_slice(&self.ed448_pk.0);
        o += PUBLIC_KEY_LEN;
        out[o..o + X448_LEN].copy_from_slice(&self.x448_pk.0);
        o += X448_LEN;
        out[o..o + 32].copy_from_slice(&self.mlkem768_ek_hash);
        o += 32;
        out[o..o + 32].copy_from_slice(&self.pq_root);
        o += 32;
        let mut dom_buf = [0u8; ExecutionDomain::WIRE_LEN];
        self.domain.write_to(&mut dom_buf);
        out[o..o + ExecutionDomain::WIRE_LEN].copy_from_slice(&dom_buf);
        o += ExecutionDomain::WIRE_LEN;
        out[o..o + 2].copy_from_slice(&self.roles_mask.to_le_bytes());
        o += 2;
        out[o..o + 8].copy_from_slice(&self.epoch.to_le_bytes());
        out
    }

    /// Pack into fixed 423-byte zero-alloc wire encoding.
    pub fn to_bytes(&self) -> [u8; Self::WIRE_LEN] {
        let mut out = [0u8; Self::WIRE_LEN];
        let body = self.signing_body();
        out[..Self::BODY_LEN].copy_from_slice(&body);
        out[Self::BODY_LEN..].copy_from_slice(&self.sig.0);
        out
    }

    /// Unpack from fixed 423-byte wire encoding.
    ///
    /// Validates magic header, canonical `ExecutionDomain`, and valid non-small-order `Ed448VerifyingKey`.
    /// Call [`verify_descriptor`](Self::verify_descriptor) to verify `OperatorId` binding and signature.
    pub fn from_bytes(bytes: &[u8; Self::WIRE_LEN]) -> Result<Self, IdError> {
        let mut o = 0usize;
        if bytes[o..o + 8] != Self::MAGIC {
            return Err(IdError::InvalidMagic);
        }
        o += 8;

        let mut op = [0u8; 32];
        op.copy_from_slice(&bytes[o..o + 32]);
        o += 32;

        let mut pk_raw = [0u8; PUBLIC_KEY_LEN];
        pk_raw.copy_from_slice(&bytes[o..o + PUBLIC_KEY_LEN]);
        let ed448_pk = Ed448VerifyingKey::from_bytes(pk_raw)?;
        o += PUBLIC_KEY_LEN;

        let mut x448_raw = [0u8; X448_LEN];
        x448_raw.copy_from_slice(&bytes[o..o + X448_LEN]);
        o += X448_LEN;

        let mut mlkem768_ek_hash = [0u8; 32];
        mlkem768_ek_hash.copy_from_slice(&bytes[o..o + 32]);
        o += 32;

        let mut pq_root = [0u8; 32];
        pq_root.copy_from_slice(&bytes[o..o + 32]);
        o += 32;

        let mut dom_raw = [0u8; ExecutionDomain::WIRE_LEN];
        dom_raw.copy_from_slice(&bytes[o..o + ExecutionDomain::WIRE_LEN]);
        let domain = ExecutionDomain::from_bytes(&dom_raw)?;
        o += ExecutionDomain::WIRE_LEN;

        let roles_mask = u16::from_le_bytes([bytes[o], bytes[o + 1]]);
        o += 2;

        let epoch = u64::from_le_bytes([
            bytes[o],
            bytes[o + 1],
            bytes[o + 2],
            bytes[o + 3],
            bytes[o + 4],
            bytes[o + 5],
            bytes[o + 6],
            bytes[o + 7],
        ]);
        o += 8;

        let mut sig_raw = [0u8; SIGNATURE_LEN];
        sig_raw.copy_from_slice(&bytes[o..o + SIGNATURE_LEN]);

        Ok(Self {
            operator_id: OperatorId(op),
            ed448_pk,
            x448_pk: X448Public(x448_raw),
            mlkem768_ek_hash,
            pq_root,
            domain,
            roles_mask,
            epoch,
            sig: Ed448Signature(sig_raw),
        })
    }

    /// Construct and sign a canonical `NodeDescriptor` under context `b"DRGNODE1"`.
    pub fn sign_descriptor(
        signing_key: &Ed448SigningKey,
        x448_pk: X448Public,
        mlkem768_ek_hash: [u8; 32],
        pq_root: [u8; 32],
        domain: ExecutionDomain,
        roles_mask: u16,
        epoch: u64,
    ) -> Self {
        let ed448_pk = signing_key.verifying_key();
        let operator_id = OperatorId::derive(&ed448_pk, &pq_root);
        let mut desc = Self {
            operator_id,
            ed448_pk,
            x448_pk,
            mlkem768_ek_hash,
            pq_root,
            domain,
            roles_mask,
            epoch,
            sig: Ed448Signature([0u8; SIGNATURE_LEN]),
        };
        let body = desc.signing_body();
        desc.sig = match signing_key.sign_ctx(Self::SIGN_CONTEXT, &body) {
            Ok(s) => s,
            Err(_) => unreachable!(),
        };
        desc
    }

    /// Verify `OperatorId::derive(&ed448_pk, &pq_root) == operator_id` and strict Ed448 signature
    /// under context `b"DRGNODE1"`.
    pub fn verify_descriptor(&self) -> Result<(), IdError> {
        let expected_id = OperatorId::derive(&self.ed448_pk, &self.pq_root);
        if expected_id != self.operator_id {
            return Err(IdError::OperatorIdMismatch);
        }
        let body = self.signing_body();
        self.ed448_pk
            .verify_ctx_strict(Self::SIGN_CONTEXT, &body, &self.sig)
    }
}

/// Free-function helper mirroring [`NodeDescriptor::sign_descriptor`].
#[inline]
pub fn sign_descriptor(
    signing_key: &Ed448SigningKey,
    x448_pk: X448Public,
    mlkem768_ek_hash: [u8; 32],
    pq_root: [u8; 32],
    domain: ExecutionDomain,
    roles_mask: u16,
    epoch: u64,
) -> NodeDescriptor {
    NodeDescriptor::sign_descriptor(
        signing_key,
        x448_pk,
        mlkem768_ek_hash,
        pq_root,
        domain,
        roles_mask,
        epoch,
    )
}

/// Free-function helper mirroring [`NodeDescriptor::verify_descriptor`].
#[inline]
pub fn verify_descriptor(desc: &NodeDescriptor) -> Result<(), IdError> {
    desc.verify_descriptor()
}

/// Single entry inside an [`EpochDirectory`].
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectoryEntry {
    pub descriptor: NodeDescriptor,
    pub bonded_dregg: u64,
    pub mlkem768_ek: Option<Vec<u8>>,
}

#[cfg(feature = "alloc")]
impl DirectoryEntry {
    /// Domain-separated BLAKE3 Merkle leaf digest for this entry.
    pub fn leaf_hash(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"DRG-DIR-LEAF-v1");
        h.update(&self.descriptor.to_bytes());
        h.update(&self.bonded_dregg.to_le_bytes());
        *h.finalize().as_bytes()
    }
}

#[cfg(feature = "alloc")]
fn hash_merkle_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRG-DIR-NODE-v1");
    h.update(left);
    h.update(right);
    *h.finalize().as_bytes()
}

/// BLAKE3 Merkle inclusion proof for a [`DirectoryEntry`] in an [`EpochDirectory`].
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryProof {
    pub leaf_index: usize,
    pub leaf_count: usize,
    pub siblings: Vec<[u8; 32]>,
}

#[cfg(feature = "alloc")]
impl EntryProof {
    /// Verify inclusion of `entry` against `expected_root`.
    pub fn verify(&self, entry: &DirectoryEntry, expected_root: &[u8; 32]) -> Result<(), IdError> {
        if self.leaf_count == 0 || self.leaf_index >= self.leaf_count {
            return Err(IdError::InvalidMerkleProof);
        }
        let mut hash = entry.leaf_hash();
        let mut idx = self.leaf_index;
        let mut width = self.leaf_count;
        let mut cursor = 0usize;

        while width > 1 {
            let sibling_idx = idx ^ 1;
            if sibling_idx < width {
                if cursor >= self.siblings.len() {
                    return Err(IdError::InvalidMerkleProof);
                }
                let sib = &self.siblings[cursor];
                cursor += 1;
                hash = if (idx & 1) == 0 {
                    hash_merkle_node(&hash, sib)
                } else {
                    hash_merkle_node(sib, &hash)
                };
            }
            idx >>= 1;
            width = (width + 1) >> 1;
        }

        if cursor != self.siblings.len() || &hash != expected_root {
            return Err(IdError::InvalidMerkleProof);
        }
        Ok(())
    }
}

/// Authenticated, deterministically sorted directory of bonded nodes for an epoch.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochDirectory {
    pub epoch: u64,
    entries: Vec<DirectoryEntry>,
}

#[cfg(feature = "alloc")]
impl EpochDirectory {
    /// Build a verified `EpochDirectory`, sorting entries by `OperatorId` and rejecting
    /// invalid signatures, epoch mismatches, bad ML-KEM-768 keys, or duplicate operators.
    pub fn new(epoch: u64, mut entries: Vec<DirectoryEntry>) -> Result<Self, IdError> {
        for entry in &entries {
            entry.descriptor.verify_descriptor()?;
            if entry.descriptor.epoch != epoch {
                return Err(IdError::InvalidEncoding);
            }
            if let Some(ref ek) = entry.mlkem768_ek {
                if ek.len() != mlkem768::EK_BYTES {
                    return Err(IdError::InvalidMlKemKey);
                }
                let mut ek_arr = [0u8; mlkem768::EK_BYTES];
                ek_arr.copy_from_slice(ek);
                mlkem768::validate_ek(&ek_arr)?;
                let digest = *blake3::hash(&ek_arr).as_bytes();
                if digest != entry.descriptor.mlkem768_ek_hash {
                    return Err(IdError::InvalidMlKemKey);
                }
            }
        }

        entries.sort_by_key(|e| e.descriptor.operator_id);
        for pair in entries.windows(2) {
            if pair[0].descriptor.operator_id == pair[1].descriptor.operator_id {
                return Err(IdError::DuplicateOperator);
            }
        }

        Ok(Self { epoch, entries })
    }

    #[inline]
    pub fn entries(&self) -> &[DirectoryEntry] {
        &self.entries
    }

    #[inline]
    pub fn get(&self, id: &OperatorId) -> Option<&DirectoryEntry> {
        self.entries
            .binary_search_by_key(id, |e| e.descriptor.operator_id)
            .ok()
            .map(|idx| &self.entries[idx])
    }

    /// Deterministic BLAKE3 Merkle root over all sorted directory entries.
    pub fn root(&self) -> [u8; 32] {
        if self.entries.is_empty() {
            let mut h = blake3::Hasher::new();
            h.update(b"DRG-DIR-EMPTY-v1");
            h.update(&self.epoch.to_le_bytes());
            return *h.finalize().as_bytes();
        }
        let mut level: Vec<[u8; 32]> = self.entries.iter().map(|e| e.leaf_hash()).collect();
        while level.len() > 1 {
            let mut next = Vec::with_capacity((level.len() + 1) >> 1);
            let mut i = 0usize;
            while i + 1 < level.len() {
                next.push(hash_merkle_node(&level[i], &level[i + 1]));
                i += 2;
            }
            if i < level.len() {
                next.push(level[i]);
            }
            level = next;
        }
        level[0]
    }

    /// Generate a Merkle inclusion proof for `id` if present in the directory.
    pub fn prove(&self, id: &OperatorId) -> Option<EntryProof> {
        let leaf_index = self
            .entries
            .binary_search_by_key(id, |e| e.descriptor.operator_id)
            .ok()?;
        let leaf_count = self.entries.len();
        let mut level: Vec<[u8; 32]> = self.entries.iter().map(|e| e.leaf_hash()).collect();
        let mut idx = leaf_index;
        let mut siblings = Vec::new();

        while level.len() > 1 {
            let sib = idx ^ 1;
            if sib < level.len() {
                siblings.push(level[sib]);
            }
            let mut next = Vec::with_capacity((level.len() + 1) >> 1);
            let mut i = 0usize;
            while i + 1 < level.len() {
                next.push(hash_merkle_node(&level[i], &level[i + 1]));
                i += 2;
            }
            if i < level.len() {
                next.push(level[i]);
            }
            level = next;
            idx >>= 1;
        }

        Some(EntryProof {
            leaf_index,
            leaf_count,
            siblings,
        })
    }

    /// Verify cohort selection diversity, bond floor, role coverage, operator concentration,
    /// and execution-domain bucket caps (`asn` for `BareMetal`, `vendor` for `Enclave`).
    ///
    /// Returns the total bonded `$DREGG` across all selected operators on success.
    pub fn verify_cohort_diversity(
        &self,
        selected: &[OperatorId],
        required_role: u16,
        min_nodes: usize,
        max_per_operator: usize,
        max_per_domain_bucket: usize,
    ) -> Result<u64, IdError> {
        if selected.len() < min_nodes {
            return Err(IdError::InsufficientCohortSize);
        }

        let mut seen_ids: BTreeMap<OperatorId, ()> = BTreeMap::new();
        let mut op_counts: BTreeMap<[u8; 32], usize> = BTreeMap::new();
        let mut bucket_counts: BTreeMap<DomainBucket, usize> = BTreeMap::new();
        let mut total_bonded: u64 = 0;

        for &op_id in selected {
            if seen_ids.insert(op_id, ()).is_some() {
                return Err(IdError::DuplicateOperator);
            }
            let entry = self.get(&op_id).ok_or(IdError::UnknownOperator)?;
            if entry.bonded_dregg == 0 {
                return Err(IdError::UnbondedOperator);
            }
            if (entry.descriptor.roles_mask & required_role) != required_role {
                return Err(IdError::MissingRequiredRole);
            }

            // Operator concentration key: `operator_tag` for BareMetal, `operator_id` for Enclave.
            let op_key = match entry.descriptor.domain {
                ExecutionDomain::BareMetal { operator_tag, .. } => {
                    let mut k = [0u8; 32];
                    k[0] = 0;
                    k[1..17].copy_from_slice(&operator_tag);
                    k
                }
                ExecutionDomain::Enclave { .. } => entry.descriptor.operator_id.0,
            };
            let op_count = op_counts.entry(op_key).or_insert(0);
            *op_count += 1;
            if *op_count > max_per_operator {
                return Err(IdError::OperatorConcentrationExceeded);
            }

            let bucket = entry.descriptor.domain.domain_bucket();
            let b_count = bucket_counts.entry(bucket).or_insert(0);
            *b_count += 1;
            if *b_count > max_per_domain_bucket {
                return Err(IdError::DomainConcentrationExceeded);
            }

            total_bonded = total_bonded.saturating_add(entry.bonded_dregg);
        }

        Ok(total_bonded)
    }
}

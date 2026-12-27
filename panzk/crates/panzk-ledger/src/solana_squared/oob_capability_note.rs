// SPDX-License-Identifier: AGPL-3.0-or-later
//! Out-of-band `ssq://note/v1/...` payment capability notes (`0` chain scan, faerie-gold-free,
//! timeout-reclaimable in [`OobCapLedger`] alone, see [`SenderReclaimBundle`]) and compact key-private 24-word seed recovery envelopes + Lean-parity
//! Stage-0 ZODA delta digest (`PanZk.Pool.OobCapabilityAndZodaRecovery`).

use std::collections::{BTreeMap, BTreeSet};

use chacha20poly1305::{
    KeyInit, XChaCha20Poly1305,
    aead::{Aead, Payload},
};
use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
use dreggference_wire::pool5::{
    DrgPool5Note, POOL5_NOTE_PREIMAGE_LEN, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_nullifier,
    pool5_pk_prf,
};
use dsig_field::keccak::turboshake256;
use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
use sha2::{Digest as _, Sha256, Sha512};
use zeroize::{Zeroize, Zeroizing};

use super::flow_keeper::FlowClear;
use super::shielded_note::{Hash, Owned, Spending, owner_of};

// ============================================================================
// Single-Block TurboSHAKE256 (0x1F) Domain Tags (Bit-Exact with Lean)
// ============================================================================

/// `TurboSHAKE256` domain byte (`PanZk.Pool.PoolSpend.poolDomain`).
pub const OOB_TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// `"DRGCAP/ID/v1"` (`12 B`): `12 + 8 * 14 = 124 B <= 135 B`.
pub const CAP_ID_TAG: &[u8; 12] = b"DRGCAP/ID/v1";
/// `"DRGCAP/CLM/v1"` (`13 B`): `13 + 64 = 77 B <= 135 B`.
pub const CAP_CLAIM_TAG: &[u8; 13] = b"DRGCAP/CLM/v1";
/// `"DRGCAP/RCL/v1"` (`13 B`): `13 + 64 = 77 B <= 135 B`.
pub const CAP_RECLAIM_TAG: &[u8; 13] = b"DRGCAP/RCL/v1";
/// `"DRGCAP/TAG/v1"` (`13 B`): `13 + 72 = 85 B <= 135 B`.
pub const CAP_SPEND_TAG_DOMAIN: &[u8; 13] = b"DRGCAP/TAG/v1";
/// `"DRGCAP/NF/v1"` (`12 B`): `12 + 104 = 116 B <= 135 B`.
pub const CAP_NF_TAG: &[u8; 12] = b"DRGCAP/NF/v1";

/// `"DRGDLT/HD/v2"` (`12 B`): `12 + 88 = 100 B <= 135 B`.
pub const DELTA_INIT_TAG: &[u8; 12] = b"DRGDLT/HD/v2";
/// `"DRGDLT/S0/v2"` (`12 B`): `12 + 8 = 20 B <= 135 B`.
pub const DELTA_SEED_TAG: &[u8; 12] = b"DRGDLT/S0/v2";
/// `"DRGDLT/WD/v2"` (`12 B`): `12 + 40 = 52 B <= 135 B`.
pub const DELTA_WORD_TAG: &[u8; 12] = b"DRGDLT/WD/v2";
/// `"DRGDLB2"` (`7 B`): `7 + 128 = 135 B` exact.
pub const DELTA_BIND_TAG: &[u8; 7] = b"DRGDLB2";
/// `"DRGNFACC/v2"` (`11 B`): `11 + 72 = 83 B <= 135 B`.
pub const NF_ACC_TAG: &[u8; 11] = b"DRGNFACC/v2";

/// URI scheme prefix for compact out-of-band payment capability links.
pub const OOB_URI_PREFIX: &str = "ssq://note/v1/";
/// Exact binary payload length of an `ssq://note/v1/` capability link (`277 B`).
pub const OOB_LINK_BINARY_LEN: usize = 1 + 32 + 4 + 8 + POOL5_NOTE_PREIMAGE_LEN + 32 + 32 + 32 + 1;
/// Exact fixed byte length of a key-private `CompactSeedEnvelope` (`248 B` = `31` `u64` words).
pub const COMPACT_SEED_ENVELOPE_BYTES: usize = 32 + 8 + 16 + 24 + 168;
/// Number of `u64` ciphertext words (`nonce (3) + aead_ct (21) = 24`) matching Lean `SeedRecoveryEntry 24`.
pub const COMPACT_SEED_KEM_WORDS: usize = 24;
/// Total `u64` words per `CompactSeedEnvelope` (`cm(4) + leaf_idx(1) + tag(2) + 24 = 31`).
pub const COMPACT_SEED_TOTAL_WORDS: usize = 7 + COMPACT_SEED_KEM_WORDS;

const SEED_REC_TAG_DOMAIN: &[u8] = b"DRG/SEEDREC/TAG/v1";
const SEED_REC_KEY_DOMAIN: &[u8] = b"DRG/SEEDREC/KEY/v1";
const SEED_REC_AAD_DOMAIN: &[u8] = b"DRG/SEEDREC/AAD/v1";
const MNEMONIC24_SEED_DOMAIN: &[u8] = b"solana2-wallet/mnemonic24-seed/v1";

const _: () = {
    assert!(OOB_LINK_BINARY_LEN == 277);
    assert!(COMPACT_SEED_ENVELOPE_BYTES == 248);
    assert!(COMPACT_SEED_TOTAL_WORDS * 8 == COMPACT_SEED_ENVELOPE_BYTES);
};

#[inline]
fn ct_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

#[inline]
fn hash32_lo_bytes(tag: &[u8], body: &[u8]) -> Hash {
    debug_assert!(tag.len() + body.len() <= 135);
    let mut msg = [0u8; 135];
    let n = tag.len() + body.len();
    msg[..tag.len()].copy_from_slice(tag);
    msg[tag.len()..n].copy_from_slice(body);
    let mut out = [0u8; 32];
    turboshake256(&msg[..n], OOB_TURBOSHAKE_DOMAIN, &mut out);
    out
}

#[inline]
fn hash32_to_words(h: &Hash) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

#[inline]
fn words_to_hash32(ws: &[u64; 4]) -> Hash {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&ws[i].to_le_bytes());
    }
    out
}

/// Lean `capClaimLock` (`77 B`, 1 block): `TurboSHAKE256("DRGCAP/CLM/v1" || cm || preimage)`.
pub fn cap_claim_lock(cm: &Hash, preimage: &Hash) -> Hash {
    let mut body = [0u8; 64];
    body[..32].copy_from_slice(cm);
    body[32..].copy_from_slice(preimage);
    hash32_lo_bytes(CAP_CLAIM_TAG, &body)
}

/// Lean `capReclaimLock` (`77 B`, 1 block): `TurboSHAKE256("DRGCAP/RCL/v1" || cm || preimage)`.
pub fn cap_reclaim_lock(cm: &Hash, preimage: &Hash) -> Hash {
    let mut body = [0u8; 64];
    body[..32].copy_from_slice(cm);
    body[32..].copy_from_slice(preimage);
    hash32_lo_bytes(CAP_RECLAIM_TAG, &body)
}

/// Lean `capId` (`124 B`, 1 block):
/// `TurboSHAKE256("DRGCAP/ID/v1" || cm || leaf_idx_le8 || expiry_batch_le8 || claim_key || reclaim_key)`.
pub fn cap_id(
    cm: &Hash,
    leaf_idx: u64,
    expiry_batch: u64,
    claim_key: &Hash,
    reclaim_key: &Hash,
) -> Hash {
    let mut body = [0u8; 112];
    body[0..32].copy_from_slice(cm);
    body[32..40].copy_from_slice(&leaf_idx.to_le_bytes());
    body[40..48].copy_from_slice(&expiry_batch.to_le_bytes());
    body[48..80].copy_from_slice(claim_key);
    body[80..112].copy_from_slice(reclaim_key);
    hash32_lo_bytes(CAP_ID_TAG, &body)
}

/// Lean `capSpendTag` (`85 B`, 1 block):
/// `TurboSHAKE256("DRGCAP/TAG/v1" || spend_secret || cap_digest || leaf_idx_le8)`.
pub fn cap_spend_tag(spend_secret: &Hash, cap_digest: &Hash, leaf_idx: u64) -> Hash {
    let mut body = [0u8; 72];
    body[0..32].copy_from_slice(spend_secret);
    body[32..64].copy_from_slice(cap_digest);
    body[64..72].copy_from_slice(&leaf_idx.to_le_bytes());
    hash32_lo_bytes(CAP_SPEND_TAG_DOMAIN, &body)
}

/// Lean `unifiedCapNullifier` (`116 B`, 1 block):
/// `TurboSHAKE256("DRGCAP/NF/v1" || cap_digest || unified_spend_tag || leaf_idx_le8 || scope)`.
pub fn unified_cap_nullifier(
    cap_digest: &Hash,
    unified_spend_tag: &Hash,
    leaf_idx: u64,
    scope: &Hash,
) -> Hash {
    let mut body = [0u8; 104];
    body[0..32].copy_from_slice(cap_digest);
    body[32..64].copy_from_slice(unified_spend_tag);
    body[64..72].copy_from_slice(&leaf_idx.to_le_bytes());
    body[72..104].copy_from_slice(scope);
    hash32_lo_bytes(CAP_NF_TAG, &body)
}

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OobCapError {
    InvalidUriPrefix,
    InvalidBase64Url,
    InvalidBinaryLength { got: usize, expected: usize },
    UnsupportedVersion(u8),
    InvalidFlags(u8),
    InvalidNotePreimage,
    NonStandardNote,
    OwnerRootMismatch,
    NoteNotInTree,
    MerklePathMismatch,
    AlreadyCommitted,
    CapabilityNotFound,
    InvalidPreimage,
    ExpiryMismatch { claimed: u64, expected: u64 },
    NotExpired { current_batch: u64, expiry_batch: u64 },
    NullifierMismatch,
    NullifierAlreadySpent,
    InsufficientAmount,
    InvalidMnemonicIndex(u16),
    InvalidMnemonicChecksum,
    EncryptionFailed,
}

// ============================================================================
// LiberatedNoteCap & OobCapLedger (Lean Parity State Machine)
// ============================================================================

/// On-chain/ledger liberated capability record (`PanZk.Pool.OobCapabilityAndZodaRecovery.LiberatedNoteCap`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiberatedNoteCap {
    pub cm: Hash,
    pub leaf_idx: u64,
    pub claim_key: Hash,
    pub reclaim_key: Hash,
    pub expiry_batch: u64,
    pub unified_spend_tag: Hash,
}

impl LiberatedNoteCap {
    /// Construct an authentic `LiberatedNoteCap` (`LiberatedNoteCap.mkAuthentic`).
    pub fn mk_authentic(
        cm: Hash,
        leaf_idx: u64,
        expiry_batch: u64,
        spend_secret: &Hash,
        reclaim_key: Hash,
    ) -> Self {
        let claim_key = cap_claim_lock(&cm, spend_secret);
        let cid = cap_id(&cm, leaf_idx, expiry_batch, &claim_key, &reclaim_key);
        let unified_spend_tag = cap_spend_tag(spend_secret, &cid, leaf_idx);
        Self {
            cm,
            leaf_idx,
            claim_key,
            reclaim_key,
            expiry_batch,
            unified_spend_tag,
        }
    }

    /// Immutable capability digest (`capId`).
    pub fn digest(&self) -> Hash {
        cap_id(
            &self.cm,
            self.leaf_idx,
            self.expiry_batch,
            &self.claim_key,
            &self.reclaim_key,
        )
    }

    /// Role-independent unified nullifier shared across recipient OOB claim, sender reclaim,
    /// and `JoinSplit` spends.
    pub fn unified_nullifier(&self, scope: &Hash) -> Hash {
        unified_cap_nullifier(&self.digest(), &self.unified_spend_tag, self.leaf_idx, scope)
    }

    /// Check path authorization against the authenticated ledger batch height `current_batch`.
    pub fn check_path(&self, current_batch: u64, path: &OobClaimPath) -> Result<(), OobCapError> {
        match path {
            OobClaimPath::RecipientClaim {
                preimage,
                claimed_expiry,
            } => {
                if *claimed_expiry != self.expiry_batch {
                    return Err(OobCapError::ExpiryMismatch {
                        claimed: *claimed_expiry,
                        expected: self.expiry_batch,
                    });
                }
                let lock_ok = ct_eq_slice(&cap_claim_lock(&self.cm, preimage), &self.claim_key);
                let tag_ok = ct_eq_slice(
                    &cap_spend_tag(preimage, &self.digest(), self.leaf_idx),
                    &self.unified_spend_tag,
                );
                if lock_ok && tag_ok {
                    Ok(())
                } else {
                    Err(OobCapError::InvalidPreimage)
                }
            }
            OobClaimPath::SenderReclaim {
                preimage,
                claimed_expiry,
            } => {
                if *claimed_expiry != self.expiry_batch {
                    return Err(OobCapError::ExpiryMismatch {
                        claimed: *claimed_expiry,
                        expected: self.expiry_batch,
                    });
                }
                if current_batch < self.expiry_batch {
                    return Err(OobCapError::NotExpired {
                        current_batch,
                        expiry_batch: self.expiry_batch,
                    });
                }
                if ct_eq_slice(&cap_reclaim_lock(&self.cm, preimage), &self.reclaim_key) {
                    Ok(())
                } else {
                    Err(OobCapError::InvalidPreimage)
                }
            }
        }
    }
}

/// Out-of-band spend authorization path (`PanZk.Pool.OobCapabilityAndZodaRecovery.OobClaimPath`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OobClaimPath {
    RecipientClaim {
        preimage: Hash,
        claimed_expiry: u64,
    },
    SenderReclaim {
        preimage: Hash,
        claimed_expiry: u64,
    },
}

impl Drop for OobClaimPath {
    fn drop(&mut self) {
        match self {
            Self::RecipientClaim { preimage, .. } | Self::SenderReclaim { preimage, .. } => {
                preimage.zeroize();
            }
        }
    }
}

/// Executable mirror of `PanZk.Pool.OobCapabilityAndZodaRecovery.OobCapLedger`. The shielded pool does
/// not run it. Its nullifier for a capability is another than the pool's for the same note, so a
/// ledger may take a note's spends by one of the two and never by both.
#[derive(Clone, Debug)]
pub struct OobCapLedger {
    pub pool_root: Hash,
    pub scope: Hash,
    pub current_batch: u64,
    pub committed: BTreeSet<(Hash, u64)>,
    pub spent: BTreeSet<Hash>,
    pub pending: BTreeMap<(Hash, u64), LiberatedNoteCap>,
}

fn verify_quad_opening(root: &Hash, cm: &Hash, leaf_idx: u64, path: &[QuadStep]) -> bool {
    if path.len() != POOL5_QUAD_DEPTH {
        return false;
    }
    let mut reconstructed_idx = 0u64;
    for (lvl, step) in path.iter().enumerate() {
        if step.position >= 4 {
            return false;
        }
        reconstructed_idx |= u64::from(step.position) << (2 * lvl);
    }
    reconstructed_idx == leaf_idx && ct_eq_slice(&quad_path_root(cm, path), root)
}

impl OobCapLedger {
    pub fn new(pool_root: Hash, scope: Hash, current_batch: u64) -> Self {
        Self {
            pool_root,
            scope,
            current_batch,
            committed: BTreeSet::new(),
            spent: BTreeSet::new(),
            pending: BTreeMap::new(),
        }
    }

    /// Record a standard (non-capability) committed note at creation.
    pub fn commit_standard_note(
        &mut self,
        cm: Hash,
        leaf_idx: u64,
        new_pool_root: Hash,
    ) -> Result<(), OobCapError> {
        if self.committed.contains(&(cm, leaf_idx)) {
            return Err(OobCapError::AlreadyCommitted);
        }
        self.pool_root = new_pool_root;
        self.committed.insert((cm, leaf_idx));
        Ok(())
    }

    /// Register a liberated capability strictly at note creation (`registerOobCap`): refuses
    /// already-committed slots (preventing retroactive namespace switching) and refuses duplicate
    /// capability registrations on `(cm, leaf_idx)`.
    pub fn register_cap(
        &mut self,
        cm: Hash,
        leaf_idx: u64,
        expiry_batch: u64,
        spend_secret: &Hash,
        reclaim_key: Hash,
        new_pool_root: Hash,
    ) -> Result<LiberatedNoteCap, OobCapError> {
        if self.committed.contains(&(cm, leaf_idx)) || self.pending.contains_key(&(cm, leaf_idx)) {
            return Err(OobCapError::AlreadyCommitted);
        }
        let cap = LiberatedNoteCap::mk_authentic(cm, leaf_idx, expiry_batch, spend_secret, reclaim_key);
        self.pool_root = new_pool_root;
        self.committed.insert((cm, leaf_idx));
        self.pending.insert((cm, leaf_idx), cap);
        Ok(cap)
    }

    /// Execute a recipient OOB claim or sender post-expiry reclaim (`spendOobCap`).
    pub fn spend_oob_cap(
        &mut self,
        cm: &Hash,
        leaf_idx: u64,
        merkle_path: &[QuadStep],
        path: &OobClaimPath,
    ) -> Result<Hash, OobCapError> {
        let cap = self
            .pending
            .get(&(*cm, leaf_idx))
            .copied()
            .ok_or(OobCapError::CapabilityNotFound)?;
        if cap.cm != *cm || cap.leaf_idx != leaf_idx {
            return Err(OobCapError::CapabilityNotFound);
        }
        if !verify_quad_opening(&self.pool_root, cm, leaf_idx, merkle_path) {
            return Err(OobCapError::MerklePathMismatch);
        }
        cap.check_path(self.current_batch, path)?;
        let nf = cap.unified_nullifier(&self.scope);
        if self.spent.contains(&nf) {
            return Err(OobCapError::NullifierAlreadySpent);
        }
        self.spent.insert(nf);
        Ok(nf)
    }

    /// Execute a `JoinSplit` spend (`spendOobJoinSplit`):
    /// - For a registered capability, requires `unified_cap_nullifier` + `cap_spend_tag` + `claim_key`.
    /// - For a standard (non-capability) note, strictly requires `pool5_nullifier`.
    #[allow(clippy::too_many_arguments)]
    pub fn spend_joinsplit(
        &mut self,
        note: &DrgPool5Note,
        sk_spend: &Hash,
        guard_root: &Hash,
        leaf_idx: u64,
        merkle_path: &[QuadStep],
        claimed_expiry: u64,
        nullifier: Hash,
    ) -> Result<Hash, OobCapError> {
        if !ct_eq_slice(&owner_of(sk_spend, guard_root), &note.owner_root) {
            return Err(OobCapError::OwnerRootMismatch);
        }
        let cm = note.commitment();
        if !verify_quad_opening(&self.pool_root, &cm, leaf_idx, merkle_path) {
            return Err(OobCapError::MerklePathMismatch);
        }
        match self.pending.get(&(cm, leaf_idx)).copied() {
            None => {
                let expected = pool5_nullifier(sk_spend, &cm, leaf_idx, &self.scope);
                if !ct_eq_slice(&nullifier, &expected) {
                    return Err(OobCapError::NullifierMismatch);
                }
            }
            Some(cap) => {
                if cap.cm != cm || cap.leaf_idx != leaf_idx {
                    return Err(OobCapError::CapabilityNotFound);
                }
                let path = OobClaimPath::RecipientClaim {
                    preimage: *sk_spend,
                    claimed_expiry,
                };
                cap.check_path(self.current_batch, &path)?;
                let expected = cap.unified_nullifier(&self.scope);
                if !ct_eq_slice(&nullifier, &expected) {
                    return Err(OobCapError::NullifierMismatch);
                }
            }
        }
        if self.spent.contains(&nullifier) {
            return Err(OobCapError::NullifierAlreadySpent);
        }
        self.spent.insert(nullifier);
        Ok(nullifier)
    }
}

// ============================================================================
// Strict Canonical RFC 4648 URL-Safe Base64 (No Padding)
// ============================================================================

const B64URL_ALPHABET: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

fn b64url_val(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'-' => Some(62),
        b'_' => Some(63),
        _ => None,
    }
}

/// Encode bytes as canonical unpadded RFC 4648 URL-safe base64.
pub fn base64url_encode(input: &[u8]) -> String {
    let mut out = String::with_capacity((input.len() * 4).div_ceil(3));
    let mut chunks = input.chunks_exact(3);
    for c in &mut chunks {
        let v = ((c[0] as u32) << 16) | ((c[1] as u32) << 8) | (c[2] as u32);
        out.push(B64URL_ALPHABET[((v >> 18) & 0x3F) as usize] as char);
        out.push(B64URL_ALPHABET[((v >> 12) & 0x3F) as usize] as char);
        out.push(B64URL_ALPHABET[((v >> 6) & 0x3F) as usize] as char);
        out.push(B64URL_ALPHABET[(v & 0x3F) as usize] as char);
    }
    match chunks.remainder() {
        [] => {}
        [a] => {
            let v = (*a as u32) << 16;
            out.push(B64URL_ALPHABET[((v >> 18) & 0x3F) as usize] as char);
            out.push(B64URL_ALPHABET[((v >> 12) & 0x3F) as usize] as char);
        }
        [a, b] => {
            let v = ((*a as u32) << 16) | ((*b as u32) << 8);
            out.push(B64URL_ALPHABET[((v >> 18) & 0x3F) as usize] as char);
            out.push(B64URL_ALPHABET[((v >> 12) & 0x3F) as usize] as char);
            out.push(B64URL_ALPHABET[((v >> 6) & 0x3F) as usize] as char);
        }
        _ => unreachable!(),
    }
    out
}

/// Strictly decode canonical unpadded RFC 4648 URL-safe base64 (rejects padding, whitespace,
/// invalid length `len % 4 == 1`, and non-zero canonical trailing bits).
pub fn base64url_decode(input: &str) -> Result<Vec<u8>, OobCapError> {
    let bytes = input.as_bytes();
    let rem = bytes.len() % 4;
    if rem == 1 {
        return Err(OobCapError::InvalidBase64Url);
    }
    let mut out = Vec::with_capacity((bytes.len() / 4) * 3 + rem.saturating_sub(1));
    let full = bytes.len() - rem;
    for chunk in bytes[..full].chunks_exact(4) {
        let a = b64url_val(chunk[0]).ok_or(OobCapError::InvalidBase64Url)? as u32;
        let b = b64url_val(chunk[1]).ok_or(OobCapError::InvalidBase64Url)? as u32;
        let c = b64url_val(chunk[2]).ok_or(OobCapError::InvalidBase64Url)? as u32;
        let d = b64url_val(chunk[3]).ok_or(OobCapError::InvalidBase64Url)? as u32;
        let v = (a << 18) | (b << 12) | (c << 6) | d;
        out.push(((v >> 16) & 0xFF) as u8);
        out.push(((v >> 8) & 0xFF) as u8);
        out.push((v & 0xFF) as u8);
    }
    match rem {
        0 => {}
        2 => {
            let a = b64url_val(bytes[full]).ok_or(OobCapError::InvalidBase64Url)? as u32;
            let b = b64url_val(bytes[full + 1]).ok_or(OobCapError::InvalidBase64Url)? as u32;
            if (b & 0x0F) != 0 {
                return Err(OobCapError::InvalidBase64Url);
            }
            out.push(((a << 2) | (b >> 4)) as u8);
        }
        3 => {
            let a = b64url_val(bytes[full]).ok_or(OobCapError::InvalidBase64Url)? as u32;
            let b = b64url_val(bytes[full + 1]).ok_or(OobCapError::InvalidBase64Url)? as u32;
            let c = b64url_val(bytes[full + 2]).ok_or(OobCapError::InvalidBase64Url)? as u32;
            if (c & 0x03) != 0 {
                return Err(OobCapError::InvalidBase64Url);
            }
            let v = (a << 12) | (b << 6) | c;
            out.push(((v >> 10) & 0xFF) as u8);
            out.push(((v >> 2) & 0xFF) as u8);
        }
        _ => unreachable!(),
    }
    Ok(out)
}

// ============================================================================
// Out-of-Band `ssq://note/v1/...` Capability URI & Claim/Reclaim Builders
// ============================================================================

/// Out-of-band payment capability transferred directly from sender to recipient (`ssq://note/v1/...`),
/// carrying the `DRGPOOL5` note opening, exact tree slot, expiry deadline, and one-time claim secret.
/// Requires ZERO chain scanning and ZERO on-chain encrypted memos.
///
/// Until it is claimed the sender can still spend the note, before `expiry_batch` too: see
/// [`SenderReclaimBundle`]. Whoever is paid by a link has the money once the note is swept
/// into one of their own ([`Self::build_recipient_claim_witness`]), and not before.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OobCapabilityLink {
    pub scope: Hash,
    pub leaf_idx: u32,
    pub expiry_batch: u64,
    pub note: DrgPool5Note,
    pub claim_secret: Hash,
    pub guard_root: Hash,
    pub reclaim_key: Hash,
}

impl Drop for OobCapabilityLink {
    fn drop(&mut self) {
        self.claim_secret.zeroize();
        self.note.salt.zeroize();
    }
}

/// Sender-retained private state needed to unilaterally reclaim an unclaimed OOB capability note
/// once `authenticated_current_batch >= capability.expiry_batch`.
///
/// **The shielded pool knows no expiry.** To it this is an ordinary note under `claim_secret`, which the
/// sender made and keeps, so the sender can spend it at any time before the recipient's claim lands.
/// [`Self::build_sender_reclaim_witness`] refuses before the expiry in the sender's own program only.
/// The expiry and the one nullifier for both paths are rules of [`OobCapLedger`], a model that no
/// ledger here runs. The pool's own nullifier is what lets only one of the two spends land.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SenderReclaimBundle {
    pub scope: Hash,
    pub capability: LiberatedNoteCap,
    pub note: DrgPool5Note,
    pub claim_secret: Hash,
    pub guard_root: Hash,
    pub reclaim_secret: Hash,
}

impl Drop for SenderReclaimBundle {
    fn drop(&mut self) {
        self.claim_secret.zeroize();
        self.reclaim_secret.zeroize();
        self.note.salt.zeroize();
    }
}

/// Recipient instant 0-scan claim witness sweeping an OOB capability note into a fresh note owned
/// solely by the recipient's private spend key.
#[derive(Clone, Debug)]
pub struct RecipientClaimWitness {
    pub capability: LiberatedNoteCap,
    pub claim_path: OobClaimPath,
    pub unified_nullifier: Hash,
    pub pool5_nullifier: Hash,
    pub spending: Spending,
    pub swept_note: DrgPool5Note,
}

/// Sender post-expiry unilateral reclaim witness returning an expired capability note to the sender.
#[derive(Clone, Debug)]
pub struct SenderReclaimWitness {
    pub capability: LiberatedNoteCap,
    pub reclaim_path: OobClaimPath,
    pub unified_nullifier: Hash,
    pub pool5_nullifier: Hash,
    pub spending: Spending,
    pub reclaimed_note: DrgPool5Note,
}

impl OobCapabilityLink {
    /// Mint a fresh out-of-band capability link + sender reclaim bundle for a `DRGPOOL5` standard note.
    /// The note's `owner_root` is bound directly to `owner_of(&claim_secret, &guard_root)`.
    #[allow(clippy::too_many_arguments)]
    pub fn create(
        scope: Hash,
        asset_id: Hash,
        amount: u64,
        salt: [u8; 24],
        leaf_idx: u32,
        expiry_batch: u64,
        claim_secret: Hash,
        guard_root: Hash,
        reclaim_secret: Hash,
    ) -> Result<(Self, SenderReclaimBundle), OobCapError> {
        let note = DrgPool5Note::standard(asset_id, amount, owner_of(&claim_secret, &guard_root), salt);
        let cm = note.commitment();
        let reclaim_key = cap_reclaim_lock(&cm, &reclaim_secret);
        let link = Self {
            scope,
            leaf_idx,
            expiry_batch,
            note,
            claim_secret,
            guard_root,
            reclaim_key,
        };
        let capability = link.capability();
        let bundle = SenderReclaimBundle {
            scope,
            capability,
            note,
            claim_secret,
            guard_root,
            reclaim_secret,
        };
        Ok((link, bundle))
    }

    /// Derive the deterministic on-chain `LiberatedNoteCap` committed for this link.
    pub fn capability(&self) -> LiberatedNoteCap {
        LiberatedNoteCap::mk_authentic(
            self.note.commitment(),
            u64::from(self.leaf_idx),
            self.expiry_batch,
            &self.claim_secret,
            self.reclaim_key,
        )
    }

    /// Compact `277 B` canonical binary representation.
    pub fn to_bytes(&self) -> Zeroizing<[u8; OOB_LINK_BINARY_LEN]> {
        let mut buf = Zeroizing::new([0u8; OOB_LINK_BINARY_LEN]);
        buf[0] = 1;
        buf[1..33].copy_from_slice(&self.scope);
        buf[33..37].copy_from_slice(&self.leaf_idx.to_le_bytes());
        buf[37..45].copy_from_slice(&self.expiry_batch.to_le_bytes());
        buf[45..180].copy_from_slice(&self.note.preimage());
        buf[180..212].copy_from_slice(&self.claim_secret);
        buf[212..244].copy_from_slice(&self.guard_root);
        buf[244..276].copy_from_slice(&self.reclaim_key);
        buf[276] = 0;
        buf
    }

    /// Decode and structurally validate a `277 B` binary capability link (verifies `DRGPN5\x01`
    /// note framing, standard `app_tag`, and `owner_of(claim_secret, guard_root) == note.owner_root`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, OobCapError> {
        if bytes.len() != OOB_LINK_BINARY_LEN {
            return Err(OobCapError::InvalidBinaryLength {
                got: bytes.len(),
                expected: OOB_LINK_BINARY_LEN,
            });
        }
        if bytes[0] != 1 {
            return Err(OobCapError::UnsupportedVersion(bytes[0]));
        }
        if bytes[276] != 0 {
            return Err(OobCapError::InvalidFlags(bytes[276]));
        }
        let scope: Hash = bytes[1..33].try_into().expect("32 B");
        let leaf_idx = u32::from_le_bytes(bytes[33..37].try_into().expect("4 B"));
        let expiry_batch = u64::from_le_bytes(bytes[37..45].try_into().expect("8 B"));
        let pre: [u8; POOL5_NOTE_PREIMAGE_LEN] = bytes[45..180].try_into().expect("135 B");
        let note = DrgPool5Note::from_preimage(&pre).ok_or(OobCapError::InvalidNotePreimage)?;
        if !note.is_standard() {
            return Err(OobCapError::NonStandardNote);
        }
        let claim_secret: Hash = bytes[180..212].try_into().expect("32 B");
        let guard_root: Hash = bytes[212..244].try_into().expect("32 B");
        let reclaim_key: Hash = bytes[244..276].try_into().expect("32 B");
        if !ct_eq_slice(&owner_of(&claim_secret, &guard_root), &note.owner_root) {
            return Err(OobCapError::OwnerRootMismatch);
        }
        Ok(Self {
            scope,
            leaf_idx,
            expiry_batch,
            note,
            claim_secret,
            guard_root,
            reclaim_key,
        })
    }

    /// Encode as a compact URL-safe `ssq://note/v1/<base64url>` capability URI.
    pub fn to_uri(&self) -> Zeroizing<String> {
        let bin = self.to_bytes();
        let mut uri = Zeroizing::new(String::with_capacity(OOB_URI_PREFIX.len() + 372));
        uri.push_str(OOB_URI_PREFIX);
        uri.push_str(&base64url_encode(&*bin));
        uri
    }

    /// Decode and authenticate an `ssq://note/v1/<base64url>` capability URI.
    pub fn from_uri(uri: &str) -> Result<Self, OobCapError> {
        let payload = uri
            .strip_prefix(OOB_URI_PREFIX)
            .ok_or(OobCapError::InvalidUriPrefix)?;
        let raw = Zeroizing::new(base64url_decode(payload)?);
        Self::from_bytes(&raw)
    }

    /// Build a recipient instant 0-scan claim witness against `tree` (faerie-gold-free: verifies
    /// the exact `DRGPOOL5` note commitment sits at `self.leaf_idx` under `tree.root()`).
    pub fn build_recipient_claim_witness(
        &self,
        tree: &SparsePool5Tree,
        binding: Hash,
        recipient_owner: Hash,
        recipient_salt: [u8; 24],
        fee_out: u64,
    ) -> Result<RecipientClaimWitness, OobCapError> {
        let net_amount = self
            .note
            .amount
            .checked_sub(fee_out)
            .ok_or(OobCapError::InsufficientAmount)?;
        let owned = Owned {
            note: self.note,
            key: self.claim_secret,
            guard: self.guard_root,
        };
        let swept_note =
            DrgPool5Note::standard(self.note.asset_id, net_amount, recipient_owner, recipient_salt);
        let mut s1 = recipient_salt;
        s1[0] ^= 1;
        let mut s2 = recipient_salt;
        s2[0] ^= 2;
        let made = [
            swept_note,
            DrgPool5Note::standard(self.note.asset_id, 0, recipient_owner, s1),
            DrgPool5Note::standard(self.note.asset_id, 0, recipient_owner, s2),
        ];
        let spending = Spending::new(self.scope, binding, &owned, self.leaf_idx, tree, made, fee_out)
            .ok_or(OobCapError::NoteNotInTree)?;
        let capability = self.capability();
        let unified_nullifier = capability.unified_nullifier(&self.scope);
        let p5_nf = spending.nullifier();
        Ok(RecipientClaimWitness {
            capability,
            claim_path: OobClaimPath::RecipientClaim {
                preimage: self.claim_secret,
                claimed_expiry: self.expiry_batch,
            },
            unified_nullifier,
            pool5_nullifier: p5_nf,
            spending,
            swept_note,
        })
    }
}

impl SenderReclaimBundle {
    /// Build a sender post-expiry unilateral reclaim witness against authenticated ledger height
    /// `authenticated_current_batch` and `tree`. Refuses strictly before `expiry_batch`.
    pub fn build_sender_reclaim_witness(
        &self,
        authenticated_current_batch: u64,
        tree: &SparsePool5Tree,
        binding: Hash,
        reclaim_owner: Hash,
        reclaim_salt: [u8; 24],
    ) -> Result<SenderReclaimWitness, OobCapError> {
        let reclaim_path = OobClaimPath::SenderReclaim {
            preimage: self.reclaim_secret,
            claimed_expiry: self.capability.expiry_batch,
        };
        self.capability
            .check_path(authenticated_current_batch, &reclaim_path)?;
        let owned = Owned {
            note: self.note,
            key: self.claim_secret,
            guard: self.guard_root,
        };
        let reclaimed_note = DrgPool5Note::standard(
            self.note.asset_id,
            self.note.amount,
            reclaim_owner,
            reclaim_salt,
        );
        let mut s1 = reclaim_salt;
        s1[0] ^= 1;
        let mut s2 = reclaim_salt;
        s2[0] ^= 2;
        let made = [
            reclaimed_note,
            DrgPool5Note::standard(self.note.asset_id, 0, reclaim_owner, s1),
            DrgPool5Note::standard(self.note.asset_id, 0, reclaim_owner, s2),
        ];
        let leaf_idx = u32::try_from(self.capability.leaf_idx)
            .map_err(|_| OobCapError::NoteNotInTree)?;
        let spending = Spending::new(self.scope, binding, &owned, leaf_idx, tree, made, 0)
            .ok_or(OobCapError::NoteNotInTree)?;
        let unified_nullifier = self.capability.unified_nullifier(&self.scope);
        let p5_nf = spending.nullifier();
        Ok(SenderReclaimWitness {
            capability: self.capability,
            reclaim_path,
            unified_nullifier,
            pool5_nullifier: p5_nf,
            spending,
            reclaimed_note,
        })
    }
}

// ============================================================================
// Pinned BIP-39 24-Word Mnemonic Encoding & Key Hierarchy
// ============================================================================

/// Pinned BIP-39 24-word mnemonic encoding: 24 × 11-bit wordlist indices (`0..2048`) = 264 bits
/// = 256-bit entropy || 8-bit `SHA-256(entropy)[0]` checksum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mnemonic24 {
    indices: [u16; 24],
    entropy: [u8; 32],
}

impl Drop for Mnemonic24 {
    fn drop(&mut self) {
        self.indices.zeroize();
        self.entropy.zeroize();
    }
}

impl Mnemonic24 {
    /// Encode 256-bit entropy into 24 canonical 11-bit BIP-39 wordlist indices with 8-bit SHA-256 checksum.
    pub fn from_entropy(entropy: [u8; 32]) -> Self {
        let checksum = Sha256::digest(entropy)[0];
        let mut packed = [0u8; 33];
        packed[..32].copy_from_slice(&entropy);
        packed[32] = checksum;
        let mut indices = [0u16; 24];
        for (i, slot) in indices.iter_mut().enumerate() {
            let bit_off = i * 11;
            let mut val = 0u16;
            for b in 0..11 {
                let pos = bit_off + b;
                let bit = (packed[pos / 8] >> (7 - (pos % 8))) & 1;
                val = (val << 1) | u16::from(bit);
            }
            *slot = val;
        }
        packed.zeroize();
        Self { indices, entropy }
    }

    /// Decode and strictly verify 24 11-bit BIP-39 wordlist indices: rejects out-of-range indices
    /// (`>= 2048`) and rejects any 1-bit SHA-256 checksum mismatch without silently producing a seed.
    pub fn from_indices(indices: [u16; 24]) -> Result<Self, OobCapError> {
        for &idx in &indices {
            if idx >= 2048 {
                return Err(OobCapError::InvalidMnemonicIndex(idx));
            }
        }
        let mut packed = [0u8; 33];
        for (i, &idx) in indices.iter().enumerate() {
            let bit_off = i * 11;
            for b in 0..11 {
                let bit = ((idx >> (10 - b)) & 1) as u8;
                let pos = bit_off + b;
                packed[pos / 8] |= bit << (7 - (pos % 8));
            }
        }
        let mut entropy = [0u8; 32];
        entropy.copy_from_slice(&packed[..32]);
        let got_chk = packed[32];
        packed.zeroize();
        let expected_chk = Sha256::digest(entropy)[0];
        if got_chk != expected_chk {
            entropy.zeroize();
            return Err(OobCapError::InvalidMnemonicChecksum);
        }
        Ok(Self { indices, entropy })
    }

    pub fn indices(&self) -> &[u16; 24] {
        &self.indices
    }

    pub fn entropy(&self) -> &[u8; 32] {
        &self.entropy
    }

    /// Derive the deterministic 32-byte master seed from this verified 24-word mnemonic + passphrase.
    pub fn to_master_seed(&self, passphrase: &str) -> Zeroizing<[u8; 32]> {
        let mut h = Sha512::new();
        h.update(MNEMONIC24_SEED_DOMAIN);
        h.update(self.entropy);
        for &idx in &self.indices {
            h.update(idx.to_le_bytes());
        }
        h.update((passphrase.len() as u64).to_le_bytes());
        h.update(passphrase.as_bytes());
        let mut wide: [u8; 64] = h.finalize().into();
        let out = Zeroizing::new(*wide.first_chunk::<32>().expect("32 bytes"));
        wide.zeroize();
        out
    }
}

fn derive_wallet_subkey(label: &str, master_seed: &[u8; 32]) -> Zeroizing<Hash> {
    let mut wide: [u8; 64] = Sha512::new()
        .chain_update(b"solana2-wallet/v1/")
        .chain_update(label.as_bytes())
        .chain_update(master_seed)
        .finalize()
        .into();
    let out = Zeroizing::new(*wide.first_chunk::<32>().expect("32 bytes"));
    wide.zeroize();
    out
}

/// Complete deterministic key material derived from a 24-word mnemonic seed alone (matching
/// `wallet-wasm/src/keys.rs` for `drgpool5-spend` and `drgpool5-view`).
pub struct SeedRecoveryKeys {
    sk_spend: Zeroizing<Hash>,
    nk_view: Zeroizing<Hash>,
    recovery_key: Zeroizing<Hash>,
}

impl SeedRecoveryKeys {
    /// Derive from a 32-byte master seed (bit-exact with `wallet-wasm/src/keys.rs::Keys::new`).
    pub fn from_master_seed(master_seed: &[u8; 32]) -> Self {
        Self {
            sk_spend: derive_wallet_subkey("drgpool5-spend", master_seed),
            nk_view: derive_wallet_subkey("drgpool5-view", master_seed),
            recovery_key: derive_wallet_subkey("drgpool5-seed-recovery", master_seed),
        }
    }

    /// Derive directly from a checksum-verified 24-word mnemonic + optional passphrase.
    pub fn from_mnemonic24(mnemonic: &Mnemonic24, passphrase: &str) -> Self {
        let seed = mnemonic.to_master_seed(passphrase);
        Self::from_master_seed(&seed)
    }

    pub fn sk_spend(&self) -> &Hash {
        &self.sk_spend
    }

    pub fn nk_view(&self) -> &Hash {
        &self.nk_view
    }

    pub fn recovery_key(&self) -> &Hash {
        &self.recovery_key
    }

    /// Construct the diversified ML-KEM-1024 wallet corresponding to this 24-word seed.
    pub fn wallet(&self) -> Wallet {
        Wallet::from_seed(&self.nk_view, &pool5_pk_prf(&self.sk_spend))
    }

    /// Derive a diversified payment address for `nonce`.
    pub fn payment_address(&self, nonce: &[u8; 8]) -> Address {
        let w = self.wallet();
        let idx = w.index(nonce);
        w.address(&idx)
    }

    /// Derive the deterministic guardian root for diversified address `nonce`.
    pub fn guardian_root(&self, nonce: &[u8; 8]) -> Hash {
        let w = self.wallet();
        let idx = w.index(nonce);
        w.guardian_root(&idx)
    }

    /// Seal a note opening into a fixed-size (`248 B`), key-private `CompactSeedEnvelope`
    /// authenticated against `(cm, leaf_idx, recovery_tag)`.
    pub fn seal_compact_envelope(
        &self,
        note: &DrgPool5Note,
        guard_root: &Hash,
        leaf_idx: u64,
        nonce: [u8; 24],
    ) -> Result<CompactSeedEnvelope, OobCapError> {
        let cm = note.commitment();
        if !ct_eq_slice(&owner_of(&self.sk_spend, guard_root), &note.owner_root) {
            return Err(OobCapError::OwnerRootMismatch);
        }
        let recovery_tag = compact_seed_tag(&self.recovery_key, &nonce, &cm);
        let key = compact_seed_aead_key(&self.recovery_key, &nonce);
        let aad = compact_seed_aad(&cm, leaf_idx, &recovery_tag);

        let mut pt = Zeroizing::new([0u8; 152]);
        pt[0..32].copy_from_slice(&note.asset_id);
        pt[32..40].copy_from_slice(&note.amount.to_le_bytes());
        pt[40..72].copy_from_slice(guard_root);
        pt[72..104].copy_from_slice(&note.app_tag);
        pt[104..128].copy_from_slice(&note.salt);
        // pt[128..152] remains zeroed reserved padding.

        let cipher = XChaCha20Poly1305::new((&*key).into());
        let ct = cipher
            .encrypt(
                (&nonce).into(),
                Payload {
                    msg: &*pt,
                    aad: &aad,
                },
            )
            .map_err(|_| OobCapError::EncryptionFailed)?;
        let aead_ct: [u8; 168] = ct.try_into().map_err(|_| OobCapError::EncryptionFailed)?;
        Ok(CompactSeedEnvelope {
            cm,
            leaf_idx,
            recovery_tag,
            nonce,
            aead_ct,
        })
    }

    /// Attempt to open a `CompactSeedEnvelope` with this seed holder's keys.
    /// Rejects foreign tags in `O(1)` constant time, authenticates AEAD + AAD, verifies
    /// zero reserved padding, verifies `owner_of(sk_spend, guard_root) == note.owner_root`, and
    /// checks `note.commitment() == env.cm`. Never panics on adversarial ciphertexts.
    pub fn open_compact_envelope(&self, env: &CompactSeedEnvelope) -> Option<Owned> {
        let expected_tag = compact_seed_tag(&self.recovery_key, &env.nonce, &env.cm);
        if !ct_eq_slice(&expected_tag, &env.recovery_tag) {
            return None;
        }
        let key = compact_seed_aead_key(&self.recovery_key, &env.nonce);
        let aad = compact_seed_aad(&env.cm, env.leaf_idx, &env.recovery_tag);
        let cipher = XChaCha20Poly1305::new((&*key).into());
        let pt = Zeroizing::new(
            cipher
                .decrypt(
                    (&env.nonce).into(),
                    Payload {
                        msg: &env.aead_ct,
                        aad: &aad,
                    },
                )
                .ok()?,
        );
        if pt.len() != 152 || !ct_eq_slice(&pt[128..152], &[0u8; 24]) {
            return None;
        }
        let asset_id: Hash = pt[0..32].try_into().ok()?;
        let amount = u64::from_le_bytes(pt[32..40].try_into().ok()?);
        let guard: Hash = pt[40..72].try_into().ok()?;
        let app_tag: Hash = pt[72..104].try_into().ok()?;
        let salt: [u8; 24] = pt[104..128].try_into().ok()?;
        let owner_root = owner_of(&self.sk_spend, &guard);
        let note = DrgPool5Note {
            asset_id,
            amount,
            owner_root,
            app_tag,
            salt,
        };
        if !ct_eq_slice(&note.commitment(), &env.cm) {
            return None;
        }
        Some(Owned {
            note,
            key: *self.sk_spend,
            guard,
        })
    }
}

fn compact_seed_tag(recovery_key: &Hash, nonce: &[u8; 24], cm: &Hash) -> [u8; 16] {
    let mut msg = Zeroizing::new([0u8; 18 + 32 + 24 + 32]);
    msg[0..18].copy_from_slice(SEED_REC_TAG_DOMAIN);
    msg[18..50].copy_from_slice(recovery_key);
    msg[50..74].copy_from_slice(nonce);
    msg[74..106].copy_from_slice(cm);
    let mut out = [0u8; 16];
    turboshake256(&*msg, OOB_TURBOSHAKE_DOMAIN, &mut out);
    out
}

fn compact_seed_aead_key(recovery_key: &Hash, nonce: &[u8; 24]) -> Zeroizing<Hash> {
    let mut msg = Zeroizing::new([0u8; 18 + 32 + 24]);
    msg[0..18].copy_from_slice(SEED_REC_KEY_DOMAIN);
    msg[18..50].copy_from_slice(recovery_key);
    msg[50..74].copy_from_slice(nonce);
    let mut out = Zeroizing::new([0u8; 32]);
    turboshake256(&*msg, OOB_TURBOSHAKE_DOMAIN, &mut out[..]);
    out
}

fn compact_seed_aad(cm: &Hash, leaf_idx: u64, recovery_tag: &[u8; 16]) -> [u8; 18 + 32 + 8 + 16] {
    let mut aad = [0u8; 18 + 32 + 8 + 16];
    aad[0..18].copy_from_slice(SEED_REC_AAD_DOMAIN);
    aad[18..50].copy_from_slice(cm);
    aad[50..58].copy_from_slice(&leaf_idx.to_le_bytes());
    aad[58..74].copy_from_slice(recovery_tag);
    aad
}

/// Fixed-size (`248 B` = `31` `u64` words) key-private seed-recovery envelope corresponding to
/// Lean `SeedRecoveryEntry 24` (`cm(4) || leafIdx(1) || seedRecoveryTag(2) || kemCiphertext(24)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactSeedEnvelope {
    pub cm: Hash,
    pub leaf_idx: u64,
    pub recovery_tag: [u8; 16],
    pub nonce: [u8; 24],
    pub aead_ct: [u8; 168],
}

impl CompactSeedEnvelope {
    pub fn to_bytes(&self) -> [u8; COMPACT_SEED_ENVELOPE_BYTES] {
        let mut out = [0u8; COMPACT_SEED_ENVELOPE_BYTES];
        out[0..32].copy_from_slice(&self.cm);
        out[32..40].copy_from_slice(&self.leaf_idx.to_le_bytes());
        out[40..56].copy_from_slice(&self.recovery_tag);
        out[56..80].copy_from_slice(&self.nonce);
        out[80..248].copy_from_slice(&self.aead_ct);
        out
    }

    pub fn from_bytes(b: &[u8; COMPACT_SEED_ENVELOPE_BYTES]) -> Self {
        Self {
            cm: b[0..32].try_into().expect("32 B"),
            leaf_idx: u64::from_le_bytes(b[32..40].try_into().expect("8 B")),
            recovery_tag: b[40..56].try_into().expect("16 B"),
            nonce: b[56..80].try_into().expect("24 B"),
            aead_ct: b[80..248].try_into().expect("168 B"),
        }
    }

    /// Exact 31-word canonical layout matching Lean `encodeSeedRecovery` (`kemWords = 24`).
    pub fn to_subcube_words(&self) -> [u64; COMPACT_SEED_TOTAL_WORDS] {
        let raw = self.to_bytes();
        std::array::from_fn(|i| {
            u64::from_le_bytes(raw[8 * i..8 * i + 8].try_into().expect("8 B"))
        })
    }
}

// ============================================================================
// Lean-Parity Stage-0 ZODA Delta Subcube & `recoveryDeltaDigest`
// ============================================================================

/// Per-batch pending flow-escrow delta (`PanZk.Pool.OobCapabilityAndZodaRecovery.PendingClearDelta`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PendingClearDelta {
    Clear(Hash),
    Set(Hash, FlowClear),
}

impl PendingClearDelta {
    pub fn escrow_cm(&self) -> Hash {
        match *self {
            Self::Clear(cm) | Self::Set(cm, _) => cm,
        }
    }

    /// Exact 10-word canonical encoding matching Lean `encodePendingClear`.
    pub fn to_subcube_words(&self) -> [u64; 10] {
        let mut out = [0u64; 10];
        let cm = self.escrow_cm();
        out[0..4].copy_from_slice(&hash32_to_words(&cm));
        match *self {
            Self::Clear(_) => {
                out[4] = 0;
            }
            Self::Set(_, clear) => {
                out[4] = 1;
                let mut padded = [0u8; 40];
                padded[..33].copy_from_slice(&clear.to_bytes());
                for i in 0..5 {
                    out[5 + i] = u64::from_le_bytes(padded[8 * i..8 * i + 8].try_into().expect("8 B"));
                }
            }
        }
        out
    }
}

/// Strictly per-batch delta (`PanZk.Pool.OobCapabilityAndZodaRecovery.ProofBoundNoteDelta 24`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofBoundNoteDelta {
    pub seq: u64,
    pub epoch: u64,
    pub reserve: [u64; 2],
    pub pre_pool_root: Hash,
    pub post_pool_root: Hash,
    pub pre_nullifier_root: Hash,
    pub post_nullifier_root: Hash,
    pub new_commitments: Vec<Hash>,
    pub new_nullifiers: Vec<(Hash, u64)>,
    pub pending_clears: Vec<PendingClearDelta>,
    pub seed_recoveries: Vec<CompactSeedEnvelope>,
}

/// Lean `nfAccStep`: `TurboSHAKE256("DRGNFACC/v2" || acc || nf || epoch_le8)`.
pub fn nf_acc_step(acc: &Hash, nf: &Hash, epoch: u64) -> Hash {
    let mut body = [0u8; 72];
    body[0..32].copy_from_slice(acc);
    body[32..64].copy_from_slice(nf);
    body[64..72].copy_from_slice(&epoch.to_le_bytes());
    hash32_lo_bytes(NF_ACC_TAG, &body)
}

/// Lean `nfAccFold`.
pub fn nf_acc_fold(init: Hash, entries: &[(Hash, u64)]) -> Hash {
    entries
        .iter()
        .fold(init, |acc, (nf, ep)| nf_acc_step(&acc, nf, *ep))
}

/// Lean `deltaSubcubeRoot` over an arbitrary word slice (`20 B` seed + `52 B` per word).
pub fn delta_subcube_root(words: &[u64]) -> Hash {
    let mut acc = hash32_lo_bytes(DELTA_SEED_TAG, &(words.len() as u64).to_le_bytes());
    let mut step = [0u8; 40];
    for &w in words {
        step[..32].copy_from_slice(&acc);
        step[32..40].copy_from_slice(&w.to_le_bytes());
        acc = hash32_lo_bytes(DELTA_WORD_TAG, &step);
    }
    acc
}

/// Lean `deltaHeaderDigest` (`100 B`, 1 block).
pub fn delta_header_digest(
    seq: u64,
    epoch: u64,
    word_count: u64,
    pre_pool_root: &Hash,
    post_pool_root: &Hash,
) -> Hash {
    let mut body = [0u8; 88];
    body[0..8].copy_from_slice(&seq.to_le_bytes());
    body[8..16].copy_from_slice(&epoch.to_le_bytes());
    body[16..24].copy_from_slice(&word_count.to_le_bytes());
    body[24..56].copy_from_slice(pre_pool_root);
    body[56..88].copy_from_slice(post_pool_root);
    hash32_lo_bytes(DELTA_INIT_TAG, &body)
}

/// Lean `recoveryDeltaDigest` (`135 B` exact final block) over canonical subcube words.
pub fn recovery_delta_digest_from_words(
    seq: u64,
    epoch: u64,
    pre_pool_root: &Hash,
    post_pool_root: &Hash,
    pre_nf_root: &Hash,
    post_nf_root: &Hash,
    subcube_words: &[u64],
) -> Hash {
    let hdr = delta_header_digest(
        seq,
        epoch,
        subcube_words.len() as u64,
        pre_pool_root,
        post_pool_root,
    );
    let sub_root = delta_subcube_root(subcube_words);
    let mut bind = [0u8; 128];
    bind[0..32].copy_from_slice(&hdr);
    bind[32..64].copy_from_slice(pre_nf_root);
    bind[64..96].copy_from_slice(post_nf_root);
    bind[96..128].copy_from_slice(&sub_root);
    hash32_lo_bytes(DELTA_BIND_TAG, &bind)
}

impl ProofBoundNoteDelta {
    /// Exact canonical word packing matching Lean `deltaSubcubeWords`.
    pub fn subcube_words(&self) -> Vec<u64> {
        let cap = 24
            + self.new_commitments.len() * 4
            + self.new_nullifiers.len() * 5
            + self.pending_clears.len() * 10
            + self.seed_recoveries.len() * COMPACT_SEED_TOTAL_WORDS;
        let mut ws = Vec::with_capacity(cap);
        ws.push(self.seq);
        ws.push(self.epoch);
        ws.push(self.reserve[0]);
        ws.push(self.reserve[1]);
        ws.extend_from_slice(&hash32_to_words(&self.pre_pool_root));
        ws.extend_from_slice(&hash32_to_words(&self.post_pool_root));
        ws.extend_from_slice(&hash32_to_words(&self.pre_nullifier_root));
        ws.extend_from_slice(&hash32_to_words(&self.post_nullifier_root));
        ws.push(self.new_commitments.len() as u64);
        ws.push(self.new_nullifiers.len() as u64);
        ws.push(self.pending_clears.len() as u64);
        ws.push(self.seed_recoveries.len() as u64);
        for cm in &self.new_commitments {
            ws.extend_from_slice(&hash32_to_words(cm));
        }
        for (nf, ep) in &self.new_nullifiers {
            ws.extend_from_slice(&hash32_to_words(nf));
            ws.push(*ep);
        }
        for pc in &self.pending_clears {
            ws.extend_from_slice(&pc.to_subcube_words());
        }
        for sr in &self.seed_recoveries {
            ws.extend_from_slice(&sr.to_subcube_words());
        }
        ws
    }

    /// Exact Lean-parity `recoveryDeltaDigest`.
    pub fn recovery_delta_digest(&self) -> Hash {
        let ws = self.subcube_words();
        recovery_delta_digest_from_words(
            self.seq,
            self.epoch,
            &self.pre_pool_root,
            &self.post_pool_root,
            &self.pre_nullifier_root,
            &self.post_nullifier_root,
            &ws,
        )
    }

    /// Helper returning the words representation of a `Hash`.
    pub fn hash_from_words(ws: &[u64; 4]) -> Hash {
        words_to_hash32(ws)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::shielded_note::note_asset;
    use super::super::NATIVE;

    fn decode_hex32(s: &str) -> Hash {
        assert_eq!(s.len(), 64);
        let mut out = [0u8; 32];
        for i in 0..32 {
            out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
        }
        out
    }

    #[test]
    fn lean_rust_parity_vectors_match_independently() {
        let cm: Hash = std::array::from_fn(|i| 0x10u8 + i as u8);
        let sk: Hash = std::array::from_fn(|i| 0x40u8 + i as u8);
        let rk_sec: Hash = std::array::from_fn(|i| 0x70u8 + i as u8);
        let scope: Hash = std::array::from_fn(|i| 0xa0u8 + i as u8);
        let leaf_idx = 0x2au64;
        let expiry = 0x03e8u64;

        let ck = cap_claim_lock(&cm, &sk);
        let rk = cap_reclaim_lock(&cm, &rk_sec);
        let cid = cap_id(&cm, leaf_idx, expiry, &ck, &rk);
        let stag = cap_spend_tag(&sk, &cid, leaf_idx);
        let nf = unified_cap_nullifier(&cid, &stag, leaf_idx, &scope);

        assert_eq!(ck, decode_hex32("373954fc66f8a7abdbf944d22ece81dff809e148deedcb31c0d133efd647b326"));
        assert_eq!(rk, decode_hex32("67ec6628fcbecafeb30c95d2d42864320d86ef07fdea259c2a2c522b547ef93c"));
        assert_eq!(cid, decode_hex32("2cf39c51f35ef510f85aad3c3692909f8c62068c87c4f6304a85535d57091334"));
        assert_eq!(stag, decode_hex32("6b0f7bf30dd34e520b45392ade63eeb33431bfaf48bf2186bcb2105383037762"));
        assert_eq!(nf, decode_hex32("59c33958be1e00d5c1148c60c8924d53a7e1b7609b409f8c999d0c726e77678c"));

        // Exact ProofBoundNoteDelta & nfAccStep vector
        let delta = ProofBoundNoteDelta {
            seq: 7,
            epoch: 2,
            reserve: [11, 22],
            pre_pool_root: words_to_hash32(&[1, 2, 3, 4]),
            post_pool_root: words_to_hash32(&[5, 6, 7, 8]),
            pre_nullifier_root: words_to_hash32(&[9, 10, 11, 12]),
            post_nullifier_root: words_to_hash32(&[13, 14, 15, 16]),
            new_commitments: vec![words_to_hash32(&[17, 18, 19, 20])],
            new_nullifiers: vec![(words_to_hash32(&[21, 22, 23, 24]), 2)],
            pending_clears: vec![],
            seed_recoveries: vec![],
        };
        let ws = delta.subcube_words();
        assert_eq!(ws.len(), 33);
        assert_eq!(
            delta_header_digest(7, 2, 33, &delta.pre_pool_root, &delta.post_pool_root),
            decode_hex32("a9b5bc51629e55859be6ac13717a16570123a8c73021b563ea446489387f40b0")
        );
        assert_eq!(
            delta_subcube_root(&ws),
            decode_hex32("27bee57992a7e1674999dd13422ed20db5d5853024d83da435cfed88dfdd11dd")
        );
        assert_eq!(
            delta.recovery_delta_digest(),
            decode_hex32("7fc3f9ecef55474e78791eeba8def6f9c21dbf1bcaac33b7ee75bf5d2351a994")
        );
        assert_eq!(
            nf_acc_step(&[0; 32], &delta.new_nullifiers[0].0, 2),
            decode_hex32("5cf94b9e8d6edd7f633c12b855cbf73ff2ec80c96b3721406b8b999d0f9a9008")
        );

        // Exact BIP-39 24-word mnemonic entropy + SHA-256 checksum vector
        let ent: [u8; 32] = std::array::from_fn(|i| i as u8);
        let mn = Mnemonic24::from_entropy(ent);
        assert_eq!(
            *mn.indices(),
            [
                0, 64, 1030, 64, 643, 28, 257, 266, 88, 771, 540, 241, 8, 1096, 610, 1045, 176,
                1478, 50, 417, 1422, 116, 963, 1891
            ]
        );
        assert_eq!(Mnemonic24::from_indices(*mn.indices()).unwrap().entropy(), &ent);
    }

    #[test]
    fn oob_uri_roundtrip_zero_scan_and_faerie_gold_rejection() {
        let scope = [0x11; 32];
        let asset = note_asset(NATIVE);
        let claim_secret = [0x22; 32];
        let guard_root = [0x33; 32];
        let reclaim_secret = [0x44; 32];
        let salt = [0x55; 24];

        let (link, _bundle) = OobCapabilityLink::create(
            scope,
            asset,
            500_000,
            salt,
            0,
            100,
            claim_secret,
            guard_root,
            reclaim_secret,
        )
        .unwrap();

        let uri = link.to_uri();
        assert!(uri.starts_with(OOB_URI_PREFIX));
        let decoded = OobCapabilityLink::from_uri(&uri).unwrap();
        assert_eq!(decoded, link);

        // Non-canonical base64url (trailing padding / non-zero pad bits / bad prefix) rejected.
        assert_eq!(OobCapabilityLink::from_uri("https://note/v1/abc"), Err(OobCapError::InvalidUriPrefix));
        assert_eq!(OobCapabilityLink::from_uri(&format!("{}=", uri.as_str())), Err(OobCapError::InvalidBase64Url));

        // Faerie-gold tamper: mutating amount in binary breaks owner_root or commitment tree opening.
        let mut tampered_bytes = *link.to_bytes();
        tampered_bytes[45 + 7 + 32] ^= 1; // flip 1 bit of note.amount
        let tampered_link = OobCapabilityLink::from_bytes(&tampered_bytes).unwrap();
        assert_ne!(tampered_link.note.commitment(), link.note.commitment());

        // Mutating owner_root in binary is caught immediately on decode.
        let mut bad_owner = *link.to_bytes();
        bad_owner[45 + 7 + 40] ^= 1;
        assert_eq!(OobCapabilityLink::from_bytes(&bad_owner), Err(OobCapError::OwnerRootMismatch));

        // Insert authentic note into DRGPOOL5 tree.
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let (idx, _root) = tree.insert(link.note.commitment()).unwrap();
        assert_eq!(idx, 0);

        // Tampered-amount faerie-gold link is rejected by tree opening check!
        let recipient_owner = owner_of(&[0x99; 32], &[0x88; 32]);
        assert_eq!(
            tampered_link
                .build_recipient_claim_witness(&tree, [0xab; 32], recipient_owner, [0x77; 24], 0)
                .unwrap_err(),
            OobCapError::NoteNotInTree
        );

        // Honest OOB link builds an instant 0-scan claim witness verified against the tree.
        let wit = link
            .build_recipient_claim_witness(&tree, [0xab; 32], recipient_owner, [0x77; 24], 1_000)
            .unwrap();
        assert_eq!(wit.swept_note.amount, 499_000);
        assert_eq!(wit.spending.at, 0);
        assert_eq!(wit.spending.out, 1_000);
        assert_eq!(quad_path_root(&link.note.commitment(), &wit.spending.path), tree.root());
    }

    #[test]
    fn immutable_param_mutation_changes_spend_tag_and_nullifier() {
        let scope = [0x11; 32];
        let sk = [0x22; 32];
        let guard = [0x33; 32];
        let rk_sec = [0x44; 32];
        let note = DrgPool5Note::standard(note_asset(NATIVE), 1000, owner_of(&sk, &guard), [0x55; 24]);
        let cm = note.commitment();
        let ck = cap_claim_lock(&cm, &sk);
        let rk = cap_reclaim_lock(&cm, &rk_sec);
        let base_id = cap_id(&cm, 5, 50, &ck, &rk);
        let base_tag = cap_spend_tag(&sk, &base_id, 5);
        let base_nf = unified_cap_nullifier(&base_id, &base_tag, 5, &scope);

        // Mutate every single parameter independently and assert tag + nullifier change.
        let mut n_asset = note; n_asset.asset_id[0] ^= 1;
        let mut n_amt = note; n_amt.amount += 1;
        let mut n_owner = note; n_owner.owner_root[0] ^= 1;
        let mut n_tag = note; n_tag.app_tag[0] ^= 1;
        let mut n_salt = note; n_salt.salt[0] ^= 1;
        for m in [n_asset, n_amt, n_owner, n_tag, n_salt] {
            let mcm = m.commitment();
            let mid = cap_id(&mcm, 5, 50, &cap_claim_lock(&mcm, &sk), &cap_reclaim_lock(&mcm, &rk_sec));
            let mtag = cap_spend_tag(&sk, &mid, 5);
            let mnf = unified_cap_nullifier(&mid, &mtag, 5, &scope);
            assert_ne!(mid, base_id);
            assert_ne!(mtag, base_tag);
            assert_ne!(mnf, base_nf);
        }

        // Mutate leaf_idx, expiry_batch, claim_key, reclaim_key, spend_secret, scope.
        let id_idx = cap_id(&cm, 6, 50, &ck, &rk);
        assert_ne!(cap_spend_tag(&sk, &id_idx, 6), base_tag);
        assert_ne!(unified_cap_nullifier(&id_idx, &cap_spend_tag(&sk, &id_idx, 6), 6, &scope), base_nf);

        let id_exp = cap_id(&cm, 5, 51, &ck, &rk);
        assert_ne!(cap_spend_tag(&sk, &id_exp, 5), base_tag);
        assert_ne!(unified_cap_nullifier(&id_exp, &cap_spend_tag(&sk, &id_exp, 5), 5, &scope), base_nf);

        let mut ck2 = ck; ck2[0] ^= 1;
        let id_ck = cap_id(&cm, 5, 50, &ck2, &rk);
        assert_ne!(cap_spend_tag(&sk, &id_ck, 5), base_tag);

        let mut rk2 = rk; rk2[0] ^= 1;
        let id_rk = cap_id(&cm, 5, 50, &ck, &rk2);
        assert_ne!(cap_spend_tag(&sk, &id_rk, 5), base_tag);

        let mut sk2 = sk; sk2[0] ^= 1;
        assert_ne!(cap_spend_tag(&sk2, &base_id, 5), base_tag);

        let mut sc2 = scope; sc2[0] ^= 1;
        assert_ne!(unified_cap_nullifier(&base_id, &base_tag, 5, &sc2), base_nf);
    }

    #[test]
    fn expiry_boundary_matrix_mutual_exclusion_and_registration_guards() {
        let scope = [0x10; 32];
        let claim_secret = [0x20; 32];
        let guard_root = [0x30; 32];
        let reclaim_secret = [0x40; 32];
        let expiry = 50u64;

        let (link, bundle) = OobCapabilityLink::create(
            scope,
            note_asset(NATIVE),
            250_000,
            [0x50; 24],
            0,
            expiry,
            claim_secret,
            guard_root,
            reclaim_secret,
        )
        .unwrap();
        let cm = link.note.commitment();
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let (idx, root) = tree.insert(cm).unwrap();
        assert_eq!(idx, 0);
        let (mp, _) = tree.opening(0).unwrap();

        let mut base_ledger = OobCapLedger::new(root, scope, expiry - 1);
        let cap = base_ledger
            .register_cap(cm, 0, expiry, &claim_secret, link.reclaim_key, root)
            .unwrap();
        assert_eq!(cap, link.capability());

        // Duplicate registration on same (cm, leaf_idx) with different secret/expiry must fail!
        assert_eq!(
            base_ledger.register_cap(cm, 0, expiry + 10, &[0x99; 32], link.reclaim_key, root),
            Err(OobCapError::AlreadyCommitted)
        );

        let recipient_owner = owner_of(&[0x71; 32], &[0x72; 32]);
        let sender_owner = owner_of(&[0x81; 32], &[0x82; 32]);
        let r_wit = link
            .build_recipient_claim_witness(&tree, [1; 32], recipient_owner, [2; 24], 0)
            .unwrap();

        // 1. Before expiry (expiry - 1): recipient succeeds, sender reclaim fails.
        assert_eq!(
            bundle.build_sender_reclaim_witness(expiry - 1, &tree, [3; 32], sender_owner, [4; 24]).unwrap_err(),
            OobCapError::NotExpired { current_batch: expiry - 1, expiry_batch: expiry }
        );
        let s_path_valid = OobClaimPath::SenderReclaim {
            preimage: reclaim_secret,
            claimed_expiry: expiry,
        };
        assert_eq!(
            base_ledger.clone().spend_oob_cap(&cm, 0, &mp, &s_path_valid),
            Err(OobCapError::NotExpired { current_batch: expiry - 1, expiry_batch: expiry })
        );

        // 2. Conflicting caller-supplied expiry rejected on BOTH paths at all batches!
        let bad_r_path = OobClaimPath::RecipientClaim { preimage: claim_secret, claimed_expiry: expiry - 1 };
        let bad_s_path = OobClaimPath::SenderReclaim { preimage: reclaim_secret, claimed_expiry: expiry + 1 };
        for b in [expiry - 1, expiry, expiry + 1] {
            let mut l = base_ledger.clone();
            l.current_batch = b;
            assert_eq!(
                l.spend_oob_cap(&cm, 0, &mp, &bad_r_path),
                Err(OobCapError::ExpiryMismatch { claimed: expiry - 1, expected: expiry })
            );
            assert_eq!(
                l.spend_oob_cap(&cm, 0, &mp, &bad_s_path),
                Err(OobCapError::ExpiryMismatch { claimed: expiry + 1, expected: expiry })
            );
        }

        // 3. At expiry (equality) and after expiry (expiry + 1): sender witness succeeds and
        // produces the BIT-IDENTICAL unified_nullifier as recipient claim!
        let s_wit = bundle
            .build_sender_reclaim_witness(expiry, &tree, [3; 32], sender_owner, [4; 24])
            .unwrap();
        assert_eq!(r_wit.unified_nullifier, s_wit.unified_nullifier);

        // Branch A: recipient claims at expiry - 1 -> sender reclaim at expiry & expiry + 1 rejected!
        let mut l_a = base_ledger.clone();
        let nf_a = l_a.spend_oob_cap(&cm, 0, &mp, &r_wit.claim_path).unwrap();
        assert_eq!(nf_a, r_wit.unified_nullifier);
        l_a.current_batch = expiry;
        assert_eq!(l_a.spend_oob_cap(&cm, 0, &mp, &s_wit.reclaim_path), Err(OobCapError::NullifierAlreadySpent));
        l_a.current_batch = expiry + 1;
        assert_eq!(l_a.spend_oob_cap(&cm, 0, &mp, &s_wit.reclaim_path), Err(OobCapError::NullifierAlreadySpent));
        assert_eq!(
            l_a.spend_joinsplit(&link.note, &claim_secret, &guard_root, 0, &mp, expiry, nf_a),
            Err(OobCapError::NullifierAlreadySpent)
        );

        // Branch B: sender reclaims at expiry -> recipient claim & JoinSplit at expiry + 1 rejected!
        let mut l_b = base_ledger.clone();
        l_b.current_batch = expiry;
        let nf_b = l_b.spend_oob_cap(&cm, 0, &mp, &s_wit.reclaim_path).unwrap();
        assert_eq!(nf_b, r_wit.unified_nullifier);
        l_b.current_batch = expiry + 1;
        assert_eq!(l_b.spend_oob_cap(&cm, 0, &mp, &r_wit.claim_path), Err(OobCapError::NullifierAlreadySpent));
        assert_eq!(
            l_b.spend_joinsplit(&link.note, &claim_secret, &guard_root, 0, &mp, expiry, nf_b),
            Err(OobCapError::NullifierAlreadySpent)
        );

        // Branch C: JoinSplit spends capability at expiry -> sender reclaim rejected!
        let mut l_c = base_ledger.clone();
        l_c.current_batch = expiry;
        let nf_c = l_c.spend_joinsplit(&link.note, &claim_secret, &guard_root, 0, &mp, expiry, nf_a).unwrap();
        assert_eq!(nf_c, nf_a);
        assert_eq!(l_c.spend_oob_cap(&cm, 0, &mp, &s_wit.reclaim_path), Err(OobCapError::NullifierAlreadySpent));

        // Phantom cap with wrong Merkle root must be refused!
        let mut l_phantom = base_ledger.clone();
        l_phantom.pool_root[0] ^= 1;
        assert_eq!(
            l_phantom.spend_oob_cap(&cm, 0, &mp, &r_wit.claim_path),
            Err(OobCapError::MerklePathMismatch)
        );
    }

    #[test]
    fn noncap_joinsplit_rejects_caller_arbitrary_nullifier_double_spend() {
        let scope = [0x15; 32];
        let sk = [0x25; 32];
        let guard = [0x35; 32];
        let note = DrgPool5Note::standard(note_asset(NATIVE), 100_000, owner_of(&sk, &guard), [0x45; 24]);
        let cm = note.commitment();
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let (idx, root) = tree.insert(cm).unwrap();
        let (mp, _) = tree.opening(idx).unwrap();

        let mut ledger = OobCapLedger::new(root, scope, 1);
        ledger.commit_standard_note(cm, u64::from(idx), root).unwrap();
        // Retroactive capability registration on an already-committed standard note must fail!
        assert_eq!(
            ledger.register_cap(cm, u64::from(idx), 50, &sk, [0xaa; 32], root),
            Err(OobCapError::AlreadyCommitted)
        );

        let real_nf = pool5_nullifier(&sk, &cm, u64::from(idx), &scope);
        let mut forged_nf = real_nf;
        forged_nf[0] ^= 1;

        // Caller-chosen arbitrary nullifier rejected!
        assert_eq!(
            ledger.spend_joinsplit(&note, &sk, &guard, u64::from(idx), &mp, 0, forged_nf),
            Err(OobCapError::NullifierMismatch)
        );
        // Canonical nullifier succeeds once, then second spend fails!
        assert_eq!(
            ledger.spend_joinsplit(&note, &sk, &guard, u64::from(idx), &mp, 0, real_nf).unwrap(),
            real_nf
        );
        assert_eq!(
            ledger.spend_joinsplit(&note, &sk, &guard, u64::from(idx), &mp, 0, real_nf),
            Err(OobCapError::NullifierAlreadySpent)
        );
        assert_eq!(
            ledger.spend_joinsplit(&note, &sk, &guard, u64::from(idx), &mp, 0, forged_nf),
            Err(OobCapError::NullifierMismatch)
        );
    }

    #[test]
    fn mnemonic24_checksum_and_compact_seed_envelope_auth() {
        let ent = [0x42u8; 32];
        let mn = Mnemonic24::from_entropy(ent);
        let mut bad_idx = *mn.indices();
        bad_idx[0] = 2048;
        assert_eq!(Mnemonic24::from_indices(bad_idx), Err(OobCapError::InvalidMnemonicIndex(2048)));
        let mut bad_chk = *mn.indices();
        bad_chk[23] ^= 1;
        assert_eq!(Mnemonic24::from_indices(bad_chk), Err(OobCapError::InvalidMnemonicChecksum));

        let alice = SeedRecoveryKeys::from_mnemonic24(&mn, "aurora");
        let bob = SeedRecoveryKeys::from_mnemonic24(&Mnemonic24::from_entropy([0x99u8; 32]), "aurora");
        let guard = alice.guardian_root(&[1; 8]);
        let note = DrgPool5Note::standard(note_asset(NATIVE), 777_777, owner_of(alice.sk_spend(), &guard), [0x66; 24]);

        let env = alice.seal_compact_envelope(&note, &guard, 12, [0x77; 24]).unwrap();
        let bytes = env.to_bytes();
        assert_eq!(bytes.len(), COMPACT_SEED_ENVELOPE_BYTES);
        assert_eq!(CompactSeedEnvelope::from_bytes(&bytes), env);

        let opened = alice.open_compact_envelope(&env).unwrap();
        assert_eq!(opened.note, note);
        assert_eq!(opened.guard, guard);
        assert!(bob.open_compact_envelope(&env).is_none());

        // Single-bit tamper on every field must be rejected.
        let mut t1 = env; t1.cm[0] ^= 1; assert!(alice.open_compact_envelope(&t1).is_none());
        let mut t2 = env; t2.leaf_idx ^= 1; assert!(alice.open_compact_envelope(&t2).is_none());
        let mut t3 = env; t3.recovery_tag[0] ^= 1; assert!(alice.open_compact_envelope(&t3).is_none());
        let mut t4 = env; t4.nonce[0] ^= 1; assert!(alice.open_compact_envelope(&t4).is_none());
        let mut t5 = env; t5.aead_ct[0] ^= 1; assert!(alice.open_compact_envelope(&t5).is_none());
    }

    #[test]
    fn recovery_delta_digest_rejects_reorder_duplicate_truncate_and_splice() {
        let alice = SeedRecoveryKeys::from_mnemonic24(&Mnemonic24::from_entropy([0x12; 32]), "");
        let g = alice.guardian_root(&[0; 8]);
        let n1 = DrgPool5Note::standard(note_asset(NATIVE), 100, owner_of(alice.sk_spend(), &g), [1; 24]);
        let n2 = DrgPool5Note::standard(note_asset(NATIVE), 200, owner_of(alice.sk_spend(), &g), [2; 24]);
        let e1 = alice.seal_compact_envelope(&n1, &g, 0, [10; 24]).unwrap();
        let e2 = alice.seal_compact_envelope(&n2, &g, 1, [20; 24]).unwrap();

        let base = ProofBoundNoteDelta {
            seq: 1,
            epoch: 0,
            reserve: [5, 7],
            pre_pool_root: [0; 32],
            post_pool_root: [1; 32],
            pre_nullifier_root: [0; 32],
            post_nullifier_root: [2; 32],
            new_commitments: vec![n1.commitment(), n2.commitment()],
            new_nullifiers: vec![([9; 32], 0)],
            pending_clears: vec![PendingClearDelta::Set(
                [3; 32],
                FlowClear { tick: 1, price: 2, size: 3, k_buy: 4, k_sell: 5 },
            )],
            seed_recoveries: vec![e1, e2],
        };
        let d_base = base.recovery_delta_digest();

        // Reorder seed recoveries -> digest changes
        let mut reordered = base.clone();
        reordered.seed_recoveries.swap(0, 1);
        assert_ne!(reordered.recovery_delta_digest(), d_base);

        // Duplicate a recovery entry -> digest changes
        let mut dup = base.clone();
        dup.seed_recoveries.push(e1);
        assert_ne!(dup.recovery_delta_digest(), d_base);

        // Truncate/omit a recovery entry -> digest changes
        let mut trunc = base.clone();
        trunc.seed_recoveries.pop();
        assert_ne!(trunc.recovery_delta_digest(), d_base);

        // Mutate reserve -> digest changes
        let mut res = base.clone();
        res.reserve[0] += 1;
        assert_ne!(res.recovery_delta_digest(), d_base);

        // Splice a recovery ciphertext from another batch -> digest changes
        let mut spliced = base.clone();
        spliced.seed_recoveries[1].aead_ct[5] ^= 1;
        assert_ne!(spliced.recovery_delta_digest(), d_base);
    }
}

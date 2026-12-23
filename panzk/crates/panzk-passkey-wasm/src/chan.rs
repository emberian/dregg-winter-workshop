//! Session keys derived from one WebAuthn `prf` output: a monotonic `DRGTAB01` (`dregg-tab`)
//! post-quantum PayWord tick emitter, a blinded conversation-prefix HMAC indexer, and an
//! AES-256-GCM memory + rollback-latched session-snapshot vault (`DRGSNAP1`), all inside the
//! module's linear memory.
//!
//! The 32-byte `prf` secret is the output of the authenticator's `hmac-secret` extension for a
//! fixed salt. It is deterministic for a credential, so a passkey synced through a keychain
//! yields the same bytes on every device, and nothing derived from it leaves the device:
//!
//! * `vault_key = HKDF-SHA256("", prf, "DRGCHN/VAULT/v1")` seals persistent memory episodes and
//!   structured versioned [`SessionSnapshot`]s (`DRGSNAP1`).
//! * `wrap_key = HKDF-SHA256("", prf, "DRGCHN/CHANWRAP/v1")` wraps the epoch's session secret
//!   `sk_chan` (generated *before* the tap so `pk_chan` can be committed inside the tap's own
//!   WebAuthn `delegation_challenge`, and used via `HKDF-SHA256(tab_id, sk_chan,
//!   "DRGTAB/PAYSEED/v1" || chain_id)` to derive each `DRGTAB01` tab's PayWord seed without ever
//!   exporting raw seeds from WASM linear memory).
//! * `kv_index_key = HKDF-SHA256("", prf, "DRGCHN/KV-INDEX/v1")` computes blinded deterministic
//!   conversation-prefix tags `HMAC-SHA256(kv_index_key, "DRGCHN/KV-PREFIX/v1" || prefix)` so a
//!   returning browser or second device matches cached KV prefill blocks without leaking prompts.
//! * `latch_key = HKDF-SHA256("", prf, "DRGCHN/SNAP-LATCH-KEY/v1")` authenticates compact
//!   `64`-byte [`SnapshotLatchAnchor`] high-water checkpoints modeled after `dregg-belt`'s
//!   `BeltLatch` (`FsBeltWal::open_existing_at_least`), rejecting stale or equivocating
//!   `DRGSNAP1` snapshots even on the very first restore.
//! * `DTIK0001` ticks and `DVCH0001` settlement vouchers are emitted and checked through the one
//!   shared `dregg-tab` Keccak-256 PayWord core expected by `dreggference-program` (`DRGTAB01`),
//!   `dreggference-node`, and `keygate` (`TAG_RELEASE_TAB_TICK = 4`): zero per-tick Ed25519
//!   signatures.

use std::collections::{BTreeMap, BTreeSet};

use aes_gcm::aead::{Aead, KeyInit, Payload};
use aes_gcm::{Aes256Gcm, Nonce};
use dsig_realcrypto::sha256::sha256;
use ed25519_dalek::SigningKey;
use panzk_passkey::Zeroizing;
pub use panzk_passkey::delegation::{
    ChannelDelegationScope, CheckpointedTabPayer, DELEGATE_DOMAIN, DEFAULT_MAX_STEP_TICKS,
    DRGTAB_CHAIN_ID_DOMAIN, DRGTAB_DISC, KEY_COMMIT_DOMAIN, MAX_ALLOWANCE_TICKS,
    PoolDelegationBundle, TAB_TICK_WIRE_BYTES, TAB_TICK_WIRE_MAGIC, TAB_VOUCHER_BINDING_LEN,
    TAB_VOUCHER_WIRE_BYTES, TAB_VOUCHER_WIRE_MAGIC, TabTickFrame, TabTickVerifier, TabTickVoucher,
    TabVoucherBinding, TabVoucherError, blinded_key_commitment, channel_key_commitment, ct_eq_32,
    delegation_challenge, derive_commitment_blind, derive_nullifier_key, drgtab_chain_id,
    payword_iterate, payword_step, pool_chan_nym, pool_nullifier,
};
pub use panzk_passkey::prf_custody::{
    ACTION_HINT_NONCE_BYTES, ACTION_HINT_SEALED_LEN, FaceIdPrfCustody, GuardianMember,
    GuardianPolicy, GuardianRecoveryApproval, GuardianVendor, NoteDiscoveryEnvelope,
    PrfDirectoryEntry, PrfRotationSalts, RecoveryStatementPolicy, compute_dir_id,
    compute_owner_root, derive_pk_prf, guardian_recovery_challenge, open_audit_note_opening,
    prf_master_salt, seal_audit_note_opening, seal_audit_note_opening_with_nonce,
    seal_note_discovery, seal_note_discovery_with_fixed_seed_for_testing,
    seal_note_discovery_with_host_entropy, verify_owner_branch0_fast_path,
    verify_owner_branch1_guardian_recovery,
};
use panzk_xorand::blake3::{blake3_hash, blake3_keyed_hash};
pub use dregg_belt::{BELT_LATCH_IDLE_BYTES, BELT_LATCH_LATCHED_BYTES, BeltLatchRecord, BeltLatchState};

pub const VAULT_INFO: &[u8] = b"DRGCHN/VAULT/v1";
/// The key [`Session::vault_seal`] and [`Session::vault_open`] use, derived from `vault_key`. The
/// caller chooses the AAD of a generic vault blob, so it is sealed under a key no `DRGSNAP1`
/// snapshot is: a generic blob can never authenticate as a snapshot.
pub const VAULT_GENERIC_INFO: &[u8] = b"DRGCHN/VAULT-GENERIC/v2";
/// Derives the key that turns `(host nonce, aad, plaintext)` into the AES-GCM nonce.
pub const SIV_NONCE_INFO: &[u8] = b"DRGCHN/SIV-NONCE/v1";
pub const WRAP_INFO: &[u8] = b"DRGCHN/CHANWRAP/v1";
pub const KV_INDEX_INFO: &[u8] = b"DRGCHN/KV-INDEX/v1";
pub const KV_PREFIX_DOMAIN: &[u8] = b"DRGCHN/KV-PREFIX/v1";
pub const SNAPSHOT_LATCH_INFO: &[u8] = b"DRGCHN/SNAP-LATCH-KEY/v1";
pub const SNAPSHOT_LATCH_DOMAIN: &[u8] = b"DRGCHN/SNAP-LATCH/v1";
pub const TAB_PAYSEED_INFO: &[u8] = b"DRGTAB/PAYSEED/v1";

/// Magic of a sealed session snapshot. It and the `DRGSNAP2/*` domains below are two schemes, not
/// two revisions of one: `DRGSNAP1` is the `prf`-sealed, rollback-latched snapshot this vault
/// restores; `DRGSNAP2` is the belt-latched TEE-quorum floor and commit.
pub const SNAPSHOT_MAGIC: &[u8; 8] = b"DRGSNAP1";
pub const SNAPSHOT_VERSION: u8 = 1;
pub const SNAPSHOT_AAD_DOMAIN: &[u8] = b"DRGCHN/SNAPSHOT-AAD/v1";

pub const SNAP2_FLOOR_DOMAIN: &[u8] = b"DRGSNAP2/FLOOR/v1";
pub const SNAP2_COMMIT_DOMAIN: &[u8] = b"DRGSNAP2/COMMIT/v1";
pub const SNAP2_DIGEST_DOMAIN: &[u8] = b"DRGSNAP2/DIG/v1";
pub const SNAP2_NONCE_INFO: &[u8] = b"DRGSNAP2/NONCE/v1";
pub const SNAP2_BELT_WAL_KEY_INFO: &[u8] = b"DRGSNAP2/BELT-WAL-KEY/v1";
const SNAP2_BELT_WAL_AAD_DOMAIN: &[u8] = b"DRGSNAP2/BELT-WAL-AAD/v1";
const SNAP2_BELT_WAL_NONCE_DOMAIN: &[u8] = b"DRGSNAP2/BELT-WAL-NONCE/v1";
const SNAP2_NONCE_SEED_INFO: &[u8] = b"DRGSNAP2/NONCE-SEED/v1";
const SNAP2_FLOOR_CHAL_INFO: &[u8] = b"DRGSNAP2/FLOOR-CHAL/v1";
const SNAP2_COMMIT_CHAL_INFO: &[u8] = b"DRGSNAP2/COMMIT-CHAL/v1";
/// Authenticated `QSAGBLT1` IndexedDB WAL envelope magic (`8` bytes).
pub const BELT_WAL_ENVELOPE_MAGIC: &[u8; 8] = b"DRGBLT2\0";
/// `DRGSNAP2/FLOOR/v1 (17) || chan_nym (32) || epoch (8 LE) || msg_digest (32) || challenge_nonce (32) || vendor (1)`.
pub const QUORUM_FLOOR_MESSAGE_LEN: usize = 17 + 32 + 8 + 32 + 32 + 1;
/// `DRGSNAP2/COMMIT/v1 (18) || chan_nym (32) || epoch (8 LE) || msg_digest (32) || challenge_nonce (32) || vendor (1)`.
pub const QUORUM_COMMIT_MESSAGE_LEN: usize = 18 + 32 + 8 + 32 + 32 + 1;
/// Packed wire length of [`QuorumEnclaveKey`]
/// (`vendor (1) || ed448 (57) || mldsa87 (2,592)`).
pub const QUORUM_ENCLAVE_KEY_LEN: usize = 1 + ENCLAVE_ED448_PK_LEN + ENCLAVE_MLDSA87_PK_LEN;
/// Packed wire length of [`QuorumFloorAttestation`] (`vendor (1) || enclave_key_id (32) ||
/// chan_nym (32) || epoch (8) || msg_digest (32) || challenge_nonce (32) || ed448_sig (114) ||
/// mldsa87_sig (4,627)`).
pub const QUORUM_ATTESTATION_LEN: usize =
    1 + 32 + 32 + 8 + 32 + 32 + ENCLAVE_ED448_SIG_LEN + ENCLAVE_MLDSA87_SIG_LEN;
/// RFC 8032 Ed448 verifying key length of a quorum enclave identity.
pub const ENCLAVE_ED448_PK_LEN: usize = dregg_id::ed448::PUBLIC_KEY_LEN;
/// RFC 8032 Ed448 signature length of a quorum enclave countersignature.
pub const ENCLAVE_ED448_SIG_LEN: usize = dregg_id::ed448::SIGNATURE_LEN;
/// FIPS 204 ML-DSA-87 verifying key length of a quorum enclave identity.
pub const ENCLAVE_MLDSA87_PK_LEN: usize = 2592;
/// FIPS 204 ML-DSA-87 signature length of a quorum enclave countersignature.
pub const ENCLAVE_MLDSA87_SIG_LEN: usize = 4627;
/// Domain of [`QuorumEnclaveKey::key_id`].
pub const SNAP2_ENCLAVE_KEY_DOMAIN: &[u8] = b"DRGSNAP2/ENCLAVE-KEY/v2";
/// RFC 8032 / FIPS 204 context string both legs of an enclave countersignature are made under.
pub const SNAP2_ENCLAVE_SIG_CTX: &[u8] = b"DRGSNAP2/ENCLAVE-SIG/v2";
/// Exact encoded byte length of an inner idle `QSAGBLT1` [`BeltLatchState`] (`49 B`).
pub const BELT_LATCH_IDLE_LEN: usize = BELT_LATCH_IDLE_BYTES;
/// Exact encoded byte length of an inner latched `QSAGBLT1` [`BeltLatchState`] (`125 B`).
pub const BELT_LATCH_LATCHED_LEN: usize = BELT_LATCH_LATCHED_BYTES;
/// Exact encoded byte length of a keyed AES-256-GCM sealed idle `DRGBLT2` belt record:
/// `magic (8) || chan_nym (32) || nonce (12) || ct (49) || tag (16) = 117 B`.
pub const BELT_SEALED_IDLE_LEN: usize = 8 + 32 + 12 + BELT_LATCH_IDLE_LEN + 16;
/// Exact encoded byte length of a keyed AES-256-GCM sealed latched `DRGBLT2` belt record:
/// `magic (8) || chan_nym (32) || nonce (12) || ct (125) || tag (16) = 193 B`.
pub const BELT_SEALED_LATCHED_LEN: usize = 8 + 32 + 12 + BELT_LATCH_LATCHED_LEN + 16;

pub const MAX_STEERING_COORDS: usize = 4096;
pub const MAX_STEERING_LABEL_BYTES: usize = 256;
pub const MAX_CHANNEL_CHECKPOINTS: usize = 256;
pub const MAX_KV_INDEX_ENTRIES: usize = 256;
pub const MAX_SNAPSHOT_NOTE_BYTES: usize = 65_536;
pub const CHECKPOINT_ENCODED_LEN: usize = 32 + 32 + 32 + 32 + 4 + 4 + 8 + 32;
pub const KV_ENTRY_ENCODED_LEN: usize = 32 + 8 + 4 + 32;
pub const SNAPSHOT_LATCH_ANCHOR_LEN: usize = 8 + 8 + 8 + 8 + 32;

const VAULT_BLOB_MIN: usize = 12 + 16;

fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut k = Zeroizing::new([0u8; 64]);
    if key.len() > 64 {
        k[..32].copy_from_slice(&sha256(key));
    } else {
        k[..key.len()].copy_from_slice(key);
    }
    let mut inner = Zeroizing::new(Vec::with_capacity(64 + msg.len()));
    inner.extend(k.iter().map(|&b| b ^ 0x36));
    inner.extend_from_slice(msg);
    let inner_hash = sha256(&inner);
    let mut outer = Zeroizing::new(Vec::with_capacity(64 + 32));
    outer.extend(k.iter().map(|&b| b ^ 0x5c));
    outer.extend_from_slice(&inner_hash);
    sha256(&outer)
}

/// HKDF-SHA256 (RFC 5869) with one output block of 32 bytes.
pub fn hkdf32(salt: &[u8], ikm: &[u8], info: &[u8]) -> [u8; 32] {
    let prk = Zeroizing::new(hmac_sha256(salt, ikm));
    let mut t = Vec::with_capacity(info.len() + 1);
    t.extend_from_slice(info);
    t.push(1);
    hmac_sha256(&*prk, &t)
}

/// Monotonic high-water latch anchor for `DRGSNAP1` snapshots (`64` bytes encoded), modeled after
/// `dregg-belt`'s `BeltLatch` (`LedgerCheckpoint` / `FsBeltWal::open_existing_at_least`).
///
/// Retaining this anchor outside the untrusted snapshot blob store ensures that even the *very
/// first* `snapshot_open` after a vault restore unconditionally rejects stale snapshots below
/// `(epoch, revision, checkpoint_seq, checkpoint_cum_fee)` as well as equivocating snapshots at
/// the exact anchored revision with a mismatched MAC tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SnapshotLatchAnchor {
    pub epoch: u64,
    pub revision: u64,
    pub checkpoint_seq: u64,
    pub checkpoint_cum_fee: u64,
    pub tag: [u8; 32],
}

impl SnapshotLatchAnchor {
    pub fn encode(&self) -> [u8; SNAPSHOT_LATCH_ANCHOR_LEN] {
        let mut out = [0u8; SNAPSHOT_LATCH_ANCHOR_LEN];
        out[0..8].copy_from_slice(&self.epoch.to_le_bytes());
        out[8..16].copy_from_slice(&self.revision.to_le_bytes());
        out[16..24].copy_from_slice(&self.checkpoint_seq.to_le_bytes());
        out[24..32].copy_from_slice(&self.checkpoint_cum_fee.to_le_bytes());
        out[32..64].copy_from_slice(&self.tag);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SNAPSHOT_LATCH_ANCHOR_LEN {
            return None;
        }
        Some(Self {
            epoch: u64::from_le_bytes(bytes[0..8].try_into().ok()?),
            revision: u64::from_le_bytes(bytes[8..16].try_into().ok()?),
            checkpoint_seq: u64::from_le_bytes(bytes[16..24].try_into().ok()?),
            checkpoint_cum_fee: u64::from_le_bytes(bytes[24..32].try_into().ok()?),
            tag: bytes[32..64].try_into().ok()?,
        })
    }

    /// Ordering key `(epoch, revision, checkpoint_seq, checkpoint_cum_fee)` for monotonic ratchets.
    pub const fn water_mark(&self) -> (u64, u64, u64, u64) {
        (self.epoch, self.revision, self.checkpoint_seq, self.checkpoint_cum_fee)
    }
}

/// Hardware TEE vendor class. A quorum is [`ENCLAVE_QUORUM`] of the pinned enclaves, one per vendor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TeeVendor {
    AmdSevSnp = 0,
    IntelTdx = 1,
    AwsNitro = 2,
}

impl TeeVendor {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::AmdSevSnp),
            1 => Some(Self::IntelTdx),
            2 => Some(Self::AwsNitro),
            _ => None,
        }
    }
}

/// Trusted enclave attestation signing identity paired with its hardware vendor class: a hybrid
/// RFC 8032 Ed448 + FIPS 204 ML-DSA-87 key pair, and a countersignature is accepted only when
/// **both** legs verify. Ed25519 (a 256-bit curve the December 2026 NSA advisory flags) is not
/// accepted; the lattice leg keeps a floor quorum unforgeable even against a quantum adversary,
/// and the Ed448 leg keeps it unforgeable if ML-DSA falls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumEnclaveKey {
    pub vendor: TeeVendor,
    pub ed448: [u8; ENCLAVE_ED448_PK_LEN],
    /// Encoded ML-DSA-87 verifying key.
    pub mldsa87: [u8; ENCLAVE_MLDSA87_PK_LEN],
}

impl QuorumEnclaveKey {
    /// `SHA-256(SNAP2_ENCLAVE_KEY_DOMAIN || vendor || ed448 || mldsa87)`: the identity an attestation
    /// names, committing to the vendor class and both verifying keys.
    pub fn key_id(&self) -> [u8; 32] {
        let mut m = Vec::with_capacity(SNAP2_ENCLAVE_KEY_DOMAIN.len() + QUORUM_ENCLAVE_KEY_LEN);
        m.extend_from_slice(SNAP2_ENCLAVE_KEY_DOMAIN);
        m.push(self.vendor as u8);
        m.extend_from_slice(&self.ed448);
        m.extend_from_slice(&self.mldsa87);
        sha256(&m)
    }

    /// Both verifying keys decode: Ed448 strictly (canonical, not small-order) and ML-DSA-87 at its
    /// exact encoded length.
    pub fn is_well_formed(&self) -> bool {
        dregg_id::ed448::Ed448VerifyingKey::from_bytes(self.ed448).is_ok() && mldsa87_vk(&self.mldsa87).is_some()
    }

    /// Verify both legs of a countersignature over `msg` under [`SNAP2_ENCLAVE_SIG_CTX`].
    pub fn verify(
        &self,
        msg: &[u8],
        ed448_sig: &[u8; ENCLAVE_ED448_SIG_LEN],
        mldsa87_sig: &[u8; ENCLAVE_MLDSA87_SIG_LEN],
    ) -> bool {
        let ed_ok = dregg_id::ed448::Ed448VerifyingKey::from_bytes(self.ed448)
            .and_then(|vk| {
                vk.verify_ctx_strict(SNAP2_ENCLAVE_SIG_CTX, msg, &dregg_id::ed448::Ed448Signature::from_bytes(*ed448_sig))
            })
            .is_ok();
        let ml_ok = (|| {
            let vk = mldsa87_vk(&self.mldsa87)?;
            let enc = ml_dsa::EncodedSignature::<ml_dsa::MlDsa87>::try_from(&mldsa87_sig[..]).ok()?;
            let sig = ml_dsa::Signature::<ml_dsa::MlDsa87>::decode(&enc)?;
            Some(vk.verify_with_context(msg, SNAP2_ENCLAVE_SIG_CTX, &sig))
        })()
        .unwrap_or(false);
        ed_ok & ml_ok
    }

    pub fn encode(&self) -> [u8; QUORUM_ENCLAVE_KEY_LEN] {
        let mut out = [0u8; QUORUM_ENCLAVE_KEY_LEN];
        out[0] = self.vendor as u8;
        out[1..1 + ENCLAVE_ED448_PK_LEN].copy_from_slice(&self.ed448);
        out[1 + ENCLAVE_ED448_PK_LEN..].copy_from_slice(&self.mldsa87);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != QUORUM_ENCLAVE_KEY_LEN {
            return None;
        }
        Some(Self {
            vendor: TeeVendor::from_u8(bytes[0])?,
            ed448: bytes[1..1 + ENCLAVE_ED448_PK_LEN].try_into().ok()?,
            mldsa87: bytes[1 + ENCLAVE_ED448_PK_LEN..].try_into().ok()?,
        })
    }
}

fn mldsa87_vk(pk: &[u8]) -> Option<ml_dsa::VerifyingKey<ml_dsa::MlDsa87>> {
    let enc = ml_dsa::EncodedVerifyingKey::<ml_dsa::MlDsa87>::try_from(pk).ok()?;
    Some(ml_dsa::VerifyingKey::decode(&enc))
}

/// Hybrid enclave countersignature over
/// `DRGSNAP2/FLOOR/v1 || chan_nym || epoch_le8 || msg_digest || challenge_nonce || vendor`
/// (or the `DRGSNAP2/COMMIT/v1` message), by the enclave whose [`QuorumEnclaveKey::key_id`] is
/// `enclave_key_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumFloorAttestation {
    pub vendor: TeeVendor,
    pub enclave_key_id: [u8; 32],
    pub chan_nym: [u8; 32],
    pub epoch: u64,
    pub msg_digest: [u8; 32],
    /// Fresh 32-byte client-supplied challenge nonce binding this floor/commit response to the
    /// live query (prevents replaying historical signed floor responses if local WAL is lost).
    pub challenge_nonce: [u8; 32],
    pub ed448_signature: [u8; ENCLAVE_ED448_SIG_LEN],
    pub mldsa87_signature: [u8; ENCLAVE_MLDSA87_SIG_LEN],
}

impl QuorumFloorAttestation {
    pub fn encode(&self) -> [u8; QUORUM_ATTESTATION_LEN] {
        let mut out = [0u8; QUORUM_ATTESTATION_LEN];
        out[0] = self.vendor as u8;
        out[1..33].copy_from_slice(&self.enclave_key_id);
        out[33..65].copy_from_slice(&self.chan_nym);
        out[65..73].copy_from_slice(&self.epoch.to_le_bytes());
        out[73..105].copy_from_slice(&self.msg_digest);
        out[105..137].copy_from_slice(&self.challenge_nonce);
        out[137..137 + ENCLAVE_ED448_SIG_LEN].copy_from_slice(&self.ed448_signature);
        out[137 + ENCLAVE_ED448_SIG_LEN..].copy_from_slice(&self.mldsa87_signature);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != QUORUM_ATTESTATION_LEN {
            return None;
        }
        Some(Self {
            vendor: TeeVendor::from_u8(bytes[0])?,
            enclave_key_id: bytes[1..33].try_into().ok()?,
            chan_nym: bytes[33..65].try_into().ok()?,
            epoch: u64::from_le_bytes(bytes[65..73].try_into().ok()?),
            msg_digest: bytes[73..105].try_into().ok()?,
            challenge_nonce: bytes[105..137].try_into().ok()?,
            ed448_signature: bytes[137..137 + ENCLAVE_ED448_SIG_LEN].try_into().ok()?,
            mldsa87_signature: bytes[137 + ENCLAVE_ED448_SIG_LEN..].try_into().ok()?,
        })
    }
}

/// Enclaves of distinct vendors that must countersign a commit, or answer for the floor.
pub const ENCLAVE_QUORUM: usize = 2;

/// Two quorums meet in an enclave, and not only in a vendor, when each vendor has one enclave: with
/// two of one vendor, a commit by `{A1, B}` and a floor from `{A2, C}` share nobody (Lean
/// `Dsig.Crypto.BeltLatch.tooth_disjoint_quorums`).
fn one_enclave_per_vendor(enclaves: &[QuorumEnclaveKey]) -> Result<(), String> {
    let vendors: BTreeSet<_> = enclaves.iter().map(|k| k.vendor).collect();
    if vendors.len() != enclaves.len() {
        return Err("quorum enclaves must be one per TEE vendor".into());
    }
    Ok(())
}

/// The pinned enclave `att` names (same vendor class and key id), if any.
fn trusted_enclave<'a>(trusted_enclaves: &'a [QuorumEnclaveKey], att: &QuorumFloorAttestation) -> Option<&'a QuorumEnclaveKey> {
    trusted_enclaves
        .iter()
        .find(|k| k.vendor == att.vendor && ct_eq_32(&k.key_id(), &att.enclave_key_id))
}

/// Canonical `122`-byte floor-query message countersigned by each TEE quorum enclave under
/// `DRGSNAP2/FLOOR/v1`, bound to a fresh vault-minted `challenge_nonce`.
pub fn quorum_floor_message(
    chan_nym: &[u8; 32],
    epoch: u64,
    msg_digest: &[u8; 32],
    challenge_nonce: &[u8; 32],
    vendor: TeeVendor,
) -> [u8; QUORUM_FLOOR_MESSAGE_LEN] {
    let mut out = [0u8; QUORUM_FLOOR_MESSAGE_LEN];
    out[0..17].copy_from_slice(SNAP2_FLOOR_DOMAIN);
    out[17..49].copy_from_slice(chan_nym);
    out[49..57].copy_from_slice(&epoch.to_le_bytes());
    out[57..89].copy_from_slice(msg_digest);
    out[89..121].copy_from_slice(challenge_nonce);
    out[121] = vendor as u8;
    out
}

/// Canonical `123`-byte commit message countersigned by each TEE quorum enclave under
/// `DRGSNAP2/COMMIT/v1`, cryptographically disjoint from [`quorum_floor_message`] so a floor quote
/// can never be replayed as a commit attestation.
pub fn quorum_commit_message(
    chan_nym: &[u8; 32],
    epoch: u64,
    msg_digest: &[u8; 32],
    challenge_nonce: &[u8; 32],
    vendor: TeeVendor,
) -> [u8; QUORUM_COMMIT_MESSAGE_LEN] {
    let mut out = [0u8; QUORUM_COMMIT_MESSAGE_LEN];
    out[0..18].copy_from_slice(SNAP2_COMMIT_DOMAIN);
    out[18..50].copy_from_slice(chan_nym);
    out[50..58].copy_from_slice(&epoch.to_le_bytes());
    out[58..90].copy_from_slice(msg_digest);
    out[90..122].copy_from_slice(challenge_nonce);
    out[122] = vendor as u8;
    out
}

/// Verify a `chan_nym`-keyed distinct-vendor quorum monotone floor response (`DRGSNAP2/FLOOR/v1`)
/// bound to a fresh non-zero `challenge_nonce`.
///
/// Requires valid hybrid countersignatures (strict RFC 8032 Ed448 **and** FIPS 204 ML-DSA-87, see
/// [`QuorumEnclaveKey`]) from at least `2` distinct hardware vendors in `trusted_enclaves` bound to
/// `(chan_nym, challenge_nonce)`, and returns `max(epoch)` over
/// all **validly verified** responses (preventing signature-poisoning DoS/rollback).
///
/// With one enclave per vendor the quorum that committed an epoch and the one that answers here share
/// an enclave, so the floor is at least every committed epoch when no enclave lies (Lean
/// `Dsig.Crypto.BeltLatch.committed_epoch_reaches_floor`). If the shared one lies, the floor can be
/// too low: two of three does not tolerate a lying enclave.
pub fn verify_quorum_floor(
    chan_nym: &[u8; 32],
    challenge_nonce: &[u8; 32],
    trusted_enclaves: &[QuorumEnclaveKey],
    attestations: &[QuorumFloorAttestation],
) -> Result<u64, String> {
    if ct_eq_32(challenge_nonce, &[0u8; 32]) {
        return Err("DRGSNAP2 quorum floor challenge_nonce must be non-zero".into());
    }
    one_enclave_per_vendor(trusted_enclaves)?;
    let mut seen_keys = BTreeSet::new();
    let mut vendors = BTreeSet::new();
    let mut max_epoch = 0u64;
    for att in attestations {
        if !ct_eq_32(&att.chan_nym, chan_nym) || !ct_eq_32(&att.challenge_nonce, challenge_nonce) {
            continue;
        }
        let Some(key) = trusted_enclave(trusted_enclaves, att) else { continue };
        if seen_keys.contains(&att.enclave_key_id) {
            continue;
        }
        let msg = quorum_floor_message(
            &att.chan_nym,
            att.epoch,
            &att.msg_digest,
            &att.challenge_nonce,
            att.vendor,
        );
        if key.verify(&msg, &att.ed448_signature, &att.mldsa87_signature) {
            seen_keys.insert(att.enclave_key_id);
            vendors.insert(att.vendor);
            max_epoch = max_epoch.max(att.epoch);
        }
    }
    if vendors.len() < ENCLAVE_QUORUM {
        return Err(format!(
            "DRGSNAP2 quorum floor requires >= 2 distinct TEE vendors matching challenge_nonce, got {}",
            vendors.len()
        ));
    }
    Ok(max_epoch)
}

/// Verify that `>= 2` distinct-vendor enclaves countersigned the exact
/// `(chan_nym, epoch, msg_digest, challenge_nonce)` under `DRGSNAP2/COMMIT/v1`.
pub fn verify_quorum_commit(
    chan_nym: &[u8; 32],
    epoch: u64,
    msg_digest: &[u8; 32],
    challenge_nonce: &[u8; 32],
    trusted_enclaves: &[QuorumEnclaveKey],
    attestations: &[QuorumFloorAttestation],
) -> Result<(), String> {
    if ct_eq_32(challenge_nonce, &[0u8; 32]) {
        return Err("DRGSNAP2 quorum commit challenge_nonce must be non-zero".into());
    }
    one_enclave_per_vendor(trusted_enclaves)?;
    let mut seen_keys = BTreeSet::new();
    let mut vendors = BTreeSet::new();
    for att in attestations {
        if att.epoch != epoch
            || !ct_eq_32(&att.chan_nym, chan_nym)
            || !ct_eq_32(&att.msg_digest, msg_digest)
            || !ct_eq_32(&att.challenge_nonce, challenge_nonce)
        {
            continue;
        }
        let Some(key) = trusted_enclave(trusted_enclaves, att) else { continue };
        if seen_keys.contains(&att.enclave_key_id) {
            continue;
        }
        let msg = quorum_commit_message(
            &att.chan_nym,
            att.epoch,
            &att.msg_digest,
            &att.challenge_nonce,
            att.vendor,
        );
        if key.verify(&msg, &att.ed448_signature, &att.mldsa87_signature) {
            seen_keys.insert(att.enclave_key_id);
            vendors.insert(att.vendor);
        }
    }
    if vendors.len() < ENCLAVE_QUORUM {
        return Err(format!(
            "DRGSNAP2 quorum commit requires >= 2 distinct TEE vendors matching challenge_nonce, got {}",
            vendors.len()
        ));
    }
    Ok(())
}

/// Compute the canonical `DRGSNAP2` state digest:
/// `BLAKE3("DRGSNAP2/DIG/v1" || chan_nym || epoch || seq || cum_fee || mmr_root || steering_hash || kv_hash || prev_tag)`.
#[allow(clippy::too_many_arguments)]
pub fn snap2_digest(
    chan_nym: &[u8; 32],
    epoch: u64,
    seq: u64,
    cum_fee: u64,
    mmr_root: &[u8; 32],
    steering_hash: &[u8; 32],
    kv_hash: &[u8; 32],
    prev_tag: &[u8; 32],
) -> [u8; 32] {
    let mut pre = Vec::with_capacity(SNAP2_DIGEST_DOMAIN.len() + 32 * 5 + 8 * 3);
    pre.extend_from_slice(SNAP2_DIGEST_DOMAIN);
    pre.extend_from_slice(chan_nym);
    pre.extend_from_slice(&epoch.to_le_bytes());
    pre.extend_from_slice(&seq.to_le_bytes());
    pre.extend_from_slice(&cum_fee.to_le_bytes());
    pre.extend_from_slice(mmr_root);
    pre.extend_from_slice(steering_hash);
    pre.extend_from_slice(kv_hash);
    pre.extend_from_slice(prev_tag);
    blake3_hash(&pre)
}

/// Output of arming [`BeltLatchState`] (wrapped in keyed AES-256-GCM `DRGBLT2`, `193 B`
/// latched) before releasing a `DRGSNAP2` snapshot ciphertext or channel voucher.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snap2BeltAttempt {
    pub chan_nym: [u8; 32],
    pub epoch: u64,
    pub msg_digest: [u8; 32],
    pub retry_salt: [u8; 32],
    /// Deterministic context-bound AEAD nonce:
    /// `HKDF-SHA256(retry_salt, vault_key, "DRGSNAP2/NONCE/v1" || chan_nym || epoch_le8 || msg_digest)[:12]`.
    pub aead_nonce: [u8; 12],
    /// Authenticated `DRGBLT2` (`193 B`) sealed `QSAGBLT1` record for IndexedDB WAL persistence.
    pub belt_latched: Vec<u8>,
    pub floor_quorum: u64,
    pub was_idempotent_retry: bool,
}

/// Monotonic `DRGTAB01` post-quantum PayWord tab recovery checkpoint (`176` bytes encoded):
/// `tab_id (32) || allowance_id (32) || chain_id (32) || pay_root (32)
///  || max_ticks (4 LE) || tick (4 LE) || unit_price (8 LE) || preimage (32)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabCheckpoint {
    pub tab_id: [u8; 32],
    pub allowance_id: [u8; 32],
    pub chain_id: [u8; 32],
    pub pay_root: [u8; 32],
    pub max_ticks: u32,
    pub tick: u32,
    pub unit_price: u64,
    pub preimage: [u8; 32],
}

impl TabCheckpoint {
    /// Cumulative fee (`tick * unit_price`) paid on this tab.
    #[inline]
    pub const fn cum_fee(&self) -> Option<u64> {
        (self.tick as u64).checked_mul(self.unit_price)
    }

    /// Total deposit (`max_ticks * unit_price`) committed by `pay_root`.
    #[inline]
    pub const fn max_spend(&self) -> Option<u64> {
        (self.max_ticks as u64).checked_mul(self.unit_price)
    }

    /// Canonical `108 B` `DTIK0001` tick frame for this checkpoint.
    #[inline]
    pub const fn to_frame(&self) -> TabTickFrame {
        TabTickFrame {
            tab_id: self.tab_id,
            allowance_id: self.allowance_id,
            tick: self.tick,
            preimage: self.preimage,
        }
    }

    /// Canonical `108 B` `DVCH0001` settlement voucher for this checkpoint.
    #[inline]
    pub const fn to_voucher(&self) -> TabTickVoucher {
        TabTickVoucher {
            tab_id: self.tab_id,
            allowance_id: self.allowance_id,
            tick: self.tick,
            preimage: self.preimage,
        }
    }

    /// Canonical `184 B` `DRGTAB01` [`TabVoucherBinding`] ready for attachment to a `DRGDEL02` bundle.
    #[inline]
    pub const fn to_voucher_binding(&self) -> TabVoucherBinding {
        TabVoucherBinding {
            voucher: self.to_voucher(),
            chain_id: self.chain_id,
            pay_root: self.pay_root,
            max_ticks: self.max_ticks,
            unit_price: self.unit_price,
        }
    }

    pub fn validate_terms(&self) -> Result<(), String> {
        if self.tab_id == [0u8; 32] {
            return Err("snapshot tab checkpoint tab_id must be non-zero".into());
        }
        if self.allowance_id == [0u8; 32]
            || self.chain_id == [0u8; 32]
            || self.pay_root == [0u8; 32]
        {
            return Err("snapshot tab checkpoint allowance_id, chain_id, and pay_root must be non-zero".into());
        }
        if self.max_ticks == 0 || self.max_ticks > MAX_ALLOWANCE_TICKS {
            return Err("snapshot tab checkpoint max_ticks out of range".into());
        }
        if self.tick == 0 || self.tick > self.max_ticks {
            return Err("snapshot tab checkpoint tick must be in 1..=max_ticks".into());
        }
        if self.unit_price == 0 {
            return Err("snapshot tab checkpoint unit_price must be non-zero".into());
        }
        if self.max_spend().is_none() {
            return Err("snapshot tab checkpoint max_ticks * unit_price overflow".into());
        }
        Ok(())
    }

    pub fn encode(&self) -> [u8; CHECKPOINT_ENCODED_LEN] {
        let mut out = [0u8; CHECKPOINT_ENCODED_LEN];
        out[0..32].copy_from_slice(&self.tab_id);
        out[32..64].copy_from_slice(&self.allowance_id);
        out[64..96].copy_from_slice(&self.chain_id);
        out[96..128].copy_from_slice(&self.pay_root);
        out[128..132].copy_from_slice(&self.max_ticks.to_le_bytes());
        out[132..136].copy_from_slice(&self.tick.to_le_bytes());
        out[136..144].copy_from_slice(&self.unit_price.to_le_bytes());
        out[144..176].copy_from_slice(&self.preimage);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != CHECKPOINT_ENCODED_LEN {
            return None;
        }
        Some(Self {
            tab_id: bytes[0..32].try_into().ok()?,
            allowance_id: bytes[32..64].try_into().ok()?,
            chain_id: bytes[64..96].try_into().ok()?,
            pay_root: bytes[96..128].try_into().ok()?,
            max_ticks: u32::from_le_bytes(bytes[128..132].try_into().ok()?),
            tick: u32::from_le_bytes(bytes[132..136].try_into().ok()?),
            unit_price: u64::from_le_bytes(bytes[136..144].try_into().ok()?),
            preimage: bytes[144..176].try_into().ok()?,
        })
    }
}

/// Private residual-stream steering vector sealed inside the `prf` vault (`Q8.7` quantized `i16`
/// coordinates + target layer index + signed milli-gain).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SteeringVector {
    pub layer_idx: u16,
    pub scale_milli: i32,
    pub label: String,
    pub coords_q7: Vec<i16>,
}

/// Blinded conversation-prefix KV-cache entry (`76` bytes encoded).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KvPrefixEntry {
    pub prefix_hmac: [u8; 32],
    pub model_id: u64,
    pub token_count: u32,
    pub kv_commitment: [u8; 32],
}

impl KvPrefixEntry {
    pub fn encode(&self) -> [u8; KV_ENTRY_ENCODED_LEN] {
        let mut out = [0u8; KV_ENTRY_ENCODED_LEN];
        out[0..32].copy_from_slice(&self.prefix_hmac);
        out[32..40].copy_from_slice(&self.model_id.to_le_bytes());
        out[40..44].copy_from_slice(&self.token_count.to_le_bytes());
        out[44..76].copy_from_slice(&self.kv_commitment);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != KV_ENTRY_ENCODED_LEN {
            return None;
        }
        Some(Self {
            prefix_hmac: bytes[0..32].try_into().ok()?,
            model_id: u64::from_le_bytes(bytes[32..40].try_into().ok()?),
            token_count: u32::from_le_bytes(bytes[40..44].try_into().ok()?),
            kv_commitment: bytes[44..76].try_into().ok()?,
        })
    }
}

/// Structured versioned session snapshot (`DRGSNAP1` v1) sealed in the `WebAuthn prf` vault.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionSnapshot {
    pub epoch: u64,
    pub revision: u64,
    pub checkpoints: BTreeMap<[u8; 32], TabCheckpoint>,
    pub active_channel: Option<[u8; 32]>,
    pub steering: Option<SteeringVector>,
    pub kv_entries: Vec<KvPrefixEntry>,
    pub note: String,
}

fn take_exact<'a>(rest: &mut &'a [u8], n: usize, what: &str) -> Result<&'a [u8], String> {
    if rest.len() < n {
        return Err(format!("snapshot truncated in {what}"));
    }
    let (head, tail) = rest.split_at(n);
    *rest = tail;
    Ok(head)
}

impl SessionSnapshot {
    /// Active tab's monotonic `DRGTAB01` checkpoint, if any.
    pub fn checkpoint(&self) -> Option<&TabCheckpoint> {
        self.active_channel.and_then(|ch| self.checkpoints.get(&ch))
    }

    /// Latest monotonic checkpoint recorded for `tab_id`, if any.
    pub fn tab_checkpoint(&self, tab_id: &[u8; 32]) -> Option<&TabCheckpoint> {
        self.checkpoints.get(tab_id)
    }

    /// Checked aggregate `(sum_ticks, sum_cum_fee)` progress across all tracked tabs.
    pub fn aggregate_tab_progress(&self) -> Result<(u64, u64), String> {
        let mut sum_ticks = 0u64;
        let mut sum_fee = 0u64;
        for cp in self.checkpoints.values() {
            let fee = cp
                .cum_fee()
                .ok_or_else(|| "tab checkpoint cum_fee overflow".to_string())?;
            sum_ticks = sum_ticks
                .checked_add(u64::from(cp.tick))
                .ok_or_else(|| "aggregate tab checkpoint tick overflow".to_string())?;
            sum_fee = sum_fee
                .checked_add(fee)
                .ok_or_else(|| "aggregate tab checkpoint cum_fee overflow".to_string())?;
        }
        Ok((sum_ticks, sum_fee))
    }

    pub fn encode(&self) -> Result<Vec<u8>, String> {
        if self.revision == 0 {
            return Err("snapshot revision must be >= 1".into());
        }
        if self.checkpoints.len() > MAX_CHANNEL_CHECKPOINTS {
            return Err(format!("checkpoints exceeds {MAX_CHANNEL_CHECKPOINTS}"));
        }
        if self.kv_entries.len() > MAX_KV_INDEX_ENTRIES {
            return Err(format!("kv_entries exceeds {MAX_KV_INDEX_ENTRIES}"));
        }
        if self.note.len() > MAX_SNAPSHOT_NOTE_BYTES {
            return Err(format!("snapshot note exceeds {MAX_SNAPSHOT_NOTE_BYTES} bytes"));
        }
        match self.active_channel {
            None => {
                if !self.checkpoints.is_empty() {
                    return Err("active_channel must be set when checkpoints is non-empty".into());
                }
            }
            Some(active) => {
                if !self.checkpoints.contains_key(&active) {
                    return Err("active_channel does not reference a present checkpoint".into());
                }
            }
        }
        let _ = self.aggregate_tab_progress()?;
        let mut out = Vec::with_capacity(
            64 + self.checkpoints.len() * CHECKPOINT_ENCODED_LEN
                + self.kv_entries.len() * KV_ENTRY_ENCODED_LEN
                + self.note.len(),
        );
        out.extend_from_slice(SNAPSHOT_MAGIC);
        out.push(SNAPSHOT_VERSION);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.revision.to_le_bytes());
        out.extend_from_slice(&(self.checkpoints.len() as u16).to_le_bytes());
        for (ch, cp) in &self.checkpoints {
            if *ch == [0u8; 32] || cp.tab_id != *ch {
                return Err("tab checkpoint key must match non-zero tab_id".into());
            }
            cp.validate_terms()?;
            out.extend_from_slice(&cp.encode());
        }
        match self.active_channel {
            None => out.push(0),
            Some(ch) => {
                out.push(1);
                out.extend_from_slice(&ch);
            }
        }
        match &self.steering {
            None => out.push(0),
            Some(st) => {
                if st.coords_q7.is_empty() || st.coords_q7.len() > MAX_STEERING_COORDS {
                    return Err(format!("steering coords length must be in 1..={MAX_STEERING_COORDS}"));
                }
                if st.label.len() > MAX_STEERING_LABEL_BYTES {
                    return Err(format!("steering label exceeds {MAX_STEERING_LABEL_BYTES} bytes"));
                }
                out.push(1);
                out.extend_from_slice(&st.layer_idx.to_le_bytes());
                out.extend_from_slice(&st.scale_milli.to_le_bytes());
                out.extend_from_slice(&(st.label.len() as u16).to_le_bytes());
                out.extend_from_slice(st.label.as_bytes());
                out.extend_from_slice(&(st.coords_q7.len() as u16).to_le_bytes());
                for &c in &st.coords_q7 {
                    out.extend_from_slice(&c.to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&(self.kv_entries.len() as u16).to_le_bytes());
        for entry in &self.kv_entries {
            out.extend_from_slice(&entry.encode());
        }
        out.extend_from_slice(&(self.note.len() as u32).to_le_bytes());
        out.extend_from_slice(self.note.as_bytes());
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        let mut rest = bytes;
        if take_exact(&mut rest, 8, "magic")? != SNAPSHOT_MAGIC {
            return Err("invalid DRGSNAP1 snapshot magic".into());
        }
        let ver = take_exact(&mut rest, 1, "version")?[0];
        if ver != SNAPSHOT_VERSION {
            return Err(format!("unsupported DRGSNAP1 version {ver}"));
        }
        let epoch = u64::from_le_bytes(take_exact(&mut rest, 8, "epoch")?.try_into().unwrap());
        let revision = u64::from_le_bytes(take_exact(&mut rest, 8, "revision")?.try_into().unwrap());
        if revision == 0 {
            return Err("snapshot revision must be >= 1".into());
        }
        let cp_count = u16::from_le_bytes(take_exact(&mut rest, 2, "checkpoint_count")?.try_into().unwrap()) as usize;
        if cp_count > MAX_CHANNEL_CHECKPOINTS {
            return Err("checkpoints count exceeds bound".into());
        }
        let mut checkpoints = BTreeMap::new();
        let mut prev_tab: Option<[u8; 32]> = None;
        for _ in 0..cp_count {
            let raw = take_exact(&mut rest, CHECKPOINT_ENCODED_LEN, "checkpoint")?;
            let cp = TabCheckpoint::decode(raw).ok_or("malformed tab checkpoint")?;
            cp.validate_terms()?;
            if let Some(prev) = prev_tab {
                if cp.tab_id <= prev {
                    return Err("non-canonical or duplicate checkpoint tab_id ordering".into());
                }
            }
            prev_tab = Some(cp.tab_id);
            checkpoints.insert(cp.tab_id, cp);
        }
        let active_channel = match take_exact(&mut rest, 1, "has_active_channel")?[0] {
            0 => {
                if !checkpoints.is_empty() {
                    return Err("missing active_channel for non-empty checkpoints".into());
                }
                None
            }
            1 => {
                let ch: [u8; 32] = take_exact(&mut rest, 32, "active_channel")?.try_into().unwrap();
                if !checkpoints.contains_key(&ch) {
                    return Err("snapshot active_channel is not present in checkpoints".into());
                }
                Some(ch)
            }
            tag => return Err(format!("non-canonical has_active_channel tag {tag}")),
        };
        let steering = match take_exact(&mut rest, 1, "has_steering")?[0] {
            0 => None,
            1 => {
                let layer_idx = u16::from_le_bytes(take_exact(&mut rest, 2, "layer_idx")?.try_into().unwrap());
                let scale_milli = i32::from_le_bytes(take_exact(&mut rest, 4, "scale_milli")?.try_into().unwrap());
                let label_len = u16::from_le_bytes(take_exact(&mut rest, 2, "label_len")?.try_into().unwrap()) as usize;
                if label_len > MAX_STEERING_LABEL_BYTES {
                    return Err("steering label exceeds bound".into());
                }
                let label = String::from_utf8(take_exact(&mut rest, label_len, "label")?.to_vec())
                    .map_err(|_| "steering label is not UTF-8".to_string())?;
                let coords_len = u16::from_le_bytes(take_exact(&mut rest, 2, "coords_len")?.try_into().unwrap()) as usize;
                if coords_len == 0 || coords_len > MAX_STEERING_COORDS {
                    return Err("steering coords length outside 1..=4096".into());
                }
                let raw_coords = take_exact(&mut rest, 2 * coords_len, "coords_q7")?;
                let coords_q7: Vec<i16> = raw_coords
                    .chunks_exact(2)
                    .map(|c| i16::from_le_bytes([c[0], c[1]]))
                    .collect();
                Some(SteeringVector { layer_idx, scale_milli, label, coords_q7 })
            }
            tag => return Err(format!("non-canonical has_steering tag {tag}")),
        };
        let kv_count = u16::from_le_bytes(take_exact(&mut rest, 2, "kv_count")?.try_into().unwrap()) as usize;
        if kv_count > MAX_KV_INDEX_ENTRIES {
            return Err("kv_entries count exceeds bound".into());
        }
        let mut kv_entries = Vec::with_capacity(kv_count);
        for _ in 0..kv_count {
            let raw = take_exact(&mut rest, KV_ENTRY_ENCODED_LEN, "kv_entry")?;
            kv_entries.push(KvPrefixEntry::decode(raw).ok_or("malformed kv_entry")?);
        }
        let note_len = u32::from_le_bytes(take_exact(&mut rest, 4, "note_len")?.try_into().unwrap()) as usize;
        if note_len > MAX_SNAPSHOT_NOTE_BYTES {
            return Err("snapshot note exceeds bound".into());
        }
        let note = String::from_utf8(take_exact(&mut rest, note_len, "note")?.to_vec())
            .map_err(|_| "snapshot note is not UTF-8".to_string())?;
        if !rest.is_empty() {
            return Err("trailing bytes after DRGSNAP1 snapshot".into());
        }
        let snap = Self {
            epoch,
            revision,
            checkpoints,
            active_channel,
            steering,
            kv_entries,
            note,
        };
        let _ = snap.aggregate_tab_progress()?;
        Ok(snap)
    }
}

struct ActiveTab {
    payer: CheckpointedTabPayer,
    unit_price: u64,
}

/// One open passkey-delegated session with per-tab monotonic `DRGTAB01` (`dregg-tab`) PayWord
/// emission and a `BeltLatch`-modeled high-water anchor preventing `DRGSNAP1` rollback across
/// restores.
pub struct Session {
    pub epoch: u64,
    /// `sk_chan`. Ed25519 because `pk_chan` is a Solana account key (the channel's refund owner
    /// and L1 transaction signer, checked by `VerifyingKey::from_bytes` in `dreggference-node`'s
    /// pool open), an external constraint; it never signs inside this module. Value it authorizes
    /// is gated by the conjunctive ML-DSA-44 leg (`ANON_POOL_PQ_LEG_DOMAIN` in
    /// `keygate`/`dreggference-node`), not by this key or the passkey alone.
    key: SigningKey,
    vault_key: Option<Zeroizing<[u8; 32]>>,
    belt_wal_key: Option<Zeroizing<[u8; 32]>>,
    kv_index_key: Option<Zeroizing<[u8; 32]>>,
    latch_key: Option<Zeroizing<[u8; 32]>>,
    nk: Option<Zeroizing<[u8; 32]>>,
    /// Deterministic 100% post-quantum `TurboSHAKE256` (`0x1F`) + `ML-KEM-1024` custody hierarchy
    /// derived in linear memory from the same `WebAuthn prf` output (zero IndexedDB mnemonics).
    prf_custody: Option<FaceIdPrfCustody>,
    /// Per-`chan_nym` monotonic `QSAGBLT1` belt latch state (never shared across tabs).
    belts: BTreeMap<[u8; 32], BeltLatchState>,
    /// Trusted TEE enclave keys pinned once for this session (never supplied per-call).
    pinned_enclaves: Option<Vec<QuorumEnclaveKey>>,
    /// Vault-internal monotonic counter & secret seed for minting fresh challenge nonces.
    nonce_counter: u64,
    nonce_seed: Zeroizing<[u8; 32]>,
    /// Active single-use vault-minted floor challenge nonces keyed by `chan_nym`.
    pending_floor_nonces: BTreeMap<[u8; 32], [u8; 32]>,
    /// Active single-use vault-minted commit challenge nonces keyed by `(chan_nym, epoch, msg_digest)`.
    pending_commit_nonces: BTreeMap<([u8; 32], u64, [u8; 32]), [u8; 32]>,
    /// Active per-tab `dregg-tab` PayWord payers (volatile-zeroized on Drop).
    tabs: BTreeMap<[u8; 32], ActiveTab>,
    checkpoints: BTreeMap<[u8; 32], TabCheckpoint>,
    active_channel: Option<[u8; 32]>,
    revision: u64,
    latch_anchor: Option<SnapshotLatchAnchor>,
    /// Set when restored under a same-epoch [`SnapshotLatchAnchor`] until `snapshot_open` verifies
    /// a snapshot at or above the committed anchor (blocking any premature tick release or sealing).
    awaiting_anchor_sync: bool,
    /// Set when restored via [`Self::restore_genesis`] without a same-epoch [`SnapshotLatchAnchor`];
    /// refuses opening any `DRGSNAP1` snapshot with `revision > 1` so an unanchored reload can
    /// never roll an advanced session back to an intermediate revision.
    unanchored_genesis: bool,
}

impl Drop for Session {
    fn drop(&mut self) {
        // Overwrite SigningKey bytes with zeros when dropping the session (`tabs` zeroize on drop).
        self.key = SigningKey::from_bytes(&[0u8; 32]);
    }
}

impl Session {
    /// A fresh epoch key from 32 bytes of host randomness. The all-zero seed is what an
    /// unfilled buffer looks like, and its channel key is known to everyone, so it is refused.
    pub fn new(epoch: u64, seed: [u8; 32]) -> Result<Self, String> {
        let seed = Zeroizing::new(seed);
        if *seed == [0u8; 32] {
            return Err("the channel seed is all zero: fill it from crypto.getRandomValues".into());
        }
        let nonce_seed = Zeroizing::new(hkdf32(&epoch.to_le_bytes(), &*seed, SNAP2_NONCE_SEED_INFO));
        Ok(Self {
            epoch,
            key: SigningKey::from_bytes(&*seed),
            vault_key: None,
            belt_wal_key: None,
            kv_index_key: None,
            latch_key: None,
            nk: None,
            prf_custody: None,
            belts: BTreeMap::new(),
            pinned_enclaves: None,
            nonce_counter: 0,
            nonce_seed,
            pending_floor_nonces: BTreeMap::new(),
            pending_commit_nonces: BTreeMap::new(),
            tabs: BTreeMap::new(),
            checkpoints: BTreeMap::new(),
            active_channel: None,
            revision: 0,
            latch_anchor: None,
            awaiting_anchor_sync: false,
            unanchored_genesis: false,
        })
    }

    pub fn public(&self) -> [u8; 32] {
        self.key.verifying_key().to_bytes()
    }

    /// Tab-scoped `DRGDEL02` WebAuthn delegation challenge for `(self.public(), self.epoch, scope)`.
    pub fn challenge(&self, scope: &ChannelDelegationScope) -> [u8; 32] {
        delegation_challenge(&self.public(), self.epoch, scope)
    }

    /// Active tab's latest monotonic checkpoint, if any.
    pub fn checkpoint(&self) -> Option<&TabCheckpoint> {
        self.active_channel.and_then(|ch| self.checkpoints.get(&ch))
    }

    /// Currently active tab identifier, if any.
    pub fn active_channel(&self) -> Option<[u8; 32]> {
        self.active_channel
    }

    /// All recorded monotonic `DRGTAB01` checkpoints in this session.
    pub fn checkpoints(&self) -> &BTreeMap<[u8; 32], TabCheckpoint> {
        &self.checkpoints
    }

    /// Latest monotonic checkpoint recorded for `tab_id`, if any.
    pub fn tab_checkpoint(&self, tab_id: &[u8; 32]) -> Option<&TabCheckpoint> {
        self.checkpoints.get(tab_id)
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    /// Current committed `DRGSNAP1` high-water latch anchor, if any snapshot has been sealed or
    /// opened (or installed via [`Self::restore_at_least`] / [`Self::enforce_latch_anchor`]).
    pub fn latch_anchor(&self) -> Option<SnapshotLatchAnchor> {
        self.latch_anchor
    }

    /// Whether this session was restored against an external same-epoch high-water anchor and
    /// still requires `snapshot_open` to catch up before signing or sealing.
    pub fn is_awaiting_anchor_sync(&self) -> bool {
        self.awaiting_anchor_sync
    }

    /// Derive `vault_key`, `belt_wal_key`, `kv_index_key`, `latch_key`, `nk`, and `wrap_key` from
    /// the tap's `prf` output and wrap the channel key for later taps.
    /// Returns `nonce (12) || ciphertext (32) || tag (16)`; the nonce is synthetic
    /// ([`seal_siv`]), `nonce` is the host's contribution to it.
    pub fn open(&mut self, prf: &[u8; 32], nonce: [u8; 12]) -> Vec<u8> {
        let vk = Zeroizing::new(hkdf32(b"", prf, VAULT_INFO));
        let bwk = Zeroizing::new(hkdf32(b"", &*vk, SNAP2_BELT_WAL_KEY_INFO));
        self.vault_key = Some(vk);
        self.belt_wal_key = Some(bwk);
        self.kv_index_key = Some(Zeroizing::new(hkdf32(b"", prf, KV_INDEX_INFO)));
        self.latch_key = Some(Zeroizing::new(hkdf32(b"", prf, SNAPSHOT_LATCH_INFO)));
        self.nk = Some(Zeroizing::new(derive_nullifier_key(prf)));
        self.prf_custody = FaceIdPrfCustody::from_prf_secret(*prf).ok();
        let wrap = Zeroizing::new(hkdf32(b"", prf, WRAP_INFO));
        let aad = self.wrap_aad();
        let sk_bytes = Zeroizing::new(self.key.to_bytes());
        seal_siv(&*wrap, nonce, &aad, &*sk_bytes)
    }

    /// Post-quantum `DRGPOOL5` & `CoReceipt` custody hierarchy unlocked by `WebAuthn prf`, if open.
    pub fn prf_custody(&self) -> Option<&FaceIdPrfCustody> {
        self.prf_custody.as_ref()
    }

    /// Initialize a `DTIK0001` PayWord tab whose root seed derives directly from the unlocked
    /// [`FaceIdPrfCustody::sk_payword`] (zero elliptic-curve key dependency).
    pub fn init_prf_tab(
        &mut self,
        tab_id: [u8; 32],
        allowance_id: [u8; 32],
        chain_id: [u8; 32],
        max_ticks: u32,
        unit_price: u64,
    ) -> Result<[u8; 32], String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before initializing tabs"
                    .into(),
            );
        }
        if tab_id == [0u8; 32] || allowance_id == [0u8; 32] || chain_id == [0u8; 32] {
            return Err("DRGTAB01 tab_id, allowance_id, and chain_id must be non-zero".into());
        }
        if max_ticks == 0 || max_ticks > MAX_ALLOWANCE_TICKS {
            return Err("DRGTAB01 max_ticks out of range (1..=MAX_ALLOWANCE_TICKS)".into());
        }
        if unit_price == 0 || u64::from(max_ticks).checked_mul(unit_price).is_none() {
            return Err("DRGTAB01 unit_price invalid or overflows u64".into());
        }
        if let Some(existing) = self.tabs.get(&tab_id) {
            if existing.payer.allowance_id() == allowance_id
                && existing.payer.chain_id() == chain_id
                && existing.payer.max_ticks() == max_ticks
                && existing.unit_price == unit_price
            {
                return Ok(existing.payer.pay_root());
            }
            return Err("DRGTAB01 tab_id already initialized with different terms".into());
        }
        let custody = self
            .prf_custody
            .as_ref()
            .ok_or_else(|| "PRF custody is locked: call session_open or session_restore_anchored first".to_string())?;
        let (payer, pay_root) = custody
            .open_tab_payer(tab_id, allowance_id, chain_id, max_ticks)
            .map_err(|e| format!("{e:?}"))?;
        self.tabs.insert(tab_id, ActiveTab { payer, unit_price });
        Ok(pay_root)
    }

    /// Derive the unlinkable per-channel pseudonym `chan_nym = BLAKE3_KEYED(K_CHANYM, nk || channel_pda)`.
    pub fn chan_nym(&self, channel_pda: &[u8; 32]) -> Option<[u8; 32]> {
        let nk = self.nk.as_ref()?;
        Some(pool_chan_nym(&**nk, channel_pda))
    }

    /// Pin the trusted TEE quorum enclaves, one per vendor, on this session once at init.
    /// Re-pinning to the exact same set is idempotent; attempting to swap to a different enclave
    /// set mid-session is refused.
    pub fn pin_quorum_enclaves(&mut self, enclaves: Vec<QuorumEnclaveKey>) -> Result<(), String> {
        one_enclave_per_vendor(&enclaves)?;
        for k in &enclaves {
            if !k.is_well_formed() {
                return Err("pinned quorum enclave key is not a valid Ed448 + ML-DSA-87 key pair".into());
            }
        }
        if enclaves.len() < ENCLAVE_QUORUM {
            return Err("pinned quorum enclaves must span at least 2 distinct TEE vendors".into());
        }
        if let Some(existing) = &self.pinned_enclaves {
            if existing == &enclaves {
                return Ok(());
            }
            return Err("quorum enclaves are already pinned to a different enclave set".into());
        }
        self.pinned_enclaves = Some(enclaves);
        Ok(())
    }

    /// Currently pinned trusted TEE quorum enclaves, if initialized.
    pub fn pinned_enclaves(&self) -> Option<&[QuorumEnclaveKey]> {
        self.pinned_enclaves.as_deref()
    }

    /// Mint and record a fresh single-use 32-byte floor challenge nonce inside the vault for
    /// `channel_pda` (mixing `host_entropy` with the vault's secret seed, key, and monotonic
    /// counter). Must be called before [`Self::begin_snap2_attempt`] or
    /// [`Self::sync_superseded_belt`].
    pub fn mint_floor_challenge(
        &mut self,
        channel_pda: &[u8; 32],
        host_entropy: [u8; 32],
    ) -> Result<[u8; 32], String> {
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let chan_nym = self
            .chan_nym(channel_pda)
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        self.nonce_counter = self
            .nonce_counter
            .checked_add(1)
            .ok_or_else(|| "vault challenge nonce counter overflow".to_string())?;
        let mut info = Vec::with_capacity(SNAP2_FLOOR_CHAL_INFO.len() + 32 + 8 + 32);
        info.extend_from_slice(SNAP2_FLOOR_CHAL_INFO);
        info.extend_from_slice(&chan_nym);
        info.extend_from_slice(&self.nonce_counter.to_le_bytes());
        info.extend_from_slice(&*self.nonce_seed);
        let mut nonce = hkdf32(&host_entropy, &**vk, &info);
        if ct_eq_32(&nonce, &[0u8; 32]) {
            nonce[0] = 1;
        }
        self.pending_floor_nonces.insert(chan_nym, nonce);
        Ok(nonce)
    }

    /// Mint and record a fresh single-use 32-byte commit challenge nonce inside the vault for the
    /// currently armed in-flight `(channel_pda, epoch, msg_digest)`. Must be called before
    /// [`Self::commit_snap2_attempt`].
    pub fn mint_commit_challenge(
        &mut self,
        channel_pda: &[u8; 32],
        epoch: u64,
        msg_digest: &[u8; 32],
        host_entropy: [u8; 32],
    ) -> Result<[u8; 32], String> {
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let chan_nym = self
            .chan_nym(channel_pda)
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let cur = self.belt_state_by_nym(&chan_nym);
        if !cur.has_in_flight
            || cur.record.epoch != epoch
            || !ct_eq_32(&cur.record.msg_digest, msg_digest)
        {
            return Err(format!("no armed QSAGBLT1 attempt matching epoch {epoch}"));
        }
        self.nonce_counter = self
            .nonce_counter
            .checked_add(1)
            .ok_or_else(|| "vault challenge nonce counter overflow".to_string())?;
        let mut info = Vec::with_capacity(SNAP2_COMMIT_CHAL_INFO.len() + 32 + 8 + 32 + 8 + 32);
        info.extend_from_slice(SNAP2_COMMIT_CHAL_INFO);
        info.extend_from_slice(&chan_nym);
        info.extend_from_slice(&epoch.to_le_bytes());
        info.extend_from_slice(msg_digest);
        info.extend_from_slice(&self.nonce_counter.to_le_bytes());
        info.extend_from_slice(&*self.nonce_seed);
        let mut nonce = hkdf32(&host_entropy, &**vk, &info);
        if ct_eq_32(&nonce, &[0u8; 32]) {
            nonce[0] = 1;
        }
        self.pending_commit_nonces
            .insert((chan_nym, epoch, *msg_digest), nonce);
        Ok(nonce)
    }

    /// Current per-`chan_nym` `dregg-belt` [`BeltLatchState`] (`QSAGBLT1`).
    pub fn belt_state(&self, channel_pda: &[u8; 32]) -> Result<BeltLatchState, String> {
        let chan_nym = self
            .chan_nym(channel_pda)
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        Ok(self.belt_state_by_nym(&chan_nym))
    }

    /// Current `BeltLatchState` indexed directly by `chan_nym`.
    pub fn belt_state_by_nym(&self, chan_nym: &[u8; 32]) -> BeltLatchState {
        self.belts
            .get(chan_nym)
            .copied()
            .unwrap_or_else(BeltLatchState::new_empty)
    }

    fn belt_wal_aad(chan_nym: &[u8; 32]) -> Vec<u8> {
        let mut aad = Vec::with_capacity(SNAP2_BELT_WAL_AAD_DOMAIN.len() + 32);
        aad.extend_from_slice(SNAP2_BELT_WAL_AAD_DOMAIN);
        aad.extend_from_slice(chan_nym);
        aad
    }

    fn belt_wal_siv_nonce(bwk: &[u8; 32], chan_nym: &[u8; 32], record: &[u8]) -> [u8; 12] {
        let mut msg = Vec::with_capacity(SNAP2_BELT_WAL_NONCE_DOMAIN.len() + 32 + record.len());
        msg.extend_from_slice(SNAP2_BELT_WAL_NONCE_DOMAIN);
        msg.extend_from_slice(chan_nym);
        msg.extend_from_slice(record);
        let digest = blake3_keyed_hash(bwk, &msg);
        let mut nonce = [0u8; 12];
        nonce.copy_from_slice(&digest[..12]);
        nonce
    }

    fn seal_belt_state(
        &self,
        chan_nym: &[u8; 32],
        belt: &BeltLatchState,
    ) -> Result<Vec<u8>, String> {
        let bwk = self
            .belt_wal_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let record = belt.to_bytes();
        let nonce = Self::belt_wal_siv_nonce(&**bwk, chan_nym, &record);
        let aad = Self::belt_wal_aad(chan_nym);
        let sealed = seal(&**bwk, nonce, &aad, &record);
        let mut out = Vec::with_capacity(8 + 32 + sealed.len());
        out.extend_from_slice(BELT_WAL_ENVELOPE_MAGIC);
        out.extend_from_slice(chan_nym);
        out.extend_from_slice(&sealed);
        Ok(out)
    }

    fn unseal_belt_state(
        &self,
        expected_chan_nym: &[u8; 32],
        sealed: &[u8],
    ) -> Result<BeltLatchState, String> {
        let bwk = self
            .belt_wal_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        if sealed.len() < BELT_SEALED_IDLE_LEN || &sealed[0..8] != BELT_WAL_ENVELOPE_MAGIC {
            return Err("invalid or unauthenticated belt WAL record (expected keyed DRGBLT2 envelope)".into());
        }
        let embedded_nym: [u8; 32] = sealed[8..40].try_into().unwrap();
        if !ct_eq_32(&embedded_nym, expected_chan_nym) {
            return Err("DRGBLT2 belt WAL record chan_nym does not match target channel".into());
        }
        let blob = &sealed[40..];
        let aad = Self::belt_wal_aad(expected_chan_nym);
        let pt = Zeroizing::new(
            open(&**bwk, &aad, blob)
                .ok_or_else(|| "DRGBLT2 belt WAL authentication failed (tampered or wrong vault key)".to_string())?,
        );
        let want_nonce = Self::belt_wal_siv_nonce(&**bwk, expected_chan_nym, &pt);
        let mut diff = 0u8;
        for i in 0..12 {
            diff |= blob[i] ^ want_nonce[i];
        }
        if diff != 0 {
            return Err("DRGBLT2 belt WAL non-canonical nonce".into());
        }
        BeltLatchState::from_bytes(&pt)
            .ok_or_else(|| "corrupted inner QSAGBLT1 belt latch record".to_string())
    }

    /// Export the authenticated `DRGBLT2` sealed [`BeltLatchState`] (`117 B` idle or `193 B`
    /// latched) for `channel_pda` under `HKDF(vault_key, "DRGSNAP2/BELT-WAL-KEY/v1")` bound to
    /// `chan_nym`. Never exposes unauthenticated `QSAGBLT1` or cleartext `retry_salt` to IndexedDB.
    pub fn belt_state_bytes(&self, channel_pda: &[u8; 32]) -> Result<Vec<u8>, String> {
        let chan_nym = self
            .chan_nym(channel_pda)
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let cur = self.belt_state_by_nym(&chan_nym);
        self.seal_belt_state(&chan_nym, &cur)
    }

    /// Synchronize a module-level monotonic [`BeltLatchState`] floor into this session for
    /// `chan_nym` (used across `chan_clear` / reload inside the WASM module).
    pub fn sync_belt_floor(&mut self, chan_nym: [u8; 32], floor: BeltLatchState) {
        let cur = self.belt_state_by_nym(&chan_nym);
        if floor.next_epoch > cur.next_epoch
            || (floor.next_epoch == cur.next_epoch && cur.has_in_flight && !floor.has_in_flight)
            || (cur == BeltLatchState::new_empty() && floor != BeltLatchState::new_empty())
        {
            self.belts.insert(chan_nym, floor);
        }
    }

    /// Restore an authenticated `DRGBLT2` belt WAL record for `channel_pda` from IndexedDB,
    /// refusing raw unkeyed `QSAGBLT1`, wrong `chan_nym`, tampered ciphertext/MAC, rollback below
    /// `next_epoch`, unauthorized `true -> false` latch clearing without quorum commit, or
    /// `false -> true` injection / equivocation at equal `next_epoch`.
    pub fn restore_belt_state(
        &mut self,
        channel_pda: &[u8; 32],
        sealed_bytes: &[u8],
    ) -> Result<BeltLatchState, String> {
        let chan_nym = self
            .chan_nym(channel_pda)
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let decoded = self.unseal_belt_state(&chan_nym, sealed_bytes)?;
        let cur = self.belt_state_by_nym(&chan_nym);
        if decoded.next_epoch < cur.next_epoch {
            return Err(format!(
                "QSAGBLT1 rollback refused: next_epoch {} < active {}",
                decoded.next_epoch, cur.next_epoch
            ));
        }
        if decoded.next_epoch == cur.next_epoch {
            if cur.has_in_flight && !decoded.has_in_flight {
                return Err(
                    "QSAGBLT1 unauthorized latch clear refused: cannot transition has_in_flight true -> false without quorum commit"
                        .into(),
                );
            }
            if !cur.has_in_flight && decoded.has_in_flight {
                return Err(
                    "QSAGBLT1 unauthorized latch injection refused: cannot transition has_in_flight false -> true at equal next_epoch"
                        .into(),
                );
            }
            if cur.has_in_flight
                && decoded.has_in_flight
                && (decoded.record.epoch != cur.record.epoch
                    || !ct_eq_32(&decoded.record.msg_digest, &cur.record.msg_digest)
                    || !ct_eq_32(&decoded.record.retry_salt, &cur.record.retry_salt))
            {
                return Err("conflicting QSAGBLT1 in-flight record at equal next_epoch".into());
            }
        }
        self.belts.insert(chan_nym, decoded);
        Ok(decoded)
    }

    /// Derive the deterministic context-bound 12-byte `DRGSNAP2` AES-256-GCM nonce from
    /// `vault_key`, `retry_salt`, and `(chan_nym, epoch, msg_digest)`:
    /// `HKDF-SHA256(retry_salt, vault_key, "DRGSNAP2/NONCE/v1" || chan_nym || epoch_le8 || msg_digest)[:12]`.
    pub fn derive_snap2_nonce(
        &self,
        chan_nym: &[u8; 32],
        epoch: u64,
        msg_digest: &[u8; 32],
        retry_salt: &[u8; 32],
    ) -> Result<[u8; 12], String> {
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let mut info = Vec::with_capacity(SNAP2_NONCE_INFO.len() + 32 + 8 + 32);
        info.extend_from_slice(SNAP2_NONCE_INFO);
        info.extend_from_slice(chan_nym);
        info.extend_from_slice(&epoch.to_le_bytes());
        info.extend_from_slice(msg_digest);
        let full = hkdf32(retry_salt, &**vk, &info);
        let mut nonce = [0u8; 12];
        nonce.copy_from_slice(&full[..12]);
        Ok(nonce)
    }

    /// Phase 1 of `BeltLatch`-sealed `DRGSNAP2`: refuse while awaiting `DRGSNAP1` anchor sync,
    /// verify the `chan_nym`-keyed distinct-vendor quorum monotone floor (`floor_quorum`) against
    /// the session's **pinned** enclaves and **vault-minted** single-use floor challenge nonce,
    /// check `seq >= floor_chain_settled_seq`, enforce `epoch > floor_quorum` (including on the
    /// idempotent retry branch!), and arm or idempotently replay the per-`chan_nym` belt latch
    /// returning an authenticated `DRGBLT2` sealed WAL blob (`193 B`).
    #[allow(clippy::too_many_arguments)]
    pub fn begin_snap2_attempt(
        &mut self,
        channel_pda: &[u8; 32],
        epoch: u64,
        seq: u64,
        cum_fee: u64,
        mmr_root: &[u8; 32],
        steering_hash: &[u8; 32],
        kv_hash: &[u8; 32],
        prev_tag: &[u8; 32],
        floor_quotes: &[QuorumFloorAttestation],
        floor_chain_settled_seq: u64,
        fresh_retry_salt: [u8; 32],
    ) -> Result<Snap2BeltAttempt, String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before DRGSNAP2 belt operations"
                    .into(),
            );
        }
        let chan_nym = self
            .chan_nym(channel_pda)
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let pinned = self
            .pinned_enclaves
            .as_deref()
            .ok_or_else(|| "quorum enclaves are not pinned on session: call pin_quorum_enclaves first".to_string())?;
        let expected_floor_nonce = self
            .pending_floor_nonces
            .get(&chan_nym)
            .copied()
            .ok_or_else(|| "no pending vault-minted floor challenge for chan_nym: call mint_floor_challenge first".to_string())?;
        let floor_quorum = verify_quorum_floor(
            &chan_nym,
            &expected_floor_nonce,
            pinned,
            floor_quotes,
        )?;
        // Single-use floor challenge: consume once verified.
        self.pending_floor_nonces.remove(&chan_nym);

        if seq < floor_chain_settled_seq {
            return Err(format!(
                "DRGSNAP2 on-chain floor refused: seq {seq} < TabEscrow.settled_tick {floor_chain_settled_seq}"
            ));
        }
        let msg_digest = snap2_digest(
            &chan_nym,
            epoch,
            seq,
            cum_fee,
            mmr_root,
            steering_hash,
            kv_hash,
            prev_tag,
        );
        let cur = self.belt_state_by_nym(&chan_nym);

        // Crash-safe idempotent retry check BEFORE arming a new epoch.
        if cur.has_in_flight && cur.record.epoch == epoch {
            if floor_quorum >= epoch {
                return Err(format!(
                    "DRGSNAP2 superseded retry: quorum floor {floor_quorum} >= armed epoch {epoch}; epoch already committed or superseded (call sync_superseded_belt)"
                ));
            }
            if !ct_eq_32(&cur.record.msg_digest, &msg_digest) {
                return Err(format!(
                    "ConflictingRetry: epoch {epoch} is already latched in QSAGBLT1 to a different msg_digest"
                ));
            }
            let retry_salt = cur.record.retry_salt;
            let aead_nonce = self.derive_snap2_nonce(&chan_nym, epoch, &msg_digest, &retry_salt)?;
            let belt_latched = self.seal_belt_state(&chan_nym, &cur)?;
            debug_assert_eq!(belt_latched.len(), BELT_SEALED_LATCHED_LEN);
            return Ok(Snap2BeltAttempt {
                chan_nym,
                epoch,
                msg_digest,
                retry_salt,
                aead_nonce,
                belt_latched,
                floor_quorum,
                was_idempotent_retry: true,
            });
        }
        if cur.has_in_flight {
            return Err(format!(
                "QSAGBLT1 already latched at uncommitted epoch {}; retry, commit, or sync_superseded_belt before starting epoch {epoch}",
                cur.record.epoch
            ));
        }
        if epoch == 0 {
            return Err("DRGSNAP2 epoch must be >= 1".into());
        }
        if epoch <= floor_quorum {
            return Err(format!(
                "DRGSNAP2 quorum rollback refused: epoch {epoch} <= quorum floor {floor_quorum}"
            ));
        }
        if epoch < cur.next_epoch {
            return Err(format!(
                "DRGSNAP2 local belt rollback refused: epoch {epoch} < next_epoch {}",
                cur.next_epoch
            ));
        }
        let armed = BeltLatchState::latched(BeltLatchRecord { epoch, msg_digest, retry_salt: fresh_retry_salt })
            .ok_or("DRGSNAP2 epoch overflow")?;
        let aead_nonce = self.derive_snap2_nonce(&chan_nym, epoch, &msg_digest, &fresh_retry_salt)?;
        let belt_latched = self.seal_belt_state(&chan_nym, &armed)?;
        debug_assert_eq!(belt_latched.len(), BELT_SEALED_LATCHED_LEN);
        self.belts.insert(chan_nym, armed);
        Ok(Snap2BeltAttempt {
            chan_nym,
            epoch,
            msg_digest,
            retry_salt: fresh_retry_salt,
            aead_nonce,
            belt_latched,
            floor_quorum,
            was_idempotent_retry: false,
        })
    }

    /// Recover a local armed in-flight belt latch that was already committed or superseded by
    /// another device (`floor_quorum >= in_flight.epoch`), verified against the session's pinned
    /// enclaves and vault-minted single-use floor challenge nonce. Returns the authenticated
    /// `DRGBLT2` idle record (`117 B`) with `next_epoch = max(cur.next_epoch, floor_quorum + 1)`.
    pub fn sync_superseded_belt(
        &mut self,
        channel_pda: &[u8; 32],
        floor_quotes: &[QuorumFloorAttestation],
    ) -> Result<Vec<u8>, String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before DRGSNAP2 belt operations"
                    .into(),
            );
        }
        let chan_nym = self
            .chan_nym(channel_pda)
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let pinned = self
            .pinned_enclaves
            .as_deref()
            .ok_or_else(|| "quorum enclaves are not pinned on session: call pin_quorum_enclaves first".to_string())?;
        let expected_floor_nonce = self
            .pending_floor_nonces
            .get(&chan_nym)
            .copied()
            .ok_or_else(|| "no pending vault-minted floor challenge for chan_nym: call mint_floor_challenge first".to_string())?;
        let floor_quorum = verify_quorum_floor(
            &chan_nym,
            &expected_floor_nonce,
            pinned,
            floor_quotes,
        )?;
        self.pending_floor_nonces.remove(&chan_nym);

        let cur = self.belt_state_by_nym(&chan_nym);
        if !cur.has_in_flight {
            return Err("no armed in-flight belt latch to supersede".into());
        }
        if floor_quorum < cur.record.epoch {
            return Err(format!(
                "quorum floor {floor_quorum} has not reached armed epoch {}; cannot clear latch without commit",
                cur.record.epoch
            ));
        }
        let next_epoch = floor_quorum
            .checked_add(1)
            .ok_or("DRGSNAP2 epoch overflow")?
            .max(cur.next_epoch);
        let mut idle = BeltLatchState::new_empty();
        idle.next_epoch = next_epoch;
        idle.has_in_flight = false;
        let sealed_idle = self.seal_belt_state(&chan_nym, &idle)?;
        self.belts.insert(chan_nym, idle);
        self.pending_commit_nonces
            .retain(|(nym, _, _), _| !ct_eq_32(nym, &chan_nym));
        Ok(sealed_idle)
    }

    /// Phase 2 of `BeltLatch`-sealed `DRGSNAP2`: refuse while awaiting `DRGSNAP1` anchor sync,
    /// require `>= 2` distinct-vendor enclave countersignatures under `DRGSNAP2/COMMIT/v1` bound
    /// to the vault-minted single-use commit challenge nonce and pinned enclaves, then clear the
    /// per-`chan_nym` in-flight latch to an authenticated `DRGBLT2` idle record (`117 B`).
    pub fn commit_snap2_attempt(
        &mut self,
        channel_pda: &[u8; 32],
        epoch: u64,
        msg_digest: &[u8; 32],
        commit_quotes: &[QuorumFloorAttestation],
    ) -> Result<Vec<u8>, String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before DRGSNAP2 belt operations"
                    .into(),
            );
        }
        let chan_nym = self
            .chan_nym(channel_pda)
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let pinned = self
            .pinned_enclaves
            .as_deref()
            .ok_or_else(|| "quorum enclaves are not pinned on session: call pin_quorum_enclaves first".to_string())?;
        let cur = self.belt_state_by_nym(&chan_nym);
        if !cur.has_in_flight
            || cur.record.epoch != epoch
            || !ct_eq_32(&cur.record.msg_digest, msg_digest)
        {
            return Err(format!("no armed QSAGBLT1 attempt matching epoch {epoch}"));
        }
        let key = (chan_nym, epoch, *msg_digest);
        let expected_commit_nonce = self
            .pending_commit_nonces
            .get(&key)
            .copied()
            .ok_or_else(|| "no pending vault-minted commit challenge: call mint_commit_challenge first".to_string())?;
        verify_quorum_commit(
            &chan_nym,
            epoch,
            msg_digest,
            &expected_commit_nonce,
            pinned,
            commit_quotes,
        )?;
        self.pending_commit_nonces.remove(&key);
        let mut idle = BeltLatchState::new_empty();
        idle.next_epoch = cur.next_epoch;
        idle.has_in_flight = false;
        let belt_idle = self.seal_belt_state(&chan_nym, &idle)?;
        debug_assert_eq!(belt_idle.len(), BELT_SEALED_IDLE_LEN);
        self.belts.insert(chan_nym, idle);
        Ok(belt_idle)
    }

    fn wrap_aad(&self) -> Vec<u8> {
        let mut aad = b"DRGCHN/CHANWRAP-AAD/v1".to_vec();
        aad.extend_from_slice(&self.epoch.to_le_bytes());
        aad.extend_from_slice(&self.public());
        aad
    }

    fn snapshot_aad(&self) -> Vec<u8> {
        let mut aad = SNAPSHOT_AAD_DOMAIN.to_vec();
        aad.extend_from_slice(&self.epoch.to_le_bytes());
        aad.extend_from_slice(&self.public());
        aad
    }

    fn compute_latch_anchor(
        &self,
        snap: &SessionSnapshot,
        encoded_plaintext: &[u8],
    ) -> Result<SnapshotLatchAnchor, String> {
        let lk = self
            .latch_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let (cp_seq, cp_cum_fee) = snap.aggregate_tab_progress()?;
        let digest = sha256(encoded_plaintext);
        let mut msg = Vec::with_capacity(SNAPSHOT_LATCH_DOMAIN.len() + 8 + 32 + 8 + 8 + 8 + 32);
        msg.extend_from_slice(SNAPSHOT_LATCH_DOMAIN);
        msg.extend_from_slice(&snap.epoch.to_le_bytes());
        msg.extend_from_slice(&self.public());
        msg.extend_from_slice(&snap.revision.to_le_bytes());
        msg.extend_from_slice(&cp_seq.to_le_bytes());
        msg.extend_from_slice(&cp_cum_fee.to_le_bytes());
        msg.extend_from_slice(&digest);
        let tag = hmac_sha256(&**lk, &msg);
        Ok(SnapshotLatchAnchor {
            epoch: snap.epoch,
            revision: snap.revision,
            checkpoint_seq: cp_seq,
            checkpoint_cum_fee: cp_cum_fee,
            tag,
        })
    }

    fn restore_raw(
        prf: &[u8; 32],
        epoch: u64,
        pk_chan: &[u8; 32],
        wrapped: &[u8],
        unanchored_genesis: bool,
    ) -> Option<Self> {
        let wrap = Zeroizing::new(hkdf32(b"", prf, WRAP_INFO));
        let mut aad = b"DRGCHN/CHANWRAP-AAD/v1".to_vec();
        aad.extend_from_slice(&epoch.to_le_bytes());
        aad.extend_from_slice(pk_chan);
        let raw_pt = Zeroizing::new(open(&*wrap, &aad, wrapped)?);
        let sk: Zeroizing<[u8; 32]> = Zeroizing::new(raw_pt.as_slice().try_into().ok()?);
        let key = SigningKey::from_bytes(&*sk);
        (key.verifying_key().to_bytes() == *pk_chan).then(|| {
            let vk = Zeroizing::new(hkdf32(b"", prf, VAULT_INFO));
            let bwk = Zeroizing::new(hkdf32(b"", &*vk, SNAP2_BELT_WAL_KEY_INFO));
            let nonce_seed = Zeroizing::new(hkdf32(&epoch.to_le_bytes(), prf, SNAP2_NONCE_SEED_INFO));
            Self {
                epoch,
                key,
                vault_key: Some(vk),
                belt_wal_key: Some(bwk),
                kv_index_key: Some(Zeroizing::new(hkdf32(b"", prf, KV_INDEX_INFO))),
                latch_key: Some(Zeroizing::new(hkdf32(b"", prf, SNAPSHOT_LATCH_INFO))),
                nk: Some(Zeroizing::new(derive_nullifier_key(prf))),
                prf_custody: FaceIdPrfCustody::from_prf_secret(*prf).ok(),
                belts: BTreeMap::new(),
                pinned_enclaves: None,
                nonce_counter: 0,
                nonce_seed,
                pending_floor_nonces: BTreeMap::new(),
                pending_commit_nonces: BTreeMap::new(),
                tabs: BTreeMap::new(),
                checkpoints: BTreeMap::new(),
                active_channel: None,
                revision: 0,
                latch_anchor: None,
                awaiting_anchor_sync: false,
                unanchored_genesis,
            }
        })
    }

    /// Recover a fresh unsealed genesis session from a wrapped key (before any `DRGSNAP1` snapshot
    /// beyond `revision == 1` exists). Any session restored via `restore_genesis` unconditionally
    /// refuses [`Self::snapshot_open`] for `revision > 1`; callers reopening a snapshotted session
    /// MUST pass the persisted [`SnapshotLatchAnchor`] to [`Self::restore_at_least`].
    pub fn restore_genesis(
        prf: &[u8; 32],
        epoch: u64,
        pk_chan: &[u8; 32],
        wrapped: &[u8],
    ) -> Option<Self> {
        Self::restore_raw(prf, epoch, pk_chan, wrapped, true)
    }

    /// Recover a session from a wrapped key while enforcing an externally retained monotonic
    /// [`SnapshotLatchAnchor`] (modeled after `dregg-belt`'s `FsBeltWal::open_existing_at_least`).
    ///
    /// * Rejects epoch rollback (`epoch < min_anchor.epoch`) immediately.
    /// * When `epoch == min_anchor.epoch`, latches the restored session so that:
    ///   - signing or sealing is refused until `snapshot_open` authenticates a snapshot at or
    ///     above `min_anchor`;
    ///   - the very first `snapshot_open` rejects any snapshot with `revision < min_anchor.revision`,
    ///     aggregate `seq < min_anchor.checkpoint_seq`, aggregate `cum_fee < min_anchor.checkpoint_cum_fee`,
    ///     or an equivocating snapshot at `revision == min_anchor.revision` with `tag != min_anchor.tag`.
    pub fn restore_at_least(
        prf: &[u8; 32],
        epoch: u64,
        pk_chan: &[u8; 32],
        wrapped: &[u8],
        min_anchor: SnapshotLatchAnchor,
    ) -> Result<Self, String> {
        let mut sess = Self::restore_raw(prf, epoch, pk_chan, wrapped, true)
            .ok_or_else(|| "the wrapped channel key does not authenticate".to_string())?;
        sess.enforce_latch_anchor(min_anchor)?;
        Ok(sess)
    }

    /// Monotonically install or raise a committed [`SnapshotLatchAnchor`] floor on this session.
    /// Never lowers an existing floor; rejects zero-revision anchors and epoch rollback
    /// (`min_anchor.epoch > self.epoch`).
    pub fn enforce_latch_anchor(&mut self, min_anchor: SnapshotLatchAnchor) -> Result<(), String> {
        if min_anchor.revision == 0 {
            return Err("invalid zero-revision DRGSNAP1 latch anchor".into());
        }
        if min_anchor.epoch > self.epoch {
            return Err(format!(
                "DRGSNAP1 epoch rollback refused: session epoch {} < committed latch epoch {}",
                self.epoch, min_anchor.epoch
            ));
        }
        if min_anchor.epoch == self.epoch {
            self.unanchored_genesis = false;
        }
        if let Some(cur) = self.latch_anchor {
            if min_anchor.water_mark() < cur.water_mark() {
                return Ok(());
            }
            if min_anchor.water_mark() == cur.water_mark() && !ct_eq_32(&min_anchor.tag, &cur.tag) {
                return Err("conflicting DRGSNAP1 latch anchor at equal water mark".into());
            }
        }
        self.latch_anchor = Some(min_anchor);
        if min_anchor.epoch == self.epoch && self.revision < min_anchor.revision {
            self.awaiting_anchor_sync = true;
        }
        Ok(())
    }

    fn derive_tab_pay_seed(&self, tab_id: &[u8; 32], chain_id: &[u8; 32]) -> Zeroizing<[u8; 32]> {
        let sk = Zeroizing::new(self.key.to_bytes());
        let mut info = Vec::with_capacity(TAB_PAYSEED_INFO.len() + 32);
        info.extend_from_slice(TAB_PAYSEED_INFO);
        info.extend_from_slice(chain_id);
        Zeroizing::new(hkdf32(tab_id, &*sk, &info))
    }

    /// Initialize (or idempotently look up) a `DRGTAB01` PayWord tab inside this session and
    /// return its deterministic `pay_root = H^{max_ticks}(pay_seed)` for `OPEN_PQ_TAB` or
    /// `OPEN_ANON_POOL_TAB`.
    ///
    /// The secret `pay_seed` is derived via `HKDF-SHA256(tab_id, sk_chan, "DRGTAB/PAYSEED/v1" || chain_id)`
    /// inside WASM linear memory and never leaves the session.
    pub fn init_tab(
        &mut self,
        tab_id: [u8; 32],
        allowance_id: [u8; 32],
        chain_id: [u8; 32],
        max_ticks: u32,
        unit_price: u64,
    ) -> Result<[u8; 32], String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before initializing tabs"
                    .into(),
            );
        }
        if tab_id == [0u8; 32] || allowance_id == [0u8; 32] || chain_id == [0u8; 32] {
            return Err("DRGTAB01 tab_id, allowance_id, and chain_id must be non-zero".into());
        }
        if max_ticks == 0 || max_ticks > MAX_ALLOWANCE_TICKS {
            return Err("DRGTAB01 max_ticks out of range (1..=MAX_ALLOWANCE_TICKS)".into());
        }
        if unit_price == 0 {
            return Err("DRGTAB01 unit_price must be non-zero".into());
        }
        if u64::from(max_ticks).checked_mul(unit_price).is_none() {
            return Err("DRGTAB01 max_ticks * unit_price overflows u64".into());
        }
        if let Some(existing) = self.tabs.get(&tab_id) {
            if existing.payer.allowance_id() == allowance_id
                && existing.payer.chain_id() == chain_id
                && existing.payer.max_ticks() == max_ticks
                && existing.unit_price == unit_price
            {
                return Ok(existing.payer.pay_root());
            }
            return Err("DRGTAB01 tab_id already initialized with different terms".into());
        }
        let pay_seed = self.derive_tab_pay_seed(&tab_id, &chain_id);
        let (payer, pay_root) =
            CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, *pay_seed)
                .map_err(|e| format!("DRGTAB01 payer init failed: {e:?}"))?;
        self.tabs.insert(tab_id, ActiveTab { payer, unit_price });
        Ok(pay_root)
    }

    /// Strict monotonic per-tab `DRGTAB01` (`DTIK0001`) PayWord tick emitter:
    /// * refuses emission while awaiting recovery against a committed `DRGSNAP1` high-water latch;
    /// * enforces `tab_id != 0`, initialized tab, and `1 <= tick <= max_ticks`;
    /// * refuses tick replay or rollback (`tick <= prev.tick`) independently for EVERY tab ever
    ///   emitted or restored in this session (switching tabs cannot wipe an earlier tab's
    ///   high-water mark).
    pub fn emit_tab_tick(&mut self, tab_id: &[u8; 32], tick: u32) -> Result<TabTickFrame, String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before emitting ticks"
                    .into(),
            );
        }
        if *tab_id == [0u8; 32] {
            return Err("DRGTAB01 tab_id must be non-zero".into());
        }
        if tick == 0 {
            return Err("DRGTAB01 tick must be >= 1".into());
        }
        if let Some(prev) = self.checkpoints.get(tab_id) {
            if tick <= prev.tick {
                return Err(format!(
                    "DRGTAB01 tick rollback refused: tick {tick} <= recovered/last tick {}",
                    prev.tick
                ));
            }
        }
        let active = self
            .tabs
            .get_mut(tab_id)
            .ok_or_else(|| "DRGTAB01 tab not initialized: call tab_init or snapshot_open first".to_string())?;
        let frame = active
            .payer
            .issue_tick(tick)
            .map_err(|e| format!("DRGTAB01 tick emit refused: {e:?}"))?;
        let cp = TabCheckpoint {
            tab_id: *tab_id,
            allowance_id: active.payer.allowance_id(),
            chain_id: active.payer.chain_id(),
            pay_root: active.payer.pay_root(),
            max_ticks: active.payer.max_ticks(),
            tick: frame.tick,
            unit_price: active.unit_price,
            preimage: frame.preimage,
        };
        self.checkpoints.insert(*tab_id, cp);
        self.active_channel = Some(*tab_id);
        Ok(frame)
    }

    /// Emit the next sequential tick (`last_tick + 1`) on `tab_id`.
    pub fn emit_next_tab_tick(&mut self, tab_id: &[u8; 32]) -> Result<TabTickFrame, String> {
        let next = self
            .checkpoints
            .get(tab_id)
            .map(|cp| cp.tick.checked_add(1).ok_or_else(|| "DRGTAB01 tick overflow".to_string()))
            .transpose()?
            .unwrap_or(1);
        self.emit_tab_tick(tab_id, next)
    }

    /// Current `DRGTAB01` [`TabVoucherBinding`] (`184 B`) for `tab_id`, ready for `DRGDEL02`
    /// bundle attachment.
    pub fn current_tab_voucher_binding(&self, tab_id: &[u8; 32]) -> Option<TabVoucherBinding> {
        self.checkpoints.get(tab_id).map(TabCheckpoint::to_voucher_binding)
    }

    /// Compute a blinded deterministic HMAC tag for a conversation prefix so cached KV blocks can
    /// be indexed and recovered across devices without exposing plaintext prompts.
    pub fn kv_prefix_tag(&self, prefix_bytes: &[u8]) -> Option<[u8; 32]> {
        let key = self.kv_index_key.as_ref()?;
        let mut msg = Vec::with_capacity(KV_PREFIX_DOMAIN.len() + prefix_bytes.len());
        msg.extend_from_slice(KV_PREFIX_DOMAIN);
        msg.extend_from_slice(prefix_bytes);
        Some(hmac_sha256(&**key, &msg))
    }

    /// Seal a structured versioned [`SessionSnapshot`] (`DRGSNAP1`) carrying all recorded per-tab
    /// monotonic `DRGTAB01` checkpoints (plus `active_channel`), private residual-steering vector,
    /// and blinded KV prefix index, and advance the authenticated [`SnapshotLatchAnchor`].
    pub fn snapshot_seal(
        &mut self,
        nonce: [u8; 12],
        steering: Option<SteeringVector>,
        kv_entries: Vec<KvPrefixEntry>,
        note: String,
    ) -> Result<Vec<u8>, String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before sealing"
                    .into(),
            );
        }
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let next_rev = self.revision.checked_add(1).ok_or("snapshot revision overflow")?;
        let snap = SessionSnapshot {
            epoch: self.epoch,
            revision: next_rev,
            checkpoints: self.checkpoints.clone(),
            active_channel: self.active_channel,
            steering,
            kv_entries,
            note,
        };
        let encoded = Zeroizing::new(snap.encode()?);
        let anchor = self.compute_latch_anchor(&snap, &encoded)?;
        let aad = self.snapshot_aad();
        let blob = seal_siv(&**vk, nonce, &aad, &encoded);
        self.revision = next_rev;
        self.latch_anchor = Some(anchor);
        Ok(blob)
    }

    /// Decrypt, authenticate, and validate a [`SessionSnapshot`] (`DRGSNAP1`), enforcing:
    /// * AEAD authentication under `(epoch, pk_chan)`;
    /// * unanchored genesis restriction (refusing `revision > 1` when restored via
    ///   [`Self::restore_genesis`] without a same-epoch [`SnapshotLatchAnchor`]);
    /// * strict monotonic high-water latch enforcement against `self.latch_anchor` and
    ///   `self.revision` (rejecting stale snapshots below the committed revision/ticks/cum_fee AND
    ///   equivocating snapshots at equal revision with mismatched MAC tags);
    /// * deterministic `dregg-tab` `pay_root` re-derivation and PayWord preimage verification
    ///   (`H^{tick}(preimage) == pay_root`) for EVERY embedded `DRGTAB01` checkpoint, resuming each
    ///   tab's [`CheckpointedTabPayer`] at `tick + 1` with per-tab anti-rollback enforcement.
    pub fn snapshot_open(&mut self, blob: &[u8]) -> Result<SessionSnapshot, String> {
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let aad = self.snapshot_aad();
        let pt = Zeroizing::new(
            open(&**vk, &aad, blob).ok_or_else(|| "snapshot ciphertext did not authenticate".to_string())?,
        );
        let snap = SessionSnapshot::decode(&pt)?;
        if snap.epoch != self.epoch {
            return Err("snapshot epoch does not match open session".into());
        }
        if self.unanchored_genesis && snap.revision > 1 {
            return Err(format!(
                "unanchored genesis restore refuses DRGSNAP1 snapshot revision {} > 1; restore with SnapshotLatchAnchor",
                snap.revision
            ));
        }
        let (snap_ticks, snap_cum_fee) = snap.aggregate_tab_progress()?;
        let cand_anchor = self.compute_latch_anchor(&snap, &pt)?;

        // High-water BeltLatch rollback and equivocation gate (enforced even on the first open after restore).
        if let Some(cur) = self.latch_anchor {
            if snap.epoch < cur.epoch {
                return Err(format!(
                    "stale DRGSNAP1 snapshot epoch {} below committed latch epoch {}",
                    snap.epoch, cur.epoch
                ));
            }
            if snap.epoch == cur.epoch {
                if snap.revision < cur.revision {
                    return Err(format!(
                        "stale DRGSNAP1 snapshot revision {} below committed latch revision {}",
                        snap.revision, cur.revision
                    ));
                }
                if snap.revision == cur.revision && !ct_eq_32(&cand_anchor.tag, &cur.tag) {
                    return Err(
                        "equivocating DRGSNAP1 snapshot at anchored revision: digest/tag mismatch"
                            .into(),
                    );
                }
                if cur.checkpoint_seq > 0 && snap.checkpoints.is_empty() {
                    return Err(
                        "stale DRGSNAP1 snapshot stripped committed tab checkpoint".into(),
                    );
                }
                if snap_ticks < cur.checkpoint_seq {
                    return Err(format!(
                        "stale DRGSNAP1 snapshot checkpoint ticks {} below committed latch ticks {}",
                        snap_ticks, cur.checkpoint_seq
                    ));
                }
                if snap_cum_fee < cur.checkpoint_cum_fee {
                    return Err(format!(
                        "stale DRGSNAP1 snapshot cum_fee {} below committed latch cum_fee {}",
                        snap_cum_fee, cur.checkpoint_cum_fee
                    ));
                }
            }
        }
        if snap.revision < self.revision {
            return Err(format!(
                "stale DRGSNAP1 snapshot revision {} below active session revision {}",
                snap.revision, self.revision
            ));
        }

        // Validate monotonic consistency against all already-tracked tabs BEFORE mutating state.
        for (tab_id, cur) in &self.checkpoints {
            let Some(cp) = snap.checkpoints.get(tab_id) else {
                return Err(
                    "stale DRGSNAP1 snapshot missing checkpoint for active tab session".into(),
                );
            };
            if cp.allowance_id != cur.allowance_id
                || cp.chain_id != cur.chain_id
                || cp.pay_root != cur.pay_root
                || cp.max_ticks != cur.max_ticks
                || cp.unit_price != cur.unit_price
            {
                return Err("conflicting snapshot checkpoint terms for active tab".into());
            }
            if cp.tick < cur.tick {
                return Err("stale snapshot checkpoint tick below active session".into());
            }
            if cp.tick == cur.tick && cp != cur {
                return Err("conflicting snapshot checkpoint at equal tick".into());
            }
        }

        // Verify deterministic session `pay_root` AND PayWord preimage for EVERY tab checkpoint,
        // and prepare resumed `CheckpointedTabPayer`s before mutating session state.
        let mut resumed_tabs = BTreeMap::new();
        for (tab_id, cp) in &snap.checkpoints {
            cp.validate_terms()?;
            let pay_seed = self.derive_tab_pay_seed(&cp.tab_id, &cp.chain_id);
            let (mut payer, derived_root) = CheckpointedTabPayer::new(
                cp.tab_id,
                cp.allowance_id,
                cp.chain_id,
                cp.max_ticks,
                *pay_seed,
            )
            .map_err(|e| format!("snapshot tab checkpoint payer rebuild failed: {e:?}"))?;
            if !ct_eq_32(&derived_root, &cp.pay_root) {
                return Err("snapshot tab checkpoint pay_root does not match session key".into());
            }
            cp.to_voucher()
                .verify_against_root(&cp.chain_id, &cp.pay_root, cp.max_ticks)
                .map_err(|e| format!("snapshot tab checkpoint PayWord preimage rejected: {e:?}"))?;
            let frame = payer
                .issue_tick(cp.tick)
                .map_err(|e| format!("snapshot tab checkpoint tick advance failed: {e:?}"))?;
            if !ct_eq_32(&frame.preimage, &cp.preimage) {
                return Err("snapshot tab checkpoint preimage disagrees with session PayWord chain".into());
            }
            resumed_tabs.insert(
                *tab_id,
                ActiveTab {
                    payer,
                    unit_price: cp.unit_price,
                },
            );
        }

        // Commit all restored checkpoints, active payers, and active_channel atomically.
        for (tab_id, cp) in &snap.checkpoints {
            if self.checkpoints.get(tab_id).is_none_or(|cur| cp.tick > cur.tick) {
                self.checkpoints.insert(*tab_id, *cp);
                if let Some(active) = resumed_tabs.remove(tab_id) {
                    self.tabs.insert(*tab_id, active);
                }
            } else if !self.tabs.contains_key(tab_id) {
                if let Some(active) = resumed_tabs.remove(tab_id) {
                    self.tabs.insert(*tab_id, active);
                }
            }
        }
        if snap.active_channel.is_some() {
            self.active_channel = snap.active_channel;
        }

        self.revision = self.revision.max(snap.revision);
        if self.latch_anchor.is_none_or(|cur| cand_anchor.water_mark() >= cur.water_mark()) {
            self.latch_anchor = Some(cand_anchor);
        }
        self.awaiting_anchor_sync = false;
        Ok(snap)
    }

    fn generic_vault_key(&self) -> Option<Zeroizing<[u8; 32]>> {
        let vk = self.vault_key.as_ref()?;
        Some(Zeroizing::new(hkdf32(b"", &**vk, VAULT_GENERIC_INFO)))
    }

    /// Seal `plaintext` under the generic vault key with a caller-chosen `aad`. An `aad` in the
    /// `DRGSNAP1` snapshot domain is refused: snapshots are sealed only by
    /// [`Self::snapshot_seal`], under a different key.
    pub fn vault_seal(&self, nonce: [u8; 12], aad: &[u8], plaintext: &[u8]) -> Result<Vec<u8>, String> {
        if aad.starts_with(SNAPSHOT_AAD_DOMAIN) {
            return Err("the vault AAD is in the reserved DRGSNAP1 snapshot domain".into());
        }
        let key = self
            .generic_vault_key()
            .ok_or_else(|| "vault is locked: call session_open".to_string())?;
        Ok(seal_siv(&*key, nonce, aad, plaintext))
    }

    /// Open a blob [`Self::vault_seal`] produced. `None` when the vault is locked, the blob does
    /// not authenticate, or `aad` is in the `DRGSNAP1` snapshot domain.
    pub fn vault_open(&self, aad: &[u8], blob: &[u8]) -> Option<Vec<u8>> {
        if aad.starts_with(SNAPSHOT_AAD_DOMAIN) {
            return None;
        }
        open(&*self.generic_vault_key()?, aad, blob)
    }
}

/// AES-256-GCM under a long-lived key with a synthetic nonce:
/// `BLAKE3_KEYED(HKDF(key, SIV_NONCE_INFO), host_nonce || len(aad) || aad || pt)[:12]`.
/// Two seals share a nonce only when host nonce, AAD and plaintext are all equal, and then
/// they are the same blob. A host that repeats its nonce therefore reveals that two blobs are
/// equal and nothing else, where a repeated raw GCM nonce gives up the XOR of the plaintexts
/// and the authentication key.
fn seal_siv(key: &[u8; 32], host_nonce: [u8; 12], aad: &[u8], pt: &[u8]) -> Vec<u8> {
    let nonce_key = Zeroizing::new(hkdf32(b"", key, SIV_NONCE_INFO));
    let mut msg = Zeroizing::new(Vec::with_capacity(12 + 8 + aad.len() + pt.len()));
    msg.extend_from_slice(&host_nonce);
    msg.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    msg.extend_from_slice(aad);
    msg.extend_from_slice(pt);
    let digest = blake3_keyed_hash(&nonce_key, &msg);
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&digest[..12]);
    seal(key, nonce, aad, pt)
}

/// `nonce (12) || ciphertext || tag (16)`.
fn seal(key: &[u8; 32], nonce: [u8; 12], aad: &[u8], pt: &[u8]) -> Vec<u8> {
    let c = Aes256Gcm::new(key.into());
    let ct = c.encrypt(Nonce::from_slice(&nonce), Payload { msg: pt, aad }).expect("AES-GCM encrypt");
    let mut out = nonce.to_vec();
    out.extend_from_slice(&ct);
    out
}

fn open(key: &[u8; 32], aad: &[u8], blob: &[u8]) -> Option<Vec<u8>> {
    if blob.len() < VAULT_BLOB_MIN {
        return None;
    }
    let (nonce, ct) = blob.split_at(12);
    Aes256Gcm::new(key.into()).decrypt(Nonce::from_slice(nonce), Payload { msg: ct, aad }).ok()
}

/// Verify a `108`-byte `DTIK0001` [`TabTickFrame`] or `DVCH0001` [`TabTickVoucher`] against
/// `(chain_id, pay_root, max_ticks)` via `dregg-tab` (`H^{tick}(preimage) == pay_root`).
pub fn verify_tab_voucher(
    chain_id: &[u8; 32],
    pay_root: &[u8; 32],
    max_ticks: u32,
    wire: &[u8],
) -> Result<TabTickVoucher, String> {
    let voucher = if let Ok(frame) = TabTickFrame::from_wire_bytes(wire) {
        TabTickVoucher {
            tab_id: frame.tab_id,
            allowance_id: frame.allowance_id,
            tick: frame.tick,
            preimage: frame.preimage,
        }
    } else if let Ok(v) = TabTickVoucher::from_wire_bytes(wire) {
        v
    } else {
        return Err("expected 108 B DTIK0001 tick frame or DVCH0001 settlement voucher".into());
    };
    if voucher.tab_id == [0u8; 32] || voucher.allowance_id == [0u8; 32] || *chain_id == [0u8; 32] || *pay_root == [0u8; 32] {
        return Err("DRGTAB01 voucher identifiers and pay_root must be non-zero".into());
    }
    voucher
        .verify_against_root(chain_id, pay_root, max_ticks)
        .map_err(|e| format!("DRGTAB01 PayWord verification failed: {e:?}"))?;
    Ok(voucher)
}

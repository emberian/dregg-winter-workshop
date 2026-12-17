//! Owner delegation of a channel key by one WebAuthn tap — verified either directly via a
//! scoped P-256 WebAuthn assertion or in zero knowledge via a `panzk-passkey` `DRGDEL02`
//! [`DelegationBundle`] — conjoined with a post-quantum signature over the same action.
//!
//! A pinned passkey is a custody root: enrolling a channel under it, or moving a channel to a
//! later epoch, mints the owner-signed channel policy that authorizes spending up to
//! `deposit_cap`. No such root action rests on P-256 alone. Every pin carries a
//! [`RequireConjunctivePqSignature`] policy naming a `Baggy` (`qsag-core`, hash-based,
//! [`ROOT_PQ_PARAMS`]) verifying key, and [`verify_root_authorization`] admits a root action
//! only when both legs verify over the same action digest (the delegation `challenge` below):
//!
//! ```text
//! pq_message = "DRGCHN/ROOT-PQ-LEG/v1" || root_id (32) || challenge (32)
//! root_id    = SHA-256("DRGCHN/CUSTODY-ROOT/v1" || credential_pubkey (65) || pq_key_identity (32))
//! ```
//!
//! `root_id` ([`PasskeyOwnerPin::id`]) commits to both verifying keys, so the PQ key is fixed
//! when the root is pinned: a forged P-256 assertion cannot be paired with a substituted PQ
//! key, and a PQ signature made for one root or one action does not verify for another.
//! An action presented with the passkey leg only is refused with [`PasskeyError::PqLegMissing`].
//!
//! Every delegation commits cryptographically to the channel key, epoch, and explicit channel
//! scope `(channel_id, spend_cap, expiry_epoch)`:
//!
//! ```text
//! challenge = SHA-256(
//!     "DRGCHN/PASSKEY-DELEGATE/v2"
//!     || pk_chan (32)
//!     || epoch (u64 LE)
//!     || channel_id (32)
//!     || spend_cap (u64 LE)
//!     || expiry_epoch (u64 LE)
//! )
//! ```
//!
//! Binding `(channel_id, spend_cap, expiry_epoch)` prevents a single passkey tap from enrolling
//! unlimited channels, inflating cumulative lamport caps, or outliving its authorized expiry.
//! `epoch` is the delegation's version: each one a tab accepts is higher than the last.
//! `expiry_epoch` is a [`crate::channel::custody_epoch`] on the broker's clock; the broker copies
//! it into the installed [`crate::channel::ChannelPolicy`], which refuses tab opens and tick
//! releases after it.
//!
//! The scope is the Authmesh grant of `PanZk.Passkey.DelegationGrant`
//! ([`ChannelDelegationScope::grant`]): root the pinned passkey ([`PasskeyOwnerPin::principal`]),
//! holder the channel key. A delegation is live at its epoch by the grant's linked `live`
//! decision, and a channel is within its root's `deposit_cap` when its grant attenuates the
//! root's [`custody_grant`] ([`within_ceiling`]).
//!
//! On the zero-knowledge [`PasskeyProof::ZkBundle`] path, the bundle carries an unlinkable
//! per-channel commitment `key_commitment = SHA-256(COSE_Key || commitment_blind)` proved inside
//! `panzk-passkey`'s [`ZkPasskeySystem`](panzk_passkey::zk_passkey::ZkPasskeySystem). The broker
//! opens `key_commitment` locally against the pinned credential public key using the enrollment's
//! 32-byte `commitment_blind` (never placed in the wire bundle), so bundles exported to external
//! workers or on-chain share zero linkable bytes across channels.

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
pub use panzk_passkey::delegation::{
    blake3_pair, blinded_key_commitment, channel_key_commitment, channel_key_principal,
    custody_grant, delegation_challenge, derive_commitment_blind, key_principal, passkey_principal,
    within_ceiling, derive_nullifier_key, derive_pool_nullifier_key, drgtab_chain_id,
    es256_cose_key, pool_chan_nym, pool_id_leaf, pool_merkle_root, pool_nullifier, pool_pk_hash,
    pool_pq_bind, redelegation_ticket_nonce, spend_ticket_nonce, ChannelDelegationScope,
    DelegationBundle, PoolDelegationBundle, PoolStatement, PoolWitness, TabVoucherBinding,
    UnifiedDelegationBundle, DEFAULT_POOL_DEPTH, DEFAULT_STATEMENT_BASE, DELEGATE_DOMAIN,
    FAST_POOL_DEPTH, KEY_COMMIT_DOMAIN, MAX_POOL_DEPTH, TAB_VOUCHER_BINDING_LEN,
};
use panzk_passkey::glue_gen::MAX_CDJ_LEN as MAX_ZK_CDJ_LEN;
use panzk_passkey::zk_passkey::PasskeyProfile;
use qsag_core::baggy::{baggy_verify, BaggyKeyBinding, BaggyParams, BaggyPublicKey, BaggySig};
use ring::digest;
use ring::signature;
use serde::Deserialize;
use thiserror::Error;

const MAX_AUTHENTICATOR_DATA: usize = 1024;
const MAX_CLIENT_DATA_JSON: usize = 4096;
/// Maximum ASN.1 DER P-256 ECDSA signature length (canonical max is 72 B; 128 B leaves safe margin).
const MAX_SIGNATURE_DER: usize = 128;
/// Maximum serialized `DRGDEL02` bundle accepted by the broker (`768 KiB`, covering both
/// `Everyday80` ~200 KiB and `Standard128` ~340 KiB proofs with headroom).
pub const MAX_ZK_BUNDLE_BYTES: usize = 768 << 10;
const FLAG_USER_PRESENT: u8 = 0x01;
const FLAG_USER_VERIFIED: u8 = 0x04;
const FLAG_BACKUP_ELIGIBLE: u8 = 0x08;
const FLAG_BACKUP_STATE: u8 = 0x10;
const FLAG_ATTESTED_CREDENTIAL_DATA: u8 = 0x40;
const FLAG_EXTENSION_DATA: u8 = 0x80;
/// `rpIdHash(32) || flags(1) || signCount(4)`: an assertion with neither attested credential
/// data nor extensions is exactly this long.
const ASSERTION_AUTH_DATA_LEN: usize = 37;

/// Parameter set of the conjunctive post-quantum root leg (`h = 32`, `d = 16`, at most
/// 71,654-byte signatures). Fixed: a pin cannot name weaker parameters.
pub const ROOT_PQ_PARAMS: BaggyParams = BaggyParams::SHA3_128F;
/// Domain of the message the post-quantum root leg signs.
pub const ROOT_PQ_LEG_DOMAIN: &[u8] = b"DRGCHN/ROOT-PQ-LEG/v1";
/// Domain of the message the anonymous-pool conjunctive post-quantum leg signs.
pub const ANON_POOL_PQ_LEG_DOMAIN: &[u8] = b"DRGPOOL/ANON-PQ-LEG/v1";
/// Domain of [`PasskeyOwnerPin::id`].
pub const CUSTODY_ROOT_DOMAIN: &[u8] = b"DRGCHN/CUSTODY-ROOT/v1";

/// Custody-root policy: every root action needs the P-256 passkey leg AND a `Baggy` signature
/// under `pq_key` over [`root_pq_leg_message`] of the same root and action digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RequireConjunctivePqSignature {
    /// The post-quantum verifying key enrolled with the root, under [`ROOT_PQ_PARAMS`].
    pub pq_key: BaggyPublicKey,
}

impl RequireConjunctivePqSignature {
    /// The policy for the `Baggy` verifying key `(pk_seed, pk_root)`.
    pub fn from_key_parts(pk_seed: [u8; 32], pk_root: [u8; 32]) -> Self {
        RequireConjunctivePqSignature {
            pq_key: BaggyPublicKey { pk_seed, pk_root },
        }
    }

    /// [`BaggyKeyBinding::identity`] of `pq_key` under [`ROOT_PQ_PARAMS`].
    pub fn key_identity(&self) -> [u8; 32] {
        BaggyKeyBinding::new(&ROOT_PQ_PARAMS, &self.pq_key).identity()
    }

    /// Verify the post-quantum leg for `action_digest` under the root `root_id`.
    pub fn verify(
        &self,
        root_id: &[u8; 32],
        action_digest: &[u8; 32],
        pq_signature: Option<&[u8]>,
    ) -> Result<(), PasskeyError> {
        let raw = pq_signature.ok_or(PasskeyError::PqLegMissing)?;
        let sig =
            BaggySig::from_wire_bytes(&ROOT_PQ_PARAMS, raw).ok_or(PasskeyError::PqLegMalformed)?;
        if !baggy_verify(
            &ROOT_PQ_PARAMS,
            &self.pq_key,
            &root_pq_leg_message(root_id, action_digest),
            &sig,
        ) {
            return Err(PasskeyError::PqLegBadSignature);
        }
        Ok(())
    }
}

/// `SHA-256(CUSTODY_ROOT_DOMAIN || credential_pubkey || policy.key_identity())`.
pub fn custody_root_id(
    credential_pubkey: &[u8; 65],
    policy: &RequireConjunctivePqSignature,
) -> [u8; 32] {
    let mut ctx = digest::Context::new(&digest::SHA256);
    ctx.update(CUSTODY_ROOT_DOMAIN);
    ctx.update(credential_pubkey);
    ctx.update(&policy.key_identity());
    ctx.finish().as_ref().try_into().expect("SHA-256 is 32 bytes")
}

/// `ROOT_PQ_LEG_DOMAIN || root_id || action_digest`: what the post-quantum root leg signs.
pub fn root_pq_leg_message(root_id: &[u8; 32], action_digest: &[u8; 32]) -> Vec<u8> {
    let mut m = Vec::with_capacity(ROOT_PQ_LEG_DOMAIN.len() + 64);
    m.extend_from_slice(ROOT_PQ_LEG_DOMAIN);
    m.extend_from_slice(root_id);
    m.extend_from_slice(action_digest);
    m
}

/// `ANON_POOL_PQ_LEG_DOMAIN || pool_id || pq_key_id || nullifier || action_digest`:
/// what the per-deposit conjunctive `Baggy` (`ROOT_PQ_PARAMS`) post-quantum leg signs for an
/// anonymous-pool spend or re-delegation.
pub fn anon_pool_pq_leg_message(
    pool_id: &[u8; 32],
    pq_key_id: &[u8; 32],
    nullifier: &[u8; 32],
    action_digest: &[u8; 32],
) -> Vec<u8> {
    let mut m = Vec::with_capacity(ANON_POOL_PQ_LEG_DOMAIN.len() + 128);
    m.extend_from_slice(ANON_POOL_PQ_LEG_DOMAIN);
    m.extend_from_slice(pool_id);
    m.extend_from_slice(pq_key_id);
    m.extend_from_slice(nullifier);
    m.extend_from_slice(action_digest);
    m
}

/// Ceilings an enrolled channel may not exceed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PasskeyCeilings {
    pub deposit_cap: u64,
    pub max_fee_per_prompt: u64,
    pub max_window_secs: u64,
    pub window_fee_cap: u64,
}

/// The owner's custody root: pinned credential, the relying party it signs for, and the
/// post-quantum key every root action must also be signed with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PasskeyOwnerPin {
    /// Uncompressed SEC1 P-256 point, `0x04 || x || y`.
    pub credential_pubkey: [u8; 65],
    /// `SHA-256(rp_id)`.
    pub rp_id_hash: [u8; 32],
    /// The exact `origin` string `clientDataJSON` must carry.
    pub origin: String,
    pub ceilings: PasskeyCeilings,
    pub root_custody: RequireConjunctivePqSignature,
}

impl PasskeyOwnerPin {
    /// Stable identifier of the custody root, committing to both verifying keys:
    /// `SHA-256(CUSTODY_ROOT_DOMAIN || credential_pubkey || root_custody.key_identity())`.
    pub fn id(&self) -> [u8; 32] {
        custody_root_id(&self.credential_pubkey, &self.root_custody)
    }

    /// Extract the `(qx, qy)` 32-byte coordinates of the pinned uncompressed SEC1 P-256 key.
    pub fn p256_xy(&self) -> Option<([u8; 32], [u8; 32])> {
        if self.credential_pubkey[0] != 0x04 {
            return None;
        }
        let qx: [u8; 32] = self.credential_pubkey[1..33].try_into().ok()?;
        let qy: [u8; 32] = self.credential_pubkey[33..65].try_into().ok()?;
        Some((qx, qy))
    }

    /// The Authmesh principal of the pinned passkey ([`passkey_principal`] of its `COSE_Key`):
    /// the root of every channel grant it delegates. It comes from the key the broker pinned,
    /// never from a bundle.
    pub fn principal(&self) -> Option<u64> {
        let (qx, qy) = self.p256_xy()?;
        Some(passkey_principal(&qx, &qy))
    }

    /// Expected per-channel blinded `key_commitment = SHA-256(COSE_Key || commitment_blind)` for
    /// this pinned credential.
    pub fn expected_key_commitment(&self, commitment_blind: &[u8; 32]) -> Option<[u8; 32]> {
        let (qx, qy) = self.p256_xy()?;
        Some(blinded_key_commitment(&qx, &qy, commitment_blind))
    }
}

/// One cleartext WebAuthn assertion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PasskeyAssertion {
    pub authenticator_data: Vec<u8>,
    pub client_data_json: Vec<u8>,
    /// ASN.1 DER ECDSA signature.
    pub signature: Vec<u8>,
}

/// On-chain `DRGPOOL2` account discriminator (`8` bytes).
pub const DRGPOOL2_DISC: [u8; 8] = *b"DRGPOOL2";
/// On-chain `DRGPOOL2` frontier depth (`20`, matching `dreggference_wire::anon_pool::ANON_POOL_DEPTH`).
pub const DRGPOOL2_FRONTIER_DEPTH: usize = DEFAULT_POOL_DEPTH;
/// `DRGPOOL2` fast root-ring capacity (`224` most recent roots).
pub const DRGPOOL2_RECENT_ROOTS_CAP: usize = 224;
/// `DRGPOOL2` checkpoint root-ring capacity (`64` checkpoints, every `64`th deposit).
pub const DRGPOOL2_CHECKPOINT_ROOTS_CAP: usize = 64;
/// Deposits between consecutive `DRGPOOL2` checkpoints (`4,096`-deposit eviction resistance).
pub const DRGPOOL2_CHECKPOINT_INTERVAL: u32 = 64;
/// Maximum combined roots mirrored from both `DRGPOOL2` rings (`224 + 64 = 288`).
pub const DRGPOOL2_MAX_VALID_ROOTS: usize =
    DRGPOOL2_RECENT_ROOTS_CAP + DRGPOOL2_CHECKPOINT_ROOTS_CAP;
/// Exact packed byte length of an on-chain `DRGPOOL2` pool account (`9,974 B`).
pub const DRGPOOL2_STATE_LEN: usize = 118
    + DRGPOOL2_FRONTIER_DEPTH * 32
    + DRGPOOL2_RECENT_ROOTS_CAP * 32
    + DRGPOOL2_CHECKPOINT_ROOTS_CAP * 32;

/// Relying-party and `DRGPOOL2` anonymous Merkle-pool policy for verifying known-key-unlinkable
/// `DRGDEL02` v3 bundles without pinning or revealing any individual hardware passkey `(qx, qy)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonPoolPolicy {
    /// Stable pool identifier (matches on-chain `DRGPOOL2` `pool_id`).
    pub pool_id: [u8; 32],
    /// Accepted `DRGPOOL2` `sol_blake3` Merkle roots mirroring BOTH on-chain root rings
    /// (the `224`-root fast ring and the `64`-root checkpoint ring).
    pub valid_pool_roots: Vec<[u8; 32]>,
    /// Required Merkle depth (`FAST_POOL_DEPTH = 10` or `DEFAULT_POOL_DEPTH = 20`).
    pub expected_depth: usize,
    /// `SHA-256(rp_id)`.
    pub rp_id_hash: [u8; 32],
    /// Exact WebAuthn `origin` string.
    pub origin: String,
    /// Spend and velocity ceilings channels enrolled from this pool must stay inside.
    pub ceilings: PasskeyCeilings,
}

impl AnonPoolPolicy {
    /// Check whether `root` is non-zero and present in `self.valid_pool_roots` (covering both
    /// mirrored `DRGPOOL2` fast and checkpoint rings).
    pub fn is_known_root(&self, root: &[u8; 32]) -> bool {
        if *root == [0u8; 32] {
            return false;
        }
        // Pool roots are public on-chain commitments; early exit avoids scanning all 288 slots.
        self.valid_pool_roots.iter().any(|candidate| candidate == root)
    }

    /// Replace `valid_pool_roots` with the deduplicated union of both `DRGPOOL2` rings:
    /// `fast_roots` (`<= 224` recent roots) and `checkpoint_roots` (`<= 64` checkpoint roots),
    /// skipping any all-zero unwritten slots.
    pub fn set_roots_from_rings(
        &mut self,
        fast_roots: &[[u8; 32]],
        checkpoint_roots: &[[u8; 32]],
    ) {
        self.valid_pool_roots.clear();
        self.valid_pool_roots
            .reserve(fast_roots.len() + checkpoint_roots.len());
        for &root in fast_roots.iter().chain(checkpoint_roots.iter()) {
            if root != [0u8; 32] && !self.valid_pool_roots.contains(&root) {
                self.valid_pool_roots.push(root);
            }
        }
    }

    /// Mirror BOTH the fast ring (`<= 224` roots) and checkpoint ring (`<= 64` roots) directly
    /// from a packed `9,974 B` on-chain `DRGPOOL2` account buffer, enforcing matching `pool_id`
    /// and `expected_depth`.
    pub fn sync_from_drgpool2_account(&mut self, account_data: &[u8]) -> Result<(), PasskeyError> {
        const POOL_ID_OFF: usize = 8;
        const DENOM_OFF: usize = 72;
        const DEPTH_OFF: usize = 112;
        const NEXT_LEAF_OFF: usize = 114;
        const RECENT_ROOTS_OFF: usize = 118 + DRGPOOL2_FRONTIER_DEPTH * 32;
        const CHECKPOINT_ROOTS_OFF: usize = RECENT_ROOTS_OFF + DRGPOOL2_RECENT_ROOTS_CAP * 32;

        if account_data.len() != DRGPOOL2_STATE_LEN || account_data[..8] != DRGPOOL2_DISC {
            return Err(PasskeyError::MalformedBundle(
                "invalid DRGPOOL2 account discriminator or length".into(),
            ));
        }
        let acct_pool_id: [u8; 32] = account_data[POOL_ID_OFF..POOL_ID_OFF + 32]
            .try_into()
            .expect("32");
        if acct_pool_id == [0u8; 32] {
            return Err(PasskeyError::ZeroPoolIdentifier("pool_id"));
        }
        if acct_pool_id != self.pool_id {
            return Err(PasskeyError::PoolIdMismatch);
        }
        let denomination = u64::from_le_bytes(
            account_data[DENOM_OFF..DENOM_OFF + 8]
                .try_into()
                .expect("8"),
        );
        if denomination == 0 {
            return Err(PasskeyError::MalformedBundle(
                "DRGPOOL2 account has zero denomination".into(),
            ));
        }
        let depth = usize::from(account_data[DEPTH_OFF]);
        if depth == 0 || depth > DRGPOOL2_FRONTIER_DEPTH || depth != self.expected_depth {
            return Err(PasskeyError::InvalidPoolDepth {
                expected: self.expected_depth,
                got: depth,
            });
        }
        let next_leaf_index = u32::from_le_bytes(
            account_data[NEXT_LEAF_OFF..NEXT_LEAF_OFF + 4]
                .try_into()
                .expect("4"),
        );
        if next_leaf_index > (1u32 << depth) {
            return Err(PasskeyError::MalformedBundle(
                "DRGPOOL2 next_leaf_index exceeds pool capacity".into(),
            ));
        }
        let fast_count = (next_leaf_index as usize + 1).min(DRGPOOL2_RECENT_ROOTS_CAP);
        let ckpt_count =
            ((next_leaf_index / DRGPOOL2_CHECKPOINT_INTERVAL) as usize).min(DRGPOOL2_CHECKPOINT_ROOTS_CAP);
        let mut fast = Vec::with_capacity(fast_count);
        for i in 0..fast_count {
            let off = RECENT_ROOTS_OFF + i * 32;
            fast.push(account_data[off..off + 32].try_into().expect("32"));
        }
        let mut checkpoints = Vec::with_capacity(ckpt_count);
        for i in 0..ckpt_count {
            let off = CHECKPOINT_ROOTS_OFF + i * 32;
            checkpoints.push(account_data[off..off + 32].try_into().expect("32"));
        }
        self.set_roots_from_rings(&fast, &checkpoints);
        Ok(())
    }
}

/// Verified anonymous-pool delegation output (`pool_id` + `chan_nym` + `nullifier` + `pool_root` + `pq_key_id`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedPoolDelegation {
    pub pool_id: [u8; 32],
    pub chan_nym: [u8; 32],
    pub nullifier: [u8; 32],
    pub pool_root: [u8; 32],
    pub ticket_nonce: [u8; 32],
    pub pq_key_id: [u8; 32],
    pub bundle: PoolDelegationBundle,
}

/// Authorization proof presented when enrolling a channel under a pinned passkey.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PasskeyProof {
    /// Zero-knowledge `panzk-passkey` `DRGDEL02` delegation bundle plus the 32-byte
    /// `commitment_blind` used to open `bundle.key_commitment` against `pin.credential_pubkey`.
    ZkBundle {
        bundle_bytes: Vec<u8>,
        commitment_blind: [u8; 32],
    },
    /// Direct WebAuthn P-256 assertion over the channel-scoped `DRGDEL02` challenge.
    DirectAssertion(PasskeyAssertion),
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PasskeyError {
    #[error("assertion or bundle exceeds its size limit")]
    PayloadTooLarge,
    #[error("invalid delegation scope: {0}")]
    InvalidScope(&'static str),
    #[error("delegation epoch {epoch} exceeds scope expiry_epoch {expiry_epoch}")]
    DelegationExpired { epoch: u64, expiry_epoch: u64 },
    #[error("delegation bundle disagrees with enrollment scope: {0}")]
    ScopeMismatch(&'static str),
    #[error("invalid pinned credential public key")]
    InvalidPinnedKey,
    #[error("bundle key_commitment does not match pinned credential and commitment_blind")]
    KeyCommitmentMismatch,
    #[error("malformed DRGDEL02 delegation bundle: {0}")]
    MalformedBundle(String),
    #[error("unsupported ZK passkey proof profile")]
    UnsupportedProfile,
    #[error("bundle statement base does not match pinned DEFAULT_STATEMENT_BASE")]
    InvalidStatementBase,
    #[error("bundle clientDataJSON length is outside supported ZK bounds")]
    InvalidClientDataLen,
    #[error("delegation bundle must use canonical stored_sign_count == 0")]
    InvalidStoredSignCount,
    #[error("anonymous pool_id does not match pinned policy")]
    PoolIdMismatch,
    #[error("anonymous pool depth {got} does not match expected {expected}")]
    InvalidPoolDepth { expected: usize, got: usize },
    #[error("anonymous pool Merkle root is not in the policy's recent-root ring buffer")]
    UnknownPoolRoot,
    #[error("anonymous pool ticket_nonce does not match expected value")]
    TicketNonceMismatch,
    #[error("anonymous pool {0} must be non-zero")]
    ZeroPoolIdentifier(&'static str),
    #[error("zero-knowledge passkey delegation proof rejected: {0}")]
    ZkProofRejected(String),
    #[error("authenticatorData is not exactly 37 bytes")]
    MalformedAuthenticatorData,
    #[error("authenticatorData carries attested credential data or extensions")]
    UnexpectedAuthenticatorDataContent,
    #[error("authenticatorData sets the backup-state flag without backup eligibility")]
    InconsistentBackupFlags,
    #[error("rpIdHash is not the pinned relying party's")]
    RpIdMismatch,
    #[error("the user-present flag is not set")]
    UserPresenceMissing,
    #[error("the user-verified flag is not set")]
    UserVerificationMissing,
    #[error("clientDataJSON is not a well-formed client data object")]
    MalformedClientData,
    #[error("clientDataJSON type is not webauthn.get")]
    WrongClientDataType,
    #[error("clientDataJSON challenge is not the delegation challenge for this key, epoch, and scope")]
    ChallengeMismatch,
    #[error("clientDataJSON origin is not the pinned origin")]
    OriginMismatch,
    #[error("the assertion was made cross-origin")]
    CrossOrigin,
    #[error("the assertion signature does not verify under the pinned credential")]
    BadSignature,
    #[error("root action carries no post-quantum signature; a passkey assertion alone does not authorize it")]
    PqLegMissing,
    #[error("post-quantum root signature is malformed")]
    PqLegMalformed,
    #[error("post-quantum root signature does not verify under the enrolled key for this root and action")]
    PqLegBadSignature,
}

#[derive(Deserialize)]
struct ClientData<'a> {
    #[serde(rename = "type")]
    kind: &'a str,
    challenge: &'a str,
    origin: &'a str,
    #[serde(rename = "crossOrigin", default)]
    cross_origin: Option<bool>,
}

fn validate_scope(epoch: u64, scope: &ChannelDelegationScope) -> Result<(), PasskeyError> {
    if epoch == 0 {
        return Err(PasskeyError::InvalidScope("epoch must be >= 1"));
    }
    if scope.channel_id == [0u8; 32] {
        return Err(PasskeyError::InvalidScope("channel_id must be non-zero"));
    }
    if !scope.live_at(epoch) {
        return Err(PasskeyError::DelegationExpired {
            epoch,
            expiry_epoch: scope.expiry_epoch,
        });
    }
    Ok(())
}

/// The P-256 leg alone, direct form: a WebAuthn assertion that the pinned owner passkey
/// delegated `(pk_chan, epoch, scope)`. Root actions go through [`verify_root_authorization`].
fn verify_passkey_delegation(
    pin: &PasskeyOwnerPin,
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
    a: &PasskeyAssertion,
) -> Result<(), PasskeyError> {
    validate_scope(epoch, scope)?;
    if a.authenticator_data.len() > MAX_AUTHENTICATOR_DATA
        || a.client_data_json.len() > MAX_CLIENT_DATA_JSON
        || a.signature.len() > MAX_SIGNATURE_DER
    {
        return Err(PasskeyError::PayloadTooLarge);
    }
    // The same authenticatorData rules the `panzk-passkey` circuit enforces on the
    // zero-knowledge path: 37 bytes, UP, UV, AT = 0, ED = 0, BS => BE.
    let auth = &a.authenticator_data;
    if auth.len() != ASSERTION_AUTH_DATA_LEN {
        return Err(PasskeyError::MalformedAuthenticatorData);
    }
    if auth[..32] != pin.rp_id_hash {
        return Err(PasskeyError::RpIdMismatch);
    }
    if auth[32] & FLAG_USER_PRESENT == 0 {
        return Err(PasskeyError::UserPresenceMissing);
    }
    if auth[32] & FLAG_USER_VERIFIED == 0 {
        return Err(PasskeyError::UserVerificationMissing);
    }
    if auth[32] & (FLAG_ATTESTED_CREDENTIAL_DATA | FLAG_EXTENSION_DATA) != 0 {
        return Err(PasskeyError::UnexpectedAuthenticatorDataContent);
    }
    if auth[32] & FLAG_BACKUP_STATE != 0 && auth[32] & FLAG_BACKUP_ELIGIBLE == 0 {
        return Err(PasskeyError::InconsistentBackupFlags);
    }
    let cd: ClientData<'_> =
        serde_json::from_slice(&a.client_data_json).map_err(|_| PasskeyError::MalformedClientData)?;
    if cd.kind != "webauthn.get" {
        return Err(PasskeyError::WrongClientDataType);
    }
    let want = URL_SAFE_NO_PAD.encode(delegation_challenge(pk_chan, epoch, scope));
    if cd.challenge != want {
        return Err(PasskeyError::ChallengeMismatch);
    }
    if cd.origin != pin.origin {
        return Err(PasskeyError::OriginMismatch);
    }
    if cd.cross_origin == Some(true) {
        return Err(PasskeyError::CrossOrigin);
    }
    let mut signed = auth.clone();
    signed.extend_from_slice(digest::digest(&digest::SHA256, &a.client_data_json).as_ref());
    signature::UnparsedPublicKey::new(&signature::ECDSA_P256_SHA256_ASN1, &pin.credential_pubkey)
        .verify(&signed, &a.signature)
        .map_err(|_| PasskeyError::BadSignature)
}

/// The P-256 leg alone, zero-knowledge form: a `panzk-passkey` `DRGDEL02` [`DelegationBundle`],
/// opening its channel-salted `key_commitment` against `pin.credential_pubkey` via
/// `commitment_blind` and enforcing exact `(pk_chan, epoch, channel_id, spend_cap, expiry_epoch)`
/// binding plus full `ZkPasskeySystem` verification. Root actions go through
/// [`verify_root_authorization`].
fn verify_passkey_zk_bundle(
    pin: &PasskeyOwnerPin,
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
    bundle_bytes: &[u8],
    commitment_blind: &[u8; 32],
) -> Result<DelegationBundle, PasskeyError> {
    validate_scope(epoch, scope)?;
    if bundle_bytes.len() > MAX_ZK_BUNDLE_BYTES {
        return Err(PasskeyError::PayloadTooLarge);
    }
    let expected_commitment = pin
        .expected_key_commitment(commitment_blind)
        .ok_or(PasskeyError::InvalidPinnedKey)?;

    let bundle = DelegationBundle::from_bytes(bundle_bytes)
        .map_err(|e| PasskeyError::MalformedBundle(format!("{e:?}")))?;

    if !matches!(
        bundle.profile,
        PasskeyProfile::Everyday80 | PasskeyProfile::Standard128
    ) {
        return Err(PasskeyError::UnsupportedProfile);
    }
    if bundle.base != DEFAULT_STATEMENT_BASE {
        return Err(PasskeyError::InvalidStatementBase);
    }
    if bundle.cdj_len == 0 || bundle.cdj_len > MAX_ZK_CDJ_LEN {
        return Err(PasskeyError::InvalidClientDataLen);
    }
    // The broker keeps no signature counter, so the only statement it accepts is the canonical
    // one; any other value would be a prover-chosen public input.
    if bundle.stored_sign_count != 0 {
        return Err(PasskeyError::InvalidStoredSignCount);
    }
    if bundle.key_commitment != expected_commitment {
        return Err(PasskeyError::KeyCommitmentMismatch);
    }
    let bundle_rp_hash: [u8; 32] = digest::digest(&digest::SHA256, &bundle.rp_id)
        .as_ref()
        .try_into()
        .expect("SHA-256 is 32 bytes");
    if bundle_rp_hash != pin.rp_id_hash {
        return Err(PasskeyError::RpIdMismatch);
    }
    if bundle.origin != pin.origin {
        return Err(PasskeyError::OriginMismatch);
    }
    if !bundle.require_uv {
        return Err(PasskeyError::UserVerificationMissing);
    }
    if bundle.pk_chan != *pk_chan {
        return Err(PasskeyError::ScopeMismatch("pk_chan"));
    }
    if bundle.epoch != epoch {
        return Err(PasskeyError::ScopeMismatch("epoch"));
    }
    if bundle.scope.channel_id != scope.channel_id {
        return Err(PasskeyError::ScopeMismatch("channel_id"));
    }
    if bundle.scope.spend_cap != scope.spend_cap {
        return Err(PasskeyError::ScopeMismatch("spend_cap"));
    }
    if bundle.scope.expiry_epoch != scope.expiry_epoch {
        return Err(PasskeyError::ScopeMismatch("expiry_epoch"));
    }

    bundle
        .verify()
        .map_err(|e| PasskeyError::ZkProofRejected(format!("{e:?}")))?;

    Ok(bundle)
}

/// Verify a known-key-unlinkable anonymous Merkle-pool `DRGDEL02` v4 [`PoolDelegationBundle`]
/// conjoined with its per-deposit post-quantum `Baggy` (`ROOT_PQ_PARAMS`) signature against
/// `policy` (without knowing or pinning `(qx, qy)`), enforcing:
/// * mandatory `pq_key` and `pq_signature` (refusing P-256-only requests with
///   [`PasskeyError::PqLegMissing`] BEFORE any ZK proof verification);
/// * `BaggyKeyBinding::new(&ROOT_PQ_PARAMS, pq_key).identity() == bundle.pool.pq_key_id` and
///   `baggy_verify` over [`anon_pool_pq_leg_message`];
/// * non-zero `policy.pool_id` matching `bundle.pool.pool_id`, valid `policy.expected_depth`
///   matching `bundle.pool.depth`, `pool.pool_root` present in `policy.valid_pool_roots`,
///   non-zero `chan_nym`, `nullifier`, and `pq_key_id`, `pool.channel_pda == scope.channel_id`,
///   and mandatory `pool.ticket_nonce == *expected_ticket_nonce`;
/// * full `PoolDelegationBundle::verify(policy.expected_depth, &policy.pool_id)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_anon_pool_zk_bundle(
    policy: &AnonPoolPolicy,
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
    expected_ticket_nonce: &[u8; 32],
    bundle_bytes: &[u8],
    pq_key: Option<&BaggyPublicKey>,
    pq_signature: Option<&[u8]>,
) -> Result<VerifiedPoolDelegation, PasskeyError> {
    let pq_key = pq_key.ok_or(PasskeyError::PqLegMissing)?;
    let raw_pq_sig = pq_signature.ok_or(PasskeyError::PqLegMissing)?;
    let pq_sig =
        BaggySig::from_wire_bytes(&ROOT_PQ_PARAMS, raw_pq_sig).ok_or(PasskeyError::PqLegMalformed)?;
    validate_scope(epoch, scope)?;
    if policy.pool_id == [0u8; 32] {
        return Err(PasskeyError::ZeroPoolIdentifier("pool_id"));
    }
    if policy.expected_depth == 0 || policy.expected_depth > MAX_POOL_DEPTH {
        return Err(PasskeyError::InvalidPoolDepth {
            expected: DEFAULT_POOL_DEPTH,
            got: policy.expected_depth,
        });
    }
    if bundle_bytes.len() > MAX_ZK_BUNDLE_BYTES {
        return Err(PasskeyError::PayloadTooLarge);
    }
    let bundle = PoolDelegationBundle::from_bytes(bundle_bytes)
        .map_err(|e| PasskeyError::MalformedBundle(format!("{e:?}")))?;

    if !matches!(
        bundle.profile,
        PasskeyProfile::Everyday80 | PasskeyProfile::Standard128
    ) {
        return Err(PasskeyError::UnsupportedProfile);
    }
    if bundle.base != DEFAULT_STATEMENT_BASE {
        return Err(PasskeyError::InvalidStatementBase);
    }
    if bundle.cdj_len == 0 || bundle.cdj_len > MAX_ZK_CDJ_LEN {
        return Err(PasskeyError::InvalidClientDataLen);
    }
    if bundle.stored_sign_count != 0 {
        return Err(PasskeyError::InvalidStoredSignCount);
    }
    if bundle.pool.pool_id != policy.pool_id {
        return Err(PasskeyError::PoolIdMismatch);
    }
    if bundle.pool.depth != policy.expected_depth {
        return Err(PasskeyError::InvalidPoolDepth {
            expected: policy.expected_depth,
            got: bundle.pool.depth,
        });
    }
    if !policy.is_known_root(&bundle.pool.pool_root) {
        return Err(PasskeyError::UnknownPoolRoot);
    }
    if bundle.pool.chan_nym == [0u8; 32] {
        return Err(PasskeyError::ZeroPoolIdentifier("chan_nym"));
    }
    if bundle.pool.nullifier == [0u8; 32] {
        return Err(PasskeyError::ZeroPoolIdentifier("nullifier"));
    }
    if bundle.pool.pq_key_id == [0u8; 32] {
        return Err(PasskeyError::ZeroPoolIdentifier("pq_key_id"));
    }
    if bundle.pool.channel_pda != scope.channel_id {
        return Err(PasskeyError::ScopeMismatch("channel_pda"));
    }
    if bundle.pool.ticket_nonce != *expected_ticket_nonce
        || bundle.pool.ticket_nonce == bundle.pool.channel_pda
    {
        return Err(PasskeyError::TicketNonceMismatch);
    }
    let bundle_rp_hash: [u8; 32] = digest::digest(&digest::SHA256, &bundle.rp_id)
        .as_ref()
        .try_into()
        .expect("SHA-256 is 32 bytes");
    if bundle_rp_hash != policy.rp_id_hash {
        return Err(PasskeyError::RpIdMismatch);
    }
    if bundle.origin != policy.origin {
        return Err(PasskeyError::OriginMismatch);
    }
    if !bundle.require_uv {
        return Err(PasskeyError::UserVerificationMissing);
    }
    if bundle.pk_chan != *pk_chan {
        return Err(PasskeyError::ScopeMismatch("pk_chan"));
    }
    if bundle.epoch != epoch {
        return Err(PasskeyError::ScopeMismatch("epoch"));
    }
    if bundle.scope.channel_id != scope.channel_id {
        return Err(PasskeyError::ScopeMismatch("channel_id"));
    }
    if bundle.scope.spend_cap != scope.spend_cap {
        return Err(PasskeyError::ScopeMismatch("spend_cap"));
    }
    if bundle.scope.expiry_epoch != scope.expiry_epoch {
        return Err(PasskeyError::ScopeMismatch("expiry_epoch"));
    }

    // Conjunctive post-quantum leg: verify Baggy key identity matches leaf-committed `pq_key_id`
    // and verify the Baggy signature over `(pool_id, pq_key_id, nullifier, delegation_challenge)`.
    let presented_pq_id = BaggyKeyBinding::new(&ROOT_PQ_PARAMS, pq_key).identity();
    if presented_pq_id != bundle.pool.pq_key_id {
        return Err(PasskeyError::PqLegBadSignature);
    }
    let action_digest = delegation_challenge(pk_chan, epoch, scope);
    let pq_msg = anon_pool_pq_leg_message(
        &policy.pool_id,
        &bundle.pool.pq_key_id,
        &bundle.pool.nullifier,
        &action_digest,
    );
    if !baggy_verify(&ROOT_PQ_PARAMS, pq_key, &pq_msg, &pq_sig) {
        return Err(PasskeyError::PqLegBadSignature);
    }

    bundle
        .verify(policy.expected_depth, &policy.pool_id)
        .map_err(|e| PasskeyError::ZkProofRejected(format!("{e:?}")))?;

    Ok(VerifiedPoolDelegation {
        pool_id: bundle.pool.pool_id,
        chan_nym: bundle.pool.chan_nym,
        nullifier: bundle.pool.nullifier,
        pool_root: bundle.pool.pool_root,
        ticket_nonce: bundle.pool.ticket_nonce,
        pq_key_id: bundle.pool.pq_key_id,
        bundle,
    })
}

/// Verify an initial single-spend anonymous-pool `DRGDEL02` v4 bundle + conjunctive `Baggy` PQ leg
/// by pinning `expected_ticket_nonce = spend_ticket_nonce(&policy.pool_id)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_anon_pool_spend_zk_bundle(
    policy: &AnonPoolPolicy,
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
    bundle_bytes: &[u8],
    pq_key: Option<&BaggyPublicKey>,
    pq_signature: Option<&[u8]>,
) -> Result<VerifiedPoolDelegation, PasskeyError> {
    let expected_nonce = spend_ticket_nonce(&policy.pool_id);
    verify_anon_pool_zk_bundle(
        policy,
        pk_chan,
        epoch,
        scope,
        &expected_nonce,
        bundle_bytes,
        pq_key,
        pq_signature,
    )
}

/// Authorize the root action `(pk_chan, epoch, scope)` under the custody root `pin`: the P-256
/// leg (a zero-knowledge `DRGDEL02` bundle or a direct WebAuthn assertion) AND the
/// post-quantum leg `pq_signature`, both over `delegation_challenge(pk_chan, epoch, scope)`.
/// A missing `pq_signature` is refused with [`PasskeyError::PqLegMissing`] before any
/// verification work. Returns `Ok(Some(key_commitment))` for a ZK bundle and `Ok(None)` for a
/// direct assertion.
pub fn verify_root_authorization(
    pin: &PasskeyOwnerPin,
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
    proof: &PasskeyProof,
    pq_signature: Option<&[u8]>,
) -> Result<Option<[u8; 32]>, PasskeyError> {
    if pq_signature.is_none() {
        return Err(PasskeyError::PqLegMissing);
    }
    let key_commitment = verify_passkey_leg(pin, pk_chan, epoch, scope, proof)?;
    pin.root_custody.verify(
        &pin.id(),
        &delegation_challenge(pk_chan, epoch, scope),
        pq_signature,
    )?;
    Ok(key_commitment)
}

fn verify_passkey_leg(
    pin: &PasskeyOwnerPin,
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
    proof: &PasskeyProof,
) -> Result<Option<[u8; 32]>, PasskeyError> {
    match proof {
        PasskeyProof::ZkBundle {
            bundle_bytes,
            commitment_blind,
        } => {
            let bundle = verify_passkey_zk_bundle(
                pin,
                pk_chan,
                epoch,
                scope,
                bundle_bytes,
                commitment_blind,
            )?;
            Ok(Some(bundle.key_commitment))
        }
        PasskeyProof::DirectAssertion(assertion) => {
            verify_passkey_delegation(pin, pk_chan, epoch, scope, assertion)?;
            Ok(None)
        }
    }
}

/// A software authenticator for tests: signs as a WebAuthn platform authenticator does and can
/// prove real `panzk-passkey` `DRGDEL02` zero-knowledge delegation bundles.
#[doc(hidden)]
pub mod testing {
    use super::*;
    use panzk_passkey::delegation::DEFAULT_STATEMENT_BASE;
    use panzk_passkey::statement::{Assertion, Statement};
    use panzk_passkey::zk_passkey::ZkPasskeySystem;
    use qsag_core::baggy::{baggy_reference_keygen, baggy_reference_sign};
    use qsag_core::tsw_baggy::PqSecretKey;
    use ring::rand::{SecureRandom, SystemRandom};
    use ring::signature::{EcdsaKeyPair, KeyPair, ECDSA_P256_SHA256_ASN1_SIGNING};

    pub const RP_ID: &str = "keys.example.test";
    pub const ORIGIN: &str = "https://keys.example.test";

    fn decode_der_rs(der: &[u8]) -> ([u8; 32], [u8; 32]) {
        fn read_int(b: &[u8]) -> ([u8; 32], &[u8]) {
            assert_eq!(b[0], 0x02);
            let n = b[1] as usize;
            let (mut v, rest) = b[2..].split_at(n);
            if v.len() > 32 && v[0] == 0 {
                v = &v[1..];
            }
            let mut out = [0u8; 32];
            out[32 - v.len()..].copy_from_slice(v);
            (out, rest)
        }
        assert_eq!(der[0], 0x30);
        let total = der[1] as usize;
        let body = &der[2..2 + total];
        let (r, rest) = read_int(body);
        let (s, tail) = read_int(rest);
        assert!(tail.is_empty());
        (r, s)
    }

    /// A single-party `Baggy` key under [`ROOT_PQ_PARAMS`], derived from a fixed seed.
    pub struct SoftPqKey {
        sk: PqSecretKey,
        pub pk: BaggyPublicKey,
    }

    impl SoftPqKey {
        pub fn from_seed(seed: [u8; 32]) -> Self {
            let part = |tag: u8| {
                let mut ctx = digest::Context::new(&digest::SHA256);
                ctx.update(b"keygate test root pq key");
                ctx.update(&[tag]);
                ctx.update(&seed);
                <[u8; 32]>::try_from(ctx.finish().as_ref()).unwrap()
            };
            let sk = PqSecretKey {
                sk_seed: part(0),
                sk_prf: part(1),
                pk_seed: part(2),
            };
            let pk = baggy_reference_keygen(&ROOT_PQ_PARAMS, &sk).unwrap();
            Self { sk, pk }
        }

        pub fn policy(&self) -> RequireConjunctivePqSignature {
            RequireConjunctivePqSignature { pq_key: self.pk }
        }

        pub fn key_id(&self) -> [u8; 32] {
            self.policy().key_identity()
        }

        /// Wire-encoded signature over [`root_pq_leg_message`]`(root_id, action_digest)`.
        pub fn sign(&self, root_id: &[u8; 32], action_digest: &[u8; 32]) -> Vec<u8> {
            baggy_reference_sign(
                &ROOT_PQ_PARAMS,
                &self.sk,
                &self.pk,
                &root_pq_leg_message(root_id, action_digest),
            )
            .unwrap()
            .to_wire_bytes()
        }

        /// Wire-encoded conjunctive signature over [`anon_pool_pq_leg_message`].
        pub fn sign_anon_pool(
            &self,
            pool_id: &[u8; 32],
            nullifier: &[u8; 32],
            action_digest: &[u8; 32],
        ) -> Vec<u8> {
            let pq_key_id = self.key_id();
            baggy_reference_sign(
                &ROOT_PQ_PARAMS,
                &self.sk,
                &self.pk,
                &anon_pool_pq_leg_message(pool_id, &pq_key_id, nullifier, action_digest),
            )
            .unwrap()
            .to_wire_bytes()
        }
    }

    /// A software custody root: a P-256 platform authenticator plus its enrolled PQ key.
    pub struct SoftPasskey {
        key: EcdsaKeyPair,
        pub pq: SoftPqKey,
    }

    impl SoftPasskey {
        pub fn generate() -> Self {
            let rng = SystemRandom::new();
            let mut pq_seed = [0u8; 32];
            rng.fill(&mut pq_seed).unwrap();
            Self::generate_with_pq(SoftPqKey::from_seed(pq_seed))
        }

        pub fn generate_with_pq(pq: SoftPqKey) -> Self {
            let rng = SystemRandom::new();
            let pkcs8 =
                EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_ASN1_SIGNING, &rng).unwrap();
            Self {
                key: EcdsaKeyPair::from_pkcs8(
                    &ECDSA_P256_SHA256_ASN1_SIGNING,
                    pkcs8.as_ref(),
                    &rng,
                )
                .unwrap(),
                pq,
            }
        }

        pub fn pin(&self, ceilings: PasskeyCeilings) -> PasskeyOwnerPin {
            PasskeyOwnerPin {
                credential_pubkey: self.key.public_key().as_ref().try_into().unwrap(),
                rp_id_hash: digest::digest(&digest::SHA256, RP_ID.as_bytes())
                    .as_ref()
                    .try_into()
                    .unwrap(),
                origin: ORIGIN.into(),
                ceilings,
                root_custody: self.pq.policy(),
            }
        }

        /// The post-quantum root leg for `(pk_chan, epoch, scope)` under this root.
        pub fn pq_authorize(
            &self,
            pk_chan: &[u8; 32],
            epoch: u64,
            scope: &ChannelDelegationScope,
        ) -> Vec<u8> {
            let credential: [u8; 65] = self.key.public_key().as_ref().try_into().unwrap();
            self.pq.sign(
                &custody_root_id(&credential, &self.pq.policy()),
                &delegation_challenge(pk_chan, epoch, scope),
            )
        }

        /// An assertion over `challenge` with the given authenticator flags and client data.
        pub fn assert_raw(
            &self,
            rp_id: &str,
            flags: u8,
            client_data_json: Vec<u8>,
        ) -> PasskeyAssertion {
            let mut auth = digest::digest(&digest::SHA256, rp_id.as_bytes())
                .as_ref()
                .to_vec();
            auth.push(flags);
            auth.extend_from_slice(&1u32.to_be_bytes());
            self.assert_auth(&auth, client_data_json)
        }

        /// Sign arbitrary `authenticator_data` bytes with the credential key.
        pub fn assert_auth(
            &self,
            authenticator_data: &[u8],
            client_data_json: Vec<u8>,
        ) -> PasskeyAssertion {
            let mut signed = authenticator_data.to_vec();
            signed.extend_from_slice(digest::digest(&digest::SHA256, &client_data_json).as_ref());
            let sig = self.key.sign(&SystemRandom::new(), &signed).unwrap();
            PasskeyAssertion {
                authenticator_data: authenticator_data.to_vec(),
                client_data_json,
                signature: sig.as_ref().to_vec(),
            }
        }

        pub fn client_data(kind: &str, challenge: &[u8; 32], origin: &str) -> Vec<u8> {
            format!(
                r#"{{"type":"{kind}","challenge":"{}","origin":"{origin}","crossOrigin":false}}"#,
                URL_SAFE_NO_PAD.encode(challenge)
            )
            .into_bytes()
        }

        /// The direct WebAuthn assertion for `(pk_chan, epoch, scope)`.
        pub fn delegate(
            &self,
            pk_chan: &[u8; 32],
            epoch: u64,
            scope: &ChannelDelegationScope,
        ) -> PasskeyAssertion {
            let cd = Self::client_data(
                "webauthn.get",
                &delegation_challenge(pk_chan, epoch, scope),
                ORIGIN,
            );
            self.assert_raw(RP_ID, FLAG_USER_PRESENT | FLAG_USER_VERIFIED, cd)
        }

        /// Prove a real `panzk-passkey` `DRGDEL02` zero-knowledge delegation bundle with an
        /// unlinkable channel-salted `key_commitment`, returning `(bundle, commitment_blind)`.
        pub fn delegate_zk(
            &self,
            pk_chan: &[u8; 32],
            epoch: u64,
            scope: &ChannelDelegationScope,
            salt: &[u8; 32],
        ) -> (DelegationBundle, [u8; 32]) {
            self.delegate_zk_with_profile(PasskeyProfile::Everyday80, pk_chan, epoch, scope, salt)
        }

        /// Prove a real `panzk-passkey` `DRGDEL02` bundle at an explicit [`PasskeyProfile`].
        pub fn delegate_zk_with_profile(
            &self,
            profile: PasskeyProfile,
            pk_chan: &[u8; 32],
            epoch: u64,
            scope: &ChannelDelegationScope,
            salt: &[u8; 32],
        ) -> (DelegationBundle, [u8; 32]) {
            let pub_bytes = self.key.public_key().as_ref();
            let qx: [u8; 32] = pub_bytes[1..33].try_into().unwrap();
            let qy: [u8; 32] = pub_bytes[33..65].try_into().unwrap();
            let cose = es256_cose_key(&qx, &qy).to_vec();
            let (commitment_blind, key_commitment) =
                channel_key_commitment(&qx, &qy, salt, pk_chan, epoch, scope);
            let assertion = self.delegate(pk_chan, epoch, scope);
            let (sig_r, sig_s) = decode_der_rs(&assertion.signature);
            let challenge = delegation_challenge(pk_chan, epoch, scope);
            let stmt = Statement {
                base: DEFAULT_STATEMENT_BASE,
                rp_id: RP_ID.as_bytes().to_vec(),
                challenge: challenge.to_vec(),
                origin: ORIGIN.into(),
                stored_sign_count: 0,
                require_uv: true,
                key_commitment,
                cdj_len: assertion.client_data_json.len(),
            };
            let zk_assertion = Assertion {
                auth_data: assertion.authenticator_data,
                client_data_json: assertion.client_data_json.clone(),
                cose_key: cose,
                blind: commitment_blind,
                sig_r,
                sig_s,
            };
            let proof = ZkPasskeySystem::new(&stmt)
                .unwrap()
                .prove_spine_with_profile(&stmt, &zk_assertion, profile, *salt)
                .unwrap();
            let bundle = DelegationBundle {
                profile,
                base: DEFAULT_STATEMENT_BASE,
                rp_id: RP_ID.as_bytes().to_vec(),
                origin: ORIGIN.into(),
                key_commitment,
                require_uv: true,
                stored_sign_count: 0,
                cdj_len: assertion.client_data_json.len(),
                pk_chan: *pk_chan,
                epoch,
                scope: *scope,
                proof,
                voucher: None,
            };
            (bundle, commitment_blind)
        }

        /// Extract `(qx, qy)` coordinates of this test passkey.
        pub fn pubkey_xy(&self) -> ([u8; 32], [u8; 32]) {
            let pub_bytes = self.key.public_key().as_ref();
            (
                pub_bytes[1..33].try_into().unwrap(),
                pub_bytes[33..65].try_into().unwrap(),
            )
        }

        /// Prove a real `panzk-passkey` anonymous Merkle-pool `DRGDEL02` v4 bundle bound to
        /// `pq_key.key_id()`, returning `(bundle, pq_signature)`.
        #[allow(clippy::too_many_arguments)]
        pub fn delegate_anon_pool_zk(
            &self,
            pk_chan: &[u8; 32],
            epoch: u64,
            scope: &ChannelDelegationScope,
            pool_id: [u8; 32],
            pool_root: [u8; 32],
            ticket_nonce: [u8; 32],
            pq_key: &SoftPqKey,
            pool_witness: &PoolWitness,
            seed: [u8; 32],
        ) -> (PoolDelegationBundle, Vec<u8>) {
            let (qx, qy) = self.pubkey_xy();
            let cose = es256_cose_key(&qx, &qy).to_vec();
            let assertion = self.delegate(pk_chan, epoch, scope);
            let (sig_r, sig_s) = decode_der_rs(&assertion.signature);
            let zk_assertion = Assertion {
                auth_data: assertion.authenticator_data,
                client_data_json: assertion.client_data_json,
                cose_key: cose,
                blind: [0u8; 32],
                sig_r,
                sig_s,
            };
            let bundle = PoolDelegationBundle::prove(
                PasskeyProfile::Everyday80,
                DEFAULT_STATEMENT_BASE,
                RP_ID.as_bytes().to_vec(),
                ORIGIN.into(),
                true,
                0,
                *pk_chan,
                epoch,
                *scope,
                pool_id,
                pool_root,
                ticket_nonce,
                pq_key.key_id(),
                &zk_assertion,
                pool_witness,
                seed,
                None,
            )
            .expect("prove anonymous pool bundle");
            let pq_sig = pq_key.sign_anon_pool(
                &pool_id,
                &bundle.pool.nullifier,
                &delegation_challenge(pk_chan, epoch, scope),
            );
            (bundle, pq_sig)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::testing::*;
    use super::*;

    const CEIL: PasskeyCeilings = PasskeyCeilings {
        deposit_cap: 1_000_000,
        max_fee_per_prompt: 100,
        max_window_secs: 3_600,
        window_fee_cap: 500,
    };

    const SCOPE: ChannelDelegationScope = ChannelDelegationScope {
        channel_id: [0xC4; 32],
        spend_cap: 800_000,
        expiry_epoch: 10,
    };

    #[test]
    fn challenge_matches_the_scoped_panzk_vector() {
        let mut ctx = digest::Context::new(&digest::SHA256);
        ctx.update(b"DRGCHN/PASSKEY-DELEGATE/v2");
        ctx.update(&[0x11; 32]);
        ctx.update(&7u64.to_le_bytes());
        ctx.update(&SCOPE.channel_id);
        ctx.update(&SCOPE.spend_cap.to_le_bytes());
        ctx.update(&SCOPE.expiry_epoch.to_le_bytes());
        let want: [u8; 32] = ctx.finish().as_ref().try_into().unwrap();
        assert_eq!(delegation_challenge(&[0x11; 32], 7, &SCOPE), want);
    }

    #[test]
    fn the_owners_tap_verifies_and_every_scope_binding_is_enforced() {
        let pk = SoftPasskey::generate();
        let pin = pk.pin(CEIL);
        let chan = [0x42; 32];
        let ok = pk.delegate(&chan, 3, &SCOPE);
        verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &ok).unwrap();

        // Different epoch, channel key, channel_id, spend_cap, or expiry_epoch -> rejected!
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 4, &SCOPE, &ok),
            Err(PasskeyError::ChallengeMismatch)
        );
        assert_eq!(
            verify_passkey_delegation(&pin, &[0x43; 32], 3, &SCOPE, &ok),
            Err(PasskeyError::ChallengeMismatch)
        );
        assert_eq!(
            verify_passkey_delegation(
                &pin,
                &chan,
                3,
                &ChannelDelegationScope { channel_id: [0xC5; 32], ..SCOPE },
                &ok,
            ),
            Err(PasskeyError::ChallengeMismatch)
        );
        assert_eq!(
            verify_passkey_delegation(
                &pin,
                &chan,
                3,
                &ChannelDelegationScope { spend_cap: 800_001, ..SCOPE },
                &ok,
            ),
            Err(PasskeyError::ChallengeMismatch)
        );
        assert_eq!(
            verify_passkey_delegation(
                &pin,
                &chan,
                3,
                &ChannelDelegationScope { expiry_epoch: 11, ..SCOPE },
                &ok,
            ),
            Err(PasskeyError::ChallengeMismatch)
        );
        // Expired epoch (`epoch > expiry_epoch`) and zero channel_id fail immediately.
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 11, &SCOPE, &ok),
            Err(PasskeyError::DelegationExpired {
                epoch: 11,
                expiry_epoch: 10,
            })
        );
        assert_eq!(
            verify_passkey_delegation(
                &pin,
                &chan,
                3,
                &ChannelDelegationScope { channel_id: [0; 32], ..SCOPE },
                &ok,
            ),
            Err(PasskeyError::InvalidScope("channel_id must be non-zero"))
        );

        // Another credential's signature.
        let other = SoftPasskey::generate().delegate(&chan, 3, &SCOPE);
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &other),
            Err(PasskeyError::BadSignature)
        );

        // Tampered authenticator data or client data breaks the signature.
        let mut t = ok.clone();
        t.authenticator_data[36] ^= 1;
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &t),
            Err(PasskeyError::BadSignature)
        );
        let mut t = ok.clone();
        t.client_data_json.push(b' ');
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &t),
            Err(PasskeyError::BadSignature)
        );
        let mut t = ok.clone();
        let n = t.signature.len();
        t.signature[n - 1] ^= 1;
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &t),
            Err(PasskeyError::BadSignature)
        );

        let ch = delegation_challenge(&chan, 3, &SCOPE);
        let up_uv = FLAG_USER_PRESENT | FLAG_USER_VERIFIED;
        let cd = |kind, origin| SoftPasskey::client_data(kind, &ch, origin);
        let cases: [(PasskeyAssertion, PasskeyError); 6] = [
            (
                pk.assert_raw("evil.example", up_uv, cd("webauthn.get", ORIGIN)),
                PasskeyError::RpIdMismatch,
            ),
            (
                pk.assert_raw(RP_ID, FLAG_USER_VERIFIED, cd("webauthn.get", ORIGIN)),
                PasskeyError::UserPresenceMissing,
            ),
            (
                pk.assert_raw(RP_ID, FLAG_USER_PRESENT, cd("webauthn.get", ORIGIN)),
                PasskeyError::UserVerificationMissing,
            ),
            (
                pk.assert_raw(RP_ID, up_uv, cd("webauthn.create", ORIGIN)),
                PasskeyError::WrongClientDataType,
            ),
            (
                pk.assert_raw(RP_ID, up_uv, cd("webauthn.get", "https://evil.example")),
                PasskeyError::OriginMismatch,
            ),
            (
                pk.assert_raw(RP_ID, up_uv, b"not json".to_vec()),
                PasskeyError::MalformedClientData,
            ),
        ];
        for (a, want) in cases {
            assert_eq!(verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &a), Err(want));
        }
        let cross = format!(
            r#"{{"type":"webauthn.get","challenge":"{}","origin":"{ORIGIN}","crossOrigin":true}}"#,
            URL_SAFE_NO_PAD.encode(ch)
        );
        assert_eq!(
            verify_passkey_delegation(
                &pin,
                &chan,
                3,
                &SCOPE,
                &pk.assert_raw(RP_ID, up_uv, cross.into_bytes()),
            ),
            Err(PasskeyError::CrossOrigin)
        );
        let short = PasskeyAssertion {
            authenticator_data: vec![0; 36],
            ..ok.clone()
        };
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &short),
            Err(PasskeyError::MalformedAuthenticatorData)
        );
        // Correctly signed by the pinned key, and still refused: trailing bytes, attested
        // credential data, extensions, and a backup state without eligibility.
        let long = pk.assert_auth(
            &[ok.authenticator_data.as_slice(), &[0u8]].concat(),
            cd("webauthn.get", ORIGIN),
        );
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &long),
            Err(PasskeyError::MalformedAuthenticatorData)
        );
        for (flags, want) in [
            (up_uv | 0x40, PasskeyError::UnexpectedAuthenticatorDataContent),
            (up_uv | 0x80, PasskeyError::UnexpectedAuthenticatorDataContent),
            (up_uv | 0x10, PasskeyError::InconsistentBackupFlags),
        ] {
            assert_eq!(
                verify_passkey_delegation(
                    &pin,
                    &chan,
                    3,
                    &SCOPE,
                    &pk.assert_raw(RP_ID, flags, cd("webauthn.get", ORIGIN)),
                ),
                Err(want)
            );
        }
        // Backup-eligible, with or without backup state, is an ordinary synced passkey.
        for flags in [up_uv | 0x08, up_uv | 0x18] {
            verify_passkey_delegation(
                &pin,
                &chan,
                3,
                &SCOPE,
                &pk.assert_raw(RP_ID, flags, cd("webauthn.get", ORIGIN)),
            )
            .unwrap();
        }
        let big_sig = PasskeyAssertion {
            signature: vec![0x30; MAX_SIGNATURE_DER + 1],
            ..ok.clone()
        };
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &big_sig),
            Err(PasskeyError::PayloadTooLarge)
        );
        // Duplicate JSON keys in clientDataJSON must be rejected fail-closed.
        let dup_origin = format!(
            r#"{{"type":"webauthn.get","challenge":"{}","origin":"https://evil.example","origin":"{ORIGIN}","crossOrigin":false}}"#,
            URL_SAFE_NO_PAD.encode(ch)
        );
        assert_eq!(
            verify_passkey_delegation(
                &pin,
                &chan,
                3,
                &SCOPE,
                &pk.assert_raw(RP_ID, up_uv, dup_origin.into_bytes()),
            ),
            Err(PasskeyError::MalformedClientData)
        );
        let big = PasskeyAssertion {
            client_data_json: vec![b' '; 5000],
            ..ok
        };
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &SCOPE, &big),
            Err(PasskeyError::PayloadTooLarge)
        );
    }

    #[test]
    fn zk_drgdel02_bundle_verifies_and_enforces_unlinkable_channel_scope() {
        let pk = SoftPasskey::generate();
        let pin = pk.pin(CEIL);
        let pk_chan = [0x42; 32];
        let salt = [0x7Au8; 32];

        let (bundle_a, blind_a) = pk.delegate_zk(&pk_chan, 3, &SCOPE, &salt);
        let raw_a = bundle_a.to_bytes();
        let verified =
            verify_passkey_zk_bundle(&pin, &pk_chan, 3, &SCOPE, &raw_a, &blind_a).unwrap();
        assert_eq!(verified.key_commitment, bundle_a.key_commitment);

        // Second channel from the SAME passkey gets a completely unlinkable key_commitment!
        let scope_b = ChannelDelegationScope {
            channel_id: [0xD5; 32],
            spend_cap: 500_000,
            expiry_epoch: 10,
        };
        let (bundle_b, blind_b) = pk.delegate_zk(&[0x43; 32], 3, &scope_b, &salt);
        assert_ne!(bundle_a.key_commitment, bundle_b.key_commitment);
        assert_ne!(blind_a, blind_b);
        verify_passkey_zk_bundle(&pin, &[0x43; 32], 3, &scope_b, &bundle_b.to_bytes(), &blind_b)
            .unwrap();

        // Wrong commitment_blind -> KeyCommitmentMismatch.
        let mut bad_blind = blind_a;
        bad_blind[0] ^= 1;
        assert_eq!(
            verify_passkey_zk_bundle(&pin, &pk_chan, 3, &SCOPE, &raw_a, &bad_blind),
            Err(PasskeyError::KeyCommitmentMismatch)
        );

        // Replaying channel A's bundle for channel B, inflated spend_cap, or different expiry -> rejected!
        assert_eq!(
            verify_passkey_zk_bundle(&pin, &pk_chan, 3, &scope_b, &raw_a, &blind_a),
            Err(PasskeyError::ScopeMismatch("channel_id"))
        );
        assert_eq!(
            verify_passkey_zk_bundle(
                &pin,
                &pk_chan,
                3,
                &ChannelDelegationScope { spend_cap: SCOPE.spend_cap + 1, ..SCOPE },
                &raw_a,
                &blind_a,
            ),
            Err(PasskeyError::ScopeMismatch("spend_cap"))
        );
        assert_eq!(
            verify_passkey_zk_bundle(
                &pin,
                &pk_chan,
                3,
                &ChannelDelegationScope { expiry_epoch: SCOPE.expiry_epoch + 1, ..SCOPE },
                &raw_a,
                &blind_a,
            ),
            Err(PasskeyError::ScopeMismatch("expiry_epoch"))
        );

        // A non-canonical stored counter is refused before the proof is looked at.
        let mut bad_ctr = bundle_a.clone();
        bad_ctr.stored_sign_count = 7;
        assert_eq!(
            verify_passkey_zk_bundle(&pin, &pk_chan, 3, &SCOPE, &bad_ctr.to_bytes(), &blind_a),
            Err(PasskeyError::InvalidStoredSignCount)
        );

        // Different passkey's ZK bundle cannot verify under `pin`!
        let stranger = SoftPasskey::generate();
        let (stranger_bundle, stranger_blind) = stranger.delegate_zk(&pk_chan, 3, &SCOPE, &salt);
        assert_eq!(
            verify_passkey_zk_bundle(
                &pin,
                &pk_chan,
                3,
                &SCOPE,
                &stranger_bundle.to_bytes(),
                &stranger_blind,
            ),
            Err(PasskeyError::KeyCommitmentMismatch)
        );

        // Splicing bundle fields without re-proving -> ZkProofRejected!
        let mut spliced = bundle_a.clone();
        spliced.scope.spend_cap += 1;
        assert!(matches!(
            verify_passkey_zk_bundle(
                &pin,
                &pk_chan,
                3,
                &spliced.scope,
                &spliced.to_bytes(),
                &blind_a,
            ),
            Err(PasskeyError::ZkProofRejected(_))
        ));
    }

    #[test]
    fn anon_pool_zk_bundle_verifies_chan_nym_and_nullifier_and_rejects_forgeries() {
        let pk = SoftPasskey::generate();
        let dep_pq = SoftPqKey::from_seed([0x61; 32]);
        let wrong_pq = SoftPqKey::from_seed([0x62; 32]);
        let (qx, qy) = pk.pubkey_xy();
        let pool_id = [0xA0; 32];
        let nk = derive_pool_nullifier_key(&[0x6Cu8; 32], &pool_id);
        let id_leaf = pool_id_leaf(&qx, &qy, &dep_pq.key_id(), &nk);

        let depth = FAST_POOL_DEPTH;
        let sibs: Vec<[u8; 32]> = (0..depth)
            .map(|lvl| *blake3::hash(&[0x55, lvl as u8]).as_bytes())
            .collect();
        let dirs: Vec<bool> = (0..depth).map(|lvl| (lvl & 1) == 1).collect();
        let pool_root = pool_merkle_root(&id_leaf, &sibs, &dirs);
        let witness = PoolWitness {
            nk,
            merkle_sibs: sibs,
            merkle_dirs: dirs,
        };

        let policy = AnonPoolPolicy {
            pool_id,
            valid_pool_roots: vec![[0x11; 32], pool_root],
            expected_depth: depth,
            rp_id_hash: digest::digest(&digest::SHA256, RP_ID.as_bytes())
                .as_ref()
                .try_into()
                .unwrap(),
            origin: ORIGIN.into(),
            ceilings: CEIL,
        };

        let pk_chan = [0x42; 32];
        let ticket_nonce = spend_ticket_nonce(&pool_id);
        let (bundle, pq_sig) = pk.delegate_anon_pool_zk(
            &pk_chan,
            3,
            &SCOPE,
            pool_id,
            pool_root,
            ticket_nonce,
            &dep_pq,
            &witness,
            [0x33; 32],
        );
        let raw = bundle.to_bytes();

        // Missing PQ key or missing PQ signature MUST be refused fail-closed (PqLegMissing)!
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(&policy, &pk_chan, 3, &SCOPE, &raw, None, Some(&pq_sig)),
            Err(PasskeyError::PqLegMissing)
        );
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(&policy, &pk_chan, 3, &SCOPE, &raw, Some(&dep_pq.pk), None),
            Err(PasskeyError::PqLegMissing)
        );
        // Malformed PQ signature -> PqLegMalformed!
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &raw,
                Some(&dep_pq.pk),
                Some(&pq_sig[..pq_sig.len() - 1]),
            ),
            Err(PasskeyError::PqLegMalformed)
        );
        // Wrong PQ key (even signing the exact message) does not match leaf-committed pq_key_id!
        let wrong_sig = wrong_pq.sign_anon_pool(
            &pool_id,
            &bundle.pool.nullifier,
            &delegation_challenge(&pk_chan, 3, &SCOPE),
        );
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &raw,
                Some(&wrong_pq.pk),
                Some(&wrong_sig),
            ),
            Err(PasskeyError::PqLegBadSignature)
        );
        // PQ signature signed for a different action digest is rejected!
        let wrong_action_sig = dep_pq.sign_anon_pool(
            &pool_id,
            &bundle.pool.nullifier,
            &delegation_challenge(&[0x99; 32], 3, &SCOPE),
        );
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &raw,
                Some(&dep_pq.pk),
                Some(&wrong_action_sig),
            ),
            Err(PasskeyError::PqLegBadSignature)
        );

        let verified = verify_anon_pool_spend_zk_bundle(
            &policy,
            &pk_chan,
            3,
            &SCOPE,
            &raw,
            Some(&dep_pq.pk),
            Some(&pq_sig),
        )
        .expect("honest anonymous pool bundle + Baggy PQ leg verifies");
        assert_eq!(verified.pool_id, pool_id);
        assert_eq!(verified.chan_nym, pool_chan_nym(&nk, &SCOPE.channel_id));
        assert_eq!(verified.nullifier, pool_nullifier(&nk, &ticket_nonce));
        assert_eq!(verified.pool_root, pool_root);
        assert_eq!(verified.pq_key_id, dep_pq.key_id());

        // Redelegation proof for a second channel is REJECTED by spend verifier!
        let scope_b = ChannelDelegationScope {
            channel_id: [0xD5; 32],
            spend_cap: 500_000,
            expiry_epoch: 10,
        };
        let ticket_b = redelegation_ticket_nonce(&pool_id, &scope_b.channel_id, 3);
        let (bundle_b, pq_sig_b) = pk.delegate_anon_pool_zk(
            &[0x43; 32],
            3,
            &scope_b,
            pool_id,
            pool_root,
            ticket_b,
            &dep_pq,
            &witness,
            [0x34; 32],
        );
        let raw_b = bundle_b.to_bytes();
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(
                &policy,
                &[0x43; 32],
                3,
                &scope_b,
                &raw_b,
                Some(&dep_pq.pk),
                Some(&pq_sig_b),
            ),
            Err(PasskeyError::TicketNonceMismatch)
        );
        let verified_b = verify_anon_pool_zk_bundle(
            &policy,
            &[0x43; 32],
            3,
            &scope_b,
            &ticket_b,
            &raw_b,
            Some(&dep_pq.pk),
            Some(&pq_sig_b),
        )
        .unwrap();
        assert_ne!(verified.chan_nym, verified_b.chan_nym);
        assert_ne!(verified.nullifier, verified_b.nullifier);

        // Wrong pool_id policy -> PoolIdMismatch.
        let wrong_pool = AnonPoolPolicy {
            pool_id: [0xA1; 32],
            ..policy.clone()
        };
        assert_eq!(
            verify_anon_pool_zk_bundle(
                &wrong_pool,
                &pk_chan,
                3,
                &SCOPE,
                &ticket_nonce,
                &raw,
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::PoolIdMismatch)
        );

        let mut bad_base = bundle.clone();
        bad_base.base = DEFAULT_STATEMENT_BASE * 2;
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &bad_base.to_bytes(),
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::InvalidStatementBase)
        );
        let mut bad_cdj = bundle.clone();
        bad_cdj.cdj_len = MAX_ZK_CDJ_LEN + 1;
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &bad_cdj.to_bytes(),
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::InvalidClientDataLen)
        );
        let mut bad_ctr = bundle.clone();
        bad_ctr.stored_sign_count = 7;
        assert_eq!(
            verify_anon_pool_spend_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &bad_ctr.to_bytes(),
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::InvalidStoredSignCount)
        );

        let stale_policy = AnonPoolPolicy {
            valid_pool_roots: vec![[0x11; 32]],
            ..policy.clone()
        };
        assert_eq!(
            verify_anon_pool_zk_bundle(
                &stale_policy,
                &pk_chan,
                3,
                &SCOPE,
                &ticket_nonce,
                &raw,
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::UnknownPoolRoot)
        );

        let wrong_depth = AnonPoolPolicy {
            expected_depth: DEFAULT_POOL_DEPTH,
            ..policy.clone()
        };
        assert_eq!(
            verify_anon_pool_zk_bundle(
                &wrong_depth,
                &pk_chan,
                3,
                &SCOPE,
                &ticket_nonce,
                &raw,
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::InvalidPoolDepth {
                expected: DEFAULT_POOL_DEPTH,
                got: depth,
            })
        );

        assert_eq!(
            verify_anon_pool_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &[0x79; 32],
                &raw,
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::TicketNonceMismatch)
        );

        let mut tampered_nym = bundle.clone();
        tampered_nym.pool.chan_nym[0] ^= 1;
        assert!(matches!(
            verify_anon_pool_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &ticket_nonce,
                &tampered_nym.to_bytes(),
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::ZkProofRejected(_))
        ));

        // Tampered nullifier breaks BOTH PQ signature binding AND ZK proof!
        let mut tampered_null = bundle;
        tampered_null.pool.nullifier[0] ^= 1;
        assert_eq!(
            verify_anon_pool_zk_bundle(
                &policy,
                &pk_chan,
                3,
                &SCOPE,
                &ticket_nonce,
                &tampered_null.to_bytes(),
                Some(&dep_pq.pk),
                Some(&pq_sig),
            ),
            Err(PasskeyError::PqLegBadSignature)
        );
    }

    #[test]
    fn anon_pool_policy_syncs_and_accepts_both_drgpool2_fast_and_checkpoint_rings() {
        let pk = SoftPasskey::generate();
        let dep_pq = SoftPqKey::from_seed([0x63; 32]);
        let (qx, qy) = pk.pubkey_xy();
        let pool_id = [0xB7; 32];
        let nk = derive_pool_nullifier_key(&[0x7Du8; 32], &pool_id);
        let id_leaf = pool_id_leaf(&qx, &qy, &dep_pq.key_id(), &nk);

        let depth = FAST_POOL_DEPTH;
        let sibs_ckpt: Vec<[u8; 32]> = (0..depth)
            .map(|lvl| *blake3::hash(&[0x61, lvl as u8]).as_bytes())
            .collect();
        let dirs_ckpt: Vec<bool> = (0..depth).map(|lvl| (lvl & 1) == 0).collect();
        let checkpoint_root = pool_merkle_root(&id_leaf, &sibs_ckpt, &dirs_ckpt);

        let sibs_fast: Vec<[u8; 32]> = (0..depth)
            .map(|lvl| *blake3::hash(&[0x62, lvl as u8]).as_bytes())
            .collect();
        let dirs_fast: Vec<bool> = (0..depth).map(|lvl| (lvl & 1) == 1).collect();
        let fast_root = pool_merkle_root(&id_leaf, &sibs_fast, &dirs_fast);

        assert_eq!(DRGPOOL2_STATE_LEN, 9_974);
        let mut acct = vec![0u8; DRGPOOL2_STATE_LEN];
        acct[0..8].copy_from_slice(&DRGPOOL2_DISC);
        acct[8..40].copy_from_slice(&pool_id);
        acct[72..80].copy_from_slice(&100_000_000u64.to_le_bytes());
        acct[112] = depth as u8;
        acct[113] = 254;
        acct[114..118].copy_from_slice(&260u32.to_le_bytes());
        let recent_off = 118 + DRGPOOL2_FRONTIER_DEPTH * 32;
        let ckpt_off = recent_off + DRGPOOL2_RECENT_ROOTS_CAP * 32;
        for i in 0..DRGPOOL2_RECENT_ROOTS_CAP {
            let mut r = [0u8; 32];
            r[..4].copy_from_slice(&((i + 100) as u32).to_le_bytes());
            r[31] = 0xAA;
            acct[recent_off + i * 32..recent_off + (i + 1) * 32].copy_from_slice(&r);
        }
        acct[recent_off + 36 * 32..recent_off + 37 * 32].copy_from_slice(&fast_root);
        acct[ckpt_off..ckpt_off + 32].copy_from_slice(&checkpoint_root);
        let poisoned_unwritten = [0xEE; 32];
        acct[ckpt_off + 4 * 32..ckpt_off + 5 * 32].copy_from_slice(&poisoned_unwritten);

        let mut policy = AnonPoolPolicy {
            pool_id,
            valid_pool_roots: Vec::new(),
            expected_depth: depth,
            rp_id_hash: digest::digest(&digest::SHA256, RP_ID.as_bytes())
                .as_ref()
                .try_into()
                .unwrap(),
            origin: ORIGIN.into(),
            ceilings: CEIL,
        };
        policy
            .sync_from_drgpool2_account(&acct)
            .expect("sync from DRGPOOL2 account");
        assert!(policy.is_known_root(&fast_root));
        assert!(policy.is_known_root(&checkpoint_root));
        assert!(!policy.is_known_root(&poisoned_unwritten));
        assert!(!policy.is_known_root(&[0u8; 32]));

        let pk_chan = [0x45; 32];
        let ticket_nonce = spend_ticket_nonce(&pool_id);
        let (bundle_ckpt, pq_ckpt) = pk.delegate_anon_pool_zk(
            &pk_chan,
            3,
            &SCOPE,
            pool_id,
            checkpoint_root,
            ticket_nonce,
            &dep_pq,
            &PoolWitness {
                nk,
                merkle_sibs: sibs_ckpt,
                merkle_dirs: dirs_ckpt,
            },
            [0x41; 32],
        );
        let v_ckpt = verify_anon_pool_spend_zk_bundle(
            &policy,
            &pk_chan,
            3,
            &SCOPE,
            &bundle_ckpt.to_bytes(),
            Some(&dep_pq.pk),
            Some(&pq_ckpt),
        )
        .expect("checkpoint-ring root must verify");
        assert_eq!(v_ckpt.pool_root, checkpoint_root);

        let (bundle_fast, pq_fast) = pk.delegate_anon_pool_zk(
            &pk_chan,
            3,
            &SCOPE,
            pool_id,
            fast_root,
            ticket_nonce,
            &dep_pq,
            &PoolWitness {
                nk,
                merkle_sibs: sibs_fast,
                merkle_dirs: dirs_fast,
            },
            [0x42; 32],
        );
        let v_fast = verify_anon_pool_spend_zk_bundle(
            &policy,
            &pk_chan,
            3,
            &SCOPE,
            &bundle_fast.to_bytes(),
            Some(&dep_pq.pk),
            Some(&pq_fast),
        )
        .expect("fast-ring root must verify");
        assert_eq!(v_fast.pool_root, fast_root);

        // Wrong pool_id or discriminator fails closed!
        let mut bad_disc = acct.clone();
        bad_disc[7] = b'1';
        assert!(policy.sync_from_drgpool2_account(&bad_disc).is_err());
        let mut wrong_pid = acct;
        wrong_pid[8] ^= 1;
        assert_eq!(
            policy.sync_from_drgpool2_account(&wrong_pid),
            Err(PasskeyError::PoolIdMismatch)
        );
    }

    #[test]
    fn root_action_requires_conjunctive_pq_leg_over_the_same_digest() {
        let pk = SoftPasskey::generate_with_pq(SoftPqKey::from_seed([0x51; 32]));
        let pin = pk.pin(CEIL);
        let chan = [0x42; 32];
        let direct = PasskeyProof::DirectAssertion(pk.delegate(&chan, 3, &SCOPE));
        let pq = pk.pq_authorize(&chan, 3, &SCOPE);

        assert_eq!(
            verify_root_authorization(&pin, &chan, 3, &SCOPE, &direct, Some(&pq)),
            Ok(None)
        );

        // The passkey leg alone does not authorize a root action.
        assert_eq!(
            verify_root_authorization(&pin, &chan, 3, &SCOPE, &direct, None),
            Err(PasskeyError::PqLegMissing)
        );

        // A PQ signature over a different action digest does not pair with this assertion.
        let other_scope = ChannelDelegationScope { spend_cap: SCOPE.spend_cap + 1, ..SCOPE };
        let pq_other_action = pk.pq_authorize(&chan, 3, &other_scope);
        assert_eq!(
            verify_root_authorization(&pin, &chan, 3, &SCOPE, &direct, Some(&pq_other_action)),
            Err(PasskeyError::PqLegBadSignature)
        );

        // A PQ key that was not enrolled with this root is refused, even over the right message.
        let stranger = SoftPqKey::from_seed([0x52; 32]);
        let action = delegation_challenge(&chan, 3, &SCOPE);
        let pq_stranger = stranger.sign(&pin.id(), &action);
        assert_eq!(
            verify_root_authorization(&pin, &chan, 3, &SCOPE, &direct, Some(&pq_stranger)),
            Err(PasskeyError::PqLegBadSignature)
        );
        // Substituting the stranger's key into the pin names a different custody root.
        let substituted = PasskeyOwnerPin { root_custody: stranger.policy(), ..pin.clone() };
        assert_ne!(substituted.id(), pin.id());
        assert_eq!(
            verify_root_authorization(&substituted, &chan, 3, &SCOPE, &direct, Some(&pq_stranger)),
            Err(PasskeyError::PqLegBadSignature)
        );

        assert_eq!(
            verify_root_authorization(&pin, &chan, 3, &SCOPE, &direct, Some(&pq[..pq.len() - 1])),
            Err(PasskeyError::PqLegMalformed)
        );
    }

    #[test]
    fn zk_drgdel02_verifies_both_everyday80_and_standard128_profiles_and_rejects_mismatch() {
        let pk = SoftPasskey::generate_with_pq(SoftPqKey::from_seed([0x77; 32]));
        let pin = pk.pin(CEIL);
        let chan = [0x46; 32];
        let pq = pk.pq_authorize(&chan, 5, &SCOPE);

        for (profile, salt_byte) in [
            (PasskeyProfile::Everyday80, 0x81u8),
            (PasskeyProfile::Standard128, 0x82u8),
        ] {
            let (bundle, blind) =
                pk.delegate_zk_with_profile(profile, &chan, 5, &SCOPE, &[salt_byte; 32]);
            let bundle_bytes = bundle.to_bytes();
            assert!(
                bundle_bytes.len() <= MAX_ZK_BUNDLE_BYTES,
                "{profile:?} bundle ({} B) must fit MAX_ZK_BUNDLE_BYTES ({MAX_ZK_BUNDLE_BYTES} B)",
                bundle_bytes.len()
            );
            let proof = PasskeyProof::ZkBundle {
                bundle_bytes,
                commitment_blind: blind,
            };
            let got = verify_root_authorization(&pin, &chan, 5, &SCOPE, &proof, Some(&pq))
                .expect("conjunctive ZK passkey + PQ authorization must verify");
            assert_eq!(got, Some(bundle.key_commitment));

            // Relabeling the profile header without matching circle/Ligero schedule is rejected
            // at decode (`MalformedBundle`) or verification (`ZkProofRejected`).
            let mut relabeled = bundle.clone();
            relabeled.profile = match profile {
                PasskeyProfile::Everyday80 => PasskeyProfile::Standard128,
                PasskeyProfile::Standard128 => PasskeyProfile::Everyday80,
            };
            let bad_profile = PasskeyProof::ZkBundle {
                bundle_bytes: relabeled.to_bytes(),
                commitment_blind: blind,
            };
            assert!(matches!(
                verify_root_authorization(&pin, &chan, 5, &SCOPE, &bad_profile, Some(&pq)),
                Err(PasskeyError::MalformedBundle(_) | PasskeyError::ZkProofRejected(_))
            ));

            // Flipping a proof payload byte is rejected by `ZkPasskeySystem` (`ZkProofRejected`).
            let mut corrupted_bytes = bundle.to_bytes();
            let mid = corrupted_bytes.len() / 2;
            corrupted_bytes[mid] ^= 0x01;
            let corrupted_proof = PasskeyProof::ZkBundle {
                bundle_bytes: corrupted_bytes,
                commitment_blind: blind,
            };
            assert!(matches!(
                verify_root_authorization(&pin, &chan, 5, &SCOPE, &corrupted_proof, Some(&pq)),
                Err(PasskeyError::MalformedBundle(_) | PasskeyError::ZkProofRejected(_))
            ));
        }
    }
}

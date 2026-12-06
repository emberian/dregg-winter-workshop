//! Non-possession signing of inference-channel states
//! ([`keygate_solana_policy::channel`]).
//!
//! The channel signing key is derived inside the broker from the master key
//! and the owner's `key_id`; it is never imported, exported or written down.
//! The agent submits one canonical dCBOR action and gets back a signature over
//! the 127-byte channel state message, or a refusal.
//!
//! For each signature, in this order:
//!
//! 1. the stateful policy admits the update against the broker's own clock;
//! 2. an audit record carrying the exact message is `fdatasync`ed;
//! 3. the channel's new ledger replaces the old one on disk, durably;
//! 4. only then is the message signed.
//!
//! A failure at 2 or 3 releases no signature. A crash after 3 loses the
//! signature but keeps the spend: the caller reads the ledger back and signs
//! the next sequence number, whose cumulative fee covers the lost one. The
//! broker never signs two different states under one sequence number.

use keygate_core::audit::{AuditEvent, AuditLog};
use keygate_core::proto::{Code, Refusal};
use keygate_core::seal::{create_dir_all_0700_synced, write_atomic, MasterKey};
use keygate_core::secret::SecretBytes;
use keygate_solana_policy::{
    verify_passkey_proof, ChannelDelegationScope, ChannelError, ChannelLedger, ChannelPolicy,
    ChannelPolicyEngine, ChannelStateUpdate, PasskeyCeilings, PasskeyError, PasskeyOwnerPin,
    PasskeyProof, SignedChannelPolicy, CHANNEL_STATE_MESSAGE_LEN, MAX_WINDOW_SECS,
};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use thiserror::Error;
use zeroize::Zeroize;

/// Directory under the state directory holding one file per channel.
pub const CHANNELS_DIR: &str = "channels";
/// Directory under the state directory holding one file per pinned owner passkey.
pub const PASSKEYS_DIR: &str = "passkeys";
const PASSKEY_OWNER_CONTEXT: &[u8] = b"keygate 2026-12 passkey channel owner v1";
/// Most passkeys one broker pins.
pub const MAX_PASSKEYS: usize = 256;
const KEY_ROOT_CONTEXT: &str = "keygate 2026-12 channel signer root v1";
const MAX_CHANNEL_FILE_BYTES: u64 = 64 << 10;
/// Most channels one broker holds.
pub const MAX_CHANNELS: usize = 4096;

#[derive(Debug, Error)]
pub enum ChannelVaultError {
    #[error("unknown channel {0}")]
    UnknownChannel(String),
    /// One answer for an absent channel and another agent's, so channel ids
    /// cannot be probed.
    #[error("no such channel for this caller")]
    NotYourChannel,
    #[error("channel refused: {0}")]
    Channel(#[from] ChannelError),
    #[error("caller may not use this channel: {0}")]
    CallerDenied(String),
    #[error("policy broker_pubkey is not the broker's channel key for this key_id")]
    BrokerPubkeyMismatch,
    #[error("the broker already holds {MAX_CHANNELS} channels")]
    TooManyChannels,
    #[error("no such pinned owner passkey")]
    UnknownPasskey,
    #[error("a different passkey is already pinned under this id")]
    PasskeyAlreadyPinned,
    #[error("the broker already pins {MAX_PASSKEYS} passkeys")]
    TooManyPasskeys,
    #[error("invalid passkey pin: {0}")]
    InvalidPasskeyPin(&'static str),
    #[error("passkey delegation refused: {0}")]
    Passkey(#[from] PasskeyError),
    #[error("passkey key_commitment was already consumed by an earlier channel or epoch enrollment")]
    ReusedKeyCommitment,
    #[error("requested {0} is above the pinned ceiling")]
    AboveCeiling(&'static str),
    #[error("audit-before-effect failed (refusing to sign): {0}")]
    AuditFailed(String),
    #[error("channel ledger could not be made durable (refusing to sign): {0}")]
    PersistFailed(String),
    #[error("channel is refusing signatures until restart: {0}")]
    Poisoned(String),
    #[error("the broker is shutting down")]
    ShuttingDown,
    #[error("the system clock is unusable: {0}")]
    Clock(String),
    #[error("internal Ed25519 error")]
    Crypto,
}

impl From<ChannelVaultError> for Refusal {
    fn from(e: ChannelVaultError) -> Self {
        let code = match &e {
            ChannelVaultError::UnknownChannel(_) => Code::UnknownRow,
            ChannelVaultError::Channel(inner) => match inner {
                ChannelError::PayloadTooLarge
                | ChannelError::InvalidDcbor
                | ChannelError::Grammar(_)
                | ChannelError::InvalidPolicy(_) => Code::BadRequest,
                ChannelError::PerPromptFeeExceeded { .. }
                | ChannelError::DepositCapExceeded { .. }
                | ChannelError::VelocityExceeded { .. } => Code::BudgetExceeded,
                _ => Code::Denied,
            },
            ChannelVaultError::InvalidPasskeyPin(_) => Code::BadRequest,
            ChannelVaultError::UnknownPasskey
            | ChannelVaultError::PasskeyAlreadyPinned
            | ChannelVaultError::Passkey(_)
            | ChannelVaultError::ReusedKeyCommitment
            | ChannelVaultError::AboveCeiling(_)
            | ChannelVaultError::NotYourChannel
            | ChannelVaultError::CallerDenied(_)
            | ChannelVaultError::BrokerPubkeyMismatch => Code::Denied,
            ChannelVaultError::TooManyChannels | ChannelVaultError::TooManyPasskeys => Code::TooLarge,
            ChannelVaultError::AuditFailed(_) => Code::AuditFailed,
            ChannelVaultError::PersistFailed(_) | ChannelVaultError::Poisoned(_) => {
                Code::JournalFailed
            }
            ChannelVaultError::ShuttingDown => Code::ShuttingDown,
            ChannelVaultError::Clock(_) => Code::ClockFailed,
            ChannelVaultError::Crypto => Code::Internal,
        };
        Refusal::new(code, e.to_string())
    }
}

/// A signed channel state, ready to send to the worker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedChannelState {
    pub update: ChannelStateUpdate,
    /// The channel user's public key.
    pub signer_pubkey: [u8; 32],
    pub message: [u8; CHANNEL_STATE_MESSAGE_LEN],
    pub signature: [u8; 64],
}

impl SignedChannelState {
    /// Check that `message` is the update's canonical message and that the
    /// signature verifies over it.
    pub fn verify(&self) -> bool {
        self.message == self.update.signing_message()
            && signature::UnparsedPublicKey::new(&signature::ED25519, &self.signer_pubkey)
                .verify(&self.message, &self.signature)
                .is_ok()
    }
}

/// What a caller may learn about a channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelStatus {
    pub policy: ChannelPolicy,
    pub last_seq: u64,
    pub last_cum_fee: u64,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ChannelFile {
    signed_policy: String,
    last_seq: u64,
    last_cum_fee: u64,
    last_unix_s: u64,
    window: Vec<(u64, u64)>,
}

fn encode_file(signed: &SignedChannelPolicy, ledger: &ChannelLedger) -> io::Result<Vec<u8>> {
    Ok(serde_json::to_vec(&ChannelFile {
        signed_policy: hex::encode(signed.to_bytes()),
        last_seq: ledger.last_seq,
        last_cum_fee: ledger.last_cum_fee,
        last_unix_s: ledger.last_unix_s,
        window: ledger.window.clone(),
    })?)
}

fn decode_file(bytes: &[u8]) -> Result<ChannelPolicyEngine, String> {
    let file: ChannelFile = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
    let policy = hex::decode(&file.signed_policy).map_err(|e| e.to_string())?;
    let signed = SignedChannelPolicy::from_bytes(&policy).map_err(|e| e.to_string())?;
    let ledger = ChannelLedger {
        last_seq: file.last_seq,
        last_cum_fee: file.last_cum_fee,
        last_unix_s: file.last_unix_s,
        window: file.window,
    };
    ChannelPolicyEngine::new(signed, ledger).map_err(|e| e.to_string())
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PasskeyFile {
    credential_pubkey: String,
    rp_id_hash: String,
    origin: String,
    deposit_cap: u64,
    max_fee_per_prompt: u64,
    max_window_secs: u64,
    window_fee_cap: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    used_commitments: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PasskeyRecord {
    pin: PasskeyOwnerPin,
    used_commitments: BTreeSet<[u8; 32]>,
}

fn encode_passkey_record(rec: &PasskeyRecord) -> io::Result<Vec<u8>> {
    let pin = &rec.pin;
    Ok(serde_json::to_vec(&PasskeyFile {
        credential_pubkey: hex::encode(pin.credential_pubkey),
        rp_id_hash: hex::encode(pin.rp_id_hash),
        origin: pin.origin.clone(),
        deposit_cap: pin.ceilings.deposit_cap,
        max_fee_per_prompt: pin.ceilings.max_fee_per_prompt,
        max_window_secs: pin.ceilings.max_window_secs,
        window_fee_cap: pin.ceilings.window_fee_cap,
        used_commitments: rec.used_commitments.iter().map(hex::encode).collect(),
    })?)
}

fn decode_passkey_record(bytes: &[u8]) -> Result<PasskeyRecord, String> {
    let f: PasskeyFile = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
    let mut credential_pubkey = [0u8; 65];
    hex::decode_to_slice(&f.credential_pubkey, &mut credential_pubkey).map_err(|e| e.to_string())?;
    let mut rp_id_hash = [0u8; 32];
    hex::decode_to_slice(&f.rp_id_hash, &mut rp_id_hash).map_err(|e| e.to_string())?;
    let pin = PasskeyOwnerPin {
        credential_pubkey,
        rp_id_hash,
        origin: f.origin,
        ceilings: PasskeyCeilings {
            deposit_cap: f.deposit_cap,
            max_fee_per_prompt: f.max_fee_per_prompt,
            max_window_secs: f.max_window_secs,
            window_fee_cap: f.window_fee_cap,
        },
    };
    validate_pin(&pin).map_err(|e| e.to_string())?;
    let mut used_commitments = BTreeSet::new();
    for raw in f.used_commitments {
        let mut kc = [0u8; 32];
        hex::decode_to_slice(&raw, &mut kc).map_err(|e| e.to_string())?;
        used_commitments.insert(kc);
    }
    Ok(PasskeyRecord {
        pin,
        used_commitments,
    })
}

fn validate_pin(pin: &PasskeyOwnerPin) -> Result<(), ChannelVaultError> {
    let bad = ChannelVaultError::InvalidPasskeyPin;
    if pin.credential_pubkey[0] != 0x04 {
        return Err(bad("credential_pubkey is not an uncompressed P-256 point"));
    }
    if pin.origin.is_empty() || pin.origin.len() > 256 {
        return Err(bad("origin must be 1..=256 bytes"));
    }
    if pin.ceilings.max_window_secs == 0 || pin.ceilings.max_window_secs > MAX_WINDOW_SECS {
        return Err(bad("max_window_secs out of range"));
    }
    Ok(())
}

/// What the owner's tap enrolls: a channel under a pinned passkey, bound to
/// `(channel_id, deposit_cap, expiry_epoch)` at `epoch`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PasskeyEnrollment {
    /// `SHA-256` of the pinned credential public key ([`PasskeyOwnerPin::id`]).
    pub passkey_id: [u8; 32],
    pub channel_id: [u8; 32],
    pub key_id: [u8; 32],
    pub agent_uid: u32,
    /// The epoch the assertion/bundle commits to; becomes the channel's `policy_version`.
    pub epoch: u64,
    /// Inclusive final epoch authorized by this delegation (`expiry_epoch >= epoch`).
    pub expiry_epoch: u64,
    /// Cumulative spend cap (lamports / base units), bound into the delegation challenge.
    pub deposit_cap: u64,
    pub max_fee_per_prompt: u64,
    pub window_secs: u64,
    pub window_fee_cap: u64,
    pub proof: PasskeyProof,
}

impl PasskeyEnrollment {
    /// The exact channel scope bound into the passkey delegation challenge.
    pub const fn scope(&self) -> ChannelDelegationScope {
        ChannelDelegationScope {
            channel_id: self.channel_id,
            spend_cap: self.deposit_cap,
            expiry_epoch: self.expiry_epoch,
        }
    }
}

struct State {
    engine: ChannelPolicyEngine,
    /// Set when the file on disk may disagree with `engine`.
    poisoned: Option<String>,
}

struct Channel {
    seed: SecretBytes,
    pubkey: [u8; 32],
    path: PathBuf,
    /// Mirrors the policy so a stranger is refused without waiting on `state`,
    /// which a signature holds across disk writes.
    agent_uid: AtomicU32,
    state: Mutex<State>,
}

impl Channel {
    fn lock(&self) -> Result<MutexGuard<'_, State>, ChannelVaultError> {
        let state = self.state.lock().unwrap_or_else(|p| p.into_inner());
        match &state.poisoned {
            Some(why) => Err(ChannelVaultError::Poisoned(why.clone())),
            None => Ok(state),
        }
    }
}

fn persist(
    path: &Path,
    state: &mut State,
    signed: &SignedChannelPolicy,
    ledger: &ChannelLedger,
) -> Result<(), ChannelVaultError> {
    encode_file(signed, ledger)
        .and_then(|bytes| write_atomic(path, &bytes))
        .map_err(|e| {
            // The rename may or may not have survived. Only a restart, which
            // reads what is actually there, can say.
            state.poisoned = Some(e.to_string());
            ChannelVaultError::PersistFailed(e.to_string())
        })
}

/// Every channel the broker signs for.
pub(crate) struct ChannelVault {
    dir: PathBuf,
    key_root: SecretBytes,
    /// Held only for lookups and inserts, never across disk.
    channels: Mutex<BTreeMap<[u8; 32], Arc<Channel>>>,
    passkey_dir: PathBuf,
    passkeys: Mutex<BTreeMap<[u8; 32], PasskeyRecord>>,
    /// Serializes policy changes.
    admin: Mutex<()>,
}

impl ChannelVault {
    /// Load every channel file. A file that cannot be read or verified fails
    /// the open: starting without it would forget what had been signed.
    pub(crate) fn open(state_dir: &Path, master: &MasterKey, broker_uid: u32) -> io::Result<Self> {
        let vault = ChannelVault {
            dir: state_dir.join(CHANNELS_DIR),
            key_root: master.derive(KEY_ROOT_CONTEXT),
            passkey_dir: state_dir.join(PASSKEYS_DIR),
            passkeys: Mutex::default(),
            channels: Mutex::default(),
            admin: Mutex::default(),
        };
        create_dir_all_0700_synced(&vault.dir)?;
        let mut channels = BTreeMap::new();
        for entry in std::fs::read_dir(&vault.dir)? {
            let name = entry?.file_name();
            // Anything else is a temporary left by an interrupted replace.
            let Some(channel_id) = name
                .to_str()
                .and_then(|n| n.strip_suffix(".json"))
                .and_then(|n| {
                    let mut id = [0u8; 32];
                    hex::decode_to_slice(n, &mut id).ok().map(|()| id)
                })
            else {
                continue;
            };
            let path = vault.dir.join(&name);
            let bad = |why: String| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: {why}", path.display()),
                )
            };
            let bytes =
                crate::harden::read_state_file(&path, broker_uid, MAX_CHANNEL_FILE_BYTES as _)?
                    .ok_or_else(|| bad("disappeared".into()))?;
            let engine = decode_file(&bytes).map_err(bad)?;
            let policy = *engine.policy();
            if policy.channel_id != channel_id {
                return Err(bad("file name does not match its channel_id".into()));
            }
            let (seed, pubkey) = vault
                .derive_key(&policy.key_id)
                .map_err(|e| bad(e.to_string()))?;
            if policy.broker_pubkey != pubkey {
                return Err(bad("policy names a different broker key".into()));
            }
            channels.insert(
                channel_id,
                Arc::new(Channel {
                    seed,
                    pubkey,
                    path: path.clone(),
                    agent_uid: AtomicU32::new(policy.agent_uid),
                    state: Mutex::new(State {
                        engine,
                        poisoned: None,
                    }),
                }),
            );
        }
        *vault.map() = channels;
        create_dir_all_0700_synced(&vault.passkey_dir)?;
        let mut pins = BTreeMap::new();
        for entry in std::fs::read_dir(&vault.passkey_dir)? {
            let name = entry?.file_name();
            let Some(id) = name
                .to_str()
                .and_then(|n| n.strip_suffix(".json"))
                .and_then(|n| {
                    let mut id = [0u8; 32];
                    hex::decode_to_slice(n, &mut id).ok().map(|()| id)
                })
            else {
                continue;
            };
            let path = vault.passkey_dir.join(&name);
            let bad = |why: String| {
                io::Error::new(io::ErrorKind::InvalidData, format!("{}: {why}", path.display()))
            };
            let bytes =
                crate::harden::read_state_file(&path, broker_uid, MAX_CHANNEL_FILE_BYTES as _)?
                    .ok_or_else(|| bad("disappeared".into()))?;
            let rec = decode_passkey_record(&bytes).map_err(bad)?;
            if rec.pin.id() != id {
                return Err(bad("file name does not match its credential".into()));
            }
            pins.insert(id, rec);
        }
        *vault.pin_map() = pins;
        Ok(vault)
    }

    fn pin_map(&self) -> MutexGuard<'_, BTreeMap<[u8; 32], PasskeyRecord>> {
        self.passkeys.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// The Ed25519 key that signs, inside the broker, the policies of channels enrolled under
    /// one pinned passkey. It exists so a passkey owner fits the Ed25519 policy format; the
    /// passkey assertion is what authorizes each use.
    fn passkey_owner_key(&self, passkey_id: &[u8; 32]) -> Result<Ed25519KeyPair, ChannelVaultError> {
        let root: &[u8; 32] = self.key_root.expose().try_into().map_err(|_| ChannelVaultError::Crypto)?;
        let mut msg = PASSKEY_OWNER_CONTEXT.to_vec();
        msg.extend_from_slice(passkey_id);
        let mut seed = *blake3::keyed_hash(root, &msg).as_bytes();
        let key = Ed25519KeyPair::from_seed_unchecked(&seed).map_err(|_| ChannelVaultError::Crypto);
        seed.zeroize();
        key
    }

    /// Pin an owner passkey and the ceilings channels enrolled under it stay inside. Pins are
    /// immutable: pinning the same credential with different terms is refused.
    pub(crate) fn pin_passkey(
        &self,
        pin: PasskeyOwnerPin,
        audit: &AuditLog,
        uid: Option<u32>,
    ) -> Result<[u8; 32], ChannelVaultError> {
        validate_pin(&pin)?;
        let id = pin.id();
        let _admin = self.admin.lock().unwrap_or_else(|p| p.into_inner());
        if let Some(existing) = self.pin_map().get(&id) {
            return if existing.pin == pin {
                Ok(id)
            } else {
                Err(ChannelVaultError::PasskeyAlreadyPinned)
            };
        }
        if self.pin_map().len() >= MAX_PASSKEYS {
            return Err(ChannelVaultError::TooManyPasskeys);
        }
        let rec = PasskeyRecord {
            pin,
            used_commitments: BTreeSet::new(),
        };
        let bytes = encode_passkey_record(&rec)
            .map_err(|e| ChannelVaultError::PersistFailed(e.to_string()))?;
        audit
            .append(&AuditEvent::Admin {
                action: "channel_passkey_pin",
                uid,
                namespace: None,
                target: &hex::encode(id),
                detail: &format!("pin={}", String::from_utf8_lossy(&bytes)),
            })
            .map_err(|e| ChannelVaultError::AuditFailed(e.to_string()))?;
        write_atomic(
            &self.passkey_dir.join(format!("{}.json", hex::encode(id))),
            &bytes,
        )
        .map_err(|e| ChannelVaultError::PersistFailed(e.to_string()))?;
        self.pin_map().insert(id, rec);
        Ok(id)
    }

    /// Enroll a channel, or move it to a later epoch, on the strength of the pinned owner's
    /// zero-knowledge `panzk-passkey` `DRGDEL02` bundle or channel-scoped direct WebAuthn
    /// assertion over `(broker channel key, epoch, channel_id, deposit_cap, expiry_epoch)`.
    /// Limits must sit inside the pin's ceilings, and every ZK bundle must carry a fresh
    /// unlinkable `key_commitment` never previously consumed under this passkey.
    pub(crate) fn enroll_passkey_channel(
        &self,
        e: PasskeyEnrollment,
        audit: &AuditLog,
        uid: Option<u32>,
    ) -> Result<(), ChannelVaultError> {
        let pin = self
            .pin_map()
            .get(&e.passkey_id)
            .map(|r| r.pin.clone())
            .ok_or(ChannelVaultError::UnknownPasskey)?;
        let (_, pk_chan) = self.derive_key(&e.key_id)?;
        let scope = e.scope();
        let zk_commitment = verify_passkey_proof(&pin, &pk_chan, e.epoch, &scope, &e.proof)?;
        let c = pin.ceilings;
        if e.deposit_cap > c.deposit_cap {
            return Err(ChannelVaultError::AboveCeiling("deposit_cap"));
        }
        if e.max_fee_per_prompt > c.max_fee_per_prompt {
            return Err(ChannelVaultError::AboveCeiling("max_fee_per_prompt"));
        }
        if e.window_secs > c.max_window_secs {
            return Err(ChannelVaultError::AboveCeiling("window_secs"));
        }
        if e.window_fee_cap > c.window_fee_cap {
            return Err(ChannelVaultError::AboveCeiling("window_fee_cap"));
        }
        let owner = self.passkey_owner_key(&e.passkey_id)?;
        let policy = ChannelPolicy {
            channel_id: e.channel_id,
            key_id: e.key_id,
            owner_pubkey: owner
                .public_key()
                .as_ref()
                .try_into()
                .map_err(|_| ChannelVaultError::Crypto)?,
            broker_pubkey: pk_chan,
            policy_version: e.epoch,
            deposit_cap: e.deposit_cap,
            max_fee_per_prompt: e.max_fee_per_prompt,
            window_secs: e.window_secs,
            window_fee_cap: e.window_fee_cap,
            agent_uid: e.agent_uid,
        };
        let signed = SignedChannelPolicy::sign(policy, &owner)?;
        let admin = self.admin.lock().unwrap_or_else(|p| p.into_inner());
        if let Some(kc) = zk_commitment {
            if self
                .pin_map()
                .get(&e.passkey_id)
                .ok_or(ChannelVaultError::UnknownPasskey)?
                .used_commitments
                .contains(&kc)
            {
                return Err(ChannelVaultError::ReusedKeyCommitment);
            }
        }
        let proof_mode = match &e.proof {
            PasskeyProof::ZkBundle { .. } => "zk_drgdel02",
            PasskeyProof::DirectAssertion(_) => "direct_p256",
        };
        audit
            .append(&AuditEvent::Admin {
                action: "channel_passkey_enroll",
                uid,
                namespace: None,
                target: &hex::encode(e.channel_id),
                detail: &format!(
                    "passkey={} epoch={} expiry_epoch={} deposit_cap={} mode={proof_mode}",
                    hex::encode(e.passkey_id),
                    e.epoch,
                    e.expiry_epoch,
                    e.deposit_cap
                ),
            })
            .map_err(|err| ChannelVaultError::AuditFailed(err.to_string()))?;
        self.set_policy_locked(&admin, signed, audit, uid)?;
        if let Some(kc) = zk_commitment {
            let mut next_rec = self
                .pin_map()
                .get(&e.passkey_id)
                .cloned()
                .ok_or(ChannelVaultError::UnknownPasskey)?;
            next_rec.used_commitments.insert(kc);
            let bytes = encode_passkey_record(&next_rec)
                .map_err(|err| ChannelVaultError::PersistFailed(err.to_string()))?;
            write_atomic(
                &self.passkey_dir.join(format!("{}.json", hex::encode(e.passkey_id))),
                &bytes,
            )
            .map_err(|err| ChannelVaultError::PersistFailed(err.to_string()))?;
            self.pin_map().insert(e.passkey_id, next_rec);
        }
        Ok(())
    }

    fn derive_key(&self, key_id: &[u8; 32]) -> Result<(SecretBytes, [u8; 32]), ChannelVaultError> {
        let root: &[u8; 32] = self
            .key_root
            .expose()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;
        let mut out = *blake3::keyed_hash(root, key_id).as_bytes();
        let seed = SecretBytes::new(out.to_vec());
        out.zeroize();
        let pubkey = Ed25519KeyPair::from_seed_unchecked(seed.expose())
            .map_err(|_| ChannelVaultError::Crypto)?
            .public_key()
            .as_ref()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;
        Ok((seed, pubkey))
    }

    pub(crate) fn public_key(&self, key_id: &[u8; 32]) -> Result<[u8; 32], ChannelVaultError> {
        self.derive_key(key_id).map(|(_, pubkey)| pubkey)
    }

    fn map(&self) -> MutexGuard<'_, BTreeMap<[u8; 32], Arc<Channel>>> {
        self.channels.lock().unwrap_or_else(|p| p.into_inner())
    }

    fn get(&self, channel_id: &[u8; 32]) -> Result<Arc<Channel>, ChannelVaultError> {
        self.map()
            .get(channel_id)
            .cloned()
            .ok_or_else(|| ChannelVaultError::UnknownChannel(hex::encode(channel_id)))
    }

    /// Whether `uid` is the agent of an existing channel. Touches no disk.
    pub(crate) fn is_agent(&self, channel_id: &[u8; 32], uid: u32) -> bool {
        self.map()
            .get(channel_id)
            .is_some_and(|c| c.agent_uid.load(Ordering::SeqCst) == uid)
    }

    /// Install a channel, or replace its policy with a higher version. The
    /// ledger of an existing channel is kept.
    pub(crate) fn set_policy(
        &self,
        signed: SignedChannelPolicy,
        audit: &AuditLog,
        uid: Option<u32>,
    ) -> Result<(), ChannelVaultError> {
        let admin = self.admin.lock().unwrap_or_else(|p| p.into_inner());
        self.set_policy_locked(&admin, signed, audit, uid)
    }

    fn set_policy_locked(
        &self,
        _admin: &MutexGuard<'_, ()>,
        signed: SignedChannelPolicy,
        audit: &AuditLog,
        uid: Option<u32>,
    ) -> Result<(), ChannelVaultError> {
        signed.verify()?;
        let policy = signed.policy;
        let (seed, pubkey) = self.derive_key(&policy.key_id)?;
        if policy.broker_pubkey != pubkey {
            return Err(ChannelVaultError::BrokerPubkeyMismatch);
        }
        let target = hex::encode(policy.channel_id);
        let record = || {
            audit
                .append(&AuditEvent::Admin {
                    action: "channel_policy_set",
                    uid,
                    namespace: None,
                    target: &target,
                    detail: &format!("signed_policy={}", hex::encode(signed.to_bytes())),
                })
                .map_err(|e| ChannelVaultError::AuditFailed(e.to_string()))
        };
        let existing = self.map().get(&policy.channel_id).cloned();
        if let Some(channel) = existing {
            let mut state = channel.lock()?;
            let mut next = state.engine.clone();
            next.update_policy(signed)?;
            record()?;
            persist(&channel.path, &mut state, &signed, next.ledger())?;
            state.engine = next;
            channel.agent_uid.store(policy.agent_uid, Ordering::SeqCst);
            return Ok(());
        }
        if self.map().len() >= MAX_CHANNELS {
            return Err(ChannelVaultError::TooManyChannels);
        }
        let engine = ChannelPolicyEngine::new(signed, ChannelLedger::default())?;
        record()?;
        let channel = Channel {
            seed,
            pubkey,
            path: self.dir.join(format!("{target}.json")),
            agent_uid: AtomicU32::new(policy.agent_uid),
            state: Mutex::new(State {
                engine: engine.clone(),
                poisoned: None,
            }),
        };
        {
            let mut state = channel.lock()?;
            persist(&channel.path, &mut state, &signed, engine.ledger())?;
        }
        self.map().insert(policy.channel_id, Arc::new(channel));
        Ok(())
    }

    /// The channel's limits and position.
    pub(crate) fn status(&self, channel_id: &[u8; 32]) -> Result<ChannelStatus, ChannelVaultError> {
        let channel = self.get(channel_id)?;
        let state = channel.lock()?;
        Ok(ChannelStatus {
            policy: *state.engine.policy(),
            last_seq: state.engine.ledger().last_seq,
            last_cum_fee: state.engine.ledger().last_cum_fee,
        })
    }

    pub(crate) fn sign(
        &self,
        update: ChannelStateUpdate,
        now_unix_s: u64,
        audit: &AuditLog,
        uid: u32,
    ) -> Result<SignedChannelState, ChannelVaultError> {
        let channel = self.get(&update.channel_id)?;
        let mut state = channel.lock()?;
        // Checked under the lock: a policy change cannot slip in between.
        if state.engine.policy().agent_uid != uid {
            return Err(ChannelVaultError::CallerDenied(format!(
                "uid {uid} is not the channel's agent"
            )));
        }
        let prepared = state.engine.prepare(update, now_unix_s)?;
        let message = update.signing_message();
        audit
            .append(&AuditEvent::Admin {
                action: "channel_state_sign",
                uid: Some(uid),
                namespace: None,
                target: &hex::encode(update.channel_id),
                detail: &format!(
                    "seq={} cum_fee={} delta_fee={} policy_version={} message={}",
                    update.seq,
                    update.cum_fee,
                    update.delta_fee,
                    prepared.policy_version,
                    hex::encode(message),
                ),
            })
            .map_err(|e| ChannelVaultError::AuditFailed(e.to_string()))?;
        let signed_policy = *state.engine.signed_policy();
        persist(&channel.path, &mut state, &signed_policy, &prepared.next)?;
        state.engine.commit(&prepared)?;
        let signature = Ed25519KeyPair::from_seed_unchecked(channel.seed.expose())
            .map_err(|_| ChannelVaultError::Crypto)?
            .sign(&message)
            .as_ref()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;
        Ok(SignedChannelState {
            update,
            signer_pubkey: channel.pubkey,
            message,
            signature,
        })
    }
}

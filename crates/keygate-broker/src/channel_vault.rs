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
    ChannelError, ChannelLedger, ChannelPolicy, ChannelPolicyEngine, ChannelStateUpdate,
    SignedChannelPolicy, CHANNEL_STATE_MESSAGE_LEN,
};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use thiserror::Error;
use zeroize::Zeroize;

/// Directory under the state directory holding one file per channel.
pub const CHANNELS_DIR: &str = "channels";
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
            ChannelVaultError::NotYourChannel
            | ChannelVaultError::CallerDenied(_)
            | ChannelVaultError::BrokerPubkeyMismatch => Code::Denied,
            ChannelVaultError::TooManyChannels => Code::TooLarge,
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
        Ok(vault)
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
        let _admin = self.admin.lock().unwrap_or_else(|p| p.into_inner());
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

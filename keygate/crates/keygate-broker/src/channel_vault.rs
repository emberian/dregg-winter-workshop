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
    verify_anon_pool_zk_bundle, verify_passkey_proof, AnonPoolPolicy, ChannelDelegationScope,
    ChannelError, ChannelLedger, ChannelPolicy, ChannelPolicyEngine, ChannelStateUpdate,
    PasskeyCeilings, PasskeyError, PasskeyOwnerPin, PasskeyProof, SignedChannelPolicy,
    VerifiedPoolDelegation, CHANNEL_STATE_MESSAGE_LEN, MAX_WINDOW_SECS,
};
use qsag_core::belt_latch::{
    BeltLatchFixedState, BeltLatchRecord, BeltLatchState, DurableWal, FsBeltWal,
    BELT_LATCH_MAX_STATE_BYTES, BELT_LATCH_MIN_STATE_BYTES,
};
use qsag_core::LedgerCheckpoint;
use ring::rand::{SecureRandom, SystemRandom};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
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
const ANON_POOL_OWNER_CONTEXT: &[u8] = b"keygate 2026-12 anon pool chan_nym owner v1";
const BELT_WAL_KEY_CONTEXT: &[u8] = b"keygate 2026-12 channel belt wal v1";
const BELT_NONCE_CONTEXT: &[u8] = b"keygate 2026-12 belt retry aead nonce v1";
const POOL_NULLIFIER_MAC_CONTEXT: &[u8] = b"keygate 2026-12 pool nullifier rec v1";
const POOL_NULLIFIERS_FILE: &str = "anon_pool_nullifiers.bin";
const POOL_NULLIFIERS_MAGIC: &[u8; 8] = b"DRGPNFS1";
const POOL_NULLIFIER_RECORD_LEN: usize = 32 + 8;
/// Dedicated size cap for the append-only authenticated anonymous-pool nullifier log (`48 MiB`,
/// holding `> 1,250,000` 40-byte nullifier records — covering the entire `D = 20` `1,048,576`-leaf
/// Merkle pool without hitting the per-channel `64 KiB` JSON limit).
pub const MAX_POOL_NULLIFIERS_FILE_BYTES: u64 = 48 << 20;
/// Exact encoded byte length of an idle `QSAGBLT1` [`BeltLatchFixedState`] (`49 B`).
pub const BELT_LATCH_IDLE_BYTES: usize = BELT_LATCH_MIN_STATE_BYTES;
/// Exact encoded byte length of a latched `QSAGBLT1` [`BeltLatchFixedState`] with empty digits (`125 B`).
pub const BELT_LATCH_LATCHED_BYTES: usize = 125;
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
    #[error("anonymous pool nullifier was already spent")]
    SpentNullifier,
    #[error("requested {0} is above the pinned ceiling")]
    AboveCeiling(&'static str),
    #[error("belt latch conflict at sequence {seq}: equivocating retry or rolled-back sequence refused")]
    BeltLatchConflict { seq: u64 },
    #[error("channel sequence {got} is below external monotone floor {floor}")]
    MonotoneFloorViolation { got: u64, floor: u64 },
    #[error("no in-flight belt latch record to commit for sequence {seq}")]
    NoInFlightBeltLatch { seq: u64 },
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
            | ChannelVaultError::SpentNullifier
            | ChannelVaultError::AboveCeiling(_)
            | ChannelVaultError::BeltLatchConflict { .. }
            | ChannelVaultError::MonotoneFloorViolation { .. }
            | ChannelVaultError::NoInFlightBeltLatch { .. }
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

/// Crash-safe pre-commit channel signing attempt armed in `FsBeltWal` with a `125 B` latched
/// `QSAGBLT1` [`BeltLatchFixedState`] record. Restarting after a mid-write crash and retrying
/// the exact same `(seq, msg_digest)` replays the identical persisted `retry_salt`, deterministic
/// `aead_nonce`, and Ed25519 voucher without equivocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatchedChannelSignAttempt {
    pub signed: SignedChannelState,
    pub msg_digest: [u8; 32],
    pub retry_salt: [u8; 32],
    pub aead_nonce: [u8; 12],
    /// Exact `125 B` latched `QSAGBLT1` wire record.
    pub qsagblt1_latched: Vec<u8>,
    /// `FsBeltWal` durable checkpoint (`LedgerCheckpoint { generation, tag }`).
    pub wal_checkpoint: LedgerCheckpoint,
    /// `true` iff this call recovered and replayed a mid-crash armed `QSAGBLT1` latch.
    pub was_idempotent_retry: bool,
}

/// Anonymous-pool channel enrollment authorized by a zero-knowledge `DRGDEL02` v3
/// `PoolDelegationBundle` (`chan_nym` + `nullifier`, zero link to `(qx, qy)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonPoolEnrollment {
    pub policy: AnonPoolPolicy,
    pub channel_id: [u8; 32],
    pub key_id: [u8; 32],
    pub agent_uid: u32,
    pub epoch: u64,
    pub expiry_epoch: u64,
    pub deposit_cap: u64,
    pub max_fee_per_prompt: u64,
    pub window_secs: u64,
    pub window_fee_cap: u64,
    /// Mandatory expected 32-byte pool ticket nonce (e.g. `SINGLE_CHANNEL_POOL_TICKET_NONCE` for
    /// 1-channel-per-leaf or a server-issued single-use challenge nonce).
    pub expected_ticket_nonce: [u8; 32],
    pub bundle_bytes: Vec<u8>,
}

impl AnonPoolEnrollment {
    pub const fn scope(&self) -> ChannelDelegationScope {
        ChannelDelegationScope {
            channel_id: self.channel_id,
            spend_cap: self.deposit_cap,
            expiry_epoch: self.expiry_epoch,
        }
    }
}

fn encode_belt_fixed(belt: &BeltLatchFixedState) -> Result<Vec<u8>, ChannelVaultError> {
    let mut buf = [0u8; BELT_LATCH_MAX_STATE_BYTES];
    let n = belt
        .encode_into(&mut buf)
        .ok_or_else(|| ChannelVaultError::PersistFailed("QSAGBLT1 encode failed".into()))?;
    Ok(buf[..n].to_vec())
}

fn fixed_to_wal_state(belt: &BeltLatchFixedState) -> BeltLatchState {
    BeltLatchState {
        next_epoch: belt.next_epoch,
        in_flight: belt.has_in_flight.then(|| BeltLatchRecord {
            epoch: belt.record.epoch,
            msg_digest: belt.record.msg_digest,
            retry_salt: belt.record.retry_salt,
            target_sum_digits: Vec::new(),
        }),
    }
}

fn wal_state_to_fixed(state: &BeltLatchState) -> Option<BeltLatchFixedState> {
    BeltLatchFixedState::decode_exact(&state.to_bytes())
}

fn derive_belt_aead_nonce(wal_key: &[u8; 32], retry_salt: &[u8; 32]) -> [u8; 12] {
    let mut msg = Vec::with_capacity(BELT_NONCE_CONTEXT.len() + 32);
    msg.extend_from_slice(BELT_NONCE_CONTEXT);
    msg.extend_from_slice(retry_salt);
    let out = blake3::keyed_hash(wal_key, &msg);
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&out.as_bytes()[..12]);
    nonce
}

fn belt_wal_path(channels_dir: &Path, channel_id: &[u8; 32]) -> PathBuf {
    channels_dir.join(format!("{}.belt.wal", hex::encode(channel_id)))
}

fn pool_nullifier_record_mac(key_root: &[u8; 32], nullifier: &[u8; 32]) -> [u8; 8] {
    let mut msg = [0u8; POOL_NULLIFIER_MAC_CONTEXT.len() + 32];
    msg[..POOL_NULLIFIER_MAC_CONTEXT.len()].copy_from_slice(POOL_NULLIFIER_MAC_CONTEXT);
    msg[POOL_NULLIFIER_MAC_CONTEXT.len()..].copy_from_slice(nullifier);
    let digest = blake3::keyed_hash(key_root, &msg);
    let mut tag = [0u8; 8];
    tag.copy_from_slice(&digest.as_bytes()[..8]);
    tag
}

fn encode_pool_nullifier_record(key_root: &[u8; 32], nullifier: &[u8; 32]) -> [u8; POOL_NULLIFIER_RECORD_LEN] {
    let mut rec = [0u8; POOL_NULLIFIER_RECORD_LEN];
    rec[..32].copy_from_slice(nullifier);
    rec[32..40].copy_from_slice(&pool_nullifier_record_mac(key_root, nullifier));
    rec
}

fn decode_spent_nullifiers(
    key_root: &[u8; 32],
    bytes: &[u8],
) -> Result<BTreeSet<[u8; 32]>, String> {
    if bytes.len() < POOL_NULLIFIERS_MAGIC.len() || &bytes[..8] != POOL_NULLIFIERS_MAGIC {
        return Err("missing DRGPNFS1 header".into());
    }
    let body = &bytes[8..];
    if body.len() % POOL_NULLIFIER_RECORD_LEN != 0 {
        return Err(format!(
            "truncated DRGPNFS1 nullifier log: {} trailing bytes",
            body.len() % POOL_NULLIFIER_RECORD_LEN
        ));
    }
    let mut out = BTreeSet::new();
    for (idx, chunk) in body.chunks_exact(POOL_NULLIFIER_RECORD_LEN).enumerate() {
        let nf: [u8; 32] = chunk[..32].try_into().expect("32 bytes");
        let want_tag = pool_nullifier_record_mac(key_root, &nf);
        let mut diff = 0u8;
        for i in 0..8 {
            diff |= chunk[32 + i] ^ want_tag[i];
        }
        if diff != 0 {
            return Err(format!("corrupted MAC tag at nullifier record {idx}"));
        }
        out.insert(nf);
    }
    Ok(out)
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
    wal: FsBeltWal,
    belt: BeltLatchFixedState,
    /// Set when the file or `FsBeltWal` on disk may disagree with `engine`.
    poisoned: Option<String>,
}

struct Channel {
    seed: SecretBytes,
    pubkey: [u8; 32],
    wal_key: SecretBytes,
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
    /// Durably persisted spent anonymous-pool nullifiers (`[b"poolnull", nullifier]` mirror).
    spent_nullifiers: Mutex<BTreeSet<[u8; 32]>>,
    /// Serializes policy changes.
    admin: Mutex<()>,
}

impl ChannelVault {
    /// Load every channel file and its companion `FsBeltWal` (`QSAGBLT1`), enforcing any
    /// externally retained [`LedgerCheckpoint`] anti-rollback floors in `belt_floors`.
    pub(crate) fn open(
        state_dir: &Path,
        master: &MasterKey,
        broker_uid: u32,
        belt_floors: &BTreeMap<[u8; 32], LedgerCheckpoint>,
    ) -> io::Result<Self> {
        let vault = ChannelVault {
            dir: state_dir.join(CHANNELS_DIR),
            key_root: master.derive(KEY_ROOT_CONTEXT),
            passkey_dir: state_dir.join(PASSKEYS_DIR),
            passkeys: Mutex::default(),
            spent_nullifiers: Mutex::default(),
            channels: Mutex::default(),
            admin: Mutex::default(),
        };
        create_dir_all_0700_synced(&vault.dir)?;
        let mut channels = BTreeMap::new();
        for entry in std::fs::read_dir(&vault.dir)? {
            let name = entry?.file_name();
            // Anything else is a temporary or `.belt.wal`/`.lock` sidecar.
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
            let wal_key_secret = vault
                .derive_wal_key(&channel_id)
                .map_err(|e| bad(e.to_string()))?;
            let wal_key: [u8; 32] = wal_key_secret
                .expose()
                .try_into()
                .map_err(|_| bad("bad wal_key len".into()))?;
            let wal_path = belt_wal_path(&vault.dir, &channel_id);
            let wal = match belt_floors.get(&channel_id) {
                Some(&min_ckpt) => FsBeltWal::open_existing_at_least(&wal_path, wal_key, min_ckpt)?,
                None => FsBeltWal::open_existing(&wal_path, wal_key)?,
            };
            let wal_state = wal
                .load()
                .map_err(|e| bad(format!("FsBeltWal load failed: {e:?}")))?
                .ok_or_else(|| bad("FsBeltWal missing state".into()))?;
            let belt = wal_state_to_fixed(&wal_state)
                .ok_or_else(|| bad("FsBeltWal QSAGBLT1 decode failed".into()))?;
            // Anti-rollback consistency check: an idle WAL must never be ahead of the JSON ledger.
            if !belt.has_in_flight && belt.next_epoch > 0 {
                let committed_seq = belt.next_epoch - 1;
                if engine.ledger().last_seq < committed_seq {
                    return Err(bad(format!(
                        "channel ledger last_seq {} rolled back below FsBeltWal committed seq {committed_seq}",
                        engine.ledger().last_seq
                    )));
                }
            }
            channels.insert(
                channel_id,
                Arc::new(Channel {
                    seed,
                    pubkey,
                    wal_key: wal_key_secret,
                    path: path.clone(),
                    agent_uid: AtomicU32::new(policy.agent_uid),
                    state: Mutex::new(State {
                        engine,
                        wal,
                        belt,
                        poisoned: None,
                    }),
                }),
            );
        }
        // Fail closed if any channel with an external floor vanished from disk (full-snapshot delete rollback).
        for (channel_id, floor) in belt_floors {
            if floor.generation > 0 && !channels.contains_key(channel_id) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "channel {} with external belt floor generation {} missing from state dir",
                        hex::encode(channel_id),
                        floor.generation
                    ),
                ));
            }
        }
        *vault.map() = channels;
        create_dir_all_0700_synced(&vault.passkey_dir)?;
        let mut pins = BTreeMap::new();
        for entry in std::fs::read_dir(&vault.passkey_dir)? {
            let name = entry?.file_name();
            if name.to_str() == Some(POOL_NULLIFIERS_FILE) {
                continue;
            }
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
        let nf_path = vault.passkey_dir.join(POOL_NULLIFIERS_FILE);
        if let Some(bytes) = crate::harden::read_state_file(
            &nf_path,
            broker_uid,
            MAX_POOL_NULLIFIERS_FILE_BYTES,
        )? {
            let root: &[u8; 32] = vault.key_root.expose().try_into().map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "invalid channel key_root len")
            })?;
            let nfs = decode_spent_nullifiers(root, &bytes).map_err(|why| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: {why}", nf_path.display()),
                )
            })?;
            *vault.nullifier_set() = nfs;
        }
        Ok(vault)
    }

    fn append_spent_nullifier_locked(
        &self,
        _admin: &MutexGuard<'_, ()>,
        nullifier: [u8; 32],
    ) -> Result<(), ChannelVaultError> {
        let root: &[u8; 32] = self
            .key_root
            .expose()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;
        let record = encode_pool_nullifier_record(root, &nullifier);
        let nf_path = self.passkey_dir.join(POOL_NULLIFIERS_FILE);
        if !nf_path.exists() {
            let mut init = Vec::with_capacity(POOL_NULLIFIERS_MAGIC.len() + POOL_NULLIFIER_RECORD_LEN);
            init.extend_from_slice(POOL_NULLIFIERS_MAGIC);
            init.extend_from_slice(&record);
            write_atomic(&nf_path, &init)
                .map_err(|e| ChannelVaultError::PersistFailed(e.to_string()))?;
            return Ok(());
        }
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .append(true)
            .custom_flags(libc::O_NOFOLLOW)
            .open(&nf_path)
            .map_err(|e| ChannelVaultError::PersistFailed(e.to_string()))?;
        let meta = file
            .metadata()
            .map_err(|e| ChannelVaultError::PersistFailed(e.to_string()))?;
        if !meta.is_file() || meta.mode() & 0o077 != 0 || meta.nlink() != 1 {
            return Err(ChannelVaultError::PersistFailed(
                "nullifier log must be a private 0600 regular file".into(),
            ));
        }
        let next_len = meta.len().saturating_add(POOL_NULLIFIER_RECORD_LEN as u64);
        if next_len > MAX_POOL_NULLIFIERS_FILE_BYTES {
            return Err(ChannelVaultError::PersistFailed(format!(
                "nullifier log exceeded {MAX_POOL_NULLIFIERS_FILE_BYTES} B limit"
            )));
        }
        file.write_all(&record)
            .and_then(|()| file.sync_data())
            .map_err(|e| ChannelVaultError::PersistFailed(e.to_string()))?;
        Ok(())
    }

    /// Pre-validate policy admission in memory before durably consuming a single-use passkey
    /// commitment or anonymous-pool nullifier, so rejected policy updates never burn a ticket.
    fn precheck_policy_locked(
        &self,
        _admin: &MutexGuard<'_, ()>,
        signed: &SignedChannelPolicy,
    ) -> Result<(), ChannelVaultError> {
        signed.verify()?;
        let policy = signed.policy;
        let (_, pubkey) = self.derive_key(&policy.key_id)?;
        if policy.broker_pubkey != pubkey {
            return Err(ChannelVaultError::BrokerPubkeyMismatch);
        }
        let existing = self.map().get(&policy.channel_id).cloned();
        if let Some(channel) = existing {
            let state = channel.lock()?;
            let mut next = state.engine.clone();
            next.update_policy(*signed)?;
        } else {
            if self.map().len() >= MAX_CHANNELS {
                return Err(ChannelVaultError::TooManyChannels);
            }
            let _ = ChannelPolicyEngine::new(*signed, ChannelLedger::default())?;
        }
        Ok(())
    }

    fn nullifier_set(&self) -> MutexGuard<'_, BTreeSet<[u8; 32]>> {
        self.spent_nullifiers.lock().unwrap_or_else(|p| p.into_inner())
    }

    fn derive_wal_key(&self, channel_id: &[u8; 32]) -> Result<SecretBytes, ChannelVaultError> {
        let root: &[u8; 32] = self
            .key_root
            .expose()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;
        let mut msg = BELT_WAL_KEY_CONTEXT.to_vec();
        msg.extend_from_slice(channel_id);
        let mut out = *blake3::keyed_hash(root, &msg).as_bytes();
        let secret = SecretBytes::new(out.to_vec());
        out.zeroize();
        Ok(secret)
    }

    fn anon_pool_owner_key(&self, chan_nym: &[u8; 32]) -> Result<Ed25519KeyPair, ChannelVaultError> {
        let root: &[u8; 32] = self
            .key_root
            .expose()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;
        let mut msg = ANON_POOL_OWNER_CONTEXT.to_vec();
        msg.extend_from_slice(chan_nym);
        let mut seed = *blake3::keyed_hash(root, &msg).as_bytes();
        let key = Ed25519KeyPair::from_seed_unchecked(&seed).map_err(|_| ChannelVaultError::Crypto);
        seed.zeroize();
        key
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
        self.precheck_policy_locked(&admin, &signed)?;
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
        // Consume the single-use `key_commitment` durably BEFORE writing the channel policy so a
        // mid-enrollment crash can never leave a replay window.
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
        self.set_policy_locked(&admin, signed, audit, uid)?;
        Ok(())
    }

    /// Enroll an unlinkable anonymous-pool channel from a verified `DRGDEL02` v3
    /// `PoolDelegationBundle` (`chan_nym` + `nullifier`), durably recording the spent `nullifier`
    /// so double-spending fails closed across restarts.
    pub(crate) fn enroll_anon_pool_channel(
        &self,
        e: AnonPoolEnrollment,
        audit: &AuditLog,
        uid: Option<u32>,
    ) -> Result<VerifiedPoolDelegation, ChannelVaultError> {
        let (_, pk_chan) = self.derive_key(&e.key_id)?;
        let scope = e.scope();
        let verified = verify_anon_pool_zk_bundle(
            &e.policy,
            &pk_chan,
            e.epoch,
            &scope,
            &e.expected_ticket_nonce,
            &e.bundle_bytes,
        )?;
        let c = e.policy.ceilings;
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
        let owner = self.anon_pool_owner_key(&verified.chan_nym)?;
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
        if self.nullifier_set().contains(&verified.nullifier) {
            return Err(ChannelVaultError::SpentNullifier);
        }
        self.precheck_policy_locked(&admin, &signed)?;
        audit
            .append(&AuditEvent::Admin {
                action: "channel_anon_pool_enroll",
                uid,
                namespace: None,
                target: &hex::encode(e.channel_id),
                detail: &format!(
                    "pool={} chan_nym={} nullifier={} epoch={} deposit_cap={}",
                    hex::encode(e.policy.pool_id),
                    hex::encode(verified.chan_nym),
                    hex::encode(verified.nullifier),
                    e.epoch,
                    e.deposit_cap
                ),
            })
            .map_err(|err| ChannelVaultError::AuditFailed(err.to_string()))?;
        // Persist and fsync the spent nullifier FIRST before committing the channel policy/WAL so
        // a crash between writes can never leave a double-spend replay window.
        self.append_spent_nullifier_locked(&admin, verified.nullifier)?;
        self.nullifier_set().insert(verified.nullifier);
        self.set_policy_locked(&admin, signed, audit, uid)?;
        Ok(verified)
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
        let wal_key_secret = self.derive_wal_key(&policy.channel_id)?;
        let wal_key: [u8; 32] = wal_key_secret
            .expose()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;
        let wal_path = belt_wal_path(&self.dir, &policy.channel_id);
        let wal = FsBeltWal::provision_genesis(&wal_path, wal_key)
            .map_err(|e| ChannelVaultError::PersistFailed(format!("FsBeltWal genesis: {e}")))?;
        let belt = BeltLatchFixedState::new_empty();
        let channel = Channel {
            seed,
            pubkey,
            wal_key: wal_key_secret,
            path: self.dir.join(format!("{target}.json")),
            agent_uid: AtomicU32::new(policy.agent_uid),
            state: Mutex::new(State {
                engine: engine.clone(),
                wal,
                belt,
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

    /// Current durable `FsBeltWal` checkpoint (`LedgerCheckpoint { generation, tag }`) for
    /// external anti-rollback pinning (`BrokerOptions::channel_belt_floors`).
    pub(crate) fn belt_checkpoint(
        &self,
        channel_id: &[u8; 32],
    ) -> Result<LedgerCheckpoint, ChannelVaultError> {
        let channel = self.get(channel_id)?;
        let state = channel.lock()?;
        Ok(state.wal.checkpoint())
    }

    /// Current [`BeltLatchFixedState`] (`QSAGBLT1`) and its exact wire encoding (`49 B` idle or
    /// `125 B` latched).
    pub(crate) fn belt_state(
        &self,
        channel_id: &[u8; 32],
    ) -> Result<(BeltLatchFixedState, Vec<u8>), ChannelVaultError> {
        let channel = self.get(channel_id)?;
        let state = channel.lock()?;
        let encoded = encode_belt_fixed(&state.belt)?;
        Ok((state.belt, encoded))
    }

    /// Phase 1 of crash-safe channel signing: arm a `125 B` latched `QSAGBLT1` record in
    /// `FsBeltWal` BEFORE releasing the Ed25519 voucher (or replay the identical persisted
    /// `retry_salt` + `aead_nonce` + signature on mid-crash idempotent retry; strictly reject
    /// conflicting equivocating retries at the same sequence!).
    pub(crate) fn begin_sign_latched(
        &self,
        update: ChannelStateUpdate,
        now_unix_s: u64,
        audit: &AuditLog,
        uid: u32,
        external_seq_floor: Option<u64>,
    ) -> Result<LatchedChannelSignAttempt, ChannelVaultError> {
        let channel = self.get(&update.channel_id)?;
        let mut state = channel.lock()?;
        // Checked under the lock: a policy change cannot slip in between.
        if state.engine.policy().agent_uid != uid {
            return Err(ChannelVaultError::CallerDenied(format!(
                "uid {uid} is not the channel's agent"
            )));
        }
        if let Some(floor) = external_seq_floor {
            if update.seq < floor {
                return Err(ChannelVaultError::MonotoneFloorViolation {
                    got: update.seq,
                    floor,
                });
            }
        }
        let message = update.signing_message();
        let msg_digest = *blake3::hash(&message).as_bytes();
        let wal_key: &[u8; 32] = channel
            .wal_key
            .expose()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;

        // Check armed `QSAGBLT1` latch for crash-safe idempotent retry vs conflicting equivocation!
        if state.belt.has_in_flight {
            if state.belt.record.epoch == update.seq {
                if state.belt.record.msg_digest != msg_digest {
                    return Err(ChannelVaultError::BeltLatchConflict { seq: update.seq });
                }
                // Idempotent retry: bring JSON ledger in sync if crash happened before JSON persist.
                if state.engine.ledger().last_seq < update.seq {
                    let prepared = state.engine.prepare(update, now_unix_s)?;
                    let signed_policy = *state.engine.signed_policy();
                    persist(&channel.path, &mut state, &signed_policy, &prepared.next)?;
                    state.engine.commit(&prepared)?;
                }
                let retry_salt = state.belt.record.retry_salt;
                let aead_nonce = derive_belt_aead_nonce(wal_key, &retry_salt);
                let qsagblt1_latched = encode_belt_fixed(&state.belt)?;
                debug_assert_eq!(qsagblt1_latched.len(), BELT_LATCH_LATCHED_BYTES);
                let signature = Ed25519KeyPair::from_seed_unchecked(channel.seed.expose())
                    .map_err(|_| ChannelVaultError::Crypto)?
                    .sign(&message)
                    .as_ref()
                    .try_into()
                    .map_err(|_| ChannelVaultError::Crypto)?;
                return Ok(LatchedChannelSignAttempt {
                    signed: SignedChannelState {
                        update,
                        signer_pubkey: channel.pubkey,
                        message,
                        signature,
                    },
                    msg_digest,
                    retry_salt,
                    aead_nonce,
                    qsagblt1_latched,
                    wal_checkpoint: state.wal.checkpoint(),
                    was_idempotent_retry: true,
                });
            }
            return Err(ChannelVaultError::BeltLatchConflict { seq: update.seq });
        }

        let prepared = state.engine.prepare(update, now_unix_s)?;
        if update.seq < state.belt.next_epoch {
            return Err(ChannelVaultError::BeltLatchConflict { seq: update.seq });
        }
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

        // Draw fresh 32-byte `retry_salt` and durably arm `QSAGBLT1` (`125 B`) in `FsBeltWal`.
        let mut retry_salt = [0u8; 32];
        SystemRandom::new()
            .fill(&mut retry_salt)
            .map_err(|_| ChannelVaultError::Crypto)?;
        let mut next_belt = BeltLatchFixedState::new_empty();
        next_belt.next_epoch = update
            .seq
            .checked_add(1)
            .ok_or(ChannelVaultError::BeltLatchConflict { seq: update.seq })?;
        next_belt.has_in_flight = true;
        next_belt.record.epoch = update.seq;
        next_belt.record.msg_digest = msg_digest;
        next_belt.record.retry_salt = retry_salt;
        next_belt.record.digits.len = 0;

        let qsagblt1_latched = encode_belt_fixed(&next_belt)?;
        debug_assert_eq!(qsagblt1_latched.len(), BELT_LATCH_LATCHED_BYTES);
        let wal_state = fixed_to_wal_state(&next_belt);
        state.wal.sync_persist(&wal_state).map_err(|e| {
            let msg = format!("FsBeltWal sync_persist failed: {e:?}");
            state.poisoned = Some(msg.clone());
            ChannelVaultError::PersistFailed(msg)
        })?;
        state.belt = next_belt;

        let signed_policy = *state.engine.signed_policy();
        persist(&channel.path, &mut state, &signed_policy, &prepared.next)?;
        state.engine.commit(&prepared)?;

        let signature = Ed25519KeyPair::from_seed_unchecked(channel.seed.expose())
            .map_err(|_| ChannelVaultError::Crypto)?
            .sign(&message)
            .as_ref()
            .try_into()
            .map_err(|_| ChannelVaultError::Crypto)?;
        let aead_nonce = derive_belt_aead_nonce(wal_key, &retry_salt);
        Ok(LatchedChannelSignAttempt {
            signed: SignedChannelState {
                update,
                signer_pubkey: channel.pubkey,
                message,
                signature,
            },
            msg_digest,
            retry_salt,
            aead_nonce,
            qsagblt1_latched,
            wal_checkpoint: state.wal.checkpoint(),
            was_idempotent_retry: false,
        })
    }

    /// Phase 2 of crash-safe channel signing: clear the in-flight `125 B` `QSAGBLT1` latch back
    /// to `49 B` idle once the quorum/caller acknowledges `(seq, msg_digest)`.
    pub(crate) fn commit_sign_latched(
        &self,
        channel_id: &[u8; 32],
        seq: u64,
        msg_digest: &[u8; 32],
    ) -> Result<(Vec<u8>, LedgerCheckpoint), ChannelVaultError> {
        let channel = self.get(channel_id)?;
        let mut state = channel.lock()?;
        if !state.belt.has_in_flight
            || state.belt.record.epoch != seq
            || state.belt.record.msg_digest != *msg_digest
        {
            return Err(ChannelVaultError::NoInFlightBeltLatch { seq });
        }
        let mut idle_belt = BeltLatchFixedState::new_empty();
        idle_belt.next_epoch = state.belt.next_epoch;
        idle_belt.has_in_flight = false;
        let qsagblt1_idle = encode_belt_fixed(&idle_belt)?;
        debug_assert_eq!(qsagblt1_idle.len(), BELT_LATCH_IDLE_BYTES);
        let wal_state = fixed_to_wal_state(&idle_belt);
        state.wal.sync_persist(&wal_state).map_err(|e| {
            let msg = format!("FsBeltWal commit sync_persist failed: {e:?}");
            state.poisoned = Some(msg.clone());
            ChannelVaultError::PersistFailed(msg)
        })?;
        state.belt = idle_belt;
        Ok((qsagblt1_idle, state.wal.checkpoint()))
    }

    pub(crate) fn sign(
        &self,
        update: ChannelStateUpdate,
        now_unix_s: u64,
        audit: &AuditLog,
        uid: u32,
    ) -> Result<SignedChannelState, ChannelVaultError> {
        let attempt = self.begin_sign_latched(update, now_unix_s, audit, uid, None)?;
        let _ = self.commit_sign_latched(&update.channel_id, update.seq, &attempt.msg_digest)?;
        Ok(attempt.signed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn pool_nullifier_log_scales_beyond_64kib_and_rejects_mac_tampering() {
        let dir = tempfile::tempdir().unwrap();
        let state = dir.path().join("state");
        std::fs::create_dir_all(&state).unwrap();
        std::fs::set_permissions(&state, std::fs::Permissions::from_mode(0o700)).unwrap();
        let master = MasterKey::from_bytes([0x42; 32]);
        let uid = crate::harden::effective_uid();
        let vault = ChannelVault::open(&state, &master, uid, &BTreeMap::new()).unwrap();

        // Append 2,500 authenticated nullifiers (`8 + 2500 * 40 = 100,008 B > MAX_CHANNEL_FILE_BYTES`)!
        let admin = vault.admin.lock().unwrap();
        for i in 0u32..2_500 {
            let mut nf = [0u8; 32];
            nf[..4].copy_from_slice(&i.to_le_bytes());
            nf[31] = 0xA5;
            vault.append_spent_nullifier_locked(&admin, nf).unwrap();
        }
        drop(admin);

        let nf_path = state.join(PASSKEYS_DIR).join(POOL_NULLIFIERS_FILE);
        let len = std::fs::metadata(&nf_path).unwrap().len();
        assert_eq!(len, (8 + 2_500 * POOL_NULLIFIER_RECORD_LEN) as u64);
        assert!(len > MAX_CHANNEL_FILE_BYTES);

        // Reopen loads all 2,500 nullifiers cleanly past the 64 KiB per-channel cap!
        drop(vault);
        let reopened = ChannelVault::open(&state, &master, uid, &BTreeMap::new()).unwrap();
        assert_eq!(reopened.nullifier_set().len(), 2_500);
        let mut sample = [0u8; 32];
        sample[..4].copy_from_slice(&2_499u32.to_le_bytes());
        sample[31] = 0xA5;
        assert!(reopened.nullifier_set().contains(&sample));
        drop(reopened);

        // Flipping 1 bit in a record's MAC tag MUST fail closed on boot!
        let mut corrupted = std::fs::read(&nf_path).unwrap();
        let last = corrupted.len() - 1;
        corrupted[last] ^= 1;
        std::fs::write(&nf_path, &corrupted).unwrap();
        let err = ChannelVault::open(&state, &master, uid, &BTreeMap::new())
            .err()
            .expect("corrupted nullifier MAC must fail closed");
        assert!(err.to_string().contains("corrupted MAC tag"), "{err}");
    }
}

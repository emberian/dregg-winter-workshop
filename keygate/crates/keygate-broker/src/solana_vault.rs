//! Non-possession Solana signing boundary inside `keygate-broker`.
//!
//! The sandboxed agent process NEVER sees Solana private key material and NEVER
//! submits raw Solana transactions or arbitrary instruction bytes. It submits
//! only canonical dCBOR bytes validated by [`keygate_solana_policy::DcborTreeAut`].
//!
//! Inside the broker boundary:
//! 1. Raw dCBOR bytes are strictly decoded by the closed action schema.
//! 2. [`PolicyEngine::prepare`] verifies owner-signed policy invariants, pinned
//!    pool allowlists, exact oracle slippage floor, sliding-window & epoch
//!    spend caps, cumulative drawdown floor from high-water mark, and linear
//!    portfolio/position limits (`A x' <= b`).
//! 3. If an [`AuditLog`] is attached, a durable `fdatasync`ed audit entry is
//!    appended *before* committing policy state or producing an Ed25519
//!    signature (audit-before-effect; fails closed on I/O failure).
//! 4. Policy state commits atomically and the isolated Ed25519 key stored in
//!    [`SecretBytes`] signs the canonical action wire payload.

use keygate_core::audit::{AuditEvent, AuditLog};
use keygate_core::seal::{sync_parent, write_atomic};
use keygate_core::secret::SecretBytes;
use keygate_solana_policy::{
    broker_action_signing_digest, compute_oracle_prices_commitment, AgentVaultAction,
    EvaluationContext, ExecuteTypedActionWire, PolicyAdmissionReceipt, PolicyEngine, PolicyError,
    PositionCheckResult, SchemaError, SignedVaultPolicy, StateSeal, MAX_ASSETS,
};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use std::collections::BTreeMap;
use std::fmt;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use thiserror::Error;
use zeroize::Zeroize;

const STATE_MAC_KEY_DOMAIN: &str = "keygate-broker/solana-vault-state-mac/v1";
const SEAL_LOG_MAC_KEY_DOMAIN: &str = "keygate-broker/solana-vault-seal-mac/v1";
const SEAL_RECORD_MAGIC: [u8; 8] = *b"KGSEAL01";
/// Fixed record size for [`AppendOnlyFileSeal`]:
/// `magic(8) || vault_id(32) || generation(8) || last_nonce(8) || last_slot(8) ||
///  policy_version(8) || snapshot_digest(32) || mac(32) = 136` bytes.
const SEAL_RECORD_LEN: usize = 8 + 32 + 8 + 8 + 8 + 8 + 32 + 32;

/// Broker-trusted source of the verified Solana chain tip slot.
///
/// Production signers MUST supply an authoritative slot feed (e.g., confirmed RPC / consensus
/// header tracker) so callers can never fast-forward `current_slot` to reset epoch or velocity caps.
pub trait SlotSource: Send + Sync {
    fn current_slot(&self) -> Result<u64, SolanaVaultError>;
}

/// Broker-trusted source of verified oracle reference prices for the vault's tracked assets.
///
/// Production signers MUST obtain oracle prices from an authenticated oracle feed rather than
/// trusting caller-supplied `EvaluationContext::oracle_prices` (preventing uniform price-scaling
/// spend-cap bypasses).
pub trait OraclePriceSource: Send + Sync {
    fn oracle_prices(&self, slot: u64) -> Result<[u64; MAX_ASSETS], SolanaVaultError>;
}

/// Closure-backed [`SlotSource`] adapter.
pub struct FnSlotSource<F>(F);

impl<F> FnSlotSource<F>
where
    F: Fn() -> Result<u64, SolanaVaultError> + Send + Sync,
{
    pub fn new(f: F) -> Self {
        Self(f)
    }
}

impl<F> SlotSource for FnSlotSource<F>
where
    F: Fn() -> Result<u64, SolanaVaultError> + Send + Sync,
{
    fn current_slot(&self) -> Result<u64, SolanaVaultError> {
        (self.0)()
    }
}

/// Atomic in-memory [`SlotSource`] convenient for advancing trusted slot tips in tests or harnesses.
pub struct AtomicSlotSource(AtomicU64);

impl AtomicSlotSource {
    pub fn new(initial_slot: u64) -> Self {
        Self(AtomicU64::new(initial_slot))
    }

    pub fn set(&self, slot: u64) {
        self.0.store(slot, Ordering::SeqCst);
    }

    pub fn get(&self) -> u64 {
        self.0.load(Ordering::SeqCst)
    }
}

impl SlotSource for AtomicSlotSource {
    fn current_slot(&self) -> Result<u64, SolanaVaultError> {
        Ok(self.0.load(Ordering::SeqCst))
    }
}

/// Closure-backed [`OraclePriceSource`] adapter.
pub struct FnOraclePriceSource<F>(F);

impl<F> FnOraclePriceSource<F>
where
    F: Fn(u64) -> Result<[u64; MAX_ASSETS], SolanaVaultError> + Send + Sync,
{
    pub fn new(f: F) -> Self {
        Self(f)
    }
}

impl<F> OraclePriceSource for FnOraclePriceSource<F>
where
    F: Fn(u64) -> Result<[u64; MAX_ASSETS], SolanaVaultError> + Send + Sync,
{
    fn oracle_prices(&self, slot: u64) -> Result<[u64; MAX_ASSETS], SolanaVaultError> {
        (self.0)(slot)
    }
}

/// Static oracle price vector [`OraclePriceSource`] (for deterministic tests and pinned feeds).
pub struct StaticOraclePriceSource([u64; MAX_ASSETS]);

impl StaticOraclePriceSource {
    pub fn new(prices: [u64; MAX_ASSETS]) -> Self {
        Self(prices)
    }
}

impl OraclePriceSource for StaticOraclePriceSource {
    fn oracle_prices(&self, _slot: u64) -> Result<[u64; MAX_ASSETS], SolanaVaultError> {
        Ok(self.0)
    }
}

/// Broker-verified on-chain Solana vault balance snapshot at a specific slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RpcAccountSnapshot {
    pub slot: u64,
    pub vault_id: [u8; 32],
    pub balances: [u64; MAX_ASSETS],
}

/// Broker-trusted source of verified on-chain vault balances.
///
/// Production signers MUST read confirmed on-chain vault token accounts rather than trusting
/// caller-supplied `EvaluationContext::pre_balances` (preventing fabricated pre-balances and
/// high-water mark ratchet denial-of-service attacks).
pub trait VaultBalanceOracle: Send + Sync {
    fn vault_balances(
        &self,
        vault_id: &[u8; 32],
        slot: u64,
    ) -> Result<RpcAccountSnapshot, SolanaVaultError>;
}

/// Closure-backed [`VaultBalanceOracle`] adapter.
pub struct FnVaultBalanceOracle<F>(F);

impl<F> FnVaultBalanceOracle<F>
where
    F: Fn(&[u8; 32], u64) -> Result<RpcAccountSnapshot, SolanaVaultError> + Send + Sync,
{
    pub fn new(f: F) -> Self {
        Self(f)
    }
}

impl<F> VaultBalanceOracle for FnVaultBalanceOracle<F>
where
    F: Fn(&[u8; 32], u64) -> Result<RpcAccountSnapshot, SolanaVaultError> + Send + Sync,
{
    fn vault_balances(
        &self,
        vault_id: &[u8; 32],
        slot: u64,
    ) -> Result<RpcAccountSnapshot, SolanaVaultError> {
        (self.0)(vault_id, slot)
    }
}

/// Mutable in-memory [`VaultBalanceOracle`] backed by an [`RwLock`] so tests and harnesses can
/// update settled on-chain vault balances cleanly across swaps.
#[derive(Debug)]
pub struct StaticVaultBalanceOracle {
    balances: RwLock<[u64; MAX_ASSETS]>,
}

impl StaticVaultBalanceOracle {
    pub fn new(balances: [u64; MAX_ASSETS]) -> Self {
        Self {
            balances: RwLock::new(balances),
        }
    }

    pub fn set(&self, balances: [u64; MAX_ASSETS]) {
        let mut guard = self.balances.write().unwrap_or_else(|e| e.into_inner());
        *guard = balances;
    }

    pub fn get(&self) -> [u64; MAX_ASSETS] {
        *self.balances.read().unwrap_or_else(|e| e.into_inner())
    }
}

impl VaultBalanceOracle for StaticVaultBalanceOracle {
    fn vault_balances(
        &self,
        vault_id: &[u8; 32],
        slot: u64,
    ) -> Result<RpcAccountSnapshot, SolanaVaultError> {
        Ok(RpcAccountSnapshot {
            slot,
            vault_id: *vault_id,
            balances: self.get(),
        })
    }
}

/// External monotonic anti-rollback seal store for persisted [`PolicyEngine`] snapshots.
pub trait MonotonicSeal: Send + Sync {
    fn read_seal(&self, vault_id: &[u8; 32]) -> Result<Option<StateSeal>, SolanaVaultError>;
    fn advance_seal(&self, vault_id: &[u8; 32], seal: StateSeal) -> Result<(), SolanaVaultError>;
}

fn validate_seal_transition(prev: &StateSeal, next: &StateSeal) -> Result<bool, SolanaVaultError> {
    if next == prev {
        return Ok(false);
    }
    if next.generation < prev.generation
        || next.last_nonce < prev.last_nonce
        || next.last_slot < prev.last_slot
        || next.policy_version < prev.policy_version
    {
        return Err(PolicyError::SnapshotRollbackDetected {
            snapshot_generation: next.generation,
            sealed_generation: prev.generation,
            snapshot_nonce: next.last_nonce,
            sealed_nonce: prev.last_nonce,
            snapshot_slot: next.last_slot,
            sealed_slot: prev.last_slot,
        }
        .into());
    }
    if next.generation == prev.generation {
        return Err(PolicyError::SnapshotDigestMismatch.into());
    }
    Ok(true)
}

/// Process-local in-memory [`MonotonicSeal`] rejecting regressed or conflicting same-generation
/// advances.
#[derive(Debug, Default)]
pub struct InMemoryMonotonicSeal {
    seals: Mutex<BTreeMap<[u8; 32], StateSeal>>,
}

impl InMemoryMonotonicSeal {
    pub fn new() -> Self {
        Self::default()
    }
}

impl MonotonicSeal for InMemoryMonotonicSeal {
    fn read_seal(&self, vault_id: &[u8; 32]) -> Result<Option<StateSeal>, SolanaVaultError> {
        let map = self.seals.lock().unwrap_or_else(|e| e.into_inner());
        Ok(map.get(vault_id).copied())
    }

    fn advance_seal(&self, vault_id: &[u8; 32], seal: StateSeal) -> Result<(), SolanaVaultError> {
        let mut map = self.seals.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(prev) = map.get(vault_id) {
            if !validate_seal_transition(prev, &seal)? {
                return Ok(());
            }
        }
        map.insert(*vault_id, seal);
        Ok(())
    }
}

/// MAC-authenticated append-only [`MonotonicSeal`] log file protected by an exclusive
/// non-blocking OS `flock` (`LOCK_EX | LOCK_NB`), `O_APPEND`, `sync_data`, and parent directory
/// `fsync`.
///
/// Every record is fixed-size (`136` bytes):
/// `magic(8="KGSEAL01") || vault_id(32) || generation(8) || last_nonce(8) || last_slot(8) ||
///  policy_version(8) || snapshot_digest(32) || mac(32)`.
/// Opening or reading replays the entire log, verifying every keyed BLAKE3 MAC and strict
/// monotonic progression per vault, failing closed on corruption, truncation, or regression.
/// Advancing appends one record to the state last verified, and replays the log first only when the
/// file is not the length this holder of the lock left it.
pub struct AppendOnlyFileSeal {
    path: PathBuf,
    mac_key: SecretBytes,
    log: Mutex<SealLog>,
}

/// The open log and what its first `len` bytes say.
struct SealLog {
    file: File,
    latest: BTreeMap<[u8; 32], StateSeal>,
    len: u64,
}

impl SealLog {
    fn replay(&mut self, mac_key: &SecretBytes) -> Result<(), SolanaVaultError> {
        (self.latest, self.len) = replay_seal_file(&mut self.file, mac_key)?;
        Ok(())
    }
}

impl fmt::Debug for AppendOnlyFileSeal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AppendOnlyFileSeal")
            .field("path", &self.path)
            .field("mac_key", &self.mac_key)
            .finish()
    }
}

impl Drop for AppendOnlyFileSeal {
    fn drop(&mut self) {
        let log = self.log.get_mut().unwrap_or_else(|e| e.into_inner());
        while let Err(rustix::io::Errno::INTR) =
            rustix::fs::flock(&log.file, rustix::fs::FlockOperation::Unlock)
        {}
    }
}

impl AppendOnlyFileSeal {
    /// Open or create a MAC-authenticated append-only seal log at `path`, acquiring an exclusive
    /// non-blocking OS `flock` and replaying all existing records to verify integrity and
    /// monotonicity before returning.
    pub fn open(path: impl AsRef<Path>, auth_key: &[u8; 32]) -> Result<Self, SolanaVaultError> {
        let path = path.as_ref().to_path_buf();
        let mut file = std::fs::OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(&path)
            .map_err(|e| SolanaVaultError::MonotonicSealFailed(e.to_string()))?;
        let meta = file
            .metadata()
            .map_err(|e| SolanaVaultError::MonotonicSealFailed(e.to_string()))?;
        if !meta.is_file() {
            return Err(SolanaVaultError::MonotonicSealFailed(format!(
                "seal log {} is not a regular file",
                path.display()
            )));
        }
        loop {
            match rustix::fs::flock(&file, rustix::fs::FlockOperation::NonBlockingLockExclusive) {
                Ok(()) => break,
                Err(rustix::io::Errno::INTR) => continue,
                Err(rustix::io::Errno::WOULDBLOCK) => {
                    return Err(SolanaVaultError::MonotonicSealFailed(format!(
                        "seal log {} is already exclusively locked by another signer",
                        path.display()
                    )));
                }
                Err(e) => {
                    return Err(SolanaVaultError::MonotonicSealFailed(format!(
                        "flock failed on {}: {e}",
                        path.display()
                    )));
                }
            }
        }
        let mut derived = blake3::derive_key(SEAL_LOG_MAC_KEY_DOMAIN, auth_key);
        let mac_key = SecretBytes::new(derived.to_vec());
        derived.zeroize();

        // Replay and verify the entire log on open so any corruption/truncation/regression
        // fails closed immediately.
        let (latest, len) = replay_seal_file(&mut file, &mac_key)?;
        sync_parent(&path).map_err(|e| SolanaVaultError::MonotonicSealFailed(e.to_string()))?;

        Ok(Self {
            path,
            mac_key,
            log: Mutex::new(SealLog { file, latest, len }),
        })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl MonotonicSeal for AppendOnlyFileSeal {
    fn read_seal(&self, vault_id: &[u8; 32]) -> Result<Option<StateSeal>, SolanaVaultError> {
        let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
        log.replay(&self.mac_key)?;
        Ok(log.latest.get(vault_id).copied())
    }

    fn advance_seal(&self, vault_id: &[u8; 32], seal: StateSeal) -> Result<(), SolanaVaultError> {
        let io = |e: std::io::Error| SolanaVaultError::MonotonicSealFailed(e.to_string());
        let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
        if log.file.metadata().map_err(io)?.len() != log.len {
            log.replay(&self.mac_key)?;
        }
        if let Some(prev) = log.latest.get(vault_id) {
            if !validate_seal_transition(prev, &seal)? {
                return Ok(());
            }
        }
        let record = encode_seal_record(vault_id, &seal, &self.mac_key);
        log.file.write_all(&record).map_err(io)?;
        log.file.sync_data().map_err(io)?;
        sync_parent(&self.path).map_err(io)?;
        log.latest.insert(*vault_id, seal);
        log.len += SEAL_RECORD_LEN as u64;
        Ok(())
    }
}

fn encode_seal_record(
    vault_id: &[u8; 32],
    seal: &StateSeal,
    mac_key: &SecretBytes,
) -> [u8; SEAL_RECORD_LEN] {
    let mut rec = [0u8; SEAL_RECORD_LEN];
    rec[0..8].copy_from_slice(&SEAL_RECORD_MAGIC);
    rec[8..40].copy_from_slice(vault_id);
    rec[40..48].copy_from_slice(&seal.generation.to_le_bytes());
    rec[48..56].copy_from_slice(&seal.last_nonce.to_le_bytes());
    rec[56..64].copy_from_slice(&seal.last_slot.to_le_bytes());
    rec[64..72].copy_from_slice(&seal.policy_version.to_le_bytes());
    rec[72..104].copy_from_slice(&seal.snapshot_digest);
    let mut key_arr = [0u8; 32];
    key_arr.copy_from_slice(mac_key.expose());
    let mac = blake3::keyed_hash(&key_arr, &rec[0..104]);
    key_arr.zeroize();
    rec[104..136].copy_from_slice(mac.as_bytes());
    rec
}

fn replay_seal_file(
    file: &mut File,
    mac_key: &SecretBytes,
) -> Result<(BTreeMap<[u8; 32], StateSeal>, u64), SolanaVaultError> {
    let mut key_arr = [0u8; 32];
    key_arr.copy_from_slice(mac_key.expose());
    let res = replay_seal_file_with_key(file, &key_arr);
    key_arr.zeroize();
    res
}

fn replay_seal_file_with_key(
    file: &mut File,
    mac_key: &[u8; 32],
) -> Result<(BTreeMap<[u8; 32], StateSeal>, u64), SolanaVaultError> {
    file.seek(SeekFrom::Start(0))
        .map_err(|e| SolanaVaultError::MonotonicSealFailed(e.to_string()))?;
    let mut buf = Vec::new();
    file.read_to_end(&mut buf)
        .map_err(|e| SolanaVaultError::MonotonicSealFailed(e.to_string()))?;
    if buf.len() % SEAL_RECORD_LEN != 0 {
        return Err(SolanaVaultError::MonotonicSealFailed(format!(
            "truncated or misaligned seal log ({} bytes, record size {SEAL_RECORD_LEN})",
            buf.len()
        )));
    }
    let mut latest: BTreeMap<[u8; 32], StateSeal> = BTreeMap::new();
    for (idx, chunk) in buf.chunks_exact(SEAL_RECORD_LEN).enumerate() {
        if chunk[0..8] != SEAL_RECORD_MAGIC {
            return Err(SolanaVaultError::MonotonicSealFailed(format!(
                "invalid magic in seal record {idx}"
            )));
        }
        let expected_mac = blake3::keyed_hash(mac_key, &chunk[0..104]);
        let mut diff = 0u8;
        for (a, b) in expected_mac.as_bytes().iter().zip(chunk[104..136].iter()) {
            diff |= a ^ b;
        }
        if diff != 0 {
            return Err(SolanaVaultError::MonotonicSealFailed(format!(
                "MAC verification failed at seal record {idx}"
            )));
        }
        let vault_id: [u8; 32] = chunk[8..40].try_into().unwrap();
        let seal = StateSeal {
            generation: u64::from_le_bytes(chunk[40..48].try_into().unwrap()),
            last_nonce: u64::from_le_bytes(chunk[48..56].try_into().unwrap()),
            last_slot: u64::from_le_bytes(chunk[56..64].try_into().unwrap()),
            policy_version: u64::from_le_bytes(chunk[64..72].try_into().unwrap()),
            snapshot_digest: chunk[72..104].try_into().unwrap(),
        };
        if let Some(prev) = latest.get(&vault_id) {
            if seal.generation <= prev.generation
                || seal.last_nonce < prev.last_nonce
                || seal.last_slot < prev.last_slot
                || seal.policy_version < prev.policy_version
            {
                return Err(SolanaVaultError::MonotonicSealFailed(format!(
                    "non-monotonic seal progression at record {idx}"
                )));
            }
        }
        latest.insert(vault_id, seal);
    }
    Ok((latest, buf.len() as u64))
}

#[cfg(test)]
mod seal_log_tests {
    use super::*;

    fn seal(generation: u64) -> StateSeal {
        StateSeal {
            generation,
            last_nonce: generation,
            last_slot: generation,
            policy_version: 1,
            snapshot_digest: [generation as u8; 32],
        }
    }

    /// Records appended without a replay read back, also after reopening, and a log that changed
    /// length under its holder is replayed before the next record.
    #[test]
    fn advances_append_to_the_verified_log_and_notice_a_changed_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("state.seal");
        let vault = [7u8; 32];
        let log = AppendOnlyFileSeal::open(&path, &[1; 32]).unwrap();
        for g in 1..=5 {
            log.advance_seal(&vault, seal(g)).unwrap();
        }
        log.advance_seal(&vault, seal(5)).unwrap();
        assert!(log.advance_seal(&vault, seal(4)).is_err());
        assert_eq!(std::fs::metadata(&path).unwrap().len(), 5 * SEAL_RECORD_LEN as u64);
        assert_eq!(log.read_seal(&vault).unwrap(), Some(seal(5)));
        drop(log);

        let log = AppendOnlyFileSeal::open(&path, &[1; 32]).unwrap();
        assert_eq!(log.read_seal(&vault).unwrap(), Some(seal(5)));
        let mut other = std::fs::OpenOptions::new().append(true).open(&path).unwrap();
        other.write_all(&[0u8; SEAL_RECORD_LEN]).unwrap();
        assert!(log.advance_seal(&vault, seal(6)).is_err());
    }
}

fn sidecar_seal_path(state_path: &Path) -> PathBuf {
    let mut os = state_path.as_os_str().to_os_string();
    os.push(".seal");
    PathBuf::from(os)
}

/// Error returned by [`SolanaVaultSigner`] and broker Solana vault hooks.
#[derive(Debug, Error)]
pub enum SolanaVaultError {
    #[error("broker Ed25519 seed must be exactly 32 bytes (got {0})")]
    InvalidKeySeedLength(usize),
    #[error("policy broker_pubkey does not match custody keypair public key")]
    BrokerPubkeyMismatch,
    #[error("unknown Solana vault id {0}")]
    UnknownVault(String),
    #[error("Solana vault id {0} is already registered")]
    VaultAlreadyRegistered(String),
    #[error("action schema rejected: {0}")]
    Schema(#[from] SchemaError),
    #[error("policy rejected action: {0}")]
    Policy(#[from] PolicyError),
    #[error("audit-before-effect failed (refusing to sign): {0}")]
    AuditFailed(String),
    #[error("trusted slot source unavailable: {0}")]
    SlotSourceFailed(String),
    #[error("trusted oracle price source unavailable: {0}")]
    OracleSourceFailed(String),
    #[error("trusted vault balance oracle unavailable: {0}")]
    BalanceOracleFailed(String),
    #[error("monotonic state seal error: {0}")]
    MonotonicSealFailed(String),
    #[error("policy state persistence I/O error: {0}")]
    PersistenceFailed(String),
    #[error("broker Ed25519 signature verification failed")]
    InvalidBrokerSignature,
    #[error("internal Ed25519 signing error")]
    CryptoFailure,
}

/// Output of a successful broker admission & non-possession Ed25519 signature.
///
/// `instruction_data` holds the canonical `ExecuteTypedActionWire` bytes
/// (leading `IX_EXECUTE_TYPED_ACTION` opcode + typed action fields + market
/// snapshot + position-limit headrooms), `signing_digest` is the domain-separated
/// [`broker_action_signing_digest`] binding `(program_id, vault_id, cluster_id, policy_hash,
/// current_slot, derived_epoch, oracle_prices_commitment, instruction_data, action,
/// position_check, receipt)`, and `signature` is the broker's Ed25519 signature over `signing_digest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedVaultAction {
    pub program_id: [u8; 32],
    pub vault_id: [u8; 32],
    pub cluster_id: [u8; 32],
    pub broker_pubkey: [u8; 32],
    pub action: AgentVaultAction,
    pub pool_id: Option<[u8; 32]>,
    pub pre_balances: [u64; MAX_ASSETS],
    pub oracle_prices: [u64; MAX_ASSETS],
    pub executed_amount_out: u64,
    pub position_check: PositionCheckResult,
    pub receipt: PolicyAdmissionReceipt,
    /// Canonical `ExecuteTypedActionWire` bytes covered by `signing_digest`.
    pub instruction_data: Vec<u8>,
    /// Domain-separated [`broker_action_signing_digest`] signed by the broker.
    pub signing_digest: [u8; 32],
    /// Broker Ed25519 signature over `signing_digest`.
    pub signature: [u8; 64],
}

impl SignedVaultAction {
    /// Independently recompute and verify the admission receipt digest from its fields,
    /// reconstruct the canonical `ExecuteTypedActionWire` payload and domain-separated
    /// [`broker_action_signing_digest`], verify exact equality with `self.instruction_data` and
    /// `self.signing_digest`, and verify the broker's Ed25519 signature over `self.signing_digest`.
    pub fn verify_signature(&self) -> Result<(), SolanaVaultError> {
        if self.receipt.vault_id != self.vault_id || self.receipt.cluster_id != self.cluster_id {
            return Err(SolanaVaultError::InvalidBrokerSignature);
        }
        // Recompute receipt digest from fields so post-signing field mutation is always rejected.
        self.receipt
            .verify_digest()
            .map_err(|_| SolanaVaultError::InvalidBrokerSignature)?;
        if self.receipt.action_hash != self.action.action_digest()
            || self.receipt.position_check_hash != self.position_check.digest()
            || self.receipt.oracle_prices_commitment
                != compute_oracle_prices_commitment(&self.oracle_prices)
        {
            return Err(SolanaVaultError::InvalidBrokerSignature);
        }
        let expected_wire = ExecuteTypedActionWire::from_action_parts(
            self.action,
            self.pool_id,
            self.pre_balances,
            self.oracle_prices,
            self.executed_amount_out,
            self.position_check.headrooms.clone(),
        );
        let expected_bytes = expected_wire.encode()?;
        if expected_bytes != self.instruction_data {
            return Err(SolanaVaultError::InvalidBrokerSignature);
        }
        let expected_digest = broker_action_signing_digest(
            &self.program_id,
            &self.vault_id,
            &self.receipt.policy_hash,
            &self.instruction_data,
            &self.action,
            &self.position_check,
            &self.receipt,
        );
        if expected_digest != self.signing_digest {
            return Err(SolanaVaultError::InvalidBrokerSignature);
        }
        let pk = signature::UnparsedPublicKey::new(&signature::ED25519, &self.broker_pubkey);
        pk.verify(&self.signing_digest, &self.signature)
            .map_err(|_| SolanaVaultError::InvalidBrokerSignature)
    }

    /// Verify domain binding (`program_id`, `vault_id`, `cluster_id`, `policy_hash`), receipt
    /// integrity, and the broker's Ed25519 signature over `signing_digest`.
    pub fn verify_for_vault(
        &self,
        expected_program_id: &[u8; 32],
        expected_vault_id: &[u8; 32],
        expected_cluster_id: &[u8; 32],
        expected_policy_hash: &[u8; 32],
    ) -> Result<(), SolanaVaultError> {
        if &self.program_id != expected_program_id
            || &self.vault_id != expected_vault_id
            || &self.cluster_id != expected_cluster_id
            || &self.receipt.policy_hash != expected_policy_hash
        {
            return Err(SolanaVaultError::InvalidBrokerSignature);
        }
        self.verify_signature()
    }
}

/// Isolated non-possession Solana vault signer owned by `keygate-broker`.
///
/// The raw 32-byte Ed25519 seed lives strictly inside [`SecretBytes`] (zeroized
/// on drop, redacted `Debug`, no getter). [`SlotSource`], [`OraclePriceSource`],
/// and [`VaultBalanceOracle`] are all mandatory so callers can never forge slots,
/// oracle prices, or pre-trade balances to bypass spend caps or ratchet HWM.
pub struct SolanaVaultSigner {
    broker_seed: SecretBytes,
    broker_pubkey: [u8; 32],
    program_id: [u8; 32],
    vault_id: [u8; 32],
    cluster_id: [u8; 32],
    engine: Mutex<PolicyEngine>,
    slot_source: Arc<dyn SlotSource>,
    oracle_source: Arc<dyn OraclePriceSource>,
    balance_oracle: Arc<dyn VaultBalanceOracle>,
    state_path: Option<PathBuf>,
    monotonic_seal: Option<Arc<dyn MonotonicSeal>>,
}

impl fmt::Debug for SolanaVaultSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SolanaVaultSigner")
            .field("program_id", &hex::encode(self.program_id))
            .field("vault_id", &hex::encode(self.vault_id))
            .field("cluster_id", &hex::encode(self.cluster_id))
            .field("broker_pubkey", &hex::encode(self.broker_pubkey))
            .field("broker_seed", &self.broker_seed)
            .finish()
    }
}

impl SolanaVaultSigner {
    fn validate_key_and_policy(
        broker_seed: &SecretBytes,
        signed_policy: &SignedVaultPolicy,
    ) -> Result<[u8; 32], SolanaVaultError> {
        if broker_seed.len() != 32 {
            return Err(SolanaVaultError::InvalidKeySeedLength(broker_seed.len()));
        }
        let kp = Ed25519KeyPair::from_seed_unchecked(broker_seed.expose())
            .map_err(|_| SolanaVaultError::CryptoFailure)?;
        let broker_pubkey: [u8; 32] = kp
            .public_key()
            .as_ref()
            .try_into()
            .map_err(|_| SolanaVaultError::CryptoFailure)?;
        if signed_policy.policy.broker_pubkey != broker_pubkey {
            return Err(SolanaVaultError::BrokerPubkeyMismatch);
        }
        Ok(broker_pubkey)
    }

    fn state_auth_key(broker_seed: &SecretBytes) -> [u8; 32] {
        blake3::derive_key(STATE_MAC_KEY_DOMAIN, broker_seed.expose())
    }

    /// Construct a new isolated signer from a 32-byte Ed25519 seed wrapped in [`SecretBytes`],
    /// an owner-signed [`SignedVaultPolicy`], and mandatory broker-trusted [`SlotSource`],
    /// [`OraclePriceSource`], and [`VaultBalanceOracle`] providers.
    pub fn new(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        initial_high_water_mark_usd: u64,
        initial_epoch: u64,
        slot_source: Arc<dyn SlotSource>,
        oracle_source: Arc<dyn OraclePriceSource>,
        balance_oracle: Arc<dyn VaultBalanceOracle>,
    ) -> Result<Self, SolanaVaultError> {
        let broker_pubkey = Self::validate_key_and_policy(&broker_seed, &signed_policy)?;
        let program_id = signed_policy.policy.program_id;
        let vault_id = signed_policy.policy.vault_id;
        let cluster_id = signed_policy.policy.cluster_id;
        let engine = PolicyEngine::new(signed_policy, initial_high_water_mark_usd, initial_epoch)?;
        Ok(Self {
            broker_seed,
            broker_pubkey,
            program_id,
            vault_id,
            cluster_id,
            engine: Mutex::new(engine),
            slot_source,
            oracle_source,
            balance_oracle,
            state_path: None,
            monotonic_seal: None,
        })
    }

    /// Restore an isolated signer from canonical MAC-authenticated persisted [`PolicyEngine`]
    /// bytes exported by [`Self::export_persisted_state`] (preserving monotonic generation,
    /// nonces, epoch spend, sliding window, high-water mark, and paused status across restarts).
    pub fn from_persisted_state(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        persisted_bytes: &[u8],
        slot_source: Arc<dyn SlotSource>,
        oracle_source: Arc<dyn OraclePriceSource>,
        balance_oracle: Arc<dyn VaultBalanceOracle>,
    ) -> Result<Self, SolanaVaultError> {
        let broker_pubkey = Self::validate_key_and_policy(&broker_seed, &signed_policy)?;
        let program_id = signed_policy.policy.program_id;
        let vault_id = signed_policy.policy.vault_id;
        let cluster_id = signed_policy.policy.cluster_id;
        let mut auth_key = Self::state_auth_key(&broker_seed);
        let engine_res =
            PolicyEngine::from_persisted_bytes(persisted_bytes, signed_policy, &auth_key);
        auth_key.zeroize();
        let engine = engine_res?;
        Ok(Self {
            broker_seed,
            broker_pubkey,
            program_id,
            vault_id,
            cluster_id,
            engine: Mutex::new(engine),
            slot_source,
            oracle_source,
            balance_oracle,
            state_path: None,
            monotonic_seal: None,
        })
    }

    /// Restore an isolated signer from persisted state bytes and verify/bind it against an
    /// external [`MonotonicSeal`] backend (e.g. Keychain, HSM, or [`InMemoryMonotonicSeal`]).
    pub fn from_persisted_state_with_seal(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        persisted_bytes: &[u8],
        slot_source: Arc<dyn SlotSource>,
        oracle_source: Arc<dyn OraclePriceSource>,
        balance_oracle: Arc<dyn VaultBalanceOracle>,
        seal: Arc<dyn MonotonicSeal>,
    ) -> Result<Self, SolanaVaultError> {
        let signer = Self::from_persisted_state(
            broker_seed,
            signed_policy,
            persisted_bytes,
            slot_source,
            oracle_source,
            balance_oracle,
        )?;
        signer.with_monotonic_seal(seal)
    }

    /// Attach a [`MonotonicSeal`] backend, verifying the signer's current persisted snapshot
    /// against any existing seal for this vault and advancing the seal to the current state.
    pub fn with_monotonic_seal(
        mut self,
        seal: Arc<dyn MonotonicSeal>,
    ) -> Result<Self, SolanaVaultError> {
        let mut auth_key = Self::state_auth_key(&self.broker_seed);
        let current_seal = {
            let engine = self.engine.lock().unwrap_or_else(|e| e.into_inner());
            let bytes = engine.to_persisted_bytes(&auth_key);
            auth_key.zeroize();
            if let Some(sealed) = seal.read_seal(&self.vault_id)? {
                engine.verify_against_seal(&bytes, &sealed)?;
            }
            engine.state_seal(&bytes)
        };
        seal.advance_seal(&self.vault_id, current_seal)?;
        self.monotonic_seal = Some(seal);
        Ok(self)
    }

    /// Attach a durable state file path so every committed action, policy update, and verified
    /// settlement is atomically persisted (`write temp + sync + rename + parent dir fsync`) and
    /// sealed before releasing a signature or returning `Ok`.
    ///
    /// Automatically attaches a sidecar [`AppendOnlyFileSeal`] at `<path>.seal` if no custom
    /// [`MonotonicSeal`] is already attached.
    pub fn with_state_path(mut self, path: impl Into<PathBuf>) -> Result<Self, SolanaVaultError> {
        let p = path.into();
        let mut auth_key = Self::state_auth_key(&self.broker_seed);
        let seal = match self.monotonic_seal.take() {
            Some(existing) => existing,
            None => match AppendOnlyFileSeal::open(sidecar_seal_path(&p), &auth_key) {
                Ok(s) => Arc::new(s),
                Err(e) => {
                    auth_key.zeroize();
                    return Err(e);
                }
            },
        };
        let (bytes, current_seal) = {
            let engine = self.engine.lock().unwrap_or_else(|e| e.into_inner());
            let bytes = engine.to_persisted_bytes(&auth_key);
            auth_key.zeroize();
            if let Some(sealed) = seal.read_seal(&self.vault_id)? {
                engine.verify_against_seal(&bytes, &sealed)?;
            }
            let current_seal = engine.state_seal(&bytes);
            (bytes, current_seal)
        };
        write_atomic_state(&p, &bytes)?;
        seal.advance_seal(&self.vault_id, current_seal)?;
        self.state_path = Some(p);
        self.monotonic_seal = Some(seal);
        Ok(self)
    }

    /// Reload a signer from an on-disk persisted state file previously written via
    /// [`Self::with_state_path`], automatically attaching its sidecar [`AppendOnlyFileSeal`] at
    /// `<path>.seal` and enforcing anti-rollback verification on reload.
    pub fn open_persisted_file(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        path: impl AsRef<Path>,
        slot_source: Arc<dyn SlotSource>,
        oracle_source: Arc<dyn OraclePriceSource>,
        balance_oracle: Arc<dyn VaultBalanceOracle>,
    ) -> Result<Self, SolanaVaultError> {
        Self::validate_key_and_policy(&broker_seed, &signed_policy)?;
        let p = path.as_ref().to_path_buf();
        let bytes = read_state_nofollow(&p)?;
        let mut auth_key = Self::state_auth_key(&broker_seed);
        let seal_res = AppendOnlyFileSeal::open(sidecar_seal_path(&p), &auth_key);
        auth_key.zeroize();
        let seal: Arc<dyn MonotonicSeal> = Arc::new(seal_res?);
        let mut signer = Self::from_persisted_state_with_seal(
            broker_seed,
            signed_policy,
            &bytes,
            slot_source,
            oracle_source,
            balance_oracle,
            seal,
        )?;
        signer.state_path = Some(p);
        Ok(signer)
    }

    /// Reload a signer from an on-disk persisted state file while verifying and binding against
    /// a caller-supplied [`MonotonicSeal`] backend.
    pub fn open_persisted_file_with_seal(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        path: impl AsRef<Path>,
        slot_source: Arc<dyn SlotSource>,
        oracle_source: Arc<dyn OraclePriceSource>,
        balance_oracle: Arc<dyn VaultBalanceOracle>,
        seal: Arc<dyn MonotonicSeal>,
    ) -> Result<Self, SolanaVaultError> {
        let p = path.as_ref().to_path_buf();
        let bytes = read_state_nofollow(&p)?;
        let mut signer = Self::from_persisted_state_with_seal(
            broker_seed,
            signed_policy,
            &bytes,
            slot_source,
            oracle_source,
            balance_oracle,
            seal,
        )?;
        signer.state_path = Some(p);
        Ok(signer)
    }

    fn persist_and_seal(&self, next_engine: &PolicyEngine) -> Result<(), SolanaVaultError> {
        if self.state_path.is_none() && self.monotonic_seal.is_none() {
            return Ok(());
        }
        let mut auth_key = Self::state_auth_key(&self.broker_seed);
        let bytes = next_engine.to_persisted_bytes(&auth_key);
        auth_key.zeroize();
        if let Some(ref path) = self.state_path {
            write_atomic_state(path, &bytes)?;
        }
        if let Some(ref seal) = self.monotonic_seal {
            seal.advance_seal(&self.vault_id, next_engine.state_seal(&bytes))?;
        }
        Ok(())
    }

    /// Export the signer's current [`PolicyEngine`] state as canonical MAC-authenticated bytes.
    pub fn export_persisted_state(&self) -> Vec<u8> {
        let mut auth_key = Self::state_auth_key(&self.broker_seed);
        let bytes = self
            .engine
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .to_persisted_bytes(&auth_key);
        auth_key.zeroize();
        bytes
    }

    /// Public key of the isolated broker signer (safe to share with Solana and agents).
    pub fn public_key(&self) -> [u8; 32] {
        self.broker_pubkey
    }

    /// Target Solana program identifier bound to this signer.
    pub fn program_id(&self) -> [u8; 32] {
        self.program_id
    }

    /// Vault PDA identifier bound to this signer.
    pub fn vault_id(&self) -> [u8; 32] {
        self.vault_id
    }

    /// Solana cluster / genesis hash bound to this signer.
    pub fn cluster_id(&self) -> [u8; 32] {
        self.cluster_id
    }

    /// Current policy signing digest committed by this signer.
    pub fn policy_hash(&self) -> [u8; 32] {
        self.engine
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .policy_hash()
    }

    /// Current monotonic nonce committed by this signer.
    pub fn last_nonce(&self) -> u64 {
        self.engine
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .last_nonce()
    }

    /// Current monotonic state generation committed by this signer.
    pub fn state_generation(&self) -> u64 {
        self.engine
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .state_generation()
    }

    /// Current monotonically ratcheted high-water mark in USD-micros.
    pub fn high_water_mark_usd(&self) -> u64 {
        self.engine
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .high_water_mark_usd()
    }

    /// Synchronize the policy engine's high-water mark from broker-verified settled on-chain
    /// balances and trusted oracle prices, durably persisting state and advancing any attached
    /// [`MonotonicSeal`] before returning the updated high-water mark.
    pub fn sync_verified_balances(&self) -> Result<u64, SolanaVaultError> {
        let trusted_slot = self.slot_source.current_slot()?;
        let trusted_prices = self.oracle_source.oracle_prices(trusted_slot)?;
        let snapshot = self
            .balance_oracle
            .vault_balances(&self.vault_id, trusted_slot)?;
        if snapshot.vault_id != self.vault_id {
            return Err(PolicyError::UntrustedVaultSnapshot {
                reason: "snapshot vault_id mismatch",
            }
            .into());
        }
        if snapshot.slot > trusted_slot {
            return Err(PolicyError::UntrustedVaultSnapshot {
                reason: "snapshot slot exceeds trusted slot",
            }
            .into());
        }

        let mut engine = self.engine.lock().unwrap_or_else(|e| e.into_inner());
        let mut next_engine = engine.clone();
        let prev_generation = next_engine.state_generation();
        let updated_hwm =
            next_engine.record_verified_settlement(&snapshot.balances, &trusted_prices)?;
        if next_engine.state_generation() != prev_generation {
            self.persist_and_seal(&next_engine)?;
            *engine = next_engine;
        }
        Ok(updated_hwm)
    }

    /// Apply an owner-signed policy update after verifying the owner's Ed25519
    /// signature and broker public key binding.
    pub fn update_policy(
        &self,
        next: SignedVaultPolicy,
        audit: Option<(&AuditLog, Option<u32>)>,
    ) -> Result<(), SolanaVaultError> {
        if next.policy.broker_pubkey != self.broker_pubkey {
            return Err(SolanaVaultError::BrokerPubkeyMismatch);
        }
        let mut engine = self.engine.lock().unwrap_or_else(|e| e.into_inner());
        next.verify()?;
        if next.policy.program_id != self.program_id
            || next.policy.vault_id != self.vault_id
            || next.policy.cluster_id != self.cluster_id
            || next.policy.owner_pubkey != engine.policy().owner_pubkey
        {
            return Err(PolicyError::PolicyIdentityMismatch.into());
        }
        if next.policy.policy_version <= engine.policy().policy_version {
            return Err(PolicyError::StalePolicyVersion {
                got: next.policy.policy_version,
                current: engine.policy().policy_version,
            }
            .into());
        }
        if let Some((log, uid)) = audit {
            let target = hex::encode(self.vault_id);
            let detail = format!("policy_version={}", next.policy.policy_version);
            log.append(&AuditEvent::Admin {
                action: "solana_vault_policy_update",
                uid,
                namespace: None,
                target: &target,
                detail: &detail,
            })
            .map_err(|e| SolanaVaultError::AuditFailed(e.to_string()))?;
        }
        let mut next_engine = engine.clone();
        next_engine.update_policy(next)?;
        self.persist_and_seal(&next_engine)?;
        *engine = next_engine;
        Ok(())
    }

    /// Validate raw untrusted dCBOR bytes through [`keygate_solana_policy::DcborTreeAut`],
    /// enforce the full deterministic spending/drawdown/position policy against the broker's
    /// mandatory trusted [`SlotSource`], [`OraclePriceSource`], and [`VaultBalanceOracle`],
    /// append a durable audit record before effect (when `audit` is provided), persist monotonic
    /// state and advance any attached [`MonotonicSeal`], commit state, and sign with the isolated
    /// broker Ed25519 key.
    pub fn admit_and_sign_dcbor(
        &self,
        raw_dcbor: &[u8],
        ctx: &EvaluationContext,
        audit: Option<(&AuditLog, Option<u32>)>,
    ) -> Result<SignedVaultAction, SolanaVaultError> {
        let action = AgentVaultAction::from_dcbor_bytes(raw_dcbor)?;
        self.admit_and_sign_action(action, ctx, audit)
    }

    /// Same as [`Self::admit_and_sign_dcbor`] for an already-decoded [`AgentVaultAction`].
    pub fn admit_and_sign_action(
        &self,
        action: AgentVaultAction,
        ctx: &EvaluationContext,
        audit: Option<(&AuditLog, Option<u32>)>,
    ) -> Result<SignedVaultAction, SolanaVaultError> {
        // Query mandatory broker-trusted slot, oracle price, and on-chain vault balance feeds;
        // reject any caller attempt to fast-forward the slot, forge/scale oracle prices, or spoof
        // pre-trade balances, and evaluate strictly using broker-authoritative values.
        let trusted_slot = self.slot_source.current_slot()?;
        if ctx.current_slot > trusted_slot {
            return Err(PolicyError::UntrustedFutureSlot {
                claimed_slot: ctx.current_slot,
                trusted_slot,
            }
            .into());
        }
        let trusted_prices = self.oracle_source.oracle_prices(trusted_slot)?;
        let snapshot = self
            .balance_oracle
            .vault_balances(&self.vault_id, trusted_slot)?;
        if snapshot.vault_id != self.vault_id {
            return Err(PolicyError::UntrustedVaultSnapshot {
                reason: "snapshot vault_id mismatch",
            }
            .into());
        }
        if snapshot.slot > trusted_slot {
            return Err(PolicyError::UntrustedVaultSnapshot {
                reason: "snapshot slot exceeds trusted slot",
            }
            .into());
        }

        let mut engine = self.engine.lock().unwrap_or_else(|e| e.into_inner());
        let derived_epoch = engine.policy().epoch_for_slot(trusted_slot);
        if ctx.current_epoch != derived_epoch {
            return Err(PolicyError::EpochSlotMismatch {
                claimed_epoch: ctx.current_epoch,
                derived_epoch,
                slot: trusted_slot,
            }
            .into());
        }
        let n_assets = engine.policy().position_limits.num_assets as usize;
        for asset_idx in 0..n_assets {
            if ctx.oracle_prices[asset_idx] != trusted_prices[asset_idx] {
                return Err(PolicyError::UntrustedOraclePriceMismatch {
                    asset: asset_idx as u8,
                    claimed_price: ctx.oracle_prices[asset_idx],
                    trusted_price: trusted_prices[asset_idx],
                }
                .into());
            }
        }
        for asset_idx in 0..n_assets {
            if ctx.pre_balances[asset_idx] != snapshot.balances[asset_idx] {
                return Err(PolicyError::UntrustedBalanceMismatch {
                    asset: asset_idx as u8,
                    claimed_balance: ctx.pre_balances[asset_idx],
                    trusted_balance: snapshot.balances[asset_idx],
                }
                .into());
            }
        }
        let authoritative_ctx = EvaluationContext {
            current_slot: trusted_slot,
            current_epoch: derived_epoch,
            pre_balances: snapshot.balances,
            oracle_prices: trusted_prices,
            executed_amount_out: ctx.executed_amount_out,
        };

        let prepared = engine.prepare(action, &authoritative_ctx)?;
        let instruction_data = prepared.to_execute_typed_action_wire().encode()?;
        let signing_digest = broker_action_signing_digest(
            &self.program_id,
            &self.vault_id,
            &prepared.policy_hash,
            &instruction_data,
            &prepared.action,
            &prepared.position_check,
            &prepared.receipt,
        );

        // Audit-before-effect: persist durable audit record BEFORE committing
        // state or producing any Ed25519 signature.
        if let Some((log, uid)) = audit {
            let target = hex::encode(self.vault_id);
            let detail = format!(
                "tag={} nonce={} slot={} policy_version={} notional_usd={} post_nav_usd={} wire_bytes={} signing_digest={} receipt={}",
                prepared.action.tag(),
                prepared.receipt.nonce,
                prepared.receipt.slot,
                prepared.policy_version,
                prepared.receipt.notional_usd,
                prepared.receipt.post_nav_usd,
                instruction_data.len(),
                hex::encode(signing_digest),
                hex::encode(prepared.receipt.receipt_digest),
            );
            log.append(&AuditEvent::Admin {
                action: keygate_core::audit::ACTION_SOLANA_VAULT_SIGN,
                uid,
                namespace: None,
                target: &target,
                detail: &detail,
            })
            .map_err(|e| SolanaVaultError::AuditFailed(e.to_string()))?;
        }

        let kp = Ed25519KeyPair::from_seed_unchecked(self.broker_seed.expose())
            .map_err(|_| SolanaVaultError::CryptoFailure)?;
        let sig_bytes: [u8; 64] = kp
            .sign(&signing_digest)
            .as_ref()
            .try_into()
            .map_err(|_| SolanaVaultError::CryptoFailure)?;

        // Persist committed monotonic state and advance any attached seal BEFORE releasing
        // the signature.
        let mut next_engine = engine.clone();
        next_engine.commit(&prepared)?;
        self.persist_and_seal(&next_engine)?;
        *engine = next_engine;

        Ok(SignedVaultAction {
            program_id: self.program_id,
            vault_id: self.vault_id,
            cluster_id: self.cluster_id,
            broker_pubkey: self.broker_pubkey,
            action: prepared.action,
            pool_id: prepared.pool_id,
            pre_balances: prepared.pre_balances,
            oracle_prices: prepared.oracle_prices,
            executed_amount_out: prepared.executed_amount_out,
            position_check: prepared.position_check,
            receipt: prepared.receipt,
            instruction_data,
            signing_digest,
            signature: sig_bytes,
        })
    }
}

/// Largest persisted vault state read back.
const MAX_STATE_BYTES: u64 = 16 << 20;

/// Read a persisted state file the way every other custody file is read: never through a
/// symlink, never blocking on a FIFO planted at the path, and only a regular file this uid
/// owns that nobody else can read or write.
fn read_state_nofollow(path: &Path) -> Result<Vec<u8>, SolanaVaultError> {
    let refuse = |why: String| {
        SolanaVaultError::PersistenceFailed(format!("{}: {why}", path.display()))
    };
    let file = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|e| refuse(e.to_string()))?;
    let meta = file.metadata().map_err(|e| refuse(e.to_string()))?;
    if !meta.is_file() {
        return Err(refuse("state file is not a regular file".into()));
    }
    let me = crate::harden::effective_uid();
    if meta.uid() != me {
        return Err(refuse(format!(
            "state file belongs to uid {}, expected uid {me}",
            meta.uid()
        )));
    }
    let mode = meta.mode() & 0o777;
    if mode & 0o077 != 0 {
        return Err(refuse(format!("state file has mode {mode:o}; expected 0600")));
    }
    let mut bytes = Vec::new();
    file.take(MAX_STATE_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| refuse(e.to_string()))?;
    if bytes.len() as u64 > MAX_STATE_BYTES {
        return Err(refuse(format!("state file exceeds {MAX_STATE_BYTES} bytes")));
    }
    Ok(bytes)
}

fn write_atomic_state(path: &Path, bytes: &[u8]) -> Result<(), SolanaVaultError> {
    write_atomic(path, bytes).map_err(|e| SolanaVaultError::PersistenceFailed(e.to_string()))
}

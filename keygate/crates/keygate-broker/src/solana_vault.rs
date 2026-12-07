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
use keygate_core::secret::SecretBytes;
use keygate_solana_policy::{
    broker_action_signing_digest, compute_oracle_prices_commitment, AgentVaultAction,
    EvaluationContext, ExecuteTypedActionWire, PolicyAdmissionReceipt, PolicyEngine, PolicyError,
    PositionCheckResult, SchemaError, SignedVaultPolicy, MAX_ASSETS,
};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use thiserror::Error;

const STATE_MAC_KEY_DOMAIN: &str = "keygate-broker/solana-vault-state-mac/v1";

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
/// on drop, redacted `Debug`, no getter). Both [`SlotSource`] and [`OraclePriceSource`]
/// are mandatory so callers can never forge slots or oracle prices to bypass spend caps.
pub struct SolanaVaultSigner {
    broker_seed: SecretBytes,
    broker_pubkey: [u8; 32],
    program_id: [u8; 32],
    vault_id: [u8; 32],
    cluster_id: [u8; 32],
    engine: Mutex<PolicyEngine>,
    slot_source: Arc<dyn SlotSource>,
    oracle_source: Arc<dyn OraclePriceSource>,
    state_path: Option<PathBuf>,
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
    /// an owner-signed [`SignedVaultPolicy`], and mandatory broker-trusted [`SlotSource`] and
    /// [`OraclePriceSource`] providers.
    pub fn new(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        initial_high_water_mark_usd: u64,
        initial_epoch: u64,
        slot_source: Arc<dyn SlotSource>,
        oracle_source: Arc<dyn OraclePriceSource>,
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
            state_path: None,
        })
    }

    /// Restore an isolated signer from canonical MAC-authenticated persisted [`PolicyEngine`]
    /// bytes exported by [`Self::export_persisted_state`] (preserving monotonic nonces, epoch
    /// spend, sliding window, high-water mark, and paused status across restarts).
    pub fn from_persisted_state(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        persisted_bytes: &[u8],
        slot_source: Arc<dyn SlotSource>,
        oracle_source: Arc<dyn OraclePriceSource>,
    ) -> Result<Self, SolanaVaultError> {
        let broker_pubkey = Self::validate_key_and_policy(&broker_seed, &signed_policy)?;
        let program_id = signed_policy.policy.program_id;
        let vault_id = signed_policy.policy.vault_id;
        let cluster_id = signed_policy.policy.cluster_id;
        let auth_key = Self::state_auth_key(&broker_seed);
        let engine = PolicyEngine::from_persisted_bytes(persisted_bytes, signed_policy, &auth_key)?;
        Ok(Self {
            broker_seed,
            broker_pubkey,
            program_id,
            vault_id,
            cluster_id,
            engine: Mutex::new(engine),
            slot_source,
            oracle_source,
            state_path: None,
        })
    }

    /// Attach a durable state file path so every committed action and policy update is atomically
    /// persisted (`write temp + sync_data + rename`) before returning a signature.
    pub fn with_state_path(mut self, path: impl Into<PathBuf>) -> Result<Self, SolanaVaultError> {
        let p = path.into();
        let bytes = self.export_persisted_state();
        write_atomic_state(&p, &bytes)?;
        self.state_path = Some(p);
        Ok(self)
    }

    /// Reload a signer from an on-disk persisted state file previously written via
    /// [`Self::with_state_path`].
    pub fn open_persisted_file(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        path: impl AsRef<Path>,
        slot_source: Arc<dyn SlotSource>,
        oracle_source: Arc<dyn OraclePriceSource>,
    ) -> Result<Self, SolanaVaultError> {
        let p = path.as_ref().to_path_buf();
        let bytes = std::fs::read(&p)
            .map_err(|e| SolanaVaultError::PersistenceFailed(e.to_string()))?;
        let mut signer = Self::from_persisted_state(
            broker_seed,
            signed_policy,
            &bytes,
            slot_source,
            oracle_source,
        )?;
        signer.state_path = Some(p);
        Ok(signer)
    }

    /// Export the signer's current [`PolicyEngine`] state as canonical MAC-authenticated bytes.
    pub fn export_persisted_state(&self) -> Vec<u8> {
        let auth_key = Self::state_auth_key(&self.broker_seed);
        self.engine
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .to_persisted_bytes(&auth_key)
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

    /// Current monotonically ratcheted high-water mark in USD-micros.
    pub fn high_water_mark_usd(&self) -> u64 {
        self.engine
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .high_water_mark_usd()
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
        engine.update_policy(next)?;
        if let Some(ref path) = self.state_path {
            let auth_key = Self::state_auth_key(&self.broker_seed);
            write_atomic_state(path, &engine.to_persisted_bytes(&auth_key))?;
        }
        Ok(())
    }

    /// Validate raw untrusted dCBOR bytes through [`keygate_solana_policy::DcborTreeAut`],
    /// enforce the full deterministic spending/drawdown/position policy against the broker's
    /// mandatory trusted [`SlotSource`] and [`OraclePriceSource`], append a durable audit record
    /// before effect (when `audit` is provided), persist monotonic state (when configured),
    /// commit state, and sign with the isolated broker Ed25519 key.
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
        // Query mandatory broker-trusted slot and oracle price feeds; reject any caller attempt to
        // fast-forward the slot or forge/scale oracle prices, and evaluate strictly using the
        // broker-authoritative `(trusted_slot, derived_epoch, trusted_prices)`.
        let trusted_slot = self.slot_source.current_slot()?;
        if ctx.current_slot > trusted_slot {
            return Err(PolicyError::UntrustedFutureSlot {
                claimed_slot: ctx.current_slot,
                trusted_slot,
            }
            .into());
        }
        let trusted_prices = self.oracle_source.oracle_prices(trusted_slot)?;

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
        let authoritative_ctx = EvaluationContext {
            current_slot: trusted_slot,
            current_epoch: derived_epoch,
            pre_balances: ctx.pre_balances,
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

        // Persist committed monotonic state BEFORE releasing the signature when a state path is attached.
        if let Some(ref path) = self.state_path {
            let mut next_engine = engine.clone();
            next_engine.commit(&prepared)?;
            let auth_key = Self::state_auth_key(&self.broker_seed);
            write_atomic_state(path, &next_engine.to_persisted_bytes(&auth_key))?;
            *engine = next_engine;
        } else {
            engine.commit(&prepared)?;
        }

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

fn write_atomic_state(path: &Path, bytes: &[u8]) -> Result<(), SolanaVaultError> {
    use std::io::Write;
    let tmp = path.with_extension("tmp");
    let mut f = std::fs::OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(true)
        .open(&tmp)
        .map_err(|e| SolanaVaultError::PersistenceFailed(e.to_string()))?;
    f.write_all(bytes)
        .map_err(|e| SolanaVaultError::PersistenceFailed(e.to_string()))?;
    f.sync_data()
        .map_err(|e| SolanaVaultError::PersistenceFailed(e.to_string()))?;
    drop(f);
    std::fs::rename(&tmp, path)
        .map_err(|e| SolanaVaultError::PersistenceFailed(e.to_string()))?;
    Ok(())
}

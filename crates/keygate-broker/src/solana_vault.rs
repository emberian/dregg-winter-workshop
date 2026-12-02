//! Non-possession Solana AI agent vault signing boundary inside `keygate-broker`.
//!
//! The sandboxed agent process NEVER sees Solana private key material and NEVER
//! submits raw Solana transactions or arbitrary instruction bytes. It submits
//! only canonical dCBOR bytes validated by [`keygate_solana_policy::DcborTreeAut`].
//!
//! Inside the broker boundary:
//! 1. Raw dCBOR bytes are strictly decoded by the closed action tree automaton.
//! 2. [`PolicyEngine::prepare`] verifies owner-signed policy invariants, pinned
//!    pool registry, exact oracle slippage floor, sliding-window & epoch
//!    velocity caps, cumulative drawdown from high-water mark, and the convex
//!    risk polytope `A x' <= b` with explicit primal slack & Farkas dual witness.
//! 3. If an [`AuditLog`] is attached, a durable `fdatasync`ed audit entry is
//!    appended *before* committing policy state or producing an Ed25519
//!    signature (audit-before-effect; fails closed on I/O failure).
//! 4. Policy state commits atomically and the isolated Ed25519 key stored in
//!    [`SecretBytes`] signs the canonical domain-separated action digest.

use keygate_core::audit::{AuditEvent, AuditLog};
use keygate_core::secret::SecretBytes;
use keygate_solana_policy::{
    broker_action_signing_digest, AgentVaultAction, EvaluationContext, PolicyAdmissionReceipt,
    PolicyEngine, PolicyError, PolytopeWitness, SchemaError, SignedVaultPolicy,
};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use std::fmt;
use std::sync::Mutex;
use thiserror::Error;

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
    #[error("broker Ed25519 signature verification failed")]
    InvalidBrokerSignature,
    #[error("internal Ed25519 signing error")]
    CryptoFailure,
}

/// Output of a successful broker admission & non-possession Ed25519 signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedVaultAction {
    pub vault_id: [u8; 32],
    pub broker_pubkey: [u8; 32],
    pub action: AgentVaultAction,
    pub pool_id: Option<[u8; 32]>,
    pub witness: PolytopeWitness,
    pub receipt: PolicyAdmissionReceipt,
    pub signing_digest: [u8; 32],
    pub signature: [u8; 64],
}

impl SignedVaultAction {
    /// Independently recompute the domain-separated signing digest and verify
    /// the broker's Ed25519 signature.
    pub fn verify_signature(&self) -> Result<(), SolanaVaultError> {
        let expected_digest = broker_action_signing_digest(
            &self.vault_id,
            &self.action,
            &self.witness,
            &self.receipt,
        );
        if expected_digest != self.signing_digest {
            return Err(SolanaVaultError::InvalidBrokerSignature);
        }
        let pk = signature::UnparsedPublicKey::new(&signature::ED25519, &self.broker_pubkey);
        pk.verify(&expected_digest, &self.signature)
            .map_err(|_| SolanaVaultError::InvalidBrokerSignature)
    }
}

/// Isolated non-possession Solana vault signer owned by `keygate-broker`.
///
/// The raw 32-byte Ed25519 seed lives strictly inside [`SecretBytes`] (zeroized
/// on drop, redacted `Debug`, no getter).
pub struct SolanaVaultSigner {
    broker_seed: SecretBytes,
    broker_pubkey: [u8; 32],
    vault_id: [u8; 32],
    engine: Mutex<PolicyEngine>,
}

impl fmt::Debug for SolanaVaultSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SolanaVaultSigner")
            .field("vault_id", &hex::encode(self.vault_id))
            .field("broker_pubkey", &hex::encode(self.broker_pubkey))
            .field("broker_seed", &self.broker_seed)
            .finish()
    }
}

impl SolanaVaultSigner {
    /// Construct a new isolated signer from a 32-byte Ed25519 seed wrapped in
    /// [`SecretBytes`] and an owner-signed [`SignedVaultPolicy`].
    pub fn new(
        broker_seed: SecretBytes,
        signed_policy: SignedVaultPolicy,
        initial_high_water_mark_usd: u64,
        initial_epoch: u64,
    ) -> Result<Self, SolanaVaultError> {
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

        let vault_id = signed_policy.policy.vault_id;
        let engine = PolicyEngine::new(signed_policy, initial_high_water_mark_usd, initial_epoch)?;
        Ok(Self {
            broker_seed,
            broker_pubkey,
            vault_id,
            engine: Mutex::new(engine),
        })
    }

    /// Public key of the isolated broker signer (safe to share with Solana and agents).
    pub fn public_key(&self) -> [u8; 32] {
        self.broker_pubkey
    }

    /// Vault PDA identifier bound to this signer.
    pub fn vault_id(&self) -> [u8; 32] {
        self.vault_id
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
        if next.policy.vault_id != self.vault_id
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
        Ok(())
    }

    /// Validate raw untrusted dCBOR bytes through [`keygate_solana_policy::DcborTreeAut`],
    /// enforce the full deterministic risk policy + polytope witness, append a
    /// durable audit record before effect (when `audit` is provided), commit state,
    /// and sign with the isolated broker Ed25519 key.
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
        let mut engine = self.engine.lock().unwrap_or_else(|e| e.into_inner());
        let prepared = engine.prepare(action, ctx)?;

        // Audit-before-effect: persist durable audit record BEFORE committing
        // state or producing any Ed25519 signature.
        if let Some((log, uid)) = audit {
            let target = hex::encode(self.vault_id);
            let detail = format!(
                "tag={} nonce={} slot={} notional_usd={} post_nav_usd={} receipt={}",
                prepared.action.tag(),
                prepared.receipt.nonce,
                prepared.receipt.slot,
                prepared.receipt.notional_usd,
                prepared.receipt.post_nav_usd,
                hex::encode(prepared.receipt.receipt_digest),
            );
            log.append(&AuditEvent::Admin {
                action: "solana_vault_sign",
                uid,
                namespace: None,
                target: &target,
                detail: &detail,
            })
            .map_err(|e| SolanaVaultError::AuditFailed(e.to_string()))?;
        }

        let signing_digest = broker_action_signing_digest(
            &self.vault_id,
            &prepared.action,
            &prepared.witness,
            &prepared.receipt,
        );
        let kp = Ed25519KeyPair::from_seed_unchecked(self.broker_seed.expose())
            .map_err(|_| SolanaVaultError::CryptoFailure)?;
        let sig_bytes: [u8; 64] = kp
            .sign(&signing_digest)
            .as_ref()
            .try_into()
            .map_err(|_| SolanaVaultError::CryptoFailure)?;

        engine.commit(&prepared)?;

        Ok(SignedVaultAction {
            vault_id: self.vault_id,
            broker_pubkey: self.broker_pubkey,
            action: prepared.action,
            pool_id: prepared.pool_id,
            witness: prepared.witness,
            receipt: prepared.receipt,
            signing_digest,
            signature: sig_bytes,
        })
    }
}

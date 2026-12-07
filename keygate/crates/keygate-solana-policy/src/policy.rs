//! Owner-signed `VaultPolicy` and deterministic `PolicyEngine` enforcing:
//! - Pinned pool allowlist (no unpinned/honeypot pools),
//! - Per-action notional cap and exact oracle slippage floor,
//! - Sliding-window slot velocity cap and per-epoch cumulative spend cap,
//! - Cumulative drawdown floor from a monotonically ratcheted high-water mark,
//! - Linear portfolio/position guardrails (`A x' <= b`),
//! - Monotonic nonces, slot deadlines, and two-phase validate-then-commit so
//!   broker signing can perform audit-before-effect atomically.

use crate::limits::{
    check_slippage_floor, compute_nav_usd, compute_notional_usd, min_allowed_nav, LimitError,
    PositionCheckResult, PositionLimits,
};
use crate::schema::{
    AgentVaultAction, ExecuteTypedActionWire, BPS_DENOM, MAX_ASSETS, MAX_PINNED_POOLS,
    MAX_POSITION_LIMITS,
};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;
use thiserror::Error;

/// Domain separation prefix for owner signatures over `VaultPolicy`.
pub const POLICY_SIGN_DOMAIN: &str = "keygate-solana-policy/vault-policy/v1";
/// Domain separation prefix for broker Ed25519 signatures over admitted actions.
pub const ACTION_SIGN_DOMAIN: &str = "keygate-solana-policy/broker-action/v1";
/// Domain separation prefix for `keygate` policy admission receipts.
pub const RECEIPT_DOMAIN: &str = "keygate-solana-policy/admission-receipt/v1";
/// Domain separation prefix for canonical oracle reference price commitments.
pub const ORACLE_PRICES_DOMAIN: &str = "keygate-solana-policy/oracle-prices/v1";
/// Domain separation prefix for persisted `PolicyEngine` state MAC key derivation.
pub const PERSISTED_STATE_MAC_DOMAIN: &str = "keygate-solana-policy/persisted-state-mac/v1";
/// Magic header for canonical authenticated `PolicyEngine` persisted state snapshots.
pub const PERSISTED_STATE_MAGIC: [u8; 8] = *b"KGSPLV01";
/// Wire version for canonical authenticated `PolicyEngine` persisted state snapshots.
pub const PERSISTED_STATE_VERSION: u32 = 2;
/// Standard Solana epoch length in slots (`432,000` slots).
pub const DEFAULT_SOLANA_SLOTS_PER_EPOCH: u64 = 432_000;

/// Compute canonical 32-byte BLAKE3 commitment over the verified oracle reference price vector.
pub fn compute_oracle_prices_commitment(oracle_prices: &[u64; MAX_ASSETS]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(ORACLE_PRICES_DOMAIN.as_bytes());
    for price in oracle_prices {
        h.update(&price.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

/// An owner-pinned liquidity pool entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinnedPool {
    pub pool_id: [u8; 32],
    pub in_asset: u8,
    pub out_asset: u8,
    pub max_slippage_bps: u16,
}

impl PinnedPool {
    pub fn write_wire(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.pool_id);
        out.push(self.in_asset);
        out.push(self.out_asset);
        out.extend_from_slice(&self.max_slippage_bps.to_le_bytes());
    }
}

/// Immutable owner-authored vault policy. Neither the sandboxed agent nor the
/// signing broker can relax this policy without a fresh Ed25519 signature from
/// `owner_pubkey`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VaultPolicy {
    pub program_id: [u8; 32],
    pub vault_id: [u8; 32],
    /// Solana cluster / genesis hash binding this policy and all broker signatures to one chain.
    pub cluster_id: [u8; 32],
    pub owner_pubkey: [u8; 32],
    pub broker_pubkey: [u8; 32],
    pub policy_version: u64,
    /// Number of Solana slots per spend-cap epoch (`epoch = slot / slots_per_epoch`; must be `> 0`).
    pub slots_per_epoch: u64,
    pub max_action_notional_usd: u64,
    pub max_drawdown_bps: u16,
    pub epoch_spend_cap_usd: u64,
    pub sliding_window_slots: u64,
    pub sliding_window_cap_usd: u64,
    pub pinned_pools: Vec<PinnedPool>,
    pub position_limits: PositionLimits,
}

impl VaultPolicy {
    /// Canonical epoch derived deterministically from `slot` and `self.slots_per_epoch`.
    #[inline]
    pub fn epoch_for_slot(&self, slot: u64) -> u64 {
        slot / self.slots_per_epoch
    }

    /// Validate internal policy invariants (bounds, pool asset indices, shape).
    pub fn validate(&self) -> Result<(), PolicyError> {
        if self.program_id == [0u8; 32] {
            return Err(PolicyError::InvalidPolicy("zero program_id"));
        }
        if self.cluster_id == [0u8; 32] {
            return Err(PolicyError::InvalidPolicy("zero cluster_id"));
        }
        if self.owner_pubkey == [0u8; 32] || self.broker_pubkey == [0u8; 32] {
            return Err(PolicyError::InvalidPolicy("zero owner or broker pubkey"));
        }
        if self.policy_version == 0 {
            return Err(PolicyError::InvalidPolicy("policy_version must be >= 1"));
        }
        if self.slots_per_epoch == 0 {
            return Err(PolicyError::InvalidPolicy("slots_per_epoch must be >= 1"));
        }
        if (self.max_drawdown_bps as u64) > BPS_DENOM {
            return Err(PolicyError::InvalidPolicy("max_drawdown_bps > 10_000"));
        }
        if self.pinned_pools.len() > MAX_PINNED_POOLS {
            return Err(PolicyError::InvalidPolicy("too many pinned pools"));
        }
        if self.position_limits.limits.len() > MAX_POSITION_LIMITS {
            return Err(PolicyError::InvalidPolicy("too many position limits"));
        }
        self.position_limits.validate_shape()?;
        let n_assets = self.position_limits.num_assets;
        for pool in &self.pinned_pools {
            if pool.pool_id == [0u8; 32] {
                return Err(PolicyError::InvalidPolicy("zero pool_id in pinned_pools"));
            }
            if pool.in_asset >= n_assets
                || pool.out_asset >= n_assets
                || pool.in_asset == pool.out_asset
            {
                return Err(PolicyError::InvalidPolicy(
                    "invalid asset indices in pinned pool",
                ));
            }
            if (pool.max_slippage_bps as u64) > BPS_DENOM {
                return Err(PolicyError::InvalidPolicy(
                    "pinned pool max_slippage_bps > 10_000",
                ));
            }
        }
        Ok(())
    }

    /// Canonical little-endian wire encoding of `VaultPolicy`.
    pub fn to_canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(592);
        out.extend_from_slice(&self.program_id);
        out.extend_from_slice(&self.vault_id);
        out.extend_from_slice(&self.cluster_id);
        out.extend_from_slice(&self.owner_pubkey);
        out.extend_from_slice(&self.broker_pubkey);
        out.extend_from_slice(&self.policy_version.to_le_bytes());
        out.extend_from_slice(&self.slots_per_epoch.to_le_bytes());
        out.extend_from_slice(&self.max_action_notional_usd.to_le_bytes());
        out.extend_from_slice(&self.max_drawdown_bps.to_le_bytes());
        out.extend_from_slice(&self.epoch_spend_cap_usd.to_le_bytes());
        out.extend_from_slice(&self.sliding_window_slots.to_le_bytes());
        out.extend_from_slice(&self.sliding_window_cap_usd.to_le_bytes());
        out.push(self.pinned_pools.len() as u8);
        for pool in &self.pinned_pools {
            pool.write_wire(&mut out);
        }
        out.push(self.position_limits.num_assets);
        out.push(self.position_limits.limits.len() as u8);
        for row in &self.position_limits.limits {
            row.write_wire(&mut out);
        }
        out
    }

    /// Domain-separated 32-byte signing digest of this policy.
    pub fn signing_digest(&self) -> [u8; 32] {
        blake3::derive_key(POLICY_SIGN_DOMAIN, &self.to_canonical_bytes())
    }
}

/// A `VaultPolicy` signed by its `owner_pubkey` using Ed25519.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedVaultPolicy {
    pub policy: VaultPolicy,
    pub owner_signature: [u8; 64],
}

impl SignedVaultPolicy {
    /// Sign `policy` with the owner's Ed25519 keypair. Fails if the keypair's
    /// public key does not match `policy.owner_pubkey` or policy validation fails.
    pub fn sign(policy: VaultPolicy, owner_keypair: &Ed25519KeyPair) -> Result<Self, PolicyError> {
        policy.validate()?;
        if owner_keypair.public_key().as_ref() != policy.owner_pubkey.as_slice() {
            return Err(PolicyError::InvalidOwnerSignature);
        }
        let digest = policy.signing_digest();
        let sig = owner_keypair.sign(&digest);
        let owner_signature: [u8; 64] = sig
            .as_ref()
            .try_into()
            .map_err(|_| PolicyError::InvalidOwnerSignature)?;
        Ok(Self {
            policy,
            owner_signature,
        })
    }

    /// Verify policy invariants and the owner's Ed25519 signature.
    pub fn verify(&self) -> Result<(), PolicyError> {
        self.policy.validate()?;
        let digest = self.policy.signing_digest();
        let pk = signature::UnparsedPublicKey::new(&signature::ED25519, &self.policy.owner_pubkey);
        pk.verify(&digest, &self.owner_signature)
            .map_err(|_| PolicyError::InvalidOwnerSignature)
    }
}

/// External market & slot context supplied to [`PolicyEngine`] when evaluating
/// a typed agent action.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluationContext {
    pub current_slot: u64,
    pub current_epoch: u64,
    /// Pre-trade portfolio balances across `0..num_assets`.
    pub pre_balances: [u64; MAX_ASSETS],
    /// Owner-pinned oracle reference prices (USD-micros per `PRICE_SCALE` units).
    pub oracle_prices: [u64; MAX_ASSETS],
    /// Realized/quoted output amount from the pinned pool (must be `>= min_amount_out`).
    pub executed_amount_out: u64,
}

/// Cryptographic admission receipt emitted by [`PolicyEngine`] binding the
/// verified policy, closed action, position check, and updated risk telemetry.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PolicyAdmissionReceipt {
    pub vault_id: [u8; 32],
    pub cluster_id: [u8; 32],
    pub policy_hash: [u8; 32],
    pub policy_version: u64,
    pub action_hash: [u8; 32],
    pub position_check_hash: [u8; 32],
    pub oracle_prices_commitment: [u8; 32],
    pub slot: u64,
    pub epoch: u64,
    pub nonce: u64,
    pub notional_usd: u64,
    pub post_nav_usd: u64,
    pub high_water_mark_usd: u64,
    pub receipt_digest: [u8; 32],
}

impl PolicyAdmissionReceipt {
    /// Recompute the canonical BLAKE3 digest directly from every authenticated receipt field.
    pub fn compute_digest(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(RECEIPT_DOMAIN.as_bytes());
        h.update(&self.vault_id);
        h.update(&self.cluster_id);
        h.update(&self.policy_hash);
        h.update(&self.policy_version.to_le_bytes());
        h.update(&self.action_hash);
        h.update(&self.position_check_hash);
        h.update(&self.oracle_prices_commitment);
        h.update(&self.slot.to_le_bytes());
        h.update(&self.epoch.to_le_bytes());
        h.update(&self.nonce.to_le_bytes());
        h.update(&self.notional_usd.to_le_bytes());
        h.update(&self.post_nav_usd.to_le_bytes());
        h.update(&self.high_water_mark_usd.to_le_bytes());
        *h.finalize().as_bytes()
    }

    /// Recompute the digest from all receipt fields and verify constant-time equality with
    /// `self.receipt_digest`, rejecting any post-signing field mutation.
    pub fn verify_digest(&self) -> Result<(), PolicyError> {
        let expected = self.compute_digest();
        let mut diff = 0u8;
        for (a, b) in expected.iter().zip(self.receipt_digest.iter()) {
            diff |= a ^ b;
        }
        if diff != 0 {
            return Err(PolicyError::InvalidReceiptDigest);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn build(
        vault_id: [u8; 32],
        cluster_id: [u8; 32],
        policy_hash: [u8; 32],
        policy_version: u64,
        action_hash: [u8; 32],
        position_check_hash: [u8; 32],
        oracle_prices_commitment: [u8; 32],
        slot: u64,
        epoch: u64,
        nonce: u64,
        notional_usd: u64,
        post_nav_usd: u64,
        high_water_mark_usd: u64,
    ) -> Self {
        let mut receipt = Self {
            vault_id,
            cluster_id,
            policy_hash,
            policy_version,
            action_hash,
            position_check_hash,
            oracle_prices_commitment,
            slot,
            epoch,
            nonce,
            notional_usd,
            post_nav_usd,
            high_water_mark_usd,
            receipt_digest: [0u8; 32],
        };
        receipt.receipt_digest = receipt.compute_digest();
        receipt
    }
}

/// Canonical domain-separated 32-byte digest signed by the broker Ed25519 key
/// over an admitted action, binding `(program_id, vault_id, cluster_id, policy_hash,
/// current_slot, derived_epoch, oracle_prices_commitment, instruction_data, action,
/// position_check, receipt.compute_digest())` under [`ACTION_SIGN_DOMAIN`].
///
/// Binding `program_id`, `vault_id`, `cluster_id`, `policy_hash`, `(slot, epoch)`, and
/// `oracle_prices_commitment` prevents cross-vault, cross-program, cross-cluster, and
/// slot/price-spoofing replay, and recomputing `receipt.compute_digest()` prevents receipt
/// field malleability even if `receipt.receipt_digest` is left untouched.
pub fn broker_action_signing_digest(
    program_id: &[u8; 32],
    vault_id: &[u8; 32],
    policy_hash: &[u8; 32],
    instruction_data: &[u8],
    action: &AgentVaultAction,
    position_check: &PositionCheckResult,
    receipt: &PolicyAdmissionReceipt,
) -> [u8; 32] {
    let instruction_hash = *blake3::hash(instruction_data).as_bytes();
    let recomputed_receipt_digest = receipt.compute_digest();
    let mut buf = Vec::with_capacity(32 * 8 + 80);
    buf.extend_from_slice(program_id);
    buf.extend_from_slice(vault_id);
    buf.extend_from_slice(&receipt.cluster_id);
    buf.extend_from_slice(policy_hash);
    buf.extend_from_slice(&receipt.slot.to_le_bytes());
    buf.extend_from_slice(&receipt.epoch.to_le_bytes());
    buf.extend_from_slice(&receipt.oracle_prices_commitment);
    buf.extend_from_slice(&instruction_hash);
    buf.extend_from_slice(&action.to_wire_bytes());
    buf.extend_from_slice(&position_check.digest());
    buf.extend_from_slice(&recomputed_receipt_digest);
    blake3::derive_key(ACTION_SIGN_DOMAIN, &buf)
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PolicyError {
    #[error("invalid vault policy: {0}")]
    InvalidPolicy(&'static str),
    #[error("invalid owner Ed25519 signature on vault policy")]
    InvalidOwnerSignature,
    #[error("policy update must strictly increase policy_version (got {got}, current {current})")]
    StalePolicyVersion { got: u64, current: u64 },
    #[error("policy update changed immutable vault_id or owner_pubkey")]
    PolicyIdentityMismatch,
    #[error(
        "prepared action bound to stale policy v{prepared_version} (current v{current_version})"
    )]
    PreparedPolicyMismatch {
        prepared_version: u64,
        current_version: u64,
    },
    #[error("vault is paused; owner-signed policy update required")]
    VaultPaused,
    #[error("stale or out-of-order nonce: got {got}, expected {expected}")]
    StaleNonce { got: u64, expected: u64 },
    #[error(
        "action deadline expired: current_slot {current_slot} > deadline_slot {deadline_slot}"
    )]
    DeadlineExpired {
        current_slot: u64,
        deadline_slot: u64,
    },
    #[error("slot regression: current_slot {current_slot} < last_slot {last_slot}")]
    SlotRegression { current_slot: u64, last_slot: u64 },
    #[error(
        "epoch/slot mismatch: claimed epoch {claimed_epoch} != slot-derived epoch {derived_epoch} at slot {slot}"
    )]
    EpochSlotMismatch {
        claimed_epoch: u64,
        derived_epoch: u64,
        slot: u64,
    },
    #[error("claimed slot {claimed_slot} exceeds trusted slot ceiling {trusted_slot}")]
    UntrustedFutureSlot {
        claimed_slot: u64,
        trusted_slot: u64,
    },
    #[error(
        "claimed oracle price {claimed_price} for asset {asset} does not match trusted oracle price {trusted_price}"
    )]
    UntrustedOraclePriceMismatch {
        asset: u8,
        claimed_price: u64,
        trusted_price: u64,
    },
    #[error(
        "claimed pre-trade balance {claimed_balance} for asset {asset} does not match trusted balance {trusted_balance}"
    )]
    UntrustedBalanceMismatch {
        asset: u8,
        claimed_balance: u64,
        trusted_balance: u64,
    },
    #[error("untrusted vault balance snapshot: {reason}")]
    UntrustedVaultSnapshot { reason: &'static str },
    #[error(
        "persisted snapshot rollback detected: snapshot (gen={snapshot_generation}, nonce={snapshot_nonce}, slot={snapshot_slot}) regressed behind seal (gen={sealed_generation}, nonce={sealed_nonce}, slot={sealed_slot})"
    )]
    SnapshotRollbackDetected {
        snapshot_generation: u64,
        sealed_generation: u64,
        snapshot_nonce: u64,
        sealed_nonce: u64,
        snapshot_slot: u64,
        sealed_slot: u64,
    },
    #[error("persisted snapshot digest does not match sealed state at the same generation")]
    SnapshotDigestMismatch,
    #[error("policy admission receipt digest does not match receipt fields")]
    InvalidReceiptDigest,
    #[error("corrupt or unauthenticated persisted policy state: {0}")]
    CorruptPersistedState(&'static str),
    #[error("unpinned pool index {pool_idx} (registry has {num_pools} pools)")]
    UnpinnedPoolIndex { pool_idx: u8, num_pools: usize },
    #[error("pool asset pair mismatch for pool {pool_idx}")]
    PoolAssetMismatch { pool_idx: u8 },
    #[error("zero trade amount or output below min_amount_out")]
    InvalidTradeAmounts,
    #[error("insufficient balance in asset {asset}: need {need}, have {have}")]
    InsufficientBalance { asset: u8, need: u64, have: u64 },
    #[error("requested slippage {requested_bps} bps exceeds pinned pool cap {pool_max_bps} bps")]
    SlippageCapExceeded {
        requested_bps: u16,
        pool_max_bps: u16,
    },
    #[error("min_amount_out violates exact oracle slippage floor")]
    OracleSlippageFloorBreached,
    #[error("action notional {notional_usd} exceeds per-action cap {cap_usd}")]
    PerActionCapExceeded { notional_usd: u64, cap_usd: u64 },
    #[error("sliding-window velocity cap exceeded: {projected_usd} > {cap_usd} over {window_slots} slots")]
    SlidingWindowVelocityExceeded {
        projected_usd: u64,
        cap_usd: u64,
        window_slots: u64,
    },
    #[error("epoch spend cap exceeded: {projected_usd} > {cap_usd}")]
    EpochSpendCapExceeded { projected_usd: u64, cap_usd: u64 },
    #[error("cumulative drawdown cap breached: post_nav {post_nav_usd} < min_allowed {min_allowed_usd} (hwm {hwm_usd})")]
    CumulativeDrawdownBreached {
        post_nav_usd: u64,
        min_allowed_usd: u64,
        hwm_usd: u64,
    },
    #[error("invalid oracle reference price (must be > 0 for active assets)")]
    InvalidOraclePrice,
    #[error("arithmetic overflow during policy evaluation")]
    ArithmeticOverflow,
    #[error(transparent)]
    PositionLimit(#[from] LimitError),
}

/// Snapshot of pending state transition produced by [`PolicyEngine::prepare`].
/// Committing this transition advances nonces, velocity windows, and HWM only
/// after the broker has durably written its audit log entry.
#[derive(Clone, Debug)]
pub struct PreparedAction {
    pub action: AgentVaultAction,
    pub position_check: PositionCheckResult,
    pub receipt: PolicyAdmissionReceipt,
    pub pool_id: Option<[u8; 32]>,
    pub policy_version: u64,
    pub policy_hash: [u8; 32],
    pub pre_balances: [u64; MAX_ASSETS],
    pub oracle_prices: [u64; MAX_ASSETS],
    pub executed_amount_out: u64,
    next_nonce: u64,
    next_slot: u64,
    next_epoch: u64,
    next_epoch_spent_usd: u64,
    next_hwm_usd: u64,
    notional_usd: u64,
    pause_vault: bool,
}

impl PreparedAction {
    /// Materialize the canonical signed wire payload for this prepared action.
    pub fn to_execute_typed_action_wire(&self) -> ExecuteTypedActionWire {
        ExecuteTypedActionWire::from_action_parts(
            self.action,
            self.pool_id,
            self.pre_balances,
            self.oracle_prices,
            self.executed_amount_out,
            self.position_check.headrooms.clone(),
        )
    }
}

/// Monotonic anti-rollback seal binding a persisted [`PolicyEngine`] snapshot's
/// generation, nonce, slot, policy version, and BLAKE3 snapshot digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StateSeal {
    pub generation: u64,
    pub last_nonce: u64,
    pub last_slot: u64,
    pub policy_version: u64,
    pub snapshot_digest: [u8; 32],
}

/// Deterministic off-chain policy engine enforcing owner-signed `VaultPolicy`,
/// cumulative drawdown, sliding-window & epoch velocity caps, and linear
/// portfolio/position limits.
#[derive(Clone, Debug)]
pub struct PolicyEngine {
    signed_policy: SignedVaultPolicy,
    policy_hash: [u8; 32],
    state_generation: u64,
    high_water_mark_usd: u64,
    last_nonce: u64,
    last_slot: u64,
    current_epoch: u64,
    epoch_spent_usd: u64,
    /// Sliding window of `(slot, notional_usd)` entries.
    window_log: VecDeque<(u64, u64)>,
    paused: bool,
}

impl PolicyEngine {
    /// Construct a new `PolicyEngine` after verifying the owner's Ed25519
    /// signature on `signed_policy`.
    pub fn new(
        signed_policy: SignedVaultPolicy,
        initial_high_water_mark_usd: u64,
        initial_epoch: u64,
    ) -> Result<Self, PolicyError> {
        signed_policy.verify()?;
        if initial_high_water_mark_usd == 0 {
            return Err(PolicyError::InvalidPolicy(
                "initial_high_water_mark_usd must be > 0",
            ));
        }
        let policy_hash = signed_policy.policy.signing_digest();
        let initial_last_slot = initial_epoch.saturating_mul(signed_policy.policy.slots_per_epoch);
        Ok(Self {
            signed_policy,
            policy_hash,
            state_generation: 0,
            high_water_mark_usd: initial_high_water_mark_usd,
            last_nonce: 0,
            last_slot: initial_last_slot,
            current_epoch: initial_epoch,
            epoch_spent_usd: 0,
            window_log: VecDeque::new(),
            paused: false,
        })
    }

    pub fn policy(&self) -> &VaultPolicy {
        &self.signed_policy.policy
    }

    pub fn policy_hash(&self) -> [u8; 32] {
        self.policy_hash
    }

    pub fn state_generation(&self) -> u64 {
        self.state_generation
    }

    pub fn high_water_mark_usd(&self) -> u64 {
        self.high_water_mark_usd
    }

    pub fn last_nonce(&self) -> u64 {
        self.last_nonce
    }

    pub fn last_slot(&self) -> u64 {
        self.last_slot
    }

    pub fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    pub fn epoch_spent_usd(&self) -> u64 {
        self.epoch_spent_usd
    }

    pub fn window_log(&self) -> &VecDeque<(u64, u64)> {
        &self.window_log
    }

    pub fn is_paused(&self) -> bool {
        self.paused
    }

    /// Compute the canonical [`StateSeal`] for this engine state and its
    /// serialized `persisted_bytes`.
    pub fn state_seal(&self, persisted_bytes: &[u8]) -> StateSeal {
        StateSeal {
            generation: self.state_generation,
            last_nonce: self.last_nonce,
            last_slot: self.last_slot,
            policy_version: self.signed_policy.policy.policy_version,
            snapshot_digest: *blake3::hash(persisted_bytes).as_bytes(),
        }
    }

    /// Verify that this engine state and its serialized `persisted_bytes` have
    /// not rolled back behind or forked at the same generation as `sealed`.
    pub fn verify_against_seal(
        &self,
        persisted_bytes: &[u8],
        sealed: &StateSeal,
    ) -> Result<(), PolicyError> {
        if self.state_generation < sealed.generation
            || self.last_nonce < sealed.last_nonce
            || self.last_slot < sealed.last_slot
            || self.signed_policy.policy.policy_version < sealed.policy_version
        {
            return Err(PolicyError::SnapshotRollbackDetected {
                snapshot_generation: self.state_generation,
                sealed_generation: sealed.generation,
                snapshot_nonce: self.last_nonce,
                sealed_nonce: sealed.last_nonce,
                snapshot_slot: self.last_slot,
                sealed_slot: sealed.last_slot,
            });
        }
        if self.state_generation == sealed.generation
            && *blake3::hash(persisted_bytes).as_bytes() != sealed.snapshot_digest
        {
            return Err(PolicyError::SnapshotDigestMismatch);
        }
        Ok(())
    }

    /// Ratchet the high-water mark strictly from broker-verified settled on-chain
    /// balances and verified oracle reference prices.
    ///
    /// Increments `state_generation` if and only if `high_water_mark_usd`
    /// increases, and returns the updated high-water mark in USD-micros.
    pub fn record_verified_settlement(
        &mut self,
        verified_balances: &[u64; MAX_ASSETS],
        verified_oracle_prices: &[u64; MAX_ASSETS],
    ) -> Result<u64, PolicyError> {
        self.signed_policy.policy.position_limits.validate_shape()?;
        let n_assets = self.signed_policy.policy.position_limits.num_assets as usize;
        let nav_usd = compute_nav_usd(verified_balances, verified_oracle_prices, n_assets)
            .ok_or(PolicyError::InvalidOraclePrice)?;
        if nav_usd > self.high_water_mark_usd {
            let next_generation = self
                .state_generation
                .checked_add(1)
                .ok_or(PolicyError::ArithmeticOverflow)?;
            self.high_water_mark_usd = nav_usd;
            self.state_generation = next_generation;
        }
        Ok(self.high_water_mark_usd)
    }

    /// Serialize the monotonic policy engine state (`state_generation`, `last_nonce`,
    /// `last_slot`, `current_epoch`, `epoch_spent_usd`, `high_water_mark_usd`,
    /// `window_log`, `paused`) into a canonical little-endian byte snapshot
    /// authenticated with a keyed BLAKE3 MAC derived from `auth_key`.
    pub fn to_persisted_bytes(&self, auth_key: &[u8; 32]) -> Vec<u8> {
        let policy = &self.signed_policy.policy;
        let body_len = 8 + 4 + 32 * 4 + 8 * 7 + 1 + 4 + self.window_log.len() * 16;
        let mut out = Vec::with_capacity(body_len + 32);
        out.extend_from_slice(&PERSISTED_STATE_MAGIC);
        out.extend_from_slice(&PERSISTED_STATE_VERSION.to_le_bytes());
        out.extend_from_slice(&policy.program_id);
        out.extend_from_slice(&policy.vault_id);
        out.extend_from_slice(&policy.cluster_id);
        out.extend_from_slice(&self.policy_hash);
        out.extend_from_slice(&policy.policy_version.to_le_bytes());
        out.extend_from_slice(&self.state_generation.to_le_bytes());
        out.extend_from_slice(&self.high_water_mark_usd.to_le_bytes());
        out.extend_from_slice(&self.last_nonce.to_le_bytes());
        out.extend_from_slice(&self.last_slot.to_le_bytes());
        out.extend_from_slice(&self.current_epoch.to_le_bytes());
        out.extend_from_slice(&self.epoch_spent_usd.to_le_bytes());
        out.push(u8::from(self.paused));
        out.extend_from_slice(&(self.window_log.len() as u32).to_le_bytes());
        for &(slot, spent) in &self.window_log {
            out.extend_from_slice(&slot.to_le_bytes());
            out.extend_from_slice(&spent.to_le_bytes());
        }
        let mac_key = blake3::derive_key(PERSISTED_STATE_MAC_DOMAIN, auth_key);
        let mac = blake3::keyed_hash(&mac_key, &out);
        out.extend_from_slice(mac.as_bytes());
        out
    }

    /// Authenticate and restore a [`PolicyEngine`] from canonical bytes produced by
    /// [`Self::to_persisted_bytes`], enforcing exact MAC authentication, owner-signed policy
    /// binding, and monotonic state invariants so restarts preserve nonces and spend caps.
    pub fn from_persisted_bytes(
        bytes: &[u8],
        signed_policy: SignedVaultPolicy,
        auth_key: &[u8; 32],
    ) -> Result<Self, PolicyError> {
        const FIXED_BODY_LEN: usize = 8 + 4 + 32 * 4 + 8 * 7 + 1 + 4;
        if bytes.len() < FIXED_BODY_LEN + 32 {
            return Err(PolicyError::CorruptPersistedState("truncated snapshot"));
        }
        let body = &bytes[..bytes.len() - 32];
        let tag = &bytes[bytes.len() - 32..];
        let mac_key = blake3::derive_key(PERSISTED_STATE_MAC_DOMAIN, auth_key);
        let expected_mac = blake3::keyed_hash(&mac_key, body);
        let mut diff = 0u8;
        for (a, b) in expected_mac.as_bytes().iter().zip(tag.iter()) {
            diff |= a ^ b;
        }
        if diff != 0 {
            return Err(PolicyError::CorruptPersistedState("MAC verification failed"));
        }

        signed_policy.verify()?;
        let policy = &signed_policy.policy;
        let expected_policy_hash = policy.signing_digest();

        if &body[0..8] != &PERSISTED_STATE_MAGIC {
            return Err(PolicyError::CorruptPersistedState("bad magic"));
        }
        let version = u32::from_le_bytes(body[8..12].try_into().unwrap());
        if version != PERSISTED_STATE_VERSION {
            return Err(PolicyError::CorruptPersistedState("unsupported version"));
        }
        let program_id: [u8; 32] = body[12..44].try_into().unwrap();
        let vault_id: [u8; 32] = body[44..76].try_into().unwrap();
        let cluster_id: [u8; 32] = body[76..108].try_into().unwrap();
        let policy_hash: [u8; 32] = body[108..140].try_into().unwrap();
        let policy_version = u64::from_le_bytes(body[140..148].try_into().unwrap());
        let state_generation = u64::from_le_bytes(body[148..156].try_into().unwrap());
        let high_water_mark_usd = u64::from_le_bytes(body[156..164].try_into().unwrap());
        let last_nonce = u64::from_le_bytes(body[164..172].try_into().unwrap());
        let last_slot = u64::from_le_bytes(body[172..180].try_into().unwrap());
        let current_epoch = u64::from_le_bytes(body[180..188].try_into().unwrap());
        let epoch_spent_usd = u64::from_le_bytes(body[188..196].try_into().unwrap());
        let paused_byte = body[196];
        let window_len = u32::from_le_bytes(body[197..201].try_into().unwrap()) as usize;

        if program_id != policy.program_id
            || vault_id != policy.vault_id
            || cluster_id != policy.cluster_id
            || policy_hash != expected_policy_hash
            || policy_version != policy.policy_version
        {
            return Err(PolicyError::CorruptPersistedState(
                "persisted snapshot does not match signed policy",
            ));
        }
        if state_generation < last_nonce {
            return Err(PolicyError::CorruptPersistedState(
                "state_generation behind last_nonce",
            ));
        }
        if high_water_mark_usd == 0 {
            return Err(PolicyError::CorruptPersistedState("zero high_water_mark_usd"));
        }
        let paused = match paused_byte {
            0 => false,
            1 => true,
            _ => return Err(PolicyError::CorruptPersistedState("invalid paused flag")),
        };
        if current_epoch != policy.epoch_for_slot(last_slot) {
            return Err(PolicyError::CorruptPersistedState(
                "current_epoch does not match last_slot",
            ));
        }
        let expected_body_len = FIXED_BODY_LEN
            .checked_add(
                window_len
                    .checked_mul(16)
                    .ok_or(PolicyError::CorruptPersistedState("window_len overflow"))?,
            )
            .ok_or(PolicyError::CorruptPersistedState("body length overflow"))?;
        if body.len() != expected_body_len {
            return Err(PolicyError::CorruptPersistedState("window_log length mismatch"));
        }

        let mut window_log = VecDeque::with_capacity(window_len);
        let mut prev_slot = 0u64;
        for i in 0..window_len {
            let off = FIXED_BODY_LEN + i * 16;
            let slot = u64::from_le_bytes(body[off..off + 8].try_into().unwrap());
            let spent = u64::from_le_bytes(body[off + 8..off + 16].try_into().unwrap());
            if slot > last_slot || (i > 0 && slot < prev_slot) {
                return Err(PolicyError::CorruptPersistedState(
                    "non-monotonic or future window_log slot",
                ));
            }
            prev_slot = slot;
            window_log.push_back((slot, spent));
        }

        Ok(Self {
            signed_policy,
            policy_hash,
            state_generation,
            high_water_mark_usd,
            last_nonce,
            last_slot,
            current_epoch,
            epoch_spent_usd,
            window_log,
            paused,
        })
    }

    /// Apply an owner-signed policy update (strictly increasing `policy_version`,
    /// same `program_id`, `vault_id`, `cluster_id`, and `owner_pubkey`). Also unpauses the vault if paused.
    pub fn update_policy(&mut self, next: SignedVaultPolicy) -> Result<(), PolicyError> {
        next.verify()?;
        if next.policy.program_id != self.signed_policy.policy.program_id
            || next.policy.vault_id != self.signed_policy.policy.vault_id
            || next.policy.cluster_id != self.signed_policy.policy.cluster_id
            || next.policy.owner_pubkey != self.signed_policy.policy.owner_pubkey
        {
            return Err(PolicyError::PolicyIdentityMismatch);
        }
        if next.policy.policy_version <= self.signed_policy.policy.policy_version {
            return Err(PolicyError::StalePolicyVersion {
                got: next.policy.policy_version,
                current: self.signed_policy.policy.policy_version,
            });
        }
        let next_generation = self
            .state_generation
            .checked_add(1)
            .ok_or(PolicyError::ArithmeticOverflow)?;
        self.policy_hash = next.policy.signing_digest();
        self.signed_policy = next;
        self.state_generation = next_generation;
        self.paused = false;
        Ok(())
    }

    /// Phase 1 (pure, non-mutating): validate `action` against every policy rule,
    /// velocity cap, cumulative drawdown floor, and linear position limit,
    /// returning a [`PreparedAction`] carrying the post-trade headrooms and
    /// `keygate` admission receipt.
    pub fn prepare(
        &self,
        action: AgentVaultAction,
        ctx: &EvaluationContext,
    ) -> Result<PreparedAction, PolicyError> {
        let policy = &self.signed_policy.policy;

        if self.paused {
            return Err(PolicyError::VaultPaused);
        }

        let expected_nonce = self
            .last_nonce
            .checked_add(1)
            .ok_or(PolicyError::ArithmeticOverflow)?;
        if action.nonce() != expected_nonce {
            return Err(PolicyError::StaleNonce {
                got: action.nonce(),
                expected: expected_nonce,
            });
        }

        if ctx.current_slot < self.last_slot {
            return Err(PolicyError::SlotRegression {
                current_slot: ctx.current_slot,
                last_slot: self.last_slot,
            });
        }
        // Derive the epoch strictly from `ctx.current_slot` so a caller cannot reset epoch spend
        // caps by bumping `ctx.current_epoch` without advancing the slot across an epoch boundary.
        let derived_epoch = policy.epoch_for_slot(ctx.current_slot);
        if ctx.current_epoch != derived_epoch {
            return Err(PolicyError::EpochSlotMismatch {
                claimed_epoch: ctx.current_epoch,
                derived_epoch,
                slot: ctx.current_slot,
            });
        }
        if derived_epoch < self.current_epoch {
            return Err(PolicyError::SlotRegression {
                current_slot: ctx.current_slot,
                last_slot: self.last_slot,
            });
        }
        if ctx.current_slot > action.deadline_slot() {
            return Err(PolicyError::DeadlineExpired {
                current_slot: ctx.current_slot,
                deadline_slot: action.deadline_slot(),
            });
        }

        let n_assets = policy.position_limits.num_assets as usize;
        let oracle_prices_commitment = compute_oracle_prices_commitment(&ctx.oracle_prices);

        match action {
            AgentVaultAction::EmergencyPause { .. } => {
                let nav = compute_nav_usd(&ctx.pre_balances, &ctx.oracle_prices, n_assets)
                    .ok_or(PolicyError::InvalidOraclePrice)?;
                let position_check = policy.position_limits.check(ctx.pre_balances)?;
                let receipt = PolicyAdmissionReceipt::build(
                    policy.vault_id,
                    policy.cluster_id,
                    self.policy_hash,
                    policy.policy_version,
                    action.action_digest(),
                    position_check.digest(),
                    oracle_prices_commitment,
                    ctx.current_slot,
                    derived_epoch,
                    expected_nonce,
                    0,
                    nav,
                    self.high_water_mark_usd,
                );
                let next_epoch_spent = if derived_epoch > self.current_epoch {
                    0
                } else {
                    self.epoch_spent_usd
                };
                Ok(PreparedAction {
                    action,
                    position_check,
                    receipt,
                    pool_id: None,
                    policy_version: policy.policy_version,
                    policy_hash: self.policy_hash,
                    pre_balances: ctx.pre_balances,
                    oracle_prices: ctx.oracle_prices,
                    executed_amount_out: 0,
                    next_nonce: expected_nonce,
                    next_slot: ctx.current_slot,
                    next_epoch: derived_epoch,
                    next_epoch_spent_usd: next_epoch_spent,
                    next_hwm_usd: self.high_water_mark_usd,
                    notional_usd: 0,
                    pause_vault: true,
                })
            }
            AgentVaultAction::SwapPinned {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                ..
            }
            | AgentVaultAction::Rebalance {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                ..
            } => {
                let pool = policy.pinned_pools.get(pool_idx as usize).ok_or(
                    PolicyError::UnpinnedPoolIndex {
                        pool_idx,
                        num_pools: policy.pinned_pools.len(),
                    },
                )?;

                if pool.in_asset != in_asset
                    || pool.out_asset != out_asset
                    || in_asset == out_asset
                    || (in_asset as usize) >= n_assets
                    || (out_asset as usize) >= n_assets
                {
                    return Err(PolicyError::PoolAssetMismatch { pool_idx });
                }

                if amount_in == 0 || min_amount_out == 0 || ctx.executed_amount_out < min_amount_out
                {
                    return Err(PolicyError::InvalidTradeAmounts);
                }

                let have_in = ctx.pre_balances[in_asset as usize];
                if amount_in > have_in {
                    return Err(PolicyError::InsufficientBalance {
                        asset: in_asset,
                        need: amount_in,
                        have: have_in,
                    });
                }

                if max_slippage_bps > pool.max_slippage_bps {
                    return Err(PolicyError::SlippageCapExceeded {
                        requested_bps: max_slippage_bps,
                        pool_max_bps: pool.max_slippage_bps,
                    });
                }

                let price_in = ctx.oracle_prices[in_asset as usize];
                let price_out = ctx.oracle_prices[out_asset as usize];
                let slip_ok = check_slippage_floor(
                    amount_in,
                    price_in,
                    min_amount_out,
                    price_out,
                    max_slippage_bps,
                )
                .ok_or(PolicyError::InvalidOraclePrice)?;
                if !slip_ok {
                    return Err(PolicyError::OracleSlippageFloorBreached);
                }

                let notional_usd = compute_notional_usd(amount_in, price_in)
                    .ok_or(PolicyError::ArithmeticOverflow)?;
                if notional_usd > policy.max_action_notional_usd {
                    return Err(PolicyError::PerActionCapExceeded {
                        notional_usd,
                        cap_usd: policy.max_action_notional_usd,
                    });
                }

                // Sliding-window velocity cap across `[current_slot - window, current_slot]`.
                let window_start = ctx.current_slot.saturating_sub(policy.sliding_window_slots);
                let mut window_sum: u64 = 0;
                for &(slot, spent) in &self.window_log {
                    if slot >= window_start {
                        window_sum = window_sum
                            .checked_add(spent)
                            .ok_or(PolicyError::ArithmeticOverflow)?;
                    }
                }
                let projected_window = window_sum
                    .checked_add(notional_usd)
                    .ok_or(PolicyError::ArithmeticOverflow)?;
                if projected_window > policy.sliding_window_cap_usd {
                    return Err(PolicyError::SlidingWindowVelocityExceeded {
                        projected_usd: projected_window,
                        cap_usd: policy.sliding_window_cap_usd,
                        window_slots: policy.sliding_window_slots,
                    });
                }

                // Per-epoch cumulative spend cap (resets ONLY on slot-derived epoch rollover).
                let base_epoch_spent = if derived_epoch > self.current_epoch {
                    0
                } else {
                    self.epoch_spent_usd
                };
                let projected_epoch = base_epoch_spent
                    .checked_add(notional_usd)
                    .ok_or(PolicyError::ArithmeticOverflow)?;
                if projected_epoch > policy.epoch_spend_cap_usd {
                    return Err(PolicyError::EpochSpendCapExceeded {
                        projected_usd: projected_epoch,
                        cap_usd: policy.epoch_spend_cap_usd,
                    });
                }

                // Verified pre-trade NAV from broker-authoritative balances.
                let pre_nav_usd = compute_nav_usd(&ctx.pre_balances, &ctx.oracle_prices, n_assets)
                    .ok_or(PolicyError::InvalidOraclePrice)?;

                // Worst-case post-trade portfolio vector using the action's hard `min_amount_out`
                // floor, plus the quoted post-trade portfolio vector x' using `executed_amount_out`.
                let remaining_in = have_in
                    .checked_sub(amount_in)
                    .ok_or(PolicyError::ArithmeticOverflow)?;
                let mut worst_post_balances = ctx.pre_balances;
                worst_post_balances[in_asset as usize] = remaining_in;
                worst_post_balances[out_asset as usize] = worst_post_balances[out_asset as usize]
                    .checked_add(min_amount_out)
                    .ok_or(PolicyError::ArithmeticOverflow)?;

                let mut post_balances = ctx.pre_balances;
                post_balances[in_asset as usize] = remaining_in;
                post_balances[out_asset as usize] = post_balances[out_asset as usize]
                    .checked_add(ctx.executed_amount_out)
                    .ok_or(PolicyError::ArithmeticOverflow)?;

                // Cumulative drawdown check against monotonically ratcheted HWM.
                // Check the minimum of worst-case (`min_amount_out`) and quoted
                // (`executed_amount_out`) post-trade NAV so a compromised caller cannot
                // hide a drawdown breach by inflating `ctx.executed_amount_out`.
                let worst_post_nav_usd =
                    compute_nav_usd(&worst_post_balances, &ctx.oracle_prices, n_assets)
                        .ok_or(PolicyError::InvalidOraclePrice)?;
                let post_nav_usd = compute_nav_usd(&post_balances, &ctx.oracle_prices, n_assets)
                    .ok_or(PolicyError::InvalidOraclePrice)?;
                let effective_post_nav_usd = worst_post_nav_usd.min(post_nav_usd);
                // Only ratchet HWM from verified pre-trade on-chain balances (`pre_nav_usd`),
                // never from unverified caller-supplied `ctx.executed_amount_out`.
                let next_hwm_usd = self.high_water_mark_usd.max(pre_nav_usd);
                let min_allowed_usd =
                    min_allowed_nav(next_hwm_usd, policy.max_drawdown_bps)
                        .ok_or(PolicyError::ArithmeticOverflow)?;
                if effective_post_nav_usd < min_allowed_usd {
                    return Err(PolicyError::CumulativeDrawdownBreached {
                        post_nav_usd: effective_post_nav_usd,
                        min_allowed_usd,
                        hwm_usd: next_hwm_usd,
                    });
                }

                // Deterministic linear portfolio/position limits (`A x' <= b`), verified on both
                // worst-case (`min_amount_out`) and quoted (`executed_amount_out`) post-balances.
                policy.position_limits.check(worst_post_balances)?;
                let position_check = policy.position_limits.check(post_balances)?;

                let receipt = PolicyAdmissionReceipt::build(
                    policy.vault_id,
                    policy.cluster_id,
                    self.policy_hash,
                    policy.policy_version,
                    action.action_digest(),
                    position_check.digest(),
                    oracle_prices_commitment,
                    ctx.current_slot,
                    derived_epoch,
                    expected_nonce,
                    notional_usd,
                    post_nav_usd,
                    next_hwm_usd,
                );

                Ok(PreparedAction {
                    action,
                    position_check,
                    receipt,
                    pool_id: Some(pool.pool_id),
                    policy_version: policy.policy_version,
                    policy_hash: self.policy_hash,
                    pre_balances: ctx.pre_balances,
                    oracle_prices: ctx.oracle_prices,
                    executed_amount_out: ctx.executed_amount_out,
                    next_nonce: expected_nonce,
                    next_slot: ctx.current_slot,
                    next_epoch: derived_epoch,
                    next_epoch_spent_usd: projected_epoch,
                    next_hwm_usd,
                    notional_usd,
                    pause_vault: false,
                })
            }
        }
    }

    /// Phase 2: commit a [`PreparedAction`] to the engine's monotonic state.
    ///
    /// Enforces exact `policy_version` and `policy_hash` match (preventing a
    /// stale `PreparedAction` from committing after `update_policy()`), paused
    /// state, strict monotonic nonce, and non-regressing slot.
    pub fn commit(&mut self, prepared: &PreparedAction) -> Result<(), PolicyError> {
        if self.paused {
            return Err(PolicyError::VaultPaused);
        }
        let current_version = self.signed_policy.policy.policy_version;
        if prepared.policy_version != current_version
            || prepared.policy_hash != self.policy_hash
            || prepared.receipt.policy_version != current_version
            || prepared.receipt.policy_hash != self.policy_hash
        {
            return Err(PolicyError::PreparedPolicyMismatch {
                prepared_version: prepared.policy_version,
                current_version,
            });
        }
        let expected_nonce = self
            .last_nonce
            .checked_add(1)
            .ok_or(PolicyError::ArithmeticOverflow)?;
        if prepared.next_nonce != expected_nonce {
            return Err(PolicyError::StaleNonce {
                got: prepared.next_nonce,
                expected: expected_nonce,
            });
        }
        if prepared.next_slot < self.last_slot {
            return Err(PolicyError::SlotRegression {
                current_slot: prepared.next_slot,
                last_slot: self.last_slot,
            });
        }
        let next_generation = self
            .state_generation
            .checked_add(1)
            .ok_or(PolicyError::ArithmeticOverflow)?;
        if prepared.notional_usd > 0 {
            if let Some(&(last_slot, last_usd)) = self.window_log.back() {
                if last_slot == prepared.next_slot {
                    last_usd
                        .checked_add(prepared.notional_usd)
                        .ok_or(PolicyError::ArithmeticOverflow)?;
                }
            }
        }
        self.state_generation = next_generation;
        self.last_nonce = prepared.next_nonce;
        self.last_slot = prepared.next_slot;
        self.current_epoch = prepared.next_epoch;
        self.epoch_spent_usd = prepared.next_epoch_spent_usd;
        self.high_water_mark_usd = prepared.next_hwm_usd;
        if prepared.pause_vault {
            self.paused = true;
        }
        let window_start = self
            .last_slot
            .saturating_sub(self.signed_policy.policy.sliding_window_slots);
        while let Some(&(slot, _)) = self.window_log.front() {
            if slot < window_start {
                self.window_log.pop_front();
            } else {
                break;
            }
        }
        if prepared.notional_usd > 0 {
            match self.window_log.back_mut() {
                Some((last_slot, last_usd)) if *last_slot == prepared.next_slot => {
                    *last_usd = last_usd
                        .checked_add(prepared.notional_usd)
                        .ok_or(PolicyError::ArithmeticOverflow)?;
                }
                _ => {
                    self.window_log
                        .push_back((prepared.next_slot, prepared.notional_usd));
                }
            }
        }
        Ok(())
    }

    /// Convenience helper running [`Self::prepare`] followed immediately by [`Self::commit`].
    pub fn evaluate_and_commit(
        &mut self,
        action: AgentVaultAction,
        ctx: &EvaluationContext,
    ) -> Result<PreparedAction, PolicyError> {
        let prepared = self.prepare(action, ctx)?;
        self.commit(&prepared)?;
        Ok(prepared)
    }
}

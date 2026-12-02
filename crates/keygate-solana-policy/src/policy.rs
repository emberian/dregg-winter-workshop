//! Owner-signed `VaultPolicy` and deterministic `PolicyEngine` enforcing:
//! - Pinned pool registry (no unpinned/honeypot pools),
//! - Per-action notional cap and exact oracle slippage floor,
//! - Sliding-window slot velocity cap and per-epoch cumulative spend cap,
//! - Cumulative drawdown cap from monotonically ratcheted high-water mark,
//! - Convex risk polytope `A x' <= b` with explicit slack & Farkas dual witness,
//! - Monotonic nonces, slot deadlines, and two-phase validate-then-commit so
//!   broker signing can perform audit-before-effect atomically.

use crate::polytope::{
    check_slippage_floor, compute_nav_usd, compute_notional_usd, min_allowed_nav, PolytopeError,
    PolytopeWitness, RiskPolytope,
};
use crate::schema::{
    AgentVaultAction, ExecuteTypedActionWire, BPS_DENOM, MAX_ASSETS, MAX_PINNED_POOLS,
    MAX_POLYTOPE_ROWS,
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
    pub vault_id: [u8; 32],
    pub owner_pubkey: [u8; 32],
    pub broker_pubkey: [u8; 32],
    pub policy_version: u64,
    pub max_action_notional_usd: u64,
    pub max_drawdown_bps: u16,
    pub epoch_spend_cap_usd: u64,
    pub sliding_window_slots: u64,
    pub sliding_window_cap_usd: u64,
    pub pinned_pools: Vec<PinnedPool>,
    pub risk_polytope: RiskPolytope,
}

impl VaultPolicy {
    /// Validate internal policy invariants (bounds, pool asset indices, shape).
    pub fn validate(&self) -> Result<(), PolicyError> {
        if self.owner_pubkey == [0u8; 32] || self.broker_pubkey == [0u8; 32] {
            return Err(PolicyError::InvalidPolicy("zero owner or broker pubkey"));
        }
        if self.policy_version == 0 {
            return Err(PolicyError::InvalidPolicy("policy_version must be >= 1"));
        }
        if (self.max_drawdown_bps as u64) > BPS_DENOM {
            return Err(PolicyError::InvalidPolicy("max_drawdown_bps > 10_000"));
        }
        if self.pinned_pools.len() > MAX_PINNED_POOLS {
            return Err(PolicyError::InvalidPolicy("too many pinned pools"));
        }
        if self.risk_polytope.rows.len() > MAX_POLYTOPE_ROWS {
            return Err(PolicyError::InvalidPolicy("too many polytope rows"));
        }
        self.risk_polytope.validate_shape()?;
        let n_assets = self.risk_polytope.num_assets;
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
        let mut out = Vec::with_capacity(512);
        out.extend_from_slice(&self.vault_id);
        out.extend_from_slice(&self.owner_pubkey);
        out.extend_from_slice(&self.broker_pubkey);
        out.extend_from_slice(&self.policy_version.to_le_bytes());
        out.extend_from_slice(&self.max_action_notional_usd.to_le_bytes());
        out.extend_from_slice(&self.max_drawdown_bps.to_le_bytes());
        out.extend_from_slice(&self.epoch_spend_cap_usd.to_le_bytes());
        out.extend_from_slice(&self.sliding_window_slots.to_le_bytes());
        out.extend_from_slice(&self.sliding_window_cap_usd.to_le_bytes());
        out.push(self.pinned_pools.len() as u8);
        for pool in &self.pinned_pools {
            pool.write_wire(&mut out);
        }
        out.push(self.risk_polytope.num_assets);
        out.push(self.risk_polytope.rows.len() as u8);
        for row in &self.risk_polytope.rows {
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
    /// Optional explicit non-negative dual weights `y_i` for the Farkas check.
    pub dual_weights: Option<Vec<u64>>,
}

/// Cryptographic admission receipt emitted by [`PolicyEngine`] binding the
/// verified policy, closed action, polytope witness, and updated risk telemetry.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PolicyAdmissionReceipt {
    pub vault_id: [u8; 32],
    pub policy_hash: [u8; 32],
    pub policy_version: u64,
    pub action_hash: [u8; 32],
    pub witness_hash: [u8; 32],
    pub slot: u64,
    pub epoch: u64,
    pub nonce: u64,
    pub notional_usd: u64,
    pub post_nav_usd: u64,
    pub high_water_mark_usd: u64,
    pub receipt_digest: [u8; 32],
}

impl PolicyAdmissionReceipt {
    #[allow(clippy::too_many_arguments)]
    fn build(
        vault_id: [u8; 32],
        policy_hash: [u8; 32],
        policy_version: u64,
        action_hash: [u8; 32],
        witness_hash: [u8; 32],
        slot: u64,
        epoch: u64,
        nonce: u64,
        notional_usd: u64,
        post_nav_usd: u64,
        high_water_mark_usd: u64,
    ) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(RECEIPT_DOMAIN.as_bytes());
        h.update(&vault_id);
        h.update(&policy_hash);
        h.update(&policy_version.to_le_bytes());
        h.update(&action_hash);
        h.update(&witness_hash);
        h.update(&slot.to_le_bytes());
        h.update(&epoch.to_le_bytes());
        h.update(&nonce.to_le_bytes());
        h.update(&notional_usd.to_le_bytes());
        h.update(&post_nav_usd.to_le_bytes());
        h.update(&high_water_mark_usd.to_le_bytes());
        let receipt_digest = *h.finalize().as_bytes();
        Self {
            vault_id,
            policy_hash,
            policy_version,
            action_hash,
            witness_hash,
            slot,
            epoch,
            nonce,
            notional_usd,
            post_nav_usd,
            high_water_mark_usd,
            receipt_digest,
        }
    }
}

/// Canonical domain-separated 32-byte digest signed by the broker Ed25519 key
/// over an admitted action + witness + receipt.
pub fn broker_action_signing_digest(
    vault_id: &[u8; 32],
    action: &AgentVaultAction,
    witness: &PolytopeWitness,
    receipt: &PolicyAdmissionReceipt,
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(32 + 64 + 32 + 32);
    buf.extend_from_slice(vault_id);
    buf.extend_from_slice(&action.to_wire_bytes());
    buf.extend_from_slice(&witness.digest());
    buf.extend_from_slice(&receipt.receipt_digest);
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
    #[error("prepared action bound to stale policy v{prepared_version} (current v{current_version})")]
    PreparedPolicyMismatch {
        prepared_version: u64,
        current_version: u64,
    },
    #[error("vault is paused; owner-signed policy update required")]
    VaultPaused,
    #[error("stale or out-of-order nonce: got {got}, expected {expected}")]
    StaleNonce { got: u64, expected: u64 },
    #[error("action deadline expired: current_slot {current_slot} > deadline_slot {deadline_slot}")]
    DeadlineExpired { current_slot: u64, deadline_slot: u64 },
    #[error("slot regression: current_slot {current_slot} < last_slot {last_slot}")]
    SlotRegression { current_slot: u64, last_slot: u64 },
    #[error("unpinned pool index {pool_idx} (registry has {num_pools} pools)")]
    UnpinnedPoolIndex { pool_idx: u8, num_pools: usize },
    #[error("pool asset pair mismatch for pool {pool_idx}")]
    PoolAssetMismatch { pool_idx: u8 },
    #[error("zero trade amount or output below min_amount_out")]
    InvalidTradeAmounts,
    #[error("insufficient balance in asset {asset}: need {need}, have {have}")]
    InsufficientBalance { asset: u8, need: u64, have: u64 },
    #[error("requested slippage {requested_bps} bps exceeds pinned pool cap {pool_max_bps} bps")]
    SlippageCapExceeded { requested_bps: u16, pool_max_bps: u16 },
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
    Polytope(#[from] PolytopeError),
}

/// Snapshot of pending state transition produced by [`PolicyEngine::prepare`].
/// Committing this transition advances nonces, velocity windows, and HWM only
/// after the broker has durably written its audit log entry.
#[derive(Clone, Debug)]
pub struct PreparedAction {
    pub action: AgentVaultAction,
    pub witness: PolytopeWitness,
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
    /// Materialize the exact `dreggference-agent-vault::wire::ExecuteTypedActionArgs`
    /// instruction payload for this prepared action.
    pub fn to_execute_typed_action_wire(&self) -> ExecuteTypedActionWire {
        ExecuteTypedActionWire::from_action_parts(
            self.action,
            self.pool_id,
            self.pre_balances,
            self.oracle_prices,
            self.executed_amount_out,
            self.witness.slacks.clone(),
            self.witness.dual_weights.clone(),
            self.witness.dual_dot_b_minus_s,
            self.witness.dual_dot_at_y_x,
        )
    }
}

/// Deterministic off-chain policy engine enforcing owner-signed `VaultPolicy`,
/// cumulative drawdown, sliding-window & epoch velocity caps, and convex risk
/// polytope witnesses.
#[derive(Clone, Debug)]
pub struct PolicyEngine {
    signed_policy: SignedVaultPolicy,
    policy_hash: [u8; 32],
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
        Ok(Self {
            signed_policy,
            policy_hash,
            high_water_mark_usd: initial_high_water_mark_usd,
            last_nonce: 0,
            last_slot: 0,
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

    pub fn high_water_mark_usd(&self) -> u64 {
        self.high_water_mark_usd
    }

    pub fn last_nonce(&self) -> u64 {
        self.last_nonce
    }

    pub fn epoch_spent_usd(&self) -> u64 {
        self.epoch_spent_usd
    }

    pub fn is_paused(&self) -> bool {
        self.paused
    }

    /// Apply an owner-signed policy update (strictly increasing `policy_version`,
    /// same `vault_id` and `owner_pubkey`). Also unpauses the vault if paused.
    pub fn update_policy(&mut self, next: SignedVaultPolicy) -> Result<(), PolicyError> {
        next.verify()?;
        if next.policy.vault_id != self.signed_policy.policy.vault_id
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
        self.policy_hash = next.policy.signing_digest();
        self.signed_policy = next;
        self.paused = false;
        Ok(())
    }

    /// Phase 1 (pure, non-mutating): validate `action` against every policy rule,
    /// velocity cap, cumulative drawdown bound, and convex risk polytope row,
    /// returning a [`PreparedAction`] carrying the slack/Farkas witness and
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
        if ctx.current_slot > action.deadline_slot() {
            return Err(PolicyError::DeadlineExpired {
                current_slot: ctx.current_slot,
                deadline_slot: action.deadline_slot(),
            });
        }

        let n_assets = policy.risk_polytope.num_assets as usize;

        match action {
            AgentVaultAction::EmergencyPause { .. } => {
                let nav = compute_nav_usd(&ctx.pre_balances, &ctx.oracle_prices, n_assets)
                    .ok_or(PolicyError::InvalidOraclePrice)?;
                let witness =
                    policy
                        .risk_polytope
                        .prove_feasible(ctx.pre_balances, None, false)?;
                let receipt = PolicyAdmissionReceipt::build(
                    policy.vault_id,
                    self.policy_hash,
                    policy.policy_version,
                    action.action_digest(),
                    witness.digest(),
                    ctx.current_slot,
                    ctx.current_epoch,
                    expected_nonce,
                    0,
                    nav,
                    self.high_water_mark_usd,
                );
                let next_epoch_spent = if ctx.current_epoch > self.current_epoch {
                    0
                } else {
                    self.epoch_spent_usd
                };
                Ok(PreparedAction {
                    action,
                    witness,
                    receipt,
                    pool_id: None,
                    policy_version: policy.policy_version,
                    policy_hash: self.policy_hash,
                    pre_balances: ctx.pre_balances,
                    oracle_prices: ctx.oracle_prices,
                    executed_amount_out: 0,
                    next_nonce: expected_nonce,
                    next_slot: ctx.current_slot,
                    next_epoch: ctx.current_epoch.max(self.current_epoch),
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
            | AgentVaultAction::RebalancePolytope {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                ..
            } => {
                let require_active_dual =
                    matches!(action, AgentVaultAction::RebalancePolytope { .. });

                let pool = policy
                    .pinned_pools
                    .get(pool_idx as usize)
                    .ok_or(PolicyError::UnpinnedPoolIndex {
                        pool_idx,
                        num_pools: policy.pinned_pools.len(),
                    })?;

                if pool.in_asset != in_asset
                    || pool.out_asset != out_asset
                    || in_asset == out_asset
                    || (in_asset as usize) >= n_assets
                    || (out_asset as usize) >= n_assets
                {
                    return Err(PolicyError::PoolAssetMismatch { pool_idx });
                }

                if amount_in == 0
                    || min_amount_out == 0
                    || ctx.executed_amount_out < min_amount_out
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

                // Per-epoch cumulative spend cap.
                let base_epoch_spent = if ctx.current_epoch > self.current_epoch {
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

                // Exact post-trade portfolio vector x'.
                let mut post_balances = ctx.pre_balances;
                post_balances[in_asset as usize] = have_in
                    .checked_sub(amount_in)
                    .ok_or(PolicyError::ArithmeticOverflow)?;
                post_balances[out_asset as usize] = post_balances[out_asset as usize]
                    .checked_add(ctx.executed_amount_out)
                    .ok_or(PolicyError::ArithmeticOverflow)?;

                // Cumulative drawdown check against monotonically ratcheted HWM.
                let post_nav_usd = compute_nav_usd(&post_balances, &ctx.oracle_prices, n_assets)
                    .ok_or(PolicyError::InvalidOraclePrice)?;
                let min_allowed_usd =
                    min_allowed_nav(self.high_water_mark_usd, policy.max_drawdown_bps)
                        .ok_or(PolicyError::ArithmeticOverflow)?;
                if post_nav_usd < min_allowed_usd {
                    return Err(PolicyError::CumulativeDrawdownBreached {
                        post_nav_usd,
                        min_allowed_usd,
                        hwm_usd: self.high_water_mark_usd,
                    });
                }
                let next_hwm_usd = self.high_water_mark_usd.max(post_nav_usd);

                // Convex risk polytope A x' <= b + explicit slack & Farkas dual witness.
                let witness = policy.risk_polytope.prove_feasible(
                    post_balances,
                    ctx.dual_weights.clone(),
                    require_active_dual,
                )?;

                let receipt = PolicyAdmissionReceipt::build(
                    policy.vault_id,
                    self.policy_hash,
                    policy.policy_version,
                    action.action_digest(),
                    witness.digest(),
                    ctx.current_slot,
                    ctx.current_epoch,
                    expected_nonce,
                    notional_usd,
                    post_nav_usd,
                    next_hwm_usd,
                );

                Ok(PreparedAction {
                    action,
                    witness,
                    receipt,
                    pool_id: Some(pool.pool_id),
                    policy_version: policy.policy_version,
                    policy_hash: self.policy_hash,
                    pre_balances: ctx.pre_balances,
                    oracle_prices: ctx.oracle_prices,
                    executed_amount_out: ctx.executed_amount_out,
                    next_nonce: expected_nonce,
                    next_slot: ctx.current_slot,
                    next_epoch: ctx.current_epoch.max(self.current_epoch),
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
            self.window_log
                .push_back((prepared.next_slot, prepared.notional_usd));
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

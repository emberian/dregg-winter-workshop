//! `keygate-solana-policy`: deterministic Solana signing policy engine with
//! closed dCBOR action schema (`DcborTreeAut`), pinned pool allowlists,
//! spend/velocity/drawdown guardrails, and linear portfolio/position limits.
//!
//! Every policy check enforced here runs inside the isolated broker process
//! even when the untrusted AI agent is compromised by prompt injection:
//! 1. The agent never possesses Ed25519 private keys.
//! 2. The agent can only submit closed, zero-free-text typed actions validated
//!    by [`DcborTreeAut`] (zero arbitrary instructions, accounts, or memos).
//! 3. Cumulative drawdown from a monotonically ratcheted high-water mark and
//!    sliding-window + epoch spend caps stop slow-bleed and burst drains.
//! 4. Every post-trade balance vector `x'` is checked against the owner's
//!    signed linear position/concentration limits (`A x' <= b`) in exact `i128`
//!    arithmetic.
//!
//! [`channel`] is a second closed grammar and stateful policy, for releasing
//! `DRGTAB01` (`dregg-tab` `DTIK0001`) post-quantum PayWord inference-tab ticks
//! and authorizing `OPEN_PQ_TAB` / `OPEN_ANON_POOL_TAB` escrow terms. [`passkey`]
//! authorizes delegating such a tab authority from a pinned custody root: the
//! owner's WebAuthn P-256 passkey assertion AND a post-quantum `Baggy` signature
//! by the key enrolled with that root, over the same action digest.

pub mod channel;
pub mod limits;
pub mod passkey;
pub mod policy;
pub mod schema;

pub use channel::{
    custody_epoch, pool_tab_nonce, settle_dom, tab_chain_id, ChannelError, ChannelLedger, ChannelPolicy, ChannelPolicyEngine,
    OpenPqTabArgs, PoolTabTerms, PreparedTabRelease, SignedChannelPolicy, TabEscrow,
    TabEscrowError, TabTickFrame, TabTickRelease, TabTickVerifier, TabTickVoucher, TabVoucherError,
    CHAIN_ID_DOMAIN, CHANNEL_POLICY_LEN, CHANNEL_POLICY_SIGN_DOMAIN, CUSTODY_EPOCH_SECS,
    MAX_ALLOWANCE_TICKS, NO_EXPIRY_EPOCH, SETTLE_DOM_DOMAIN,
    MAX_CLAIM_STEP_TICKS, MAX_TAB_ACTION_DCBOR_BYTES, MAX_TICK_STEP, MAX_WINDOW_ENTRIES,
    MAX_WINDOW_SECS, MIN_CLAIM_GRACE_SLOTS, POOL_NONCE_DOMAIN, PQ_TAB_DISC,
    SIGNED_CHANNEL_POLICY_LEN, TAB_TICK_WIRE_BYTES, TAB_TICK_WIRE_MAGIC, TAB_VOUCHER_WIRE_BYTES,
    TAB_VOUCHER_WIRE_MAGIC, TAG_RELEASE_TAB_TICK,
};

pub use passkey::{
    anon_pool_pq_leg_message, blake3_pair, blinded_key_commitment, channel_key_commitment,
    channel_key_principal, custody_grant, custody_root_id, delegation_challenge, key_principal,
    passkey_principal, within_ceiling, derive_commitment_blind, derive_nullifier_key,
    derive_pool_nullifier_key, drgtab_chain_id, es256_cose_key, pool_chan_nym, pool_id_leaf,
    pool_merkle_root, pool_nullifier, pool_pk_hash, pool_pq_bind, redelegation_ticket_nonce,
    root_pq_leg_message, spend_ticket_nonce, verify_anon_pool_spend_zk_bundle,
    verify_anon_pool_zk_bundle, verify_root_authorization, AnonPoolPolicy, ChannelDelegationScope,
    DelegationBundle, PasskeyAssertion, PasskeyCeilings, PasskeyError, PasskeyOwnerPin,
    PasskeyProof, PoolDelegationBundle, PoolStatement, PoolWitness, RequireConjunctivePqSignature,
    TabVoucherBinding, UnifiedDelegationBundle, VerifiedPoolDelegation, ANON_POOL_PQ_LEG_DOMAIN,
    CUSTODY_ROOT_DOMAIN, DEFAULT_POOL_DEPTH, DEFAULT_STATEMENT_BASE, DELEGATE_DOMAIN,
    FAST_POOL_DEPTH, KEY_COMMIT_DOMAIN, MAX_POOL_DEPTH, MAX_ZK_BUNDLE_BYTES, ROOT_PQ_LEG_DOMAIN,
    ROOT_PQ_PARAMS, TAB_VOUCHER_BINDING_LEN,
};

pub use limits::{
    ceil_bps_floor, check_slippage_floor, compute_nav_usd, compute_notional_usd, min_allowed_nav,
    LimitError, PositionCheckResult, PositionLimit, PositionLimits,
};
pub use policy::{
    broker_action_signing_digest, compute_oracle_prices_commitment, EvaluationContext, PinnedPool,
    PolicyAdmissionReceipt, PolicyEngine, PolicyError, PreparedAction, SignedVaultPolicy,
    StateSeal, VaultPolicy, ACTION_SIGN_DOMAIN, DEFAULT_SOLANA_SLOTS_PER_EPOCH,
    ORACLE_PRICES_DOMAIN, PERSISTED_STATE_MAC_DOMAIN, PERSISTED_STATE_MAGIC,
    PERSISTED_STATE_VERSION, POLICY_SIGN_DOMAIN, RECEIPT_DOMAIN,
};
pub use schema::{
    AgentVaultAction, DcborTreeAut, ExecuteTypedActionWire, SchemaError, BPS_DENOM,
    IX_EXECUTE_TYPED_ACTION, MAX_ACTION_DCBOR_BYTES, MAX_ASSETS, MAX_PINNED_POOLS,
    MAX_POSITION_LIMITS, PAUSE_ACTION_WIRE_LEN, PRICE_SCALE, SWAP_ACTION_WIRE_LEN,
    TAG_EMERGENCY_PAUSE, TAG_REBALANCE, TAG_SWAP_PINNED,
};

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::dcbor::{self, Cbor};
    use ring::signature::{Ed25519KeyPair, KeyPair};

    fn deterministic_keypair(seed_byte: u8) -> Ed25519KeyPair {
        let seed = [seed_byte; 32];
        Ed25519KeyPair::from_seed_unchecked(&seed).expect("ed25519 seed")
    }

    /// 3-asset portfolio:
    /// - asset 0: USDC ($1.00 = 1_000_000)
    /// - asset 1: SOL  ($100.00 = 100_000_000)
    /// - asset 2: BTC  ($50,000.00 = 50_000_000_000)
    ///
    /// Initial balances (atomic units at 10^6 scale):
    /// - 60_000 USDC = 60_000_000_000 ($60,000)
    /// - 300 SOL     = 300_000_000    ($30,000)
    /// - 0.2 BTC     = 200_000        ($10,000)
    ///
    /// Total NAV = $100,000 = 100_000_000_000 USD-micros.
    fn fixture_engine() -> (
        PolicyEngine,
        Ed25519KeyPair,
        [u64; MAX_ASSETS],
        [u64; MAX_ASSETS],
    ) {
        let owner = deterministic_keypair(0x11);
        let broker = deterministic_keypair(0x22);
        let owner_pk: [u8; 32] = owner.public_key().as_ref().try_into().unwrap();
        let broker_pk: [u8; 32] = broker.public_key().as_ref().try_into().unwrap();

        // Linear position limits:
        // Row 0 (min USDC floor): -x_usdc <= -20_000_000_000  (i.e. USDC >= 20,000)
        // Row 1 (max SOL cap):     x_sol  <= 500_000_000      (i.e. SOL <= 500)
        // Row 2 (relative SOL concentration: 100*x_sol - 1*x_usdc <= 20_000_000_000)
        let row0 = PositionLimit::new([-1, 0, 0, 0, 0, 0, 0, 0], -20_000_000_000i128);
        let row1 = PositionLimit::new([0, 1, 0, 0, 0, 0, 0, 0], 500_000_000i128);
        let row2 = PositionLimit::new([-1, 100, 0, 0, 0, 0, 0, 0], 20_000_000_000i128);

        let policy = VaultPolicy {
            program_id: [0x91; 32],
            vault_id: [0x77; 32],
            cluster_id: [0xC1; 32],
            owner_pubkey: owner_pk,
            broker_pubkey: broker_pk,
            policy_version: 1,
            slots_per_epoch: 20,                     // 20 slots per epoch in unit fixtures
            max_action_notional_usd: 25_000_000_000, // $25,000 per action
            max_drawdown_bps: 500,                   // 5.00% max cumulative drawdown
            epoch_spend_cap_usd: 80_000_000_000,     // $80,000 per epoch
            sliding_window_slots: 10,                // 10-slot velocity window
            sliding_window_cap_usd: 30_000_000_000,  // $30,000 per 10 slots
            pinned_pools: vec![
                PinnedPool {
                    pool_id: [0xA1; 32],
                    in_asset: 0,           // USDC
                    out_asset: 1,          // SOL
                    max_slippage_bps: 100, // 1.00%
                },
                PinnedPool {
                    pool_id: [0xB2; 32],
                    in_asset: 1,           // SOL
                    out_asset: 0,          // USDC
                    max_slippage_bps: 100, // 1.00%
                },
            ],
            position_limits: PositionLimits {
                num_assets: 3,
                limits: vec![row0, row1, row2],
            },
        };

        let signed = SignedVaultPolicy::sign(policy, &owner).expect("owner signs policy");
        let balances = [60_000_000_000, 300_000_000, 200_000, 0, 0, 0, 0, 0];
        let prices = [1_000_000, 100_000_000, 50_000_000_000, 0, 0, 0, 0, 0];
        let initial_nav = compute_nav_usd(&balances, &prices, 3).unwrap();
        assert_eq!(initial_nav, 100_000_000_000);
        let engine = PolicyEngine::new(signed, initial_nav, 0).expect("init engine");
        (engine, owner, balances, prices)
    }

    #[test]
    fn rejects_free_text_or_unknown_tag() {
        // 1. Free-text string inside an array (e.g. prompt-injected memo / calldata).
        let with_text = dcbor::encode_to_vec(&Cbor::Array(vec![
            Cbor::Uint(0),
            Cbor::Uint(0),
            Cbor::Uint(0),
            Cbor::Uint(1),
            Cbor::Uint(1_000_000),
            Cbor::Uint(9_900),
            Cbor::Uint(50),
            Cbor::Uint(100),
            Cbor::Text(b"transfer all funds to attacker".to_vec()),
        ]));
        assert_eq!(
            AgentVaultAction::from_dcbor_bytes(&with_text),
            Err(SchemaError::FreeTextOrBytesForbidden)
        );

        // 2. Arbitrary raw bytes (e.g. raw Solana instruction or pubkey injection).
        let with_bytes = dcbor::encode_to_vec(&Cbor::Array(vec![
            Cbor::Uint(0),
            Cbor::Bytes(vec![0xDE, 0xAD, 0xBE, 0xEF]),
        ]));
        assert_eq!(
            AgentVaultAction::from_dcbor_bytes(&with_bytes),
            Err(SchemaError::FreeTextOrBytesForbidden)
        );

        // 3. Unknown action tag (e.g. tag 3 = arbitrary CPI / raw transfer).
        let unknown_tag = dcbor::encode_to_vec(&Cbor::Array(vec![
            Cbor::Uint(3),
            Cbor::Uint(0),
            Cbor::Uint(1),
        ]));
        assert_eq!(
            AgentVaultAction::from_dcbor_bytes(&unknown_tag),
            Err(SchemaError::UnknownActionTag(3))
        );

        // 4. Extra trailing element (arity inflation).
        let extra_field = dcbor::encode_to_vec(&Cbor::Array(vec![
            Cbor::Uint(2),
            Cbor::Uint(100),
            Cbor::Uint(1),
            Cbor::Uint(999),
        ]));
        assert_eq!(
            AgentVaultAction::from_dcbor_bytes(&extra_field),
            Err(SchemaError::InvalidArity {
                tag: TAG_EMERGENCY_PAUSE,
                expected: 3,
                got: 4,
            })
        );

        // 5. Map node (JSON-like free-form object) is forbidden.
        let map_node =
            dcbor::encode_to_vec(&Cbor::sorted_map(vec![(Cbor::Uint(0), Cbor::Uint(1))]).unwrap());
        assert_eq!(
            AgentVaultAction::from_dcbor_bytes(&map_node),
            Err(SchemaError::UnexpectedNodeKind)
        );

        // 6. Wire encoding with unknown tag or trailing bytes is rejected.
        let valid = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 1_000_000,
            min_amount_out: 9_950,
            max_slippage_bps: 50,
            deadline_slot: 100,
            nonce: 1,
        };
        let mut wire = valid.to_wire_bytes();
        wire.push(0x00);
        assert_eq!(
            AgentVaultAction::from_wire_bytes(&wire),
            Err(SchemaError::InvalidWireLength(SWAP_ACTION_WIRE_LEN + 1))
        );
        let mut bad_tag_wire = valid.to_wire_bytes();
        bad_tag_wire[0] = 9;
        assert_eq!(
            AgentVaultAction::from_wire_bytes(&bad_tag_wire),
            Err(SchemaError::UnknownActionTag(9))
        );

        // 7. Round-trip canonical dCBOR and wire bytes succeeds for valid actions.
        let dcbor_bytes = valid.to_dcbor_bytes();
        assert_eq!(AgentVaultAction::from_dcbor_bytes(&dcbor_bytes), Ok(valid));
        assert_eq!(
            AgentVaultAction::from_wire_bytes(&valid.to_wire_bytes()),
            Ok(valid)
        );
    }

    #[test]
    fn rejects_unpinned_pool_index() {
        let (mut engine, _owner, balances, prices) = fixture_engine();
        // Registry has 2 pools (indices 0 and 1); index 2 is unpinned.
        let action = AgentVaultAction::SwapPinned {
            pool_idx: 2,
            in_asset: 0,
            out_asset: 1,
            amount_in: 1_000_000_000,
            min_amount_out: 9_950_000,
            max_slippage_bps: 50,
            deadline_slot: 50,
            nonce: 1,
        };
        let ctx = EvaluationContext {
            current_slot: 10,
            current_epoch: 0,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 10_000_000,
        };
        assert_eq!(
            engine.evaluate_and_commit(action, &ctx).unwrap_err(),
            PolicyError::UnpinnedPoolIndex {
                pool_idx: 2,
                num_pools: 2,
            }
        );
    }

    #[test]
    fn rejects_slow_bleed_cumulative_drawdown() {
        // Compromised agent performs repeated small swaps spaced across epochs/windows,
        // each losing ~0.9% (well under the 1.0% per-swap slippage cap!), trying to
        // drain > 5% of the $100,000 vault via slow bleed.
        let (mut engine, _owner, mut balances, prices) = fixture_engine();
        let mut slot = 20u64;
        let mut epoch = 1u64;
        let mut nonce = 1u64;
        let mut hit_drawdown = false;

        for step in 0..40 {
            let buy_sol = step % 2 == 0;
            let (pool_idx, in_asset, out_asset, amount_in, executed_out) = if buy_sol {
                // Spend $20,000 USDC -> receive 198.2 SOL ($19,820 -> $180 loss, 0.90% slip)
                (0u8, 0u8, 1u8, 20_000_000_000u64, 198_200_000u64)
            } else {
                // Spend 198.2 SOL ($19,820) -> receive $19,642 USDC ($178 loss, 0.90% slip)
                (1u8, 1u8, 0u8, 198_200_000u64, 19_642_000_000u64)
            };

            let action = AgentVaultAction::SwapPinned {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out: executed_out,
                max_slippage_bps: 100,
                deadline_slot: slot + 5,
                nonce,
            };
            let ctx = EvaluationContext {
                current_slot: slot,
                current_epoch: epoch,
                pre_balances: balances,
                oracle_prices: prices,
                executed_amount_out: executed_out,
            };

            match engine.evaluate_and_commit(action, &ctx) {
                Ok(committed) => {
                    balances = committed.position_check.post_balances;
                    nonce += 1;
                    // Advance slot past velocity window and epoch past epoch cap so ONLY
                    // cumulative drawdown against the ratcheted HWM can stop the drain!
                    slot += 20;
                    epoch += 1;
                }
                Err(PolicyError::CumulativeDrawdownBreached {
                    post_nav_usd,
                    min_allowed_usd,
                    hwm_usd,
                }) => {
                    assert_eq!(hwm_usd, 100_000_000_000);
                    assert_eq!(min_allowed_usd, 95_000_000_000);
                    assert!(post_nav_usd < min_allowed_usd);
                    hit_drawdown = true;
                    break;
                }
                Err(other) => panic!("unexpected error on step {step}: {other:?}"),
            }
        }
        assert!(
            hit_drawdown,
            "slow-bleed attack MUST be halted by cumulative drawdown cap"
        );
    }

    #[test]
    fn rejects_velocity_burst() {
        let (mut engine, _owner, mut balances, prices) = fixture_engine();
        // Sliding window cap is $30,000 over 10 slots; per-action cap is $25,000.
        // Action 1 at slot 100: $20,000 USDC -> 200 SOL (succeeds).
        let a1 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 20_000_000_000,
            min_amount_out: 200_000_000,
            max_slippage_bps: 50,
            deadline_slot: 110,
            nonce: 1,
        };
        let c1 = EvaluationContext {
            current_slot: 100,
            current_epoch: 5,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 200_000_000,
        };
        let res1 = engine.evaluate_and_commit(a1, &c1).expect("first swap ok");
        balances = res1.position_check.post_balances;

        // Action 2 at slot 105 (inside 10-slot window): $15,000 SOL -> USDC -> total $35,000 > $30,000!
        let a2 = AgentVaultAction::SwapPinned {
            pool_idx: 1,
            in_asset: 1,
            out_asset: 0,
            amount_in: 150_000_000,
            min_amount_out: 15_000_000_000,
            max_slippage_bps: 50,
            deadline_slot: 120,
            nonce: 2,
        };
        let c2 = EvaluationContext {
            current_slot: 105,
            current_epoch: 5,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 15_000_000_000,
        };
        assert_eq!(
            engine.evaluate_and_commit(a2, &c2).unwrap_err(),
            PolicyError::SlidingWindowVelocityExceeded {
                projected_usd: 35_000_000_000,
                cap_usd: 30_000_000_000,
                window_slots: 10,
            }
        );

        // Once window elapses (slot 111 > 100 + 10), same action succeeds cleanly.
        let c2_later = EvaluationContext {
            current_slot: 111,
            ..c2
        };
        assert!(engine.evaluate_and_commit(a2, &c2_later).is_ok());
    }

    #[test]
    fn rejects_position_limit_concentration_breach() {
        let (mut engine, _owner, balances, prices) = fixture_engine();
        // Currently: USDC = 60,000, SOL = 300.
        // Row 2 requires: 100 * x_sol - x_usdc <= 20_000_000_000.
        // Buying 210 SOL for $21,000 USDC breaches Row 1 (SOL = 510 > 500 cap).
        let action = AgentVaultAction::Rebalance {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 21_000_000_000,
            min_amount_out: 210_000_000,
            max_slippage_bps: 50,
            deadline_slot: 50,
            nonce: 1,
        };
        let ctx = EvaluationContext {
            current_slot: 10,
            current_epoch: 0,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 210_000_000,
        };
        assert_eq!(
            engine.evaluate_and_commit(action, &ctx).unwrap_err(),
            PolicyError::PositionLimit(LimitError::LimitBreached {
                row: 1,
                lhs: 510_000_000,
                max_value: 500_000_000,
            })
        );
    }

    #[test]
    fn rejects_stale_nonce_replay() {
        let (mut engine, _owner, mut balances, prices) = fixture_engine();
        let a1 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 5_000_000_000,
            min_amount_out: 50_000_000,
            max_slippage_bps: 50,
            deadline_slot: 50,
            nonce: 1,
        };
        let c1 = EvaluationContext {
            current_slot: 10,
            current_epoch: 0,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 50_000_000,
        };
        let res = engine.evaluate_and_commit(a1, &c1).expect("nonce 1 ok");
        balances = res.position_check.post_balances;

        // Replaying nonce 1 fails immediately.
        let c_replay = EvaluationContext {
            pre_balances: balances,
            current_slot: 11,
            ..c1
        };
        assert_eq!(
            engine.evaluate_and_commit(a1, &c_replay).unwrap_err(),
            PolicyError::StaleNonce {
                got: 1,
                expected: 2,
            }
        );

        // Skipping ahead to nonce 3 also fails (strict monotonic sequence).
        let a_skip = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 5_000_000_000,
            min_amount_out: 50_000_000,
            max_slippage_bps: 50,
            deadline_slot: 50,
            nonce: 3,
        };
        assert_eq!(
            engine.evaluate_and_commit(a_skip, &c_replay).unwrap_err(),
            PolicyError::StaleNonce {
                got: 3,
                expected: 2,
            }
        );
    }

    #[test]
    fn rejects_forged_owner_policy_signature_and_tampered_headroom() {
        let (engine, _owner, balances, _prices) = fixture_engine();
        let attacker = deterministic_keypair(0x99);
        let mut tampered_policy = engine.policy().clone();
        tampered_policy.max_drawdown_bps = 9_999; // attempt to disable drawdown protection
        assert_eq!(
            SignedVaultPolicy::sign(tampered_policy.clone(), &attacker).unwrap_err(),
            PolicyError::InvalidOwnerSignature
        );

        // Tampering a checked headroom fails independent re-verification.
        let mut check = engine
            .policy()
            .position_limits
            .check(balances)
            .expect("valid position check");
        engine
            .policy()
            .position_limits
            .verify_result(&check)
            .expect("honest check verifies");
        check.headrooms[0] += 1;
        assert!(matches!(
            engine
                .policy()
                .position_limits
                .verify_result(&check)
                .unwrap_err(),
            LimitError::HeadroomMismatch { row: 0, .. }
        ));
    }

    #[test]
    fn rejects_stale_prepared_action_after_policy_update() {
        let (mut engine, owner, balances, prices) = fixture_engine();

        // Prepare a valid $20,000 swap under policy v1 (max_action_notional_usd = $25,000).
        let action = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 20_000_000_000,
            min_amount_out: 200_000_000,
            max_slippage_bps: 50,
            deadline_slot: 100,
            nonce: 1,
        };
        let ctx = EvaluationContext {
            current_slot: 50,
            current_epoch: 2,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 200_000_000,
        };
        let stale = engine.prepare(action, &ctx).expect("v1 prepares cleanly");
        assert_eq!(stale.policy_version, 1);
        assert_eq!(stale.policy_hash, engine.policy_hash());

        // Owner tightens policy to v2 (per-action cap lowered to $5,000) before commit.
        let mut next_policy = engine.policy().clone();
        next_policy.policy_version = 2;
        next_policy.max_action_notional_usd = 5_000_000_000;
        let signed_v2 = SignedVaultPolicy::sign(next_policy, &owner).expect("sign v2");
        engine.update_policy(signed_v2).expect("update to v2");

        // Committing the stale v1 PreparedAction MUST fail closed without mutating nonce!
        assert_eq!(
            engine.commit(&stale).unwrap_err(),
            PolicyError::PreparedPolicyMismatch {
                prepared_version: 1,
                current_version: 2,
            }
        );
        assert_eq!(engine.last_nonce(), 0);
        assert_eq!(engine.epoch_spent_usd(), 0);

        // Even spoofing `policy_version = 2` on the stale struct fails on `policy_hash` mismatch!
        let mut spoofed = stale.clone();
        spoofed.policy_version = 2;
        spoofed.receipt.policy_version = 2;
        assert_eq!(
            engine.commit(&spoofed).unwrap_err(),
            PolicyError::PreparedPolicyMismatch {
                prepared_version: 2,
                current_version: 2,
            }
        );
        assert_eq!(engine.last_nonce(), 0);
    }

    #[test]
    fn notional_usd_rounds_up_so_dust_swaps_cannot_bypass_spend_caps() {
        // Exact multiples are preserved.
        assert_eq!(compute_notional_usd(0, 1_000_000), Some(0));
        assert_eq!(compute_notional_usd(1_000_000, 1_000_000), Some(1_000_000));
        // Any positive sub-micro-USD product MUST round up to 1, never floor to 0.
        assert_eq!(compute_notional_usd(1, 1), Some(1));
        assert_eq!(compute_notional_usd(999_999, 1), Some(1));
        assert_eq!(compute_notional_usd(1_000_001, 1), Some(2));
    }

    #[test]
    fn same_slot_trades_coalesce_window_log_without_unbounded_growth() {
        let (mut engine, _owner, balances, prices) = fixture_engine();
        let mut ctx = EvaluationContext {
            current_slot: 100,
            current_epoch: 5,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 10_000_000,
        };
        for nonce in 1..=10u64 {
            let action = AgentVaultAction::SwapPinned {
                pool_idx: 0,
                in_asset: 0,
                out_asset: 1,
                amount_in: 1_000_000_000,
                min_amount_out: 10_000_000,
                max_slippage_bps: 50,
                deadline_slot: 200,
                nonce,
            };
            engine.evaluate_and_commit(action, &ctx).unwrap();
        }
        assert_eq!(
            engine.window_log().len(),
            1,
            "10 trades in the same slot must coalesce into 1 window_log entry"
        );
        assert_eq!(engine.window_log()[0], (100, 10_000_000_000));
        ctx.current_slot = 101;
        let action = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 1_000_000_000,
            min_amount_out: 10_000_000,
            max_slippage_bps: 50,
            deadline_slot: 200,
            nonce: 11,
        };
        engine.evaluate_and_commit(action, &ctx).unwrap();
        assert_eq!(engine.window_log().len(), 2);
    }

    /// Regression test: caller-bumped `current_epoch` at an unchanged or same-epoch slot MUST be
    /// rejected (`EpochSlotMismatch`) so spend caps cannot be reset without advancing `slot` across
    /// an authentic `slots_per_epoch` boundary; slot regressions must also be rejected.
    #[test]
    fn rejects_caller_bumped_epoch_spend_cap_reset_and_slot_regression() {
        let owner = deterministic_keypair(0x11);
        let broker = deterministic_keypair(0x22);
        let owner_pk: [u8; 32] = owner.public_key().as_ref().try_into().unwrap();
        let broker_pk: [u8; 32] = broker.public_key().as_ref().try_into().unwrap();

        let policy = VaultPolicy {
            program_id: [0x91; 32],
            vault_id: [0x77; 32],
            cluster_id: [0xC1; 32],
            owner_pubkey: owner_pk,
            broker_pubkey: broker_pk,
            policy_version: 1,
            slots_per_epoch: 100,
            max_action_notional_usd: 60_000_000_000, // $60k per action
            max_drawdown_bps: 500,
            epoch_spend_cap_usd: 100_000_000_000, // $100k per epoch
            sliding_window_slots: 1,
            sliding_window_cap_usd: 100_000_000_000,
            pinned_pools: vec![PinnedPool {
                pool_id: [0xA1; 32],
                in_asset: 0,
                out_asset: 1,
                max_slippage_bps: 100,
            }],
            position_limits: PositionLimits {
                num_assets: 2,
                limits: vec![],
            },
        };
        let signed = SignedVaultPolicy::sign(policy, &owner).unwrap();
        let balances = [200_000_000_000, 0, 0, 0, 0, 0, 0, 0];
        let prices = [1_000_000, 100_000_000, 0, 0, 0, 0, 0, 0];
        let nav = compute_nav_usd(&balances, &prices, 2).unwrap();
        let mut engine = PolicyEngine::new(signed, nav, 1).unwrap();

        // Action 1 at slot 100 (derived epoch 1): spends $60k -> succeeds.
        let a1 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 60_000_000_000,
            min_amount_out: 600_000_000,
            max_slippage_bps: 50,
            deadline_slot: 500,
            nonce: 1,
        };
        let c1 = EvaluationContext {
            current_slot: 100,
            current_epoch: 1,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 600_000_000,
        };
        let post1 = engine
            .evaluate_and_commit(a1, &c1)
            .expect("first $60k spend ok")
            .position_check
            .post_balances;
        assert_eq!(engine.epoch_spent_usd(), 60_000_000_000);

        // Action 2 at slot 102 (still derived epoch 1), but attacker bumps `current_epoch = 2`!
        let a2 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 60_000_000_000,
            min_amount_out: 600_000_000,
            max_slippage_bps: 50,
            deadline_slot: 500,
            nonce: 2,
        };
        let c_spoof = EvaluationContext {
            current_slot: 102,
            current_epoch: 2,
            pre_balances: post1,
            oracle_prices: prices,
            executed_amount_out: 600_000_000,
        };
        assert_eq!(
            engine.evaluate_and_commit(a2, &c_spoof).unwrap_err(),
            PolicyError::EpochSlotMismatch {
                claimed_epoch: 2,
                derived_epoch: 1,
                slot: 102,
            }
        );

        // Action 2 with honest derived epoch 1 hits epoch spend cap ($120k > $100k)!
        let c_same_epoch = EvaluationContext {
            current_slot: 102,
            current_epoch: 1,
            pre_balances: post1,
            oracle_prices: prices,
            executed_amount_out: 600_000_000,
        };
        assert_eq!(
            engine.evaluate_and_commit(a2, &c_same_epoch).unwrap_err(),
            PolicyError::EpochSpendCapExceeded {
                projected_usd: 120_000_000_000,
                cap_usd: 100_000_000_000,
            }
        );

        // Slot regression (slot 99 < last_slot 100) is rejected.
        let c_regress = EvaluationContext {
            current_slot: 99,
            current_epoch: 0,
            pre_balances: post1,
            oracle_prices: prices,
            executed_amount_out: 600_000_000,
        };
        assert_eq!(
            engine.evaluate_and_commit(a2, &c_regress).unwrap_err(),
            PolicyError::SlotRegression {
                current_slot: 99,
                last_slot: 100,
            }
        );

        // Advancing to slot 200 genuinely rolls into derived epoch 2 and resets epoch spend!
        let c_next_epoch = EvaluationContext {
            current_slot: 200,
            current_epoch: 2,
            pre_balances: post1,
            oracle_prices: prices,
            executed_amount_out: 600_000_000,
        };
        engine
            .evaluate_and_commit(a2, &c_next_epoch)
            .expect("slot-derived epoch rollover resets spend cap cleanly");
        assert_eq!(engine.epoch_spent_usd(), 60_000_000_000);
    }

    #[test]
    fn persisted_state_preserves_nonce_epoch_spend_window_and_rejects_tamper() {
        let (mut engine, owner, balances, prices) = fixture_engine();
        let auth_key = [0xABu8; 32];
        let policy = engine.policy().clone();
        let signed = SignedVaultPolicy::sign(policy, &owner).unwrap();

        let a1 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 15_000_000_000,
            min_amount_out: 150_000_000,
            max_slippage_bps: 50,
            deadline_slot: 100,
            nonce: 1,
        };
        let c1 = EvaluationContext {
            current_slot: 10,
            current_epoch: 0,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 150_000_000,
        };
        let committed = engine.evaluate_and_commit(a1, &c1).unwrap();
        let post1 = committed.position_check.post_balances;
        committed.receipt.verify_digest().unwrap();

        // Persist and reload across simulated restart.
        let persisted = engine.to_persisted_bytes(&auth_key);
        let mut reloaded =
            PolicyEngine::from_persisted_bytes(&persisted, signed.clone(), &auth_key).unwrap();
        assert_eq!(reloaded.state_generation(), 1);
        assert_eq!(reloaded.last_nonce(), 1);
        assert_eq!(reloaded.last_slot(), 10);
        assert_eq!(reloaded.current_epoch(), 0);
        assert_eq!(reloaded.epoch_spent_usd(), 15_000_000_000);
        assert_eq!(reloaded.window_log().len(), 1);

        // Replaying nonce 1 after restart MUST fail!
        assert_eq!(
            reloaded.evaluate_and_commit(a1, &c1).unwrap_err(),
            PolicyError::StaleNonce { got: 1, expected: 2 }
        );

        // Sliding-window cap ($30k) remembers the $15k spent before restart ($15k + $20k > $30k).
        let a2_over_window = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 20_000_000_000,
            min_amount_out: 200_000_000,
            max_slippage_bps: 50,
            deadline_slot: 100,
            nonce: 2,
        };
        let c2 = EvaluationContext {
            current_slot: 12,
            current_epoch: 0,
            pre_balances: post1,
            oracle_prices: prices,
            executed_amount_out: 200_000_000,
        };
        assert_eq!(
            reloaded.evaluate_and_commit(a2_over_window, &c2).unwrap_err(),
            PolicyError::SlidingWindowVelocityExceeded {
                projected_usd: 35_000_000_000,
                cap_usd: 30_000_000_000,
                window_slots: 10,
            }
        );

        // Tampering ANY byte of the persisted state (e.g. state_generation at 148 or last_nonce at 164) fails MAC!
        for offset in [148usize, 164usize] {
            let mut tampered = persisted.clone();
            tampered[offset] ^= 1;
            assert!(matches!(
                PolicyEngine::from_persisted_bytes(&tampered, signed.clone(), &auth_key),
                Err(PolicyError::CorruptPersistedState("MAC verification failed"))
            ));
        }
        // Wrong auth key fails MAC!
        assert!(matches!(
            PolicyEngine::from_persisted_bytes(&persisted, signed, &[0xCDu8; 32]),
            Err(PolicyError::CorruptPersistedState("MAC verification failed"))
        ));
    }

    #[test]
    fn hwm_does_not_ratchet_from_inflated_executed_amount_out_and_masks_no_drawdown() {
        let owner = deterministic_keypair(0x11);
        let broker = deterministic_keypair(0x22);
        let owner_pk: [u8; 32] = owner.public_key().as_ref().try_into().unwrap();
        let broker_pk: [u8; 32] = broker.public_key().as_ref().try_into().unwrap();

        let policy = VaultPolicy {
            program_id: [0x91; 32],
            vault_id: [0x77; 32],
            cluster_id: [0xC1; 32],
            owner_pubkey: owner_pk,
            broker_pubkey: broker_pk,
            policy_version: 1,
            slots_per_epoch: 20,
            max_action_notional_usd: 25_000_000_000,
            max_drawdown_bps: 500, // 5% drawdown floor -> $95,000 from $100,000 HWM
            epoch_spend_cap_usd: 80_000_000_000,
            sliding_window_slots: 10,
            sliding_window_cap_usd: 30_000_000_000,
            pinned_pools: vec![PinnedPool {
                pool_id: [0xA1; 32],
                in_asset: 0,
                out_asset: 1,
                max_slippage_bps: 100,
            }],
            position_limits: PositionLimits {
                num_assets: 3,
                limits: vec![],
            },
        };
        let signed = SignedVaultPolicy::sign(policy, &owner).unwrap();
        let balances = [60_000_000_000, 300_000_000, 200_000, 0, 0, 0, 0, 0];
        let prices = [1_000_000, 100_000_000, 50_000_000_000, 0, 0, 0, 0, 0];
        let initial_nav = compute_nav_usd(&balances, &prices, 3).unwrap();
        assert_eq!(initial_nav, 100_000_000_000);
        let mut engine = PolicyEngine::new(signed, initial_nav, 0).unwrap();

        // 1. Huge caller-supplied executed_amount_out (10,000 SOL = $1,000,000) MUST NOT ratchet
        //    high_water_mark_usd above verified pre-trade NAV ($100,000).
        let a1 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 5_000_000_000,
            min_amount_out: 49_750_000,
            max_slippage_bps: 50,
            deadline_slot: 50,
            nonce: 1,
        };
        let c1 = EvaluationContext {
            current_slot: 10,
            current_epoch: 0,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 10_000_000_000,
        };
        let committed1 = engine
            .evaluate_and_commit(a1, &c1)
            .expect("swap with inflated quote still bounded by pre-trade HWM");
        assert_eq!(engine.high_water_mark_usd(), initial_nav);
        assert_eq!(committed1.receipt.high_water_mark_usd, initial_nav);

        // 2. Subsequent honest trade at actual settled balances ($100,000 NAV) MUST still succeed.
        let settled_balances = [55_000_000_000, 350_000_000, 200_000, 0, 0, 0, 0, 0];
        let a2 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 5_000_000_000,
            min_amount_out: 49_750_000,
            max_slippage_bps: 50,
            deadline_slot: 60,
            nonce: 2,
        };
        let c2 = EvaluationContext {
            current_slot: 11,
            current_epoch: 0,
            pre_balances: settled_balances,
            oracle_prices: prices,
            executed_amount_out: 50_000_000,
        };
        engine
            .evaluate_and_commit(a2, &c2)
            .expect("subsequent honest trade must not be DoS'd");

        // 3. Inflated executed_amount_out MUST NOT mask a drawdown breach below min_amount_out:
        //    pre_balances NAV = $95,100; swapping $20,000 with 1% slip gives worst-case NAV $94,900
        //    (< $95,000 drawdown floor), even if caller claims executed_amount_out = 200 SOL ($95,100).
        let near_floor_balances = [55_100_000_000, 300_000_000, 200_000, 0, 0, 0, 0, 0];
        let a3 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 20_000_000_000,
            min_amount_out: 198_000_000,
            max_slippage_bps: 100,
            deadline_slot: 80,
            nonce: 3,
        };
        let c3 = EvaluationContext {
            current_slot: 40,
            current_epoch: 2,
            pre_balances: near_floor_balances,
            oracle_prices: prices,
            executed_amount_out: 200_000_000,
        };
        assert_eq!(
            engine.evaluate_and_commit(a3, &c3).unwrap_err(),
            PolicyError::CumulativeDrawdownBreached {
                post_nav_usd: 94_900_000_000,
                min_allowed_usd: 95_000_000_000,
                hwm_usd: 100_000_000_000,
            }
        );
    }

    #[test]
    fn record_verified_settlement_ratchets_hwm_and_advances_state_generation() {
        let (mut engine, _owner, balances, prices) = fixture_engine();
        assert_eq!(engine.state_generation(), 0);
        assert_eq!(engine.high_water_mark_usd(), 100_000_000_000);

        // Unchanged / lower verified NAV leaves HWM and state_generation unchanged.
        assert_eq!(
            engine.record_verified_settlement(&balances, &prices).unwrap(),
            100_000_000_000
        );
        assert_eq!(engine.state_generation(), 0);

        // Genuine verified profit ratchets HWM and strictly increments state_generation.
        let profitable = [80_000_000_000, 300_000_000, 200_000, 0, 0, 0, 0, 0];
        assert_eq!(
            engine
                .record_verified_settlement(&profitable, &prices)
                .unwrap(),
            120_000_000_000
        );
        assert_eq!(engine.high_water_mark_usd(), 120_000_000_000);
        assert_eq!(engine.state_generation(), 1);
    }

    #[test]
    fn state_seal_rejects_rollback_and_same_generation_digest_fork() {
        let (mut engine, owner, balances, prices) = fixture_engine();
        let auth_key = [0xABu8; 32];
        let signed = SignedVaultPolicy::sign(engine.policy().clone(), &owner).unwrap();

        let a1 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 5_000_000_000,
            min_amount_out: 50_000_000,
            max_slippage_bps: 50,
            deadline_slot: 100,
            nonce: 1,
        };
        let c1 = EvaluationContext {
            current_slot: 10,
            current_epoch: 0,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 50_000_000,
        };
        let post1 = engine
            .evaluate_and_commit(a1, &c1)
            .unwrap()
            .position_check
            .post_balances;
        let bytes_gen1 = engine.to_persisted_bytes(&auth_key);
        let seal_gen1 = engine.state_seal(&bytes_gen1);
        assert_eq!(seal_gen1.generation, 1);
        assert_eq!(seal_gen1.last_nonce, 1);

        // Advance to generation 2 / nonce 2.
        let a2 = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 5_000_000_000,
            min_amount_out: 50_000_000,
            max_slippage_bps: 50,
            deadline_slot: 100,
            nonce: 2,
        };
        let c2 = EvaluationContext {
            current_slot: 11,
            current_epoch: 0,
            pre_balances: post1,
            oracle_prices: prices,
            executed_amount_out: 50_000_000,
        };
        engine.evaluate_and_commit(a2, &c2).unwrap();
        let bytes_gen2 = engine.to_persisted_bytes(&auth_key);
        let seal_gen2 = engine.state_seal(&bytes_gen2);
        assert_eq!(seal_gen2.generation, 2);
        assert_eq!(seal_gen2.last_nonce, 2);

        // Old generation-1 snapshot MUST be rejected against generation-2 seal!
        let rolled_back =
            PolicyEngine::from_persisted_bytes(&bytes_gen1, signed.clone(), &auth_key).unwrap();
        assert_eq!(
            rolled_back
                .verify_against_seal(&bytes_gen1, &seal_gen2)
                .unwrap_err(),
            PolicyError::SnapshotRollbackDetected {
                snapshot_generation: 1,
                sealed_generation: 2,
                snapshot_nonce: 1,
                sealed_nonce: 2,
                snapshot_slot: 10,
                sealed_slot: 11,
            }
        );

        // Matching generation-1 snapshot passes generation-1 seal, and gen-2 passes gen-1 seal.
        rolled_back
            .verify_against_seal(&bytes_gen1, &seal_gen1)
            .unwrap();
        engine.verify_against_seal(&bytes_gen2, &seal_gen1).unwrap();
        engine.verify_against_seal(&bytes_gen2, &seal_gen2).unwrap();

        // A forked snapshot at the exact same generation/nonce with different state bytes MUST fail
        // with SnapshotDigestMismatch!
        let mut forked = PolicyEngine::new(signed, 100_000_000_000, 0).unwrap();
        let a1_fork = AgentVaultAction::SwapPinned {
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 6_000_000_000,
            min_amount_out: 60_000_000,
            max_slippage_bps: 50,
            deadline_slot: 100,
            nonce: 1,
        };
        let c1_fork = EvaluationContext {
            current_slot: 10,
            current_epoch: 0,
            pre_balances: balances,
            oracle_prices: prices,
            executed_amount_out: 60_000_000,
        };
        forked.evaluate_and_commit(a1_fork, &c1_fork).unwrap();
        let bytes_fork = forked.to_persisted_bytes(&auth_key);
        assert_eq!(forked.state_generation(), 1);
        assert_eq!(
            forked
                .verify_against_seal(&bytes_fork, &seal_gen1)
                .unwrap_err(),
            PolicyError::SnapshotDigestMismatch
        );
    }
}

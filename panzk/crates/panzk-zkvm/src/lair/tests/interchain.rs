use super::{AsyncPowercallRequest, make_test_lair};
use crate::anchor_powercall::AnchorPortalHost;
use crate::captp_vat::MembraneRegistry;
use crate::lair::interchain::{REFUNDED_TO_MAKER, SCHEMA_ESCROW_OUTCOME_V1, SETTLED_TO_SOLVER};
use crate::soonvar::{BrokenReason, SoonError};
use dreggference_wire::interchain::{
    CrossChainCoReceiptTerms, EscrowLifecycle, EvmOutboxPayoutClaim, EvmSpineTipFields,
    INTERCHAIN_NATIVE_ASSET, InterchainError, InterchainSettlementVerifier, SolanaEvmPayoutRoute,
    SolanaToEvmScope, evm_pool_scope, layerless_spine_scope, solana_pool_scope,
};

fn terms_for_nonce(nonce: [u8; 32]) -> CrossChainCoReceiptTerms {
    CrossChainCoReceiptTerms {
        origin_chain_scope: solana_pool_scope(&[3; 32], &[4; 32], &[5; 32]),
        target_chain_scope: evm_pool_scope(8453, &[6; 20], &[7; 32]),
        origin_nullifier: [8; 32],
        sell_asset: INTERCHAIN_NATIVE_ASSET,
        sell_amount: 500,
        buy_asset: INTERCHAIN_NATIVE_ASSET,
        min_buy_amount: 90,
        receive_precommit: [10; 32],
        owner_root: [11; 32],
        target_proceeds_cm: [0; 32],
        expiry_timestamp: 100,
        drglink_bus_commit48: crate::drglink_bus_commit48(3, [12; 4], [13; 4]),
        nonce,
    }
}

fn delayed_claim(spine_scope: [u8; 32], terms: &CrossChainCoReceiptTerms) -> EvmOutboxPayoutClaim {
    EvmOutboxPayoutClaim {
        outbox_root: [0; 32],
        spine_scope,
        target_chain_scope: terms.target_chain_scope,
        intent_id: terms.intent_id(),
        fill_key: terms.fill_key(),
        asset: terms.sell_asset,
        recipient: [17; 20],
        amount: 0,
        payout_nonce: [18; 32],
        fill_timestamp: 99,
        drglink_bus_commit48: terms.drglink_bus_commit48,
    }
}

#[test]
fn delayed_delivery_and_refund_resolve_distinct_local_watches() {
    let (mut lair, _) = make_test_lair(42, 0x55);
    let reg = MembraneRegistry::new();
    // An independent host upcall already owns the first explicit ID.
    let mut portal = AnchorPortalHost::new([0xaa; 32], 10, 6, true).unwrap();
    let handle = portal
        .powercall_send_async(AsyncPowercallRequest {
            caller: [1; 32],
            target_cell_or_class: [2; 32],
            method_tag: [3; 32],
            payload: vec![],
            attached_asset: 1,
            attached_amount: 0,
            return_asset: 1,
            min_return_floor: 0,
            expiry_era: 20,
            callback_target: [4; 32],
            bus_salt: [5; 4],
        })
        .unwrap();
    lair.accept_powercall_async(&handle, &reg, [9; 50], vec![], 10, 20, [8; 4])
        .unwrap();

    // Synthetic origin. The test never moves SOL or assumes an era is a timestamp.
    let spine_scope = layerless_spine_scope(&[1; 32], &[2; 32]);
    let mut source = InterchainSettlementVerifier::new(spine_scope, 10);
    let scope = SolanaToEvmScope::new(&[3; 32], &[4; 32], &[5; 32], 8453, &[6; 20], &[7; 32]);
    let route = SolanaEvmPayoutRoute {
        payout_account: [0x91; 32],
        solver_alias: [17; 20],
        salt: [14; 32],
    };
    let alternate = SolanaEvmPayoutRoute {
        salt: [16; 32],
        ..route
    };
    let a = terms_for_nonce(route.intent_nonce(scope).unwrap());
    let b = CrossChainCoReceiptTerms {
        origin_nullifier: [15; 32],
        nonce: alternate.intent_nonce(scope).unwrap(),
        ..a
    };
    let id_a = source.escrow_solana_origin(scope, &route, a, 90).unwrap();
    let id_b = source
        .escrow_solana_origin(scope, &alternate, b, 90)
        .unwrap();
    let watch_a = lair
        .watch_escrow(&source, id_a, &reg, [9; 50], vec![], 10, 50, [1; 4])
        .unwrap();
    let watch_b = lair
        .watch_escrow(&source, id_b, &reg, [9; 50], vec![], 10, 50, [2; 4])
        .unwrap();
    let short = lair
        .watch_escrow(&source, id_a, &reg, [9; 50], vec![], 10, 11, [3; 4])
        .unwrap();
    assert_eq!(handle.soon_id, 1);
    assert_eq!((watch_a.soon_id, watch_b.soon_id, short.soon_id), (2, 3, 4));
    assert_eq!(
        lair.poll_escrow(watch_a, &source, &reg, 10, [4; 4]),
        Ok(None)
    );
    assert_eq!(
        lair.tick_era(12, &reg),
        vec![(short.soon_id, BrokenReason::Expired { at_era: 12 })]
    );
    assert!(matches!(
        lair.poll_escrow(short, &source, &reg, 12, [4; 4]),
        Err(SoonError::AlreadyBroken(_))
    ));
    assert_eq!(source.escrows[&id_a].1, EscrowLifecycle::Open);
    let mut other = source.clone();
    other.spine_scope[0] ^= 1;
    assert!(matches!(
        lair.poll_escrow(watch_a, &other, &reg, 12, [4; 4]),
        Err(SoonError::HeaderMismatch(_))
    ));
    other.spine_scope = spine_scope;
    other.escrows.get_mut(&id_a).unwrap().0.drglink_bus_commit48[47] ^= 1;
    assert!(matches!(
        lair.poll_escrow(watch_a, &other, &reg, 12, [4; 4]),
        Err(SoonError::ConstraintRefused("invalid escrow binding"))
    ));
    other.escrows.remove(&id_a);
    assert!(matches!(
        lair.poll_escrow(watch_a, &other, &reg, 12, [4; 4]),
        Err(SoonError::ConstraintRefused("unknown origin escrow"))
    ));

    for (watch, terms) in [(watch_a, a), (watch_b, b)] {
        for now in [101, 110] {
            assert_eq!(
                source.request_origin_refund(&terms, now),
                Err(InterchainError::NotYetExpired)
            );
        }
        assert_eq!(source.request_origin_refund(&terms, 111), Ok(121));
        assert_eq!(
            source.finalize_origin_refund(&terms, 121),
            Err(InterchainError::RefundChallengeWindowOpen)
        );
        assert_eq!(lair.poll_escrow(watch, &source, &reg, 13, [4; 4]), Ok(None));
    }

    let mut claim = delayed_claim(spine_scope, &a);
    claim.outbox_root = claim.leaf_hash();
    assert_eq!(
        source.settle_solana_origin_via_spine(scope, &route, &a, &claim, 0, &[]),
        Err(InterchainError::UnknownOutboxRoot)
    );
    // Synthetic one-leaf tip. The wire verifier assumes an upstream finality decision.
    source
        .record_finalized_tip(
            &EvmSpineTipFields {
                height: 1,
                prev_tip_root: [2; 32],
                tip_root: [0; 32],
                outbox_root: claim.outbox_root,
                nft_root: [3; 32],
                receipts_commitment: [4; 32],
                lane_vk_commitment: [5; 32],
                prev_agent_state_root: [6; 32],
                agent_state_root: [7; 32],
                payouts_total: 0,
                outbox_count: 1,
                batch_count: 1,
            }
            .with_computed_root(),
        )
        .unwrap();
    assert_eq!(
        lair.poll_escrow(watch_a, &source, &reg, 14, [4; 4]),
        Ok(None)
    );
    // A failed host application must leave the local watch unresolved.
    assert_eq!(
        source.settle_solana_origin_and_apply(scope, &route, &a, &claim, 0, &[], |_| {
            Err(InterchainError::ScopeMismatch)
        }),
        Err(InterchainError::ScopeMismatch)
    );
    assert_eq!(
        lair.poll_escrow(watch_a, &source, &reg, 14, [4; 4]),
        Ok(None)
    );
    let mut credited = None;
    let payout = source
        .settle_solana_origin_and_apply(scope, &route, &a, &claim, 0, &[], |p| {
            credited = Some(p);
            Ok(())
        })
        .unwrap();
    assert_eq!(credited, Some(payout));
    assert_eq!(payout.account, route.payout_account);
    assert_eq!((payout.asset, payout.amount), (a.sell_asset, 500));
    let wrong = crate::lair::interchain::EscrowWatch {
        intent_id: id_a,
        ..watch_b
    };
    assert!(lair.poll_escrow(wrong, &source, &reg, 15, [4; 4]).is_err());
    assert_eq!(
        lair.poll_escrow(watch_a, &source, &reg, 15, [0; 4]),
        Err(SoonError::BusSaltZero)
    );
    let settled = lair
        .poll_escrow(watch_a, &source, &reg, 15, [4; 4])
        .unwrap()
        .unwrap();
    assert_eq!(settled.scalar_value, SETTLED_TO_SOLVER);
    assert_eq!(settled.resolved_port.schema, SCHEMA_ESCROW_OUTCOME_V1);
    assert_eq!(
        settled.resolved_port.commit,
        dreggference_wire::interchain::drglink_bus_commit48(
            SCHEMA_ESCROW_OUTCOME_V1,
            settled.output_words,
            [4; 4],
        )
    );
    assert_eq!(
        lair.poll_escrow(watch_a, &source, &reg, 16, [4; 4]),
        Err(SoonError::AlreadySettled(watch_a.soon_id))
    );
    assert_eq!(
        source.finalize_origin_refund(&a, 122),
        Err(InterchainError::IntentNotOpen)
    );
    assert_eq!(
        lair.poll_escrow(watch_b, &source, &reg, 16, [5; 4]),
        Ok(None)
    );
    source.finalize_origin_refund(&b, 122).unwrap();
    let refund = lair
        .poll_escrow(watch_b, &source, &reg, 17, [5; 4])
        .unwrap()
        .unwrap();
    assert_eq!(refund.scalar_value, REFUNDED_TO_MAKER);
    assert_ne!(refund.resolved_port.commit, settled.resolved_port.commit);
}

#[test]
fn open_solver_watch_commits_the_credited_account_after_retry() {
    use crate::lair::interchain::SCHEMA_OPEN_SOLANA_PAYOUT_V1;
    use dreggference_wire::interchain::{SolanaOpenFill, SolanaOpenOrder};

    let run = |payout_account| {
        let (mut lair, _) = make_test_lair(42, 0x55);
        let registry = MembraneRegistry::new();
        let spine_scope = layerless_spine_scope(&[1; 32], &[2; 32]);
        let mut source = InterchainSettlementVerifier::new(spine_scope, 10);
        let scope = SolanaToEvmScope::new(&[3; 32], &[4; 32], &[5; 32], 8453, &[6; 20], &[7; 32]);
        let order = SolanaOpenOrder { salt: [14; 32] };
        let terms = terms_for_nonce(order.intent_nonce(scope).unwrap());
        let id = source
            .escrow_open_solana_origin(scope, &order, terms, 90)
            .unwrap();
        let watch = lair
            .watch_escrow(&source, id, &registry, [9; 50], vec![], 10, 50, [1; 4])
            .unwrap();
        assert_eq!(source.request_refund_by_id(&id, 111), Ok(121));
        let mut fill = SolanaOpenFill {
            payout_account,
            claim: delayed_claim(spine_scope, &terms),
        };
        // Local observation model only. Finality is supplied by the host.
        fill.claim.outbox_root = fill.leaf_hash();
        source.finalized_outbox_roots.insert(fill.claim.outbox_root);
        assert_eq!(
            source.settle_open_solana_origin_and_apply(
                scope,
                &order,
                &terms,
                &fill,
                0,
                &[],
                |_| { Err(InterchainError::Overflow) }
            ),
            Err(InterchainError::Overflow)
        );
        assert_eq!(
            lair.poll_escrow(watch, &source, &registry, 14, [4; 4]),
            Ok(None)
        );
        let mut credited = None;
        source
            .settle_open_solana_origin_and_apply(scope, &order, &terms, &fill, 0, &[], |p| {
                credited = Some(p.account);
                Ok(())
            })
            .unwrap();
        assert_eq!(credited, Some(payout_account));
        // The callback uses only authoritative state. No solver receipt is passed to Lair.
        let result = lair
            .poll_escrow(watch, &source, &registry, 15, [4; 4])
            .unwrap()
            .unwrap();
        assert_eq!(result.scalar_value, SETTLED_TO_SOLVER);
        assert_eq!(result.resolved_port.schema, SCHEMA_OPEN_SOLANA_PAYOUT_V1);
        (id, result.resolved_port.commit)
    };
    let winner = [17; 32];
    let mut other = winner;
    other[31] ^= 1;
    let (intent, first) = run(winner);
    assert_eq!(run(winner), (intent, first));
    let (same_intent, second) = run(other);
    assert_eq!(same_intent, intent);
    assert_ne!(first, second);
}

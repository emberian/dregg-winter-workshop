use super::*;

fn terms() -> DarkSettlementTerms {
    DarkSettlementTerms {
        good_asset: 1,
        quote_asset: 2,
        lot_size: 7,
        tick_base: 100,
        tick_step: 20,
    }
}

fn order(id: u8, buy_good: bool, limit_tick: u8, lots: u16) -> DarkCoWOrder {
    DarkCoWOrder {
        order_id: [id; 32],
        principal_id: id.into(),
        buy_good,
        limit_tick,
        lots,
    }
}

#[test]
fn bid_budget_is_checked_before_clearing() {
    let mut t = terms();
    t.tick_base = u64::MAX;
    assert_eq!(order(1, true, 0, 1).sell_budget(&t, 1).unwrap(), u64::MAX);
    assert!(matches!(
        InterchainCoWNetter.clear_batch([1, 2], t, &[order(1, true, 0, 2)]),
        Err(DreggFiRouterError::Pool5(Pool5Error::Overflow))
    ));
    assert!(matches!(
        InterchainCoWNetter.clear_batch([1, 2], t, &[order(1, true, 1, 1)]),
        Err(DreggFiRouterError::DarkBatch(DarkBatchError::PriceOverflow))
    ));
}

#[test]
fn out_of_market_bid_keeps_its_own_limit_after_clearing() {
    let outcome = InterchainCoWNetter
        .clear_batch(
            [1, 2],
            terms(),
            &[
                order(1, false, 3, 2),
                order(2, true, 3, 2),
                order(3, true, 1, 4),
            ],
        )
        .unwrap();
    assert_eq!(outcome.clearing_tick, Some(3));
    assert_eq!(outcome.per_order[1].netted_quote_amount, 2 * 160);
    assert_eq!(outcome.per_order[2].netted_lots, 0);
    assert_eq!(outcome.per_order[2].residual_sell_amount, 4 * 120);
}

#[test]
fn partial_lot_floor_respects_dust_bucket_cap_and_final_close() {
    for max_buckets in [1, 8] {
        let planner = DreggFiPrivacyPlanner::new(DenominationPolicy {
            min_bucket_unit: 4,
            max_buckets,
            randomized_subsplit_bps: 0,
            min_tranches: 1,
            max_tranches: 4,
            min_batch_delay_ms: 0,
            max_batch_delay_ms: 0,
            slot_duration_ms: 1,
        })
        .unwrap();
        // A fully aligned slice still cannot claim the final-fill exception.
        let slice = planner
            .plan_residual_execution(20, 4, 8, 10, 0, &[])
            .unwrap();
        assert!(slice.tranches.is_empty());
        assert_eq!(slice.unroutable_shielded_change, 8);
        for amount in 0..=64 {
            let plan = planner
                .plan_residual_execution(
                    amount,
                    0,
                    amount,
                    10,
                    0,
                    &[(0, ExternalVenueKind::PqTlsnOtc, 64)],
                )
                .unwrap();
            let mut remaining = amount;
            for t in &plan.tranches {
                assert!(t.sell_amount >= 10 || t.sell_amount == remaining);
                remaining -= t.sell_amount;
            }
            assert_eq!(remaining, plan.unroutable_shielded_change);
            if amount == 8 || (max_buckets == 8 && amount == 12) {
                assert_eq!(remaining, 0);
            }
            if amount == 11 || (max_buckets == 1 && amount == 12) {
                assert_eq!(remaining, amount);
            }
        }
    }
}

#[test]
fn bounded_scans_pin_indices_and_deduplicate_across_batches() {
    let wallet = DreggFiClientWallet::from_webauthn_prf([7; 32], None).unwrap();
    let desc = wallet.descriptor();
    let mut pool = ChainShieldedPool::new(
        ChainDomain::Solana {
            cluster_genesis: [1; 32],
            program_id: [2; 32],
            pool_id: [3; 32],
        },
        2,
    )
    .unwrap();
    let scope = pool.pool_scope();
    let seal = |note: &DrgPool5Note, idx: u32| {
        seal_dreggfi_discovery_memo(
            &desc.ek_1024,
            &desc.dir_id,
            &scope,
            note,
            u64::from(idx),
            &[],
        )
        .unwrap()
    };
    let first = DrgPool5Note::standard([5; 32], 100, wallet.owner_root(), [6; 24]);
    let second = DrgPool5Note::standard([5; 32], 50, wallet.owner_root(), [7; 24]);
    let (a, _) = pool.deposit_note(first).unwrap();
    let (b, _) = pool.deposit_note(second).unwrap();
    let one = seal(&first, a);
    let resealed = seal(&first, a);
    let two = seal(&second, b);
    let envs: [&[u8]; 5] = [&one, &one, &resealed, b"", &two];
    let all = wallet.scan_chain_memos_fmd(&pool, &envs);
    assert_eq!(all.discovered_notes.len(), 2);
    assert_eq!(all.next_memo_index, None);
    let mut cursor = wallet.begin_fmd_scan(&pool, &envs);
    let zero = cursor.next_batch(0);
    assert_eq!(zero.next_memo_index, Some(0));
    assert_eq!(zero.total_envelopes_scanned, 0);
    let mut notes = Vec::new();
    let mut rejected = 0;
    for end in [Some(1), Some(3), None] {
        let page = cursor.next_batch(1);
        assert_eq!(page.next_memo_index, end);
        assert_eq!(page.mlkem_decapsulations, 1);
        assert_eq!(page.false_positive_hints, 0);
        rejected += page.rejected_scope_or_inclusion_or_dup;
        notes.extend(page.discovered_notes);
    }
    assert_eq!(rejected, 2);
    assert_eq!(notes, all.discovered_notes);
    assert_eq!(cursor.next_batch(1).total_envelopes_scanned, 0);
}

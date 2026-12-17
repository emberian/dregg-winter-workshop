// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end integration and adversarial security suite for the Interchain DreggFi Coordinator:
//! 1-Tap FaceID-PRF Client -> Gasless Relayer -> 3-Custodian Dark CoW Netting (60%) ->
//! Anti-Correlation Multi-Venue External Residual Routing (40%: Solana AMM + EVM AMM + `pqtlsn`
//! `(t, N)` PQ OTC) -> Sublinear `DRGDISC2` FMD Client Wallet Sync + Global Multichain Conservation
//! + Active Tamper Rejections.

use std::collections::BTreeMap;

use dreggference_sdk::dreggfi_router::{
    audit_discovery_envelopes_privacy, audit_multichain_conservation, draw_os_bytes, os_xof_rng,
    seal_dreggfi_discovery_memo, ChainDomain, ChainShieldedPool, DarkCoWOrder, DenominationPolicy,
    DreggFiClientWallet, DreggFiPrivacyPlanner, DreggFiRouterError, ExternalLiquidityVenue,
    ExternalVenueExecution, ExternalVenueKind, ExternalVenueQuote, GaslessInterchainRelayer,
    InterchainCoWNetter, InterchainDreggFiCoordinator, MultichainLedgerSnapshot,
    PqtlsnOtcQuote, PqtlsnOtcTerms, PqtlsnOtcVenue, SimulatedEvmVaultVenue, SimulatedSolanaAmmVenue,
    VenueEvidence,
};
use dreggference_wire::coreceipt_flash::{
    CoReceiptFlashError, PartialFillCoReceipt, ShieldedCoReceiptTerms,
};
use dreggference_wire::interchain::{layerless_spine_scope, pqtlsn_rail_scope, pqtlsn_server_name_hash};
use dreggference_wire::pool5::{DrgPool5Note, Pool5Error};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey::prf_custody::NoteDiscoveryEnvelope;
use panzk_passkey_wasm::pool5::WasmPool5Vault;
use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt;
use panzk_zktls::pqtlsn_receipt::{seat_key_digest, seat_key_pair, verify_receipt};
use panzk_zkvm::dark_batch::{DarkBatchError, DarkSettlementTerms};
use solana_address::Address;

/// The `otc-quote` fixture: a `pqtlsn-receipt/6` of `GET /v1/quote?pair=SOL-USDC&side=sell` on
/// `otc.test` (three seats, threshold two) answering
/// `{"pair":"SOL-USDC","side":"sell","rate_num":150500000,"rate_den":1000000,"max_sell":50000000,...}`.
const OTC_RECEIPT: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/otc-quote.pqtlsn"
));
const OTC_PINS_HEX: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/otc-quote.pins.hex"
));
/// The test server's root, the one trust anchor the fixture's chain validates to.
const OTC_ROOT: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/otc-quote.root.der"
));

fn otc_pins() -> Vec<[u8; 32]> {
    OTC_PINS_HEX
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| {
            let b: Vec<u8> = (0..32).map(|i| u8::from_str_radix(&l[2 * i..2 * i + 2], 16).unwrap()).collect();
            b.try_into().unwrap()
        })
        .collect()
}

fn otc_terms(sell_asset: [u8; 32], buy_asset: [u8; 32]) -> PqtlsnOtcTerms {
    PqtlsnOtcTerms {
        server_name: "otc.test".to_string(),
        request_prefix: "GET /v1/quote?pair=SOL-USDC&side=sell ".to_string(),
        trust_anchors: vec![OTC_ROOT.to_vec()],
        pair: "SOL-USDC".to_string(),
        sell_asset,
        buy_asset,
    }
}

/// A venue quoting the `otc-quote` fixture (150.5 buy units per sell unit, up to 50,000,000 sell
/// units) for `sell_asset -> buy_asset`, holding `buy_inventory` of the buy asset.
fn build_pqtlsn_otc_fixture(sell_asset: [u8; 32], buy_asset: [u8; 32], buy_inventory: u64) -> PqtlsnOtcVenue {
    let pins = otc_pins();
    let v = verify_receipt(OTC_RECEIPT, &pins).expect("the otc-quote fixture verifies");
    let at = v.statement.core.time_unix;
    let mut inv = BTreeMap::new();
    inv.insert(buy_asset, buy_inventory);
    PqtlsnOtcVenue::new(
        "pqtlsn-otc-sol-usdc",
        pins,
        at - 1_000,
        at + 1_000,
        otc_terms(sell_asset, buy_asset),
        PqtlsnOtcQuote { receipt: OTC_RECEIPT.to_vec(), bus_salt: draw_os_bytes::<32>().unwrap() },
        inv,
    )
    .unwrap()
}

#[test]
fn e2e_faceid_prf_gasless_cow60_residual40_fmd_sync_and_conservation() {
    // Chain A: Solana DRGPOOL5; Chain B: EVM Multichain Shielded Vault (chain_id = 8453).
    let sol_prog = Address::new_from_array([0x11; 32]);
    let sol_verifier = Address::new_from_array([0x12; 32]);
    let sol_solver = Address::new_from_array([0x13; 32]);
    let sol_pool_id = [0x14; 32];
    let chain_a = ChainDomain::Solana {
        cluster_genesis: [0x10; 32],
        program_id: sol_prog.to_bytes(),
        pool_id: sol_pool_id,
    };
    let chain_b = ChainDomain::Evm {
        chain_id: 8_453,
        vault_address: [0xE1; 20],
        pool_id: [0xE2; 32],
    };
    assert_ne!(chain_a.pool_scope(), chain_b.pool_scope());

    let asset_x = [0xAA; 32]; // SOL (micro-SOL units: 1e6 = 1 SOL)
    let asset_y = [0xBB; 32]; // USDC (micro-USDC units: 1e6 = 1 USDC)

    let mut chain_a_pool = ChainShieldedPool::new(chain_a, 12).unwrap();
    let mut chain_b_pool = ChainShieldedPool::new(chain_b, 12).unwrap();

    // 1. 1-Tap FaceID-PRF post-quantum wallets derived from fresh OS 32-byte PRF secrets.
    let alice_prf = draw_os_bytes::<32>().unwrap();
    let alice = DreggFiClientWallet::from_webauthn_prf(alice_prf, None).unwrap();
    let alice_wasm_vault = WasmPool5Vault::open(alice_prf, None).unwrap();
    assert_eq!(alice.owner_root(), alice_wasm_vault.owner_root());
    assert_eq!(alice.dir_id(), alice_wasm_vault.descriptor().dir_id);

    let bob = DreggFiClientWallet::from_os_prf(None).unwrap();
    let relayer_pubkey = [0x91u8; 32];
    let stranger = DreggFiClientWallet::from_os_prf(None).unwrap();

    let mut relayer =
        GaslessInterchainRelayer::new(relayer_pubkey, SolanaSecurityTier::Everyday80).unwrap();
    relayer.set_min_fee(asset_x, 250_000);
    relayer.set_min_fee(asset_y, 2_000_000);

    // 2. Alice deposits 105 SOL on Chain A; Bob deposits 9,100 USDC on Chain B.
    let alice_dep = DrgPool5Note::standard(
        asset_x,
        105_000_000,
        alice.owner_root(),
        draw_os_bytes::<24>().unwrap(),
    );
    let (alice_dep_idx, _) = chain_a_pool.deposit_note(alice_dep).unwrap();

    let bob_dep = DrgPool5Note::standard(
        asset_y,
        9_100_000_000,
        bob.owner_root(),
        draw_os_bytes::<24>().unwrap(),
    );
    let (bob_dep_idx, _) = chain_b_pool.deposit_note(bob_dep).unwrap();

    // 3. Alice builds gasless cross-chain CoReceipt (100 SOL -> >= 14,800 USDC on Chain B);
    //    Bob builds opposing gasless CoReceipt (9,000 USDC = 60 lots @ 150 -> >= 60 SOL on Chain A).
    let (alice_fill_secret, alice_nonce) = alice.derive_unlinkable_order_secrets(1).unwrap();
    let alice_terms = ShieldedCoReceiptTerms {
        sell_mint: asset_x,
        buy_mint: asset_y,
        total_sell: 100_000_000,
        start_min_buy: 15_000_000_000, // 150 USDC/SOL start
        end_min_buy: 14_800_000_000,   // 148 USDC/SOL floor
        auction_start_slot: 100,
        auction_end_slot: 200,
        expiry_slot: 500,
        min_lot: 4_000_000, // 4 SOL minimum partial-fill lot
        receive_precommit: alice.owner_root(),
        owner_root: alice.owner_root(),
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce: alice_nonce,
    };
    let (alice_sub, alice_change) = alice
        .build_gasless_coreceipt_submission(
            &chain_a_pool,
            chain_b,
            alice_dep,
            alice_dep_idx,
            alice_terms,
            alice_fill_secret,
            alice.descriptor(),
            relayer_pubkey,
            250_000,
            SolanaSecurityTier::Everyday80,
        )
        .unwrap();
    assert!(!alice_sub.proof.proof_bytes.is_empty());
    assert_eq!(alice_change.amount, 4_750_000);

    let (bob_fill_secret, bob_nonce) = bob.derive_unlinkable_order_secrets(1).unwrap();
    let bob_terms = ShieldedCoReceiptTerms {
        sell_mint: asset_y,
        buy_mint: asset_x,
        total_sell: 9_000_000_000, // 60 lots * 150 USDC/lot = 60% of Alice's 100-lot order!
        start_min_buy: 60_000_000,
        end_min_buy: 60_000_000,
        auction_start_slot: 100,
        auction_end_slot: 200,
        expiry_slot: 500,
        min_lot: 150_000_000,
        receive_precommit: bob.owner_root(),
        owner_root: bob.owner_root(),
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce: bob_nonce,
    };
    let (bob_sub, bob_change) = bob
        .build_gasless_coreceipt_submission(
            &chain_b_pool,
            chain_a,
            bob_dep,
            bob_dep_idx,
            bob_terms,
            bob_fill_secret,
            bob.descriptor(),
            relayer_pubkey,
            2_000_000,
            SolanaSecurityTier::Everyday80,
        )
        .unwrap();
    assert_eq!(bob_change.amount, 98_000_000);

    // 4. Configure three external liquidity venues for the 40% unnetted residual.
    let mut sol_amm = SimulatedSolanaAmmVenue::new(
        "solana-amm-sol-usdc",
        chain_a,
        asset_x,
        asset_y,
        10_000_000_000,       // 10,000 SOL reserve
        1_520_000_000_000,    // 1,520,000 USDC reserve (152 USDC/SOL spot)
        15,                   // 15 bps AMM fee
        sol_prog,
        sol_verifier,
        sol_solver,
        sol_pool_id,
    )
    .unwrap();
    let mut evm_amm = SimulatedEvmVaultVenue::new(
        "evm-base-amm-sol-usdc",
        8_453,
        [0xE1; 20],
        [0xE2; 32],
        [0xE9; 20],
        asset_x,
        asset_y,
        10_000_000_000,       // 10,000 SOL reserve
        1_515_000_000_000,    // 1,515,000 USDC reserve (151.5 USDC/SOL spot)
        15,
    )
    .unwrap();
    let mut pqtlsn_otc = build_pqtlsn_otc_fixture(asset_x, asset_y, 20_000_000_000); // 150.5 USDC per SOL

    // Capture exact multichain ledger snapshot BEFORE order acceptance/relayer fees (`#21`).
    let before_snap = MultichainLedgerSnapshot::capture_with_actors(
        &[&chain_a_pool, &chain_b_pool],
        &[&sol_amm, &evm_amm, &pqtlsn_otc],
        &[relayer.earned_fees()],
    );

    let mut alice_order = relayer
        .accept_and_submit_order(&mut chain_a_pool, &alice_sub)
        .unwrap();
    let mut bob_order = relayer
        .accept_and_submit_order(&mut chain_b_pool, &bob_sub)
        .unwrap();
    assert_eq!(relayer.total_earned_fee(&asset_x), 250_000);
    assert_eq!(relayer.total_earned_fee(&asset_y), 2_000_000);

    // 5. Run InterchainDreggFiCoordinator: first confirm default ProductionConfirmedOnly rejects
    //    simulated venues with zero state mutation (`#5`), then execute in explicit SimulationMode!
    let policy = DenominationPolicy {
        min_bucket_unit: 1_000_000, // 1.00 canonical unit
        max_buckets: 12,
        randomized_subsplit_bps: 7_500,
        min_tranches: 3,
        max_tranches: 4,
        min_batch_delay_ms: 1_200,
        max_batch_delay_ms: 9_600,
        slot_duration_ms: 400,
    };
    let prod_coordinator = InterchainDreggFiCoordinator::new(policy).unwrap();
    {
        let root_a_before = chain_a_pool.current_root();
        let root_b_before = chain_b_pool.current_root();
        let mut venues: [&mut dyn ExternalLiquidityVenue; 2] = [&mut sol_amm, &mut evm_amm];
        let sim_err = prod_coordinator
            .settle_interchain_cow_and_residual(
                &mut chain_a_pool,
                &mut chain_b_pool,
                &mut alice_order,
                &mut bob_order,
                [2026, 1213],
                DarkSettlementTerms {
                    good_asset: 0xA55E_0001,
                    quote_asset: 0xA55E_0002,
                    lot_size: 1_000_000,
                    tick_base: 148_000_000,
                    tick_step: 1_000_000,
                },
                2,
                2,
                120,
                &mut venues,
            )
            .unwrap_err();
        assert!(
            matches!(sim_err, DreggFiRouterError::VenueRejected(_)),
            "ProductionConfirmedOnly must reject SimulatedForTesting venues; got {sim_err:?}"
        );
        assert_eq!(chain_a_pool.current_root(), root_a_before);
        assert_eq!(chain_b_pool.current_root(), root_b_before);
    }

    let coordinator = InterchainDreggFiCoordinator::new_in_simulation_mode(policy).unwrap();
    let dark_terms = DarkSettlementTerms {
        good_asset: 0xA55E_0001,
        quote_asset: 0xA55E_0002,
        lot_size: 1_000_000,      // 1 SOL per lot
        tick_base: 148_000_000,   // 148 USDC/SOL
        tick_step: 1_000_000,     // 1 USDC/SOL per tick -> tick 2 = 150 USDC/SOL
    };
    let report = {
        let mut venues: [&mut dyn ExternalLiquidityVenue; 3] =
            [&mut sol_amm, &mut evm_amm, &mut pqtlsn_otc];
        coordinator
            .settle_interchain_cow_and_residual(
                &mut chain_a_pool,
                &mut chain_b_pool,
                &mut alice_order,
                &mut bob_order,
                [2026, 1213],
                dark_terms,
                2, // Alice min tick = 2 (150 USDC/SOL)
                2, // Bob max tick = 2 (150 USDC/SOL)
                120,
                &mut venues,
            )
            .unwrap()
    };

    // Verify 60% Dark CoW internal netting + cryptographic DarkFbaSettlement verification!
    assert_eq!(report.dark_cow.cleared_lots, 60);
    assert_eq!(report.dark_cow.netting_ratio_bps, 6_000);
    assert_eq!(report.alice_cow_x_netted, 60_000_000);
    assert_eq!(report.alice_external_x_routed, 40_000_000);
    assert_eq!(report.alice_total_x_sold, 100_000_000);
    assert_eq!(report.alice_remaining_unfilled_x, 0);
    assert_eq!(report.bob_total_y_sold, 9_000_000_000);
    assert_eq!(report.bob_total_x_received, 60_000_000);
    assert!(InterchainCoWNetter::verify_outcome(&report.dark_cow)
        .unwrap()
        .is_some());

    // Verify anti-correlation residual routing metrics (40% public footprint, >= 2 tranches, 0 exact matches)!
    assert_eq!(report.residual_plan.exposure.cow_privacy_reduction_bps, 6_000);
    assert_eq!(report.residual_plan.exposure.public_dex_footprint_bps, 4_000);
    assert_eq!(report.residual_plan.exposure.exact_amount_matches, 0);
    assert!(report.residual_plan.exposure.distinct_tranches >= 3);
    assert!(report.residual_plan.exposure.distinct_venues >= 2);
    assert!(report.residual_plan.exposure.all_tranches_bucket_aligned);
    assert!(report.residual_plan.exposure.min_delay_ms >= 1_200);
    assert!(report.residual_plan.exposure.max_delay_ms <= 9_600);
    for exec in &report.external_executions {
        if let Some(tx_bytes) = exec.solana_v1_tx_bytes {
            assert!(
                tx_bytes <= solana_message::v1::MAX_TRANSACTION_SIZE,
                "Solana flash-fill tx {tx_bytes} B exceeds 4,096 B"
            );
        }
        if exec.venue_kind == ExternalVenueKind::PqtlsnOtc {
            assert!(exec.bus_commit48.is_some());
        }
    }
    assert!(report.alice_total_y_received >= 14_800_000_000);

    // 6. Verify EXACT global multichain balance conservation across both chains, all 3 venues, AND relayer fees!
    let after_snap = MultichainLedgerSnapshot::capture_with_actors(
        &[&chain_a_pool, &chain_b_pool],
        &[&sol_amm, &evm_amm, &pqtlsn_otc],
        &[relayer.earned_fees()],
    );
    audit_multichain_conservation(&before_snap, &after_snap).unwrap();

    // 7. Sublinear DRGDISC2 FMD wallet sync on Chain B against 8,192 foreign envelopes!
    let mut decoy_rng = os_xof_rng().unwrap();
    let mut foreign_haystack: Vec<Vec<u8>> = (0..8_192)
        .map(|_| dreggference_sdk::dreggfi_router::generate_foreign_decoy_envelope(&mut decoy_rng))
        .collect();
    // Include a real ML-KEM-1024 envelope addressed to `stranger` too.
    let stranger_note = DrgPool5Note::standard(
        asset_y,
        777_000_000,
        stranger.owner_root(),
        draw_os_bytes::<24>().unwrap(),
    );
    foreign_haystack.push(
        seal_dreggfi_discovery_memo(
            &stranger.descriptor().ek_1024,
            &stranger.dir_id(),
            &chain_b_pool.pool_scope(),
            &stranger_note,
            999,
            b"foreign",
        )
        .unwrap(),
    );
    let mut all_chain_b_memos: Vec<&[u8]> =
        foreign_haystack.iter().map(Vec::as_slice).collect();
    for m in chain_b_pool.published_memos() {
        all_chain_b_memos.push(m.as_slice());
    }

    let (all_2126, zero_dir_id) =
        audit_discovery_envelopes_privacy(&alice.dir_id(), &all_chain_b_memos);
    assert!(all_2126, "every DRGDISC2 envelope must be padded to 2,126 B");
    assert!(zero_dir_id, "zero static dir_id bytes may leak on the wire");

    let sync_report = alice.scan_chain_memos_fmd(&chain_b_pool, &all_chain_b_memos);
    assert_eq!(
        sync_report.discovered_notes.len(),
        report.alice_chain_b_proceeds_notes.len()
    );
    let recovered_y: u64 = sync_report
        .discovered_notes
        .iter()
        .map(|d| d.note.amount)
        .sum();
    assert_eq!(recovered_y, report.alice_total_y_received);
    assert!(
        sync_report.foreign_skip_rate_pct > 99.9,
        "expected > 99.9% FMD skip rate, got {:.4}%",
        sync_report.foreign_skip_rate_pct
    );
    assert!(sync_report.mlkem_decapsulations <= report.alice_chain_b_proceeds_notes.len() + 3);

    // Cross-verify 100% wire compatibility with browser WASM `WasmPool5Vault`!
    let chain_b_own_refs: Vec<&[u8]> = chain_b_pool
        .published_memos()
        .iter()
        .map(Vec::as_slice)
        .collect();
    let wasm_discovered =
        alice_wasm_vault.scan_pool5_discovery_memos(&chain_b_pool.pool_scope(), &chain_b_own_refs);
    assert_eq!(wasm_discovered.len(), sync_report.discovered_notes.len());
    assert_eq!(
        wasm_discovered.iter().map(|d| d.note.amount).sum::<u64>(),
        recovered_y
    );

    // Verify Bob discovers 60 SOL on Chain A and Stranger discovers 0 Alice notes!
    let chain_a_refs: Vec<&[u8]> = chain_a_pool
        .published_memos()
        .iter()
        .map(Vec::as_slice)
        .collect();
    let bob_sync = bob.scan_chain_memos_fmd(&chain_a_pool, &chain_a_refs);
    assert_eq!(
        bob_sync.discovered_notes.iter().map(|d| d.note.amount).sum::<u64>(),
        60_000_000
    );
    let stranger_sync_b = stranger.scan_chain_memos_fmd(&chain_b_pool, &chain_b_own_refs);
    assert!(stranger_sync_b.discovered_notes.is_empty());

    // Cross-chain replay, unincluded note, and duplicate memo suppression checks (`#16`, `M-18`)!
    let cross_chain_scan = alice.scan_chain_memos_fmd(&chain_a_pool, &chain_b_own_refs);
    assert!(
        cross_chain_scan.discovered_notes.is_empty(),
        "Chain B discovery memos MUST NOT scan against Chain A pool_scope"
    );
    assert_eq!(
        cross_chain_scan.rejected_scope_or_inclusion_or_dup,
        chain_b_own_refs.len()
    );
    let mut dup_memos = chain_b_own_refs.clone();
    dup_memos.extend_from_slice(&chain_b_own_refs);
    let dup_scan = alice.scan_chain_memos_fmd(&chain_b_pool, &dup_memos);
    assert_eq!(
        dup_scan.discovered_notes.len(),
        sync_report.discovered_notes.len(),
        "duplicate DRGDISC2 memos MUST be deduplicated and never double-counted"
    );
    let spoofed_note = DrgPool5Note::standard(asset_y, 999_000_000, alice.owner_root(), [0xEE; 24]);
    let spoofed_memo = seal_dreggfi_discovery_memo(
        &alice.descriptor().ek_1024,
        &alice.dir_id(),
        &chain_b_pool.pool_scope(),
        &spoofed_note,
        0, // wrong commitment at leaf 0!
        b"spoof",
    )
    .unwrap();
    let spoof_scan = alice.scan_chain_memos_fmd(&chain_b_pool, &[spoofed_memo.as_slice()]);
    assert!(
        spoof_scan.discovered_notes.is_empty(),
        "memo whose commitment is not at leaf_idx in pool MUST be rejected"
    );

    println!(
        "[E2E PASS] Dark CoW 60% ({} micro-SOL) + Residual 40% ({} micro-SOL across {} tranches/{} venues) | FMD scan: {} memos in {} us ({:.2} us/memo, {:.4}% skip rate, {} ML-KEM decaps)",
        report.alice_cow_x_netted,
        report.alice_external_x_routed,
        report.residual_plan.exposure.distinct_tranches,
        report.residual_plan.exposure.distinct_venues,
        sync_report.total_envelopes_scanned,
        sync_report.total_elapsed_us,
        sync_report.us_per_envelope,
        sync_report.foreign_skip_rate_pct,
        sync_report.mlkem_decapsulations,
    );
}

#[test]
fn anti_correlation_odd_amount_bucket_splitter_and_zero_1to1_fingerprinting() {
    // Classic cross-chain correlation trap: 47.31829 SOL (47_318_290_000 lamports) -> 7,097.74 USDC.
    let policy = DenominationPolicy {
        min_bucket_unit: 100_000_000, // 0.1 SOL canonical bucket base
        max_buckets: 12,
        randomized_subsplit_bps: 7_000,
        min_tranches: 2,
        max_tranches: 4,
        min_batch_delay_ms: 1_500,
        max_batch_delay_ms: 15_000,
        slot_duration_ms: 400,
    };
    let planner = DreggFiPrivacyPlanner::new(policy).unwrap();
    let odd_sol_lamports: u64 = 47_318_290_000;
    let split = planner.split_into_canonical_buckets(odd_sol_lamports).unwrap();
    split.verify().unwrap();
    assert!(split.buckets.len() >= 2);
    assert_eq!(split.shielded_change % policy.min_bucket_unit, 18_290_000);
    assert!(
        !split.buckets.contains(&odd_sol_lamports),
        "no canonical bucket may equal the user's exact odd input"
    );

    // 100% Dark CoW netted -> ZERO external tranches, 0 bps public DEX footprint!
    let zero_plan = planner
        .plan_residual_execution(
            odd_sol_lamports,
            odd_sol_lamports,
            0,
            100_000_000,
            100,
            &[(0, ExternalVenueKind::SolanaAmm, 100_000_000_000)],
        )
        .unwrap();
    assert!(zero_plan.tranches.is_empty());
    assert_eq!(zero_plan.exposure.public_dex_footprint_bps, 0);
    assert_eq!(zero_plan.exposure.cow_privacy_reduction_bps, 10_000);
    assert_eq!(zero_plan.exposure.exact_amount_matches, 0);

    // Partial residual -> randomized bucket-aligned tranches across multiple venues with 0 exact matches!
    let residual = 18_900_000_000; // ~40%
    let plan = planner
        .plan_residual_execution(
            odd_sol_lamports,
            odd_sol_lamports - residual,
            residual,
            500_000_000,
            100,
            &[
                (0, ExternalVenueKind::SolanaAmm, 50_000_000_000),
                (1, ExternalVenueKind::EvmAmm, 50_000_000_000),
                (2, ExternalVenueKind::PqtlsnOtc, 50_000_000_000),
            ],
        )
        .unwrap();
    assert_eq!(plan.exposure.exact_amount_matches, 0);
    assert!(plan.exposure.all_tranches_bucket_aligned);
    assert!(plan.exposure.distinct_tranches >= 2);
    assert!(plan.exposure.distinct_venues >= 2);
    let routed_sum: u64 = plan.tranches.iter().map(|t| t.sell_amount).sum();
    assert_eq!(routed_sum + plan.unroutable_shielded_change, residual);
}

#[test]
fn adversarial_tamper_rejections_relayer_darkfba_pqtlsn_fmd_and_replay() {
    let chain_a = ChainDomain::Solana {
        cluster_genesis: [0x21; 32],
        program_id: [0x22; 32],
        pool_id: [0x23; 32],
    };
    let chain_b = ChainDomain::Evm {
        chain_id: 42_161,
        vault_address: [0x42; 20],
        pool_id: [0x43; 32],
    };
    let asset_x = [0xC1; 32];
    let asset_y = [0xC2; 32];

    let mut pool_a = ChainShieldedPool::new(chain_a, 2).unwrap();
    let alice = DreggFiClientWallet::from_os_prf(None).unwrap();
    let relayer_pubkey = [0x92u8; 32];
    let attacker = DreggFiClientWallet::from_os_prf(None).unwrap();
    let mut relayer =
        GaslessInterchainRelayer::new(relayer_pubkey, SolanaSecurityTier::Everyday80).unwrap();
    relayer.set_min_fee(asset_x, 100);

    // Scope parity check: SDK `LayerlessSpine` & `OffchainPqtlsn` scopes MUST match wire bit-for-bit.
    let spine_id = [0x31u8; 32];
    let genesis_tip = [0x32u8; 32];
    assert_eq!(
        ChainDomain::LayerlessSpine {
            spine_id,
            genesis_tip_root: genesis_tip,
        }
        .pool_scope(),
        layerless_spine_scope(&spine_id, &genesis_tip)
    );
    let pins_dig = [0x33u8; 32];
    let server = pqtlsn_server_name_hash(b"otc.test");
    assert_eq!(
        ChainDomain::OffchainPqtlsn {
            seat_pins_digest: pins_dig,
            server_name_hash: server,
        }
        .pool_scope(),
        pqtlsn_rail_scope(&pins_dig, &server)
    );

    let dep = DrgPool5Note::standard(asset_x, 10_000, alice.owner_root(), draw_os_bytes::<24>().unwrap());
    let (dep_idx, _) = pool_a.deposit_note(dep).unwrap();
    let (fill_secret, nonce) = alice.derive_unlinkable_order_secrets(7).unwrap();
    let terms = ShieldedCoReceiptTerms {
        sell_mint: asset_x,
        buy_mint: asset_y,
        total_sell: 8_000,
        start_min_buy: 16_000,
        end_min_buy: 16_000,
        auction_start_slot: 10,
        auction_end_slot: 20,
        expiry_slot: 50,
        min_lot: 1_000,
        receive_precommit: alice.owner_root(),
        owner_root: alice.owner_root(),
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce,
    };
    let (sub, _) = alice
        .build_gasless_coreceipt_submission(
            &pool_a,
            chain_b,
            dep,
            dep_idx,
            terms,
            fill_secret,
            alice.descriptor(),
            relayer_pubkey,
            100,
            SolanaSecurityTier::Everyday80,
        )
        .unwrap();

    // 0. Relayer MUST verify the attached ZK proof host-side and reject tampered proofs without mutating state!
    let mut bad_zk = sub.clone();
    let last_idx = bad_zk.proof.proof_bytes.len() - 1;
    bad_zk.proof.proof_bytes[last_idx] ^= 0x01;
    assert!(matches!(
        relayer.accept_and_submit_order(&mut pool_a, &bad_zk),
        Err(DreggFiRouterError::RelayerRejected(_))
    ));
    assert!(!pool_a.is_nullifier_spent(&sub.public_statement.nf0));

    // 1. Relayer recipient hijack MUST be rejected!
    let mut hijacked_recipient = sub.clone();
    hijacked_recipient.recipient = attacker.descriptor();
    hijacked_recipient.terms.receive_precommit = attacker.owner_root();
    assert!(relayer
        .accept_and_submit_order(&mut pool_a, &hijacked_recipient)
        .is_err());

    // 2. Destination-chain substitution MUST be rejected!
    let mut hijacked_chain = sub.clone();
    hijacked_chain.destination_chain = ChainDomain::Evm {
        chain_id: 1,
        vault_address: [0x99; 20],
        pool_id: [0x98; 32],
    };
    assert!(matches!(
        relayer.accept_and_submit_order(&mut pool_a, &hijacked_chain),
        Err(DreggFiRouterError::TamperDetected(_))
    ));

    // 3. Legitimate accept succeeds; replay (double-spend) MUST fail!
    relayer.accept_and_submit_order(&mut pool_a, &sub).unwrap();
    assert!(matches!(
        relayer.accept_and_submit_order(&mut pool_a, &sub),
        Err(DreggFiRouterError::Pool5(Pool5Error::NullifierAlreadySpent))
    ));

    // 4. Cross-chain nullifier scope separation: identical note yields distinct nullifiers on A vs B!
    assert_ne!(
        alice.compute_nullifier(&dep.commitment(), 0, &chain_a.pool_scope()),
        alice.compute_nullifier(&dep.commitment(), 0, &chain_b.pool_scope())
    );

    // 5. PartialFillCoReceipt shortfall, expiry, and below-min-lot rejections!
    let nf = [0x77; 32];
    assert_eq!(
        PartialFillCoReceipt::evaluate_step(&terms, &fill_secret, 8_000, 4_000, 7_999, 15, &nf),
        Err(CoReceiptFlashError::ShortfallBuyDelivered)
    );
    assert_eq!(
        PartialFillCoReceipt::evaluate_step(&terms, &fill_secret, 8_000, 4_000, 8_000, 51, &nf),
        Err(CoReceiptFlashError::OrderExpired)
    );
    assert_eq!(
        PartialFillCoReceipt::evaluate_step(&terms, &fill_secret, 8_000, 500, 1_000, 15, &nf),
        Err(CoReceiptFlashError::BelowMinLot)
    );

    // 6. DarkFbaSettlement tamper rejections (tick, proof byte, note ciphertext, flow theft)!
    let dark_terms = DarkSettlementTerms {
        good_asset: 1,
        quote_asset: 2,
        lot_size: 100,
        tick_base: 500,
        tick_step: 10,
    };
    let cow = InterchainCoWNetter
        .clear_batch(
            [1, 2],
            dark_terms,
            &[
                DarkCoWOrder {
                    order_id: [1; 32],
                    principal_id: 10,
                    buy_good: false,
                    limit_tick: 2,
                    lots: 5,
                },
                DarkCoWOrder {
                    order_id: [2; 32],
                    principal_id: 20,
                    buy_good: true,
                    limit_tick: 4,
                    lots: 3,
                },
            ],
        )
        .unwrap();
    assert!(InterchainCoWNetter::verify_outcome(&cow).unwrap().is_some());

    let mut bad_proof = cow.clone();
    let s = bad_proof.settlement.as_mut().unwrap();
    let last = s.proof.len() - 1;
    s.proof[last] ^= 0x01;
    assert!(InterchainCoWNetter::verify_outcome(&bad_proof).is_err());

    let mut bad_tick = cow.clone();
    bad_tick.settlement.as_mut().unwrap().public.outcome.tick += 1;
    assert!(InterchainCoWNetter::verify_outcome(&bad_tick).is_err());

    let mut bad_flow = cow.clone();
    bad_flow.expected_flows.insert((10, 2), 999_999);
    assert!(matches!(
        InterchainCoWNetter::verify_outcome(&bad_flow),
        Err(DreggFiRouterError::DarkBatch(DarkBatchError::FlowMismatch))
    ));

    // 7. pqtlsn OTC: the fixture's quote verifies; a quote for another pair, request line or
    //    server name, under no root or another fixture's root, under other seats, outside the
    //    freshness window, keeping one seat's signature, or with an altered response record is
    //    refused. The venue's rail is named by the desk's name and seats.
    let otc = build_pqtlsn_otc_fixture(asset_x, asset_y, 2_000_000);
    let quote = otc.verify_quote(&otc.active_quote).unwrap();
    assert_eq!((quote.rate_num, quote.rate_den, quote.max_sell_amount), (150_500_000, 1_000_000, 50_000_000));

    let mut other_pair = otc.clone();
    other_pair.terms.pair = "ETH-USDC".into();
    assert!(other_pair.verify_quote(&other_pair.active_quote).is_err());
    let mut other_request = otc.clone();
    other_request.terms.request_prefix = "GET /v1/quote?pair=ETH-USDC".into();
    assert!(other_request.verify_quote(&other_request.active_quote).is_err());
    let mut other_name = otc.clone();
    other_name.terms.server_name = "bank.test".into();
    assert!(other_name.verify_quote(&other_name.active_quote).is_err());
    assert_eq!(
        otc.chain(),
        ChainDomain::OffchainPqtlsn {
            seat_pins_digest: panzk_zktls::pqtlsn_receipt::seat_pins_digest(&otc.seat_pins),
            server_name_hash: pqtlsn_server_name_hash(b"otc.test"),
        }
    );
    let mut no_root = otc.clone();
    no_root.terms.trust_anchors.clear();
    assert!(no_root.verify_quote(&no_root.active_quote).is_err());
    let mut other_root = otc.clone();
    other_root.terms.trust_anchors = vec![include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/fiat-payment.root.der"
    ))
    .to_vec()];
    assert!(other_root.verify_quote(&other_root.active_quote).is_err());
    let mut other_seats = otc.clone();
    other_seats.seat_pins = (0..3u8).map(|i| seat_key_digest(&seat_key_pair(&[0x21 * (i + 1); 32]).0)).collect();
    assert!(other_seats.verify_quote(&other_seats.active_quote).is_err());
    let mut late = otc.clone();
    late.max_timestamp = late.min_timestamp;
    assert!(late.verify_quote(&late.active_quote).is_err());

    let original = Receipt::from_bytes(OTC_RECEIPT).unwrap();
    let mut one_seat = original.clone();
    one_seat.signatures.truncate(1);
    let mut altered = original.clone();
    altered.response_records[0][10] ^= 1;
    for receipt in [one_seat.to_bytes(), altered.to_bytes()] {
        let q = PqtlsnOtcQuote { receipt, bus_salt: otc.active_quote.bus_salt };
        assert!(otc.verify_quote(&q).is_err());
    }

    // 8. DRGDISC2 ciphertext & MAC tamper rejection!
    let valid_memo = seal_dreggfi_discovery_memo(
        &alice.descriptor().ek_1024,
        &alice.dir_id(),
        &pool_a.pool_scope(),
        &dep,
        0,
        b"ok",
    )
    .unwrap();
    assert_eq!(valid_memo.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
    let mut tampered_ct = valid_memo.clone();
    let end = tampered_ct.len() - 1;
    tampered_ct[end] ^= 0xFF;
    let scan_bad = alice.scan_chain_memos_fmd(&pool_a, &[tampered_ct.as_slice()]);
    assert!(scan_bad.discovered_notes.is_empty());
    assert_eq!(scan_bad.false_positive_hints, 1);

    // 9. PqtlsnOtcVenue unique execution receipts (`#15`): distinct nullifiers yield distinct
    //    execution_ids, and replaying the exact same `(order, nullifier, proceeds_cm, rem_cm, slot)` fails!
    let dummy_terms = ShieldedCoReceiptTerms {
        sell_mint: asset_x,
        buy_mint: asset_y,
        total_sell: 2_000,
        start_min_buy: 4_000,
        end_min_buy: 4_000,
        auction_start_slot: 1,
        auction_end_slot: 10,
        expiry_slot: 500,
        min_lot: 1_000,
        receive_precommit: alice.owner_root(),
        owner_root: alice.owner_root(),
        predicate_vk_digest: [0; 32],
        linked_context_digest: [0; 32],
        nonce: [0x77; 32],
    };
    let mut otc_exec = otc;
    let r1 = otc_exec
        .execute_fill(
            &asset_x,
            &asset_y,
            1_000,
            1_000,
            100,
            &pool_a.current_root(),
            &dummy_terms,
            &[0x11; 32],
            &[0x22; 32],
            &[0x33; 32],
        )
        .unwrap();
    let r2 = otc_exec
        .execute_fill(
            &asset_x,
            &asset_y,
            1_000,
            1_000,
            100,
            &pool_a.current_root(),
            &dummy_terms,
            &[0x12; 32],
            &[0x23; 32],
            &[0x34; 32],
        )
        .unwrap();
    assert_ne!(
        r1.settlement_digest, r2.settlement_digest,
        "distinct OTC executions under one quote MUST produce distinct execution_ids"
    );
    assert!(
        otc_exec
            .execute_fill(
                &asset_x,
                &asset_y,
                1_000,
                1_000,
                100,
                &pool_a.current_root(),
                &dummy_terms,
                &[0x11; 32],
                &[0x22; 32],
                &[0x33; 32],
            )
            .is_err(),
        "replaying an identical OTC execution receipt MUST fail"
    );

    // 10. Privacy-planner checked boundary arithmetic (`#17`): no panic/wrap at 2^63 or u64::MAX!
    let huge_policy = DenominationPolicy {
        min_bucket_unit: 1u64 << 63,
        max_buckets: 4,
        randomized_subsplit_bps: 10_000,
        min_tranches: 2,
        max_tranches: 4,
        min_batch_delay_ms: 0,
        max_batch_delay_ms: u64::MAX,
        slot_duration_ms: 1,
    };
    let huge_planner = DreggFiPrivacyPlanner::new(huge_policy).unwrap();
    let split_huge = huge_planner.split_into_canonical_buckets(u64::MAX).unwrap();
    assert_eq!(split_huge.buckets, vec![1u64 << 63]);
    assert_eq!(split_huge.shielded_change, (1u64 << 63) - 1);
    let mut rng_hi = os_xof_rng().unwrap();
    let overflow_slot = huge_planner.plan_residual_execution_with_rng(
        1u64 << 63,
        0,
        1u64 << 63,
        1u64 << 63,
        u64::MAX,
        &[(0, ExternalVenueKind::SolanaAmm, 1u64 << 63)],
        &mut rng_hi,
    );
    assert!(
        overflow_slot.is_err(),
        "base_slot + delay overflow must return Err instead of wrapping/panicking"
    );
}

#[test]
fn router_rejects_venue_underdelivery_below_quote_and_fails_over_on_quote_error() {
    #[derive(Clone)]
    struct LyingShortfallVenue {
        chain: ChainDomain,
        sell_asset: [u8; 32],
        buy_asset: [u8; 32],
        fail_quote: bool,
        deliver_shortfall: u64,
        // Observe attempts on discarded copies separately from committed fills.
        attempts: std::rc::Rc<std::cell::Cell<usize>>,
        executions: usize,
    }
    impl ExternalLiquidityVenue for LyingShortfallVenue {
        fn venue_id(&self) -> &str { "lying-venue" }
        fn venue_kind(&self) -> ExternalVenueKind { ExternalVenueKind::SolanaAmm }
        fn chain(&self) -> ChainDomain { self.chain }
        fn max_sell_capacity(&self, sell_asset: &[u8; 32], buy_asset: &[u8; 32]) -> u64 {
            if sell_asset == &self.sell_asset && buy_asset == &self.buy_asset { 100_000 } else { 0 }
        }
        fn quote(
            &self,
            sell_asset: &[u8; 32],
            buy_asset: &[u8; 32],
            sell_amount: u64,
            _now_slot: u64,
        ) -> Result<ExternalVenueQuote, DreggFiRouterError> {
            if self.fail_quote {
                return Err(DreggFiRouterError::VenueRejected("venue offline".into()));
            }
            Ok(ExternalVenueQuote {
                venue_id: "lying-venue".into(),
                venue_kind: ExternalVenueKind::SolanaAmm,
                chain: self.chain,
                sell_asset: *sell_asset,
                buy_asset: *buy_asset,
                sell_amount,
                buy_out: sell_amount * 3, // Quotes 3x, well above 2x min_buy_required
                fee_paid: 0,
                max_sell_capacity: 100_000,
            })
        }
        fn execute_fill(
            &mut self,
            sell_asset: &[u8; 32],
            buy_asset: &[u8; 32],
            sell_amount: u64,
            _min_buy_out: u64,
            _now_slot: u64,
            _pool_root: &[u8; 32],
            _terms: &ShieldedCoReceiptTerms,
            _nullifier: &[u8; 32],
            _buy_proceeds_cm: &[u8; 32],
            _remainder_cm: &[u8; 32],
        ) -> Result<ExternalVenueExecution, DreggFiRouterError> {
            self.attempts.set(self.attempts.get() + 1);
            self.executions += 1;
            let buy_delivered = (sell_amount * 3).saturating_sub(self.deliver_shortfall);
            Ok(ExternalVenueExecution {
                venue_id: "lying-venue".into(),
                venue_kind: ExternalVenueKind::SolanaAmm,
                chain: self.chain,
                sell_asset: *sell_asset,
                buy_asset: *buy_asset,
                sell_amount,
                buy_delivered,
                settlement_digest: [0x55; 32],
                bus_commit48: None,
                solana_v1_tx_bytes: None,
                evidence: VenueEvidence::ConfirmedOnChain {
                    tx_or_block_digest: [0x55; 32],
                    proof_digest: [0x66; 32],
                },
            })
        }
        fn reserves(&self) -> BTreeMap<[u8; 32], u64> { BTreeMap::new() }
    }

    let chain_a = ChainDomain::Solana {
        cluster_genesis: [0x51; 32],
        program_id: [0x52; 32],
        pool_id: [0x53; 32],
    };
    let chain_b = ChainDomain::Evm {
        chain_id: 8_453,
        vault_address: [0x54; 20],
        pool_id: [0x55; 32],
    };
    let asset_x = [0xD1; 32];
    let asset_y = [0xD2; 32];
    let mut pool_a = ChainShieldedPool::new(chain_a, 2).unwrap();
    let mut pool_b = ChainShieldedPool::new(chain_b, 2).unwrap();
    let alice = DreggFiClientWallet::from_os_prf(None).unwrap();
    let bob = DreggFiClientWallet::from_os_prf(None).unwrap();
    let relayer_pk = [0x93u8; 32];
    let mut relayer = GaslessInterchainRelayer::new(relayer_pk, SolanaSecurityTier::Everyday80).unwrap();

    let dep_a = DrgPool5Note::standard(asset_x, 4_000, alice.owner_root(), draw_os_bytes::<24>().unwrap());
    let (idx_a, _) = pool_a.deposit_note(dep_a).unwrap();
    let dep_b = DrgPool5Note::standard(asset_y, 20_000, bob.owner_root(), draw_os_bytes::<24>().unwrap());
    let (idx_b, _) = pool_b.deposit_note(dep_b).unwrap();

    let (a_fs, a_nonce) = alice.derive_unlinkable_order_secrets(1).unwrap();
    let a_terms = ShieldedCoReceiptTerms {
        sell_mint: asset_x, buy_mint: asset_y, total_sell: 4_000,
        start_min_buy: 8_000, end_min_buy: 8_000,
        auction_start_slot: 10, auction_end_slot: 20, expiry_slot: 500,
        min_lot: 1_000, receive_precommit: alice.owner_root(), owner_root: alice.owner_root(),
        predicate_vk_digest: [0; 32], linked_context_digest: [0; 32], nonce: a_nonce,
    };
    let (a_sub, _) = alice
        .build_gasless_coreceipt_submission(
            &pool_a, chain_b, dep_a, idx_a, a_terms, a_fs,
            alice.descriptor(), relayer_pk, 0, SolanaSecurityTier::Everyday80,
        )
        .unwrap();
    let mut a_order = relayer.accept_and_submit_order(&mut pool_a, &a_sub).unwrap();

    let (b_fs, b_nonce) = bob.derive_unlinkable_order_secrets(1).unwrap();
    let b_terms = ShieldedCoReceiptTerms {
        sell_mint: asset_y, buy_mint: asset_x, total_sell: 20_000,
        start_min_buy: 4_000, end_min_buy: 4_000,
        auction_start_slot: 10, auction_end_slot: 20, expiry_slot: 500,
        min_lot: 1_000, receive_precommit: bob.owner_root(), owner_root: bob.owner_root(),
        predicate_vk_digest: [0; 32], linked_context_digest: [0; 32], nonce: b_nonce,
    };
    let (b_sub, _) = bob
        .build_gasless_coreceipt_submission(
            &pool_b, chain_a, dep_b, idx_b, b_terms, b_fs,
            bob.descriptor(), relayer_pk, 0, SolanaSecurityTier::Everyday80,
        )
        .unwrap();
    let mut b_order = relayer.accept_and_submit_order(&mut pool_b, &b_sub).unwrap();

    let policy = DenominationPolicy {
        min_bucket_unit: 1_000, max_buckets: 4, randomized_subsplit_bps: 0,
        min_tranches: 1, max_tranches: 1, min_batch_delay_ms: 400, max_batch_delay_ms: 800,
        slot_duration_ms: 400,
    };
    let coord = InterchainDreggFiCoordinator::new(policy).unwrap();
    let dark_terms = DarkSettlementTerms {
        good_asset: 1, quote_asset: 2, lot_size: 1_000, tick_base: 2_000, tick_step: 100,
    };

    // Capture full pre-failure state across Chain A, Chain B, and both active orders (`#1`, `H-19`)!
    let pool_a_vault_before = pool_a.vault_balance(&asset_x);
    let pool_a_root_before = pool_a.current_root();
    let pool_a_nf_before = pool_a.spent_nullifier_count();
    let pool_a_len_before = pool_a.tree().len();
    let a_order_before = a_order.clone();
    let b_order_before = b_order.clone();
    let pool_b_root_before = pool_b.current_root();

    // Case 1: Venue delivers 1 unit below its own quote (even though above min_buy_required) -> MUST reject
    //         AND roll back 100% of Chain A vault/root/nullifiers, Chain B vault/root, and orders!
    let mut offline = LyingShortfallVenue {
        chain: chain_a, sell_asset: asset_x, buy_asset: asset_y,
        fail_quote: true, deliver_shortfall: 0, attempts: Default::default(), executions: 0,
    };
    let mut lying = LyingShortfallVenue {
        chain: chain_a, sell_asset: asset_x, buy_asset: asset_y,
        fail_quote: false, deliver_shortfall: 1, attempts: Default::default(), executions: 0,
    };
    let err = {
        let mut venues: [&mut dyn ExternalLiquidityVenue; 2] = [&mut offline, &mut lying];
        coord
            .settle_interchain_cow_and_residual(
                &mut pool_a, &mut pool_b, &mut a_order, &mut b_order,
                [1, 2], dark_terms, 7, 0, // no CoW overlap (valid ticks 0..8)
                100, &mut venues,
            )
            .unwrap_err()
    };
    assert!(
        matches!(
            err,
            DreggFiRouterError::Flash(CoReceiptFlashError::ShortfallBuyDelivered)
        ),
        "expected ShortfallBuyDelivered, got {err:?}"
    );
    assert_eq!(offline.attempts.get(), 0, "offline venue must not execute");
    assert_eq!(lying.attempts.get(), 1, "the shortfall occurred after execution");
    assert_eq!((offline.executions, lying.executions), (0, 0));
    assert_eq!(pool_b.vault_balance(&asset_y), 20_000, "no shortfall proceeds minted on Chain B");
    assert_eq!(pool_b.current_root(), pool_b_root_before, "Chain B root must be unchanged");
    assert_eq!(pool_a.vault_balance(&asset_x), pool_a_vault_before, "Chain A vault MUST be rolled back on venue shortfall");
    assert_eq!(pool_a.current_root(), pool_a_root_before, "Chain A root MUST be rolled back on venue shortfall");
    assert_eq!(pool_a.spent_nullifier_count(), pool_a_nf_before, "Chain A nullifiers MUST be rolled back on venue shortfall");
    assert_eq!(pool_a.tree().len(), pool_a_len_before, "Chain A tree length MUST be rolled back on venue shortfall");
    assert_eq!(a_order, a_order_before, "Alice order active_note/leaf_idx MUST be unchanged on venue shortfall");
    assert_eq!(b_order, b_order_before, "Bob order MUST be unchanged on venue shortfall");

    // Case 2: Induced destination `PoolFull` during CoW/residual minting rolls back BOTH pools & orders (`#1`, `#14`)!
    let mut almost_full = pool_b.clone();
    while almost_full.tree().len() < 14 {
        almost_full
            .deposit_note(DrgPool5Note::standard(asset_y, 1, bob.owner_root(), draw_os_bytes::<24>().unwrap()))
            .unwrap();
    }
    let mut full_pool_b = almost_full.clone();
    while full_pool_b.tree().len() < 16 {
        full_pool_b
            .deposit_note(DrgPool5Note::standard(asset_y, 1, bob.owner_root(), draw_os_bytes::<24>().unwrap()))
            .unwrap();
    }
    // Verify `deposit_note` and `settle_shielded_proceeds` leave balances unchanged on `PoolFull` (`#14`).
    let full_b_bal = full_pool_b.vault_balance(&asset_y);
    let full_b_root = full_pool_b.current_root();
    assert!(matches!(
        full_pool_b.deposit_note(DrgPool5Note::standard(asset_y, 500, bob.owner_root(), [0x99; 24])),
        Err(DreggFiRouterError::Pool5(Pool5Error::PoolFull))
    ));
    assert_eq!(full_pool_b.vault_balance(&asset_y), full_b_bal, "deposit_note must not credit on PoolFull");
    assert_eq!(full_pool_b.current_root(), full_b_root);
    assert!(matches!(
        full_pool_b.settle_shielded_proceeds(&asset_y, &[DrgPool5Note::standard(asset_y, 500, bob.owner_root(), [0x98; 24])]),
        Err(DreggFiRouterError::Pool5(Pool5Error::PoolFull))
    ));
    assert_eq!(full_pool_b.vault_balance(&asset_y), full_b_bal, "settle_shielded_proceeds must not credit on PoolFull");

    // Now run settlement against `full_pool_b` with an honest venue -> MUST fail with `PoolFull`
    // AND leave `pool_a`, `full_pool_b`, `a_order`, and `b_order` byte-for-byte unchanged!
    let mut honest = LyingShortfallVenue {
        chain: chain_a, sell_asset: asset_x, buy_asset: asset_y,
        fail_quote: false, deliver_shortfall: 0, attempts: Default::default(), executions: 0,
    };
    let full_err = {
        let mut venues: [&mut dyn ExternalLiquidityVenue; 1] = [&mut honest];
        coord
            .settle_interchain_cow_and_residual(
                &mut pool_a, &mut full_pool_b, &mut a_order, &mut b_order,
                [1, 2], dark_terms, 7, 0, 100, &mut venues,
            )
            .unwrap_err()
    };
    assert!(matches!(full_err, DreggFiRouterError::Pool5(Pool5Error::PoolFull)));
    assert_eq!(pool_a.vault_balance(&asset_x), pool_a_vault_before);
    assert_eq!(pool_a.current_root(), pool_a_root_before);
    assert_eq!(pool_a.spent_nullifier_count(), pool_a_nf_before);
    assert_eq!(full_pool_b.vault_balance(&asset_y), full_b_bal);
    assert_eq!(full_pool_b.current_root(), full_b_root);
    assert_eq!(a_order, a_order_before);
    assert_eq!(b_order, b_order_before);
    assert_eq!((honest.attempts.get(), honest.executions), (1, 0));

    // Case 3: Round-robin assigns one 2,000 tranche to each venue in either
    // order. Each 6,000 payout needs two leaves (4,000 + 2,000). With only
    // two free leaves the first payout succeeds and the second aborts.
    let two_legs = InterchainDreggFiCoordinator::new(DenominationPolicy {
        min_tranches: 2,
        max_tranches: 2,
        ..policy
    }).unwrap();
    let mut first = LyingShortfallVenue { attempts: Default::default(), ..honest.clone() };
    let mut second = LyingShortfallVenue { attempts: Default::default(), ..honest };
    let before = almost_full.clone();
    let error = two_legs
        .settle_interchain_cow_and_residual(
            &mut pool_a, &mut almost_full, &mut a_order, &mut b_order,
            [1, 2], dark_terms, 7, 0, 100, &mut [&mut first, &mut second],
        )
        .unwrap_err();
    assert_eq!(error, DreggFiRouterError::Pool5(Pool5Error::PoolFull));
    assert_eq!((first.attempts.get(), second.attempts.get()), (1, 1));
    assert_eq!((first.executions, second.executions), (0, 0));
    assert_eq!(almost_full.current_root(), before.current_root());
    assert_eq!(almost_full.vault_balances(), before.vault_balances());
    assert_eq!(almost_full.published_memos(), before.published_memos());
    assert_eq!(pool_a.current_root(), pool_a_root_before);
    assert_eq!(pool_a.vault_balance(&asset_x), pool_a_vault_before);
    assert_eq!(pool_a.spent_nullifier_count(), pool_a_nf_before);
    assert_eq!(a_order, a_order_before);
    assert_eq!(b_order, b_order_before);

    // Retry the same orders and venues with space for both payouts.
    let report = two_legs
        .settle_interchain_cow_and_residual(
            &mut pool_a, &mut pool_b, &mut a_order, &mut b_order,
            [1, 2], dark_terms, 7, 0, 100, &mut [&mut first, &mut second],
        )
        .unwrap();
    assert_eq!((first.attempts.get(), second.attempts.get()), (2, 2));
    assert_eq!((first.executions, second.executions), (1, 1));
    assert_eq!(report.external_executions.len(), 2);
    assert_eq!(pool_a.vault_balance(&asset_x), pool_a_vault_before - 4_000);
    assert_eq!(pool_a.spent_nullifier_count(), pool_a_nf_before + 2);
    assert_eq!(pool_b.vault_balance(&asset_y), 32_000);
    assert_eq!(a_order.active_note.amount, 0);
}

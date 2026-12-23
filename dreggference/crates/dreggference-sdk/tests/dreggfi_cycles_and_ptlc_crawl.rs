// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end integration tests for general `K`-network directed conservation-cycle clearing
//! (`N_1 -> N_2 -> ... -> N_K -> N_1`, `K = 2, 3, 4, 5`) and multi-hop unbounded-`H` constant-norm
//! `Ring71` PTLC fallback crawl across 4+ intersecting native exchange pools with `0` wrapped IOU
//! tokens and strict per-network native asset conservation.

use std::collections::BTreeMap;

use dreggference_sdk::dreggfi_router::{
    audit_discovery_envelopes_privacy, audit_native_network_conservation,
    find_best_intersecting_pool_path, seal_dreggfi_discovery_memo, ChainDomain, ChainShieldedPool,
    DenominationPolicy, DreggFiClientWallet, DreggFiRouterError, IntersectingExchangePool,
    IntersectingNetworkCycleAndPtlcRouter, MultichainNativeNetworkSnapshot,
};
use dreggference_wire::pool5::{DrgPool5Note, Pool5Error};
use dsig_dark_coord::pq_adaptor_sig::{PqAdaptorParams, PqSecretKey};
use dsig_dark_coord::pq_ptlc::{PtlcHopLinkCrs, SecurityTier, PTLC_WITNESS_BOUND};
use dsig_field::rng::XofRng;
use dsig_solana_wire::pcs::SolanaSecurityTier;

fn make_policy() -> DenominationPolicy {
    DenominationPolicy {
        min_bucket_unit: 100,
        max_buckets: 12,
        randomized_subsplit_bps: 3_000,
        min_tranches: 2,
        max_tranches: 4,
        min_batch_delay_ms: 500,
        max_batch_delay_ms: 2_500,
        slot_duration_ms: 400,
    }
}

fn setup_5_networks_with_depth(depth: usize) -> (BTreeMap<String, ChainShieldedPool>, [[u8; 32]; 5]) {
    let sol = [0xA1; 32];
    let eth = [0xB2; 32];
    let arb = [0xC3; 32];
    let drg = [0xD4; 32];
    let usd = [0xE5; 32];

    let mut pools = BTreeMap::new();
    pools.insert(
        "solana".to_string(),
        ChainShieldedPool::new(
            ChainDomain::Solana {
                cluster_genesis: [0x10; 32],
                program_id: [0x11; 32],
                pool_id: [0x12; 32],
            },
            depth,
        )
        .unwrap(),
    );
    pools.insert(
        "base-evm".to_string(),
        ChainShieldedPool::new(
            ChainDomain::Evm {
                chain_id: 8_453,
                vault_address: [0x21; 20],
                pool_id: [0x22; 32],
            },
            depth,
        )
        .unwrap(),
    );
    pools.insert(
        "arbitrum-evm".to_string(),
        ChainShieldedPool::new(
            ChainDomain::Evm {
                chain_id: 42_161,
                vault_address: [0x31; 20],
                pool_id: [0x32; 32],
            },
            depth,
        )
        .unwrap(),
    );
    pools.insert(
        "layerless-spine".to_string(),
        ChainShieldedPool::new(
            ChainDomain::LayerlessSpine {
                spine_id: [0x41; 32],
                genesis_tip_root: [0x42; 32],
            },
            depth,
        )
        .unwrap(),
    );
    pools.insert(
        "pqtlsn-fiat".to_string(),
        ChainShieldedPool::new(
            ChainDomain::OffchainPqtlsn {
                seat_pins_digest: [0x51; 32],
                server_name_hash: [0x52; 32],
            },
            depth,
        )
        .unwrap(),
    );
    (pools, [sol, eth, arb, drg, usd])
}

fn setup_5_networks() -> (BTreeMap<String, ChainShieldedPool>, [[u8; 32]; 5]) {
    setup_5_networks_with_depth(12)
}

#[test]
fn five_network_conservation_ring_and_four_pool_multihop_ptlc_crawl_zero_wrapped_ious() {
    let params = PqAdaptorParams::new(SecurityTier::Everyday80);
    let crs = PtlcHopLinkCrs::setup(params).expect("Ring71 PTLC CRS");
    let mut rng = XofRng::from_seed([0x5E; 32]);

    let (mut shielded_pools, [sol, eth, arb, drg, usd]) = setup_5_networks();
    let net_names = [
        "solana",
        "base-evm",
        "arbitrum-evm",
        "layerless-spine",
        "pqtlsn-fiat",
    ];
    let assets = [sol, eth, arb, drg, usd];

    // 1. Create 4 intersecting native exchange pools spanning all 5 networks (`0` wrapped IOUs!):
    //    Pool 0: Solana(SOL)        <-> Base(ETH)
    //    Pool 1: Base(ETH)          <-> Arbitrum(ARB)
    //    Pool 2: Arbitrum(ARB)      <-> LayerlessSpine(DRG)
    //    Pool 3: LayerlessSpine(DRG)<-> PqtlsnFiat(USD)
    let mut exchange_pools = Vec::new();
    for i in 0..4usize {
        let (_, vat_sk) = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap();
        let ex = IntersectingExchangePool::new(
            format!("intersect-vat-pool-{i}"),
            net_names[i],
            net_names[i + 1],
            assets[i],
            assets[i + 1],
            2_000_000,
            2_000_000,
            25, // 25 bps pool fee
            50, // 50 bps symmetric griefing bond floor
            vat_sk,
        )
        .unwrap();
        exchange_pools.push(ex);
    }

    // Verify 4-pool multi-hop path discovery from Solana(SOL) to PqtlsnFiat(USD)!
    let preview_route = find_best_intersecting_pool_path(
        &exchange_pools,
        "solana",
        &sol,
        "pqtlsn-fiat",
        &usd,
        10_000,
        8,
    )
    .expect("4-pool intersecting crawl route");
    assert_eq!(preview_route.steps.len(), 4);
    assert!(preview_route.final_buy_out > 9_000);

    // 2. Fund 5 shielded makers forming a 5-network conservation ring:
    //    Maker 0: Solana(SOL)         -> Base(ETH)
    //    Maker 1: Base(ETH)           -> Arbitrum(ARB)
    //    Maker 2: Arbitrum(ARB)       -> LayerlessSpine(DRG)
    //    Maker 3: LayerlessSpine(DRG) -> PqtlsnFiat(USD)
    //    Maker 4: PqtlsnFiat(USD)     -> Solana(SOL)
    //    PLUS Maker 5 (acyclic residual): Solana(SOL) -> PqtlsnFiat(USD) routed via the 4
    //    intersecting exchange pools using a 5-hop constant-norm Ring71 PTLC crawl!
    let mut wallets = Vec::new();
    let mut intents = Vec::new();
    let mut expected_nullifiers: Vec<(String, [u8; 32])> = Vec::new();

    for i in 0..5usize {
        let w = DreggFiClientWallet::from_webauthn_prf([0x70 + i as u8; 32], None).unwrap();
        let src_net = net_names[i];
        let dst_net = net_names[(i + 1) % 5];
        let src_asset = assets[i];
        let dst_asset = assets[(i + 1) % 5];
        let sell_amt = 20_000u64 + (i as u64) * 500;
        let min_buy = 19_000u64; // rate product (19000/20000)... < 1 -> feasible 5-cycle!

        let deposit = DrgPool5Note::standard(src_asset, sell_amt, w.owner_root(), [0x10 + i as u8; 24]);
        let (leaf_idx, _) = shielded_pools
            .get_mut(src_net)
            .unwrap()
            .deposit_note(deposit)
            .unwrap();
        let (_, payer_sk) = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap();
        let src_pool_ref = shielded_pools.get(src_net).unwrap();
        let dst_pool_ref = shielded_pools.get(dst_net).unwrap();
        let (intent, _change) = w
            .build_funded_network_intent(
                src_pool_ref,
                dst_pool_ref,
                src_net,
                dst_net,
                [0xC0 + i as u8; 32],
                (i + 1) as u64,
                deposit,
                leaf_idx,
                sell_amt,
                dst_asset,
                min_buy,
                w.descriptor(),
                payer_sk,
                SolanaSecurityTier::Everyday80,
            )
            .expect("funded network intent Pool5JoinSplit");
        expected_nullifiers.push((src_net.to_string(), intent.funding_auth.source_nullifier()));
        intents.push(intent);
        wallets.push(w);
    }

    // Maker 5: acyclic intent from Solana(SOL) -> PqtlsnFiat(USD), guaranteed to trigger the
    // 4-intersecting-pool multi-hop Ring71 PTLC fallback crawl!
    let w_crawl = DreggFiClientWallet::from_webauthn_prf([0x99; 32], None).unwrap();
    let crawl_sell = 12_000u64;
    let crawl_dep = DrgPool5Note::standard(sol, crawl_sell, w_crawl.owner_root(), [0x99; 24]);
    let (crawl_leaf_idx, _) = shielded_pools
        .get_mut("solana")
        .unwrap()
        .deposit_note(crawl_dep)
        .unwrap();
    let (_, crawl_sk) = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap();
    let (crawl_intent, _crawl_change) = w_crawl
        .build_funded_network_intent(
            shielded_pools.get("solana").unwrap(),
            shielded_pools.get("pqtlsn-fiat").unwrap(),
            "solana",
            "pqtlsn-fiat",
            [0xFE; 32],
            99,
            crawl_dep,
            crawl_leaf_idx,
            crawl_sell,
            usd,
            10_500,
            w_crawl.descriptor(),
            crawl_sk,
            SolanaSecurityTier::Everyday80,
        )
        .expect("funded crawl network intent Pool5JoinSplit");
    expected_nullifiers.push(("solana".to_string(), crawl_intent.funding_auth.source_nullifier()));
    intents.push(crawl_intent);

    let snap_before = MultichainNativeNetworkSnapshot::capture(&shielded_pools, &exchange_pools);

    let router = IntersectingNetworkCycleAndPtlcRouter::new(
        make_policy(),
        crs,
        8,   // max_cycle_len
        8,   // max_crawl_hops
        120, // timelock_delta_sec
        50,  // min_grief_bond_bps
    )
    .unwrap();

    let report = router
        .settle_cycles_and_multihop_ptlc_with_rng(
            &mut shielded_pools,
            &mut exchange_pools,
            &intents,
            49_000,
            50_000,
            &mut rng,
        )
        .expect("5-cycle conservation ring + 4-pool PTLC crawl settlement");

    // Verify Stage 1 (multi-ring dark conservation clearing: K = 5 ring + K = 2 bilateral CoW ring
    // automatically discovered in the same batch!) & Stage 2 (4-pool PTLC fallback crawl):
    assert!(report.settled_rings.len() >= 2);
    assert_eq!(report.max_cycle_len_cleared, 5);
    assert!(report.cycles_searched_whole);
    assert!(report.settled_rings.iter().any(|r| r.clear.cycle_len == 5));
    assert!(report.settled_rings.iter().any(|r| r.clear.cycle_len == 2));
    for ring in &report.settled_rings {
        assert!(ring.ptlc_ring_report.zero_aborts);
        assert!(ring.ptlc_ring_report.all_signatures_verified);
        assert!(ring.ptlc_ring_report.all_escrows_conserved);
    }

    // Maker 5's unnetted residual crawls all 4 intersecting native exchange pools via 5-hop Ring71 PTLC:
    assert!(report.max_ptlc_crawl_hops >= 4);
    let maker5_crawl = report
        .settled_ptlc_crawls
        .iter()
        .find(|c| c.intent_id == [0xFE; 32])
        .expect("Maker 5 settled residual via 4-pool PTLC crawl");
    assert_eq!(maker5_crawl.route.steps.len(), 4);
    assert_eq!(maker5_crawl.ptlc_path_report.hop_count, 5); // 4 intersecting pools = 5 native PTLC hops!
    assert!(maker5_crawl.ptlc_path_report.zero_aborts);
    assert!(maker5_crawl.ptlc_path_report.all_signatures_verified);
    assert!(maker5_crawl.ptlc_path_report.all_escrows_conserved);

    // Constant witness norm <= 2^17 across EVERY ring leg and crawl hop, and ZERO wrapped IOUs!
    assert!(report.max_ptlc_witness_norm_inf <= PTLC_WITNESS_BOUND as u64);
    assert_eq!(report.wrapped_iou_tokens_minted, 0);
    assert!(report.per_network_conservation_verified);

    // Verify EVERY settled intent's source note nullifier was atomically consumed!
    for (net, nf) in &expected_nullifiers {
        assert!(
            shielded_pools.get(net).unwrap().is_nullifier_spent(nf),
            "source nullifier on {net} MUST be spent after settlement"
        );
    }
    // Re-submitting the already-settled batch MUST fail with NullifierAlreadySpent!
    let respend_err = router
        .settle_cycles_and_multihop_ptlc_with_rng(
            &mut shielded_pools,
            &mut exchange_pools,
            &intents,
            49_000,
            50_000,
            &mut rng,
        )
        .unwrap_err();
    assert!(
        matches!(respend_err, DreggFiRouterError::Pool5(Pool5Error::NullifierAlreadySpent)),
        "re-submitting settled intents must fail with NullifierAlreadySpent; got {respend_err:?}"
    );

    // Double-check strict per-network native asset conservation independently!
    let snap_after = MultichainNativeNetworkSnapshot::capture(&shielded_pools, &exchange_pools);
    audit_native_network_conservation(&snap_before, &snap_after)
        .expect("exact per-network native asset conservation");

    // Verify Maker 5 discovers EVERY canonical bucketed USD note (both dark-ring + 4-pool PTLC
    // crawl proceeds!) on `pqtlsn-fiat` via DRGDISC2 FMD with zero dir_id leakage, and confirm
    // duplicate & cross-chain memo replay NEVER double-counts!
    let maker5_ring_usd: u64 = report
        .settled_rings
        .iter()
        .flat_map(|r| r.clear.legs.iter())
        .filter(|l| l.intent_id == [0xFE; 32])
        .map(|l| l.buy_received)
        .sum();
    let usd_pool = shielded_pools.get("pqtlsn-fiat").unwrap();
    let memo_slices: Vec<&[u8]> = usd_pool.published_memos().iter().map(Vec::as_slice).collect();
    let (all_2126b, zero_dir_leak) =
        audit_discovery_envelopes_privacy(&w_crawl.dir_id(), &memo_slices);
    assert!(all_2126b && zero_dir_leak);
    let sync = w_crawl.scan_chain_memos_fmd(usd_pool, &memo_slices);
    let discovered_sum: u64 = sync.discovered_notes.iter().map(|n| n.note.amount).sum();
    assert_eq!(discovered_sum, maker5_ring_usd + maker5_crawl.route.final_buy_out);

    let mut dup_slices = memo_slices.clone();
    dup_slices.extend_from_slice(&memo_slices);
    let dup_sync = w_crawl.scan_chain_memos_fmd(usd_pool, &dup_slices);
    assert_eq!(
        dup_sync.discovered_notes.iter().map(|n| n.note.amount).sum::<u64>(),
        discovered_sum,
        "replayed duplicate DRGDISC2 envelopes MUST NOT double-count balances"
    );
    let wrong_pool_sync = w_crawl.scan_chain_memos_fmd(shielded_pools.get("solana").unwrap(), &memo_slices);
    assert!(
        wrong_pool_sync.discovered_notes.is_empty(),
        "USD pool memos replayed onto Solana pool MUST be rejected by pool_scope binding"
    );
    eprintln!(
        "Intersecting-network E2E PASS: rings={} (max K={}), maker5_ring_usd={}, maker5_4pool_crawl_usd={}, max_witness_norm_inf={}, wrapped_ious={}",
        report.settled_rings.len(),
        report.max_cycle_len_cleared,
        maker5_ring_usd,
        maker5_crawl.route.final_buy_out,
        report.max_ptlc_witness_norm_inf,
        report.wrapped_iou_tokens_minted
    );

    // Negative conservation tamper test: inflating any network's native balance by 1 unit MUST fail!
    let mut tampered = snap_after.clone();
    *tampered
        .totals_by_network_asset
        .get_mut(&("solana".to_string(), sol))
        .unwrap() += 1;
    assert!(audit_native_network_conservation(&snap_before, &tampered).is_err());
}

#[test]
fn triangular_k3_cycle_and_infeasible_rate_product_rejected_cleanly() {
    use dsig_dark_coord::pq_ptlc::{detect_and_clear_conservation_cycles, ConservationIntentEdge};

    let a = [0x01; 32];
    let b = [0x02; 32];
    let c = [0x03; 32];

    // Feasible K = 3 ring: prod(min_buy / sell) = (95/100)^3 = 0.857 < 1.
    let feasible_k3 = vec![
        ConservationIntentEdge {
            intent_id: [1; 32],
            principal_id: 1,
            src_network: "net-a".into(),
            dst_network: "net-b".into(),
            src_asset: a,
            dst_asset: b,
            sell_amount: 10_000,
            min_buy_amount: 9_500,
        },
        ConservationIntentEdge {
            intent_id: [2; 32],
            principal_id: 2,
            src_network: "net-b".into(),
            dst_network: "net-c".into(),
            src_asset: b,
            dst_asset: c,
            sell_amount: 10_000,
            min_buy_amount: 9_500,
        },
        ConservationIntentEdge {
            intent_id: [3; 32],
            principal_id: 3,
            src_network: "net-c".into(),
            dst_network: "net-a".into(),
            src_asset: c,
            dst_asset: a,
            sell_amount: 10_000,
            min_buy_amount: 9_500,
        },
    ];
    let plan = detect_and_clear_conservation_cycles(&feasible_k3, 6).unwrap();
    assert_eq!(plan.cleared_cycles.len(), 1);
    assert_eq!(plan.max_cycle_len_cleared, 3);
    assert!(plan.cleared_cycles[0]
        .net_native_supply_deltas
        .values()
        .all(|&d| d == 0));

    // Infeasible K = 3 ring: prod(min_buy / sell) = (105/100)^3 > 1 -> 0 cycles cleared!
    let infeasible_k3: Vec<ConservationIntentEdge> = feasible_k3
        .into_iter()
        .map(|mut e| {
            e.min_buy_amount = 10_500;
            e
        })
        .collect();
    let bad_plan = detect_and_clear_conservation_cycles(&infeasible_k3, 6).unwrap();
    assert!(bad_plan.cleared_cycles.is_empty());
    assert_eq!(bad_plan.residual_sell_by_intent, vec![10_000, 10_000, 10_000]);
}

#[test]
fn adversarial_ownership_forgery_respend_and_transactional_rollback_plus_k4_standard128() {
    let params = PqAdaptorParams::new(SecurityTier::Standard128);
    let crs = PtlcHopLinkCrs::setup(params).expect("Standard128 Ring71 PTLC CRS");
    let mut rng = XofRng::from_seed([0x6F; 32]);

    // 1. Standard128 K = 4 conservation ring with real depth-2 Pool5JoinSplit funding proofs (`M-23`, `C-05`, `C-06`)
    //    AND induced PoolFull transactional rollback (`H-19`)!
    let (mut pools, [sol, eth, arb, drg, _usd]) = setup_5_networks_with_depth(2);
    let nets = ["solana", "base-evm", "arbitrum-evm", "layerless-spine"];
    let assets = [sol, eth, arb, drg];

    let mut intents = Vec::new();
    let mut nfs = Vec::new();
    for i in 0..4usize {
        let w = DreggFiClientWallet::from_webauthn_prf([0x40 + i as u8; 32], None).unwrap();
        let src_net = nets[i];
        let dst_net = nets[(i + 1) % 4];
        let dep = DrgPool5Note::standard(assets[i], 10_000, w.owner_root(), [0x30 + i as u8; 24]);
        let (leaf_idx, _) = pools.get_mut(src_net).unwrap().deposit_note(dep).unwrap();
        let (_, payer_sk) = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap();
        let (intent, _) = w
            .build_funded_network_intent(
                pools.get(src_net).unwrap(),
                pools.get(dst_net).unwrap(),
                src_net,
                dst_net,
                [0xD0 + i as u8; 32],
                (i + 1) as u64,
                dep,
                leaf_idx,
                10_000,
                assets[(i + 1) % 4],
                9_500,
                w.descriptor(),
                payer_sk,
                SolanaSecurityTier::Standard128,
            )
            .unwrap();
        nfs.push((src_net.to_string(), intent.funding_auth.source_nullifier()));
        intents.push(intent);
    }

    let router = IntersectingNetworkCycleAndPtlcRouter::new(
        DenominationPolicy {
            min_bucket_unit: 5_000,
            max_buckets: 2,
            randomized_subsplit_bps: 0,
            min_tranches: 1,
            max_tranches: 2,
            min_batch_delay_ms: 400,
            max_batch_delay_ms: 800,
            slot_duration_ms: 400,
        },
        crs,
        8,
        4,
        120,
        50,
    )
    .unwrap();

    // Negative test (C-05): swapping in an attacker's unrelated `payer_sk` MUST be rejected with ZERO state change!
    let mut forged_pools = pools.clone();
    let (_, attacker_sk) = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap();
    let orig_sk = std::mem::replace(&mut intents[0].payer_sk, attacker_sk);
    let before_roots: Vec<[u8; 32]> = nets.iter().map(|n| forged_pools.get(*n).unwrap().current_root()).collect();
    let before_bals: Vec<u64> = nets
        .iter()
        .enumerate()
        .map(|(i, n)| forged_pools.get(*n).unwrap().vault_balance(&assets[i]))
        .collect();
    let err_payer = router
        .settle_cycles_and_multihop_ptlc_with_rng(&mut forged_pools, &mut [], &intents, 49_000, 50_000, &mut rng)
        .unwrap_err();
    assert!(
        matches!(err_payer, DreggFiRouterError::TamperDetected(_)),
        "unrelated payer_sk must fail funding binding; got {err_payer:?}"
    );
    let after_roots: Vec<[u8; 32]> = nets.iter().map(|n| forged_pools.get(*n).unwrap().current_root()).collect();
    let after_bals: Vec<u64> = nets
        .iter()
        .enumerate()
        .map(|(i, n)| forged_pools.get(*n).unwrap().vault_balance(&assets[i]))
        .collect();
    assert_eq!(before_roots, after_roots);
    assert_eq!(before_bals, after_bals);
    intents[0].payer_sk = orig_sk;

    // Negative test (H-19): fill the 4th destination pool (`solana`) to capacity (`16` leaves for depth 2)
    // so Stage 1 ring settlement hits `PoolFull` AFTER earlier legs would have debited/minted — MUST roll
    // back EVERY pool's vault balance, root, and spent nullifiers byte-for-byte!
    let mut full_pools = pools.clone();
    {
        let sol_pool = full_pools.get_mut("solana").unwrap();
        let filler_owner = [0x88u8; 32];
        let mut s = 1u8;
        while sol_pool.tree().len() < 15 {
            sol_pool
                .deposit_note(DrgPool5Note::standard(sol, 1, filler_owner, [s; 24]))
                .unwrap();
            s += 1;
        }
    }
    let full_roots_before: Vec<[u8; 32]> = nets.iter().map(|n| full_pools.get(*n).unwrap().current_root()).collect();
    let full_bals_before: Vec<u64> = nets
        .iter()
        .enumerate()
        .map(|(i, n)| full_pools.get(*n).unwrap().vault_balance(&assets[i]))
        .collect();
    let full_nfs_before: Vec<usize> = nets.iter().map(|n| full_pools.get(*n).unwrap().spent_nullifier_count()).collect();
    let err_full = router
        .settle_cycles_and_multihop_ptlc_with_rng(&mut full_pools, &mut [], &intents, 49_000, 50_000, &mut rng)
        .unwrap_err();
    assert!(
        matches!(err_full, DreggFiRouterError::Pool5(Pool5Error::PoolFull)),
        "induced destination PoolFull must fail cleanly; got {err_full:?}"
    );
    for (i, n) in nets.iter().enumerate() {
        let p = full_pools.get(*n).unwrap();
        assert_eq!(p.current_root(), full_roots_before[i], "pool {n} root must roll back on PoolFull");
        assert_eq!(p.vault_balance(&assets[i]), full_bals_before[i], "pool {n} vault must roll back on PoolFull");
        assert_eq!(p.spent_nullifier_count(), full_nfs_before[i], "pool {n} nullifiers must roll back on PoolFull");
    }

    // The ring's last hop expires at 50_120: from then on nothing settles and no pool changes.
    let mut late_pools = pools.clone();
    let err_late = router
        .settle_cycles_and_multihop_ptlc_with_rng(&mut late_pools, &mut [], &intents, 50_120, 50_000, &mut rng)
        .unwrap_err();
    assert!(
        matches!(&err_late, DreggFiRouterError::DarkCoord(e) if e.contains("TimelockViolation")),
        "an expired ring must be refused; got {err_late:?}"
    );
    for (n, root) in nets.iter().zip(&before_roots) {
        assert_eq!(late_pools.get(*n).unwrap().current_root(), *root);
    }

    // Honest Standard128 K = 4 ring succeeds, burns all 4 source nullifiers, and rejects source respend!
    let snap_b = MultichainNativeNetworkSnapshot::capture(&pools, &[]);
    let rep = router
        .settle_cycles_and_multihop_ptlc_with_rng(&mut pools, &mut [], &intents, 49_000, 50_000, &mut rng)
        .expect("Standard128 K = 4 ring must settle");
    assert!(!rep.settled_rings.is_empty());
    assert_eq!(rep.max_cycle_len_cleared, 4);
    for (net, nf) in &nfs {
        assert!(pools.get(net).unwrap().is_nullifier_spent(nf));
    }
    let snap_a = MultichainNativeNetworkSnapshot::capture(&pools, &[]);
    audit_native_network_conservation(&snap_b, &snap_a).unwrap();
    // Respending the exact same funded intents MUST fail (source nullifiers burned, C-06)!
    let respend_err = router
        .settle_cycles_and_multihop_ptlc_with_rng(&mut pools, &mut [], &intents, 49_000, 50_000, &mut rng)
        .unwrap_err();
    assert!(
        matches!(respend_err, DreggFiRouterError::Pool5(Pool5Error::NullifierAlreadySpent)),
        "respend of cleared ring intents must fail with NullifierAlreadySpent; got {respend_err:?}"
    );

    // Explicit spoofed memo non-inclusion test (`#16`, `M-18`):
    let w0 = DreggFiClientWallet::from_webauthn_prf([0x40; 32], None).unwrap();
    let fake_note = DrgPool5Note::standard(eth, 99_999, w0.owner_root(), [0xEE; 24]);
    let fake_memo = seal_dreggfi_discovery_memo(
        &w0.descriptor().ek_1024,
        &w0.dir_id(),
        &pools.get("base-evm").unwrap().pool_scope(),
        &fake_note,
        0,
        b"spoof",
    )
    .unwrap();
    let spoof_scan = w0.scan_chain_memos_fmd(pools.get("base-evm").unwrap(), &[fake_memo.as_slice()]);
    assert!(spoof_scan.discovered_notes.is_empty());
}

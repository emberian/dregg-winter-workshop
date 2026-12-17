// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Runnable Interchain DreggFi Demo:
//! 1-Tap FaceID-PRF Client -> Gasless Relayer -> 3-Custodian Dark CoW Netting (60%) ->
//! Multi-Venue Anti-Correlation Residual Flash-Fill (40%: Solana AMM + EVM AMM + `pqtlsn` OTC) ->
//! Sublinear `DRGDISC2` FMD Client Wallet Sync (measuring empirical skip rate & µs latency) +
//! Exact Global Multichain Conservation Audit.

use std::collections::BTreeMap;

use dreggference_sdk::dreggfi_router::{
    audit_discovery_envelopes_privacy, audit_multichain_conservation, draw_os_bytes,
    generate_foreign_decoy_envelope, os_xof_rng, ChainDomain, ChainShieldedPool,
    DenominationPolicy, DreggFiClientWallet, ExternalLiquidityVenue,
    GaslessInterchainRelayer, InterchainCoWNetter, InterchainDreggFiCoordinator,
    MultichainLedgerSnapshot, PqtlsnOtcQuote, PqtlsnOtcTerms, PqtlsnOtcVenue,
    SimulatedEvmVaultVenue, SimulatedSolanaAmmVenue,
};
use dreggference_wire::coreceipt_flash::ShieldedCoReceiptTerms;
use dreggference_wire::pool5::DrgPool5Note;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_zktls::pqtlsn_receipt::verify_receipt;

/// A `pqtlsn` receipt of an OTC desk's quote call (`GET /v1/quote?pair=SOL-USDC&side=sell` on
/// `otc.test`, three seats, threshold two), and its seats' pins.
const OTC_RECEIPT: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/otc-quote.pqtlsn"
));
const OTC_PINS_HEX: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/otc-quote.pins.hex"
));
const OTC_ROOT: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/otc-quote.root.der"
));
use panzk_zkvm::dark_batch::DarkSettlementTerms;
use solana_address::Address;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("=== Interchain DreggFi PrivacyFi Router, Relayer & Sublinear FMD Demo ===");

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
    let asset_x = [0xAA; 32]; // SOL (1e6 = 1 SOL)
    let asset_y = [0xBB; 32]; // USDC (1e6 = 1 USDC)

    let mut chain_a_pool = ChainShieldedPool::new(chain_a, 12).map_err(|e| format!("{e:?}"))?;
    let mut chain_b_pool = ChainShieldedPool::new(chain_b, 12).map_err(|e| format!("{e:?}"))?;

    // 1. 1-Tap FaceID-PRF PQ wallets derived from OS /dev/urandom 32-byte WebAuthn PRF outputs.
    let alice = DreggFiClientWallet::from_os_prf(None).map_err(|e| format!("{e:?}"))?;
    let bob = DreggFiClientWallet::from_os_prf(None).map_err(|e| format!("{e:?}"))?;
    let relayer_wallet = DreggFiClientWallet::from_os_prf(None).map_err(|e| format!("{e:?}"))?;
    println!(
        "[1] FaceID-PRF PQ wallets derived (Alice dir_id={:02x}{:02x}.., Bob dir_id={:02x}{:02x}..)",
        alice.dir_id()[0],
        alice.dir_id()[1],
        bob.dir_id()[0],
        bob.dir_id()[1],
    );

    // 2. Deposits + Gasless Cross-Chain CoReceipt Submissions.
    let mut relayer = GaslessInterchainRelayer::new(
        relayer_wallet.owner_root(),
        SolanaSecurityTier::Everyday80,
    )
    .map_err(|e| format!("{e:?}"))?;
    relayer.set_min_fee(asset_x, 250_000);
    relayer.set_min_fee(asset_y, 2_000_000);

    let alice_dep = DrgPool5Note::standard(
        asset_x,
        105_000_000,
        alice.owner_root(),
        draw_os_bytes::<24>().map_err(|e| format!("{e:?}"))?,
    );
    let (alice_dep_idx, _) = chain_a_pool
        .deposit_note(alice_dep)
        .map_err(|e| format!("{e:?}"))?;

    let bob_dep = DrgPool5Note::standard(
        asset_y,
        9_100_000_000,
        bob.owner_root(),
        draw_os_bytes::<24>().map_err(|e| format!("{e:?}"))?,
    );
    let (bob_dep_idx, _) = chain_b_pool
        .deposit_note(bob_dep)
        .map_err(|e| format!("{e:?}"))?;

    let (alice_fill_secret, alice_nonce) = alice
        .derive_unlinkable_order_secrets(1)
        .map_err(|e| format!("{e:?}"))?;
    let alice_terms = ShieldedCoReceiptTerms {
        sell_mint: asset_x,
        buy_mint: asset_y,
        total_sell: 100_000_000,
        start_min_buy: 15_000_000_000,
        end_min_buy: 14_800_000_000,
        auction_start_slot: 100,
        auction_end_slot: 200,
        expiry_slot: 500,
        min_lot: 4_000_000,
        receive_precommit: alice.owner_root(),
        owner_root: alice.owner_root(),
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce: alice_nonce,
    };
    let (alice_sub, _) = alice
        .build_gasless_coreceipt_submission(
            &chain_a_pool,
            chain_b,
            alice_dep,
            alice_dep_idx,
            alice_terms,
            alice_fill_secret,
            alice.descriptor(),
            relayer_wallet.owner_root(),
            250_000,
            SolanaSecurityTier::Everyday80,
        )
        .map_err(|e| format!("{e:?}"))?;

    let (bob_fill_secret, bob_nonce) = bob
        .derive_unlinkable_order_secrets(1)
        .map_err(|e| format!("{e:?}"))?;
    let bob_terms = ShieldedCoReceiptTerms {
        sell_mint: asset_y,
        buy_mint: asset_x,
        total_sell: 9_000_000_000,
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
    let (bob_sub, _) = bob
        .build_gasless_coreceipt_submission(
            &chain_b_pool,
            chain_a,
            bob_dep,
            bob_dep_idx,
            bob_terms,
            bob_fill_secret,
            bob.descriptor(),
            relayer_wallet.owner_root(),
            2_000_000,
            SolanaSecurityTier::Everyday80,
        )
        .map_err(|e| format!("{e:?}"))?;

    let mut alice_order = relayer
        .accept_and_submit_order(&mut chain_a_pool, &alice_sub)
        .map_err(|e| format!("{e:?}"))?;
    let mut bob_order = relayer
        .accept_and_submit_order(&mut chain_b_pool, &bob_sub)
        .map_err(|e| format!("{e:?}"))?;
    println!(
        "[2] Gasless Relayer verified & committed both CoReceipts (relayer fees: {} micro-SOL, {} micro-USDC)",
        relayer.total_earned_fee(&asset_x),
        relayer.total_earned_fee(&asset_y),
    );

    // 3. Simulated External Liquidity Venues (Solana AMM + EVM Vault + pqtlsn (2,3) PQ OTC).
    let mut sol_amm = SimulatedSolanaAmmVenue::new(
        "solana-amm-sol-usdc",
        chain_a,
        asset_x,
        asset_y,
        10_000_000_000,
        1_520_000_000_000,
        15,
        sol_prog,
        sol_verifier,
        sol_solver,
        sol_pool_id,
    )
    .map_err(|e| format!("{e:?}"))?;
    let mut evm_amm = SimulatedEvmVaultVenue::new(
        "evm-base-amm-sol-usdc",
        8_453,
        [0xE1; 20],
        [0xE2; 32],
        [0xE9; 20],
        asset_x,
        asset_y,
        10_000_000_000,
        1_515_000_000_000,
        15,
    )
    .map_err(|e| format!("{e:?}"))?;

    let pins = OTC_PINS_HEX
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| {
            (0..32)
                .map(|i| u8::from_str_radix(&l[2 * i..2 * i + 2], 16))
                .collect::<Result<Vec<u8>, _>>()
                .map(|b| <[u8; 32]>::try_from(b).expect("32 bytes"))
        })
        .collect::<Result<Vec<[u8; 32]>, _>>()?;
    let notarized = verify_receipt(OTC_RECEIPT, &pins).map_err(|e| format!("{e:?}"))?;
    let at = notarized.statement.core.time_unix;
    let mut otc_inv = BTreeMap::new();
    otc_inv.insert(asset_y, 20_000_000_000);
    let mut pqtlsn_otc = PqtlsnOtcVenue::new(
        "pqtlsn-otc-sol-usdc",
        pins,
        at - 1_000,
        at + 1_000,
        PqtlsnOtcTerms {
            server_name: "otc.test".to_string(),
            request_prefix: "GET /v1/quote?pair=SOL-USDC&side=sell ".to_string(),
            trust_anchors: vec![OTC_ROOT.to_vec()],
            pair: "SOL-USDC".to_string(),
            sell_asset: asset_x,
            buy_asset: asset_y,
        },
        PqtlsnOtcQuote {
            receipt: OTC_RECEIPT.to_vec(),
            bus_salt: draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?,
        },
        otc_inv,
    )
    .map_err(|e| format!("{e:?}"))?;

    let before_snap = MultichainLedgerSnapshot::capture_with_actors(
        &[&chain_a_pool, &chain_b_pool],
        &[&sol_amm, &evm_amm, &pqtlsn_otc],
        &[relayer.earned_fees()],
    );

    // 4. Execute Interchain Coordinator in explicit SimulationMode: Dark CoW 60% + Anti-Correlation Residual 40%.
    let coordinator = InterchainDreggFiCoordinator::new_in_simulation_mode(DenominationPolicy {
        min_bucket_unit: 1_000_000,
        max_buckets: 12,
        randomized_subsplit_bps: 7_500,
        min_tranches: 3,
        max_tranches: 4,
        min_batch_delay_ms: 1_200,
        max_batch_delay_ms: 9_600,
        slot_duration_ms: 400,
    })
    .map_err(|e| format!("{e:?}"))?;
    let dark_terms = DarkSettlementTerms {
        good_asset: 0xA55E_0001,
        quote_asset: 0xA55E_0002,
        lot_size: 1_000_000,
        tick_base: 148_000_000,
        tick_step: 1_000_000,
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
                2,
                2,
                120,
                &mut venues,
            )
            .map_err(|e| format!("{e:?}"))?
    };
    InterchainCoWNetter::verify_outcome(&report.dark_cow).map_err(|e| format!("{e:?}"))?;
    println!(
        "[3] Dark CoW Netting: {} lots ({:.2}%) matched internally with 0 public DEX volume; residual {} micro-SOL routed across {} tranches / {} venues (jitter {}..{} ms, {} exact-amount matches)",
        report.dark_cow.cleared_lots,
        f64::from(report.dark_cow.netting_ratio_bps) / 100.0,
        report.alice_external_x_routed,
        report.residual_plan.exposure.distinct_tranches,
        report.residual_plan.exposure.distinct_venues,
        report.residual_plan.exposure.min_delay_ms,
        report.residual_plan.exposure.max_delay_ms,
        report.residual_plan.exposure.exact_amount_matches,
    );
    for exec in &report.external_executions {
        println!(
            "    -> Venue {:22} ({:?}): sold {} micro-SOL -> {} micro-USDC (solana_v1_tx={:?} B, pqtlsn_bus48={})",
            exec.venue_id,
            exec.venue_kind,
            exec.sell_amount,
            exec.buy_delivered,
            exec.solana_v1_tx_bytes,
            exec.bus_commit48.is_some(),
        );
    }

    // 5. Multichain conservation audit + Sublinear DRGDISC2 FMD wallet sync on Chain B.
    let after_snap = MultichainLedgerSnapshot::capture_with_actors(
        &[&chain_a_pool, &chain_b_pool],
        &[&sol_amm, &evm_amm, &pqtlsn_otc],
        &[relayer.earned_fees()],
    );
    audit_multichain_conservation(&before_snap, &after_snap).map_err(|e| format!("{e:?}"))?;
    println!("[4] Global multichain balance conservation verified (0 atomic units created/lost).");

    let mut decoy_rng = os_xof_rng().map_err(|e| format!("{e:?}"))?;
    let decoys: Vec<Vec<u8>> = (0..8_192)
        .map(|_| generate_foreign_decoy_envelope(&mut decoy_rng))
        .collect();
    let mut memos: Vec<&[u8]> = decoys.iter().map(Vec::as_slice).collect();
    for m in chain_b_pool.published_memos() {
        memos.push(m.as_slice());
    }
    let (all_2126, zero_dir_id) = audit_discovery_envelopes_privacy(&alice.dir_id(), &memos);
    let sync = alice.scan_chain_memos_fmd(&chain_b_pool, &memos);
    let discovered_total: u64 = sync.discovered_notes.iter().map(|n| n.note.amount).sum();
    println!(
        "[5] DRGDISC2 FMD Sync: scanned {} envelopes in {} us ({:.2} us/env) | skip rate={:.4}% (theoretical {:.4}%) | ML-KEM decaps={} | recovered {} canonical bucketed notes totaling {} micro-USDC | uniform_2126B={} zero_dir_id_leaked={}",
        sync.total_envelopes_scanned,
        sync.total_elapsed_us,
        sync.us_per_envelope,
        sync.foreign_skip_rate_pct,
        sync.theoretical_skip_rate_pct,
        sync.mlkem_decapsulations,
        sync.discovered_notes.len(),
        discovered_total,
        all_2126,
        zero_dir_id,
    );
    assert_eq!(discovered_total, report.alice_total_y_received);
    assert!(all_2126 && zero_dir_id);
    Ok(())
}

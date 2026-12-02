// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Real Agave SBF VM (`LiteSVM`) execution, adversarial rejection, and exact
//! Compute Unit (CU) benchmark suite running `target/deploy/dreggference_agent_vault.so`.

use std::path::PathBuf;

use dreggference_agent_vault::state::{
    AgentVaultConfig, PinnedPoolEntry, PolytopeRowEntry, MAX_ASSETS, VAULT_SEED_PREFIX,
};
use dreggference_agent_vault::wire::{
    build_polytope_witness, compute_nav_usd, ExecuteTypedActionArgs, InitVaultArgs,
    UpdatePolicyArgs, VaultError, ACTION_EMERGENCY_PAUSE, ACTION_REBALANCE_POLYTOPE,
    ACTION_SWAP_PINNED,
};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_system_interface::program as system_program;
use solana_transaction::Transaction;

const SYSTEM_PROGRAM_ID: Address = system_program::ID;
const CU_TARGET_LIMIT: u64 = 60_000;

fn sbf_so_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop(); // crates/
    p.pop(); // repo root
    p.push("target/deploy/dreggference_agent_vault.so");
    p
}

fn vault_pda(program_id: &Address, owner: &Address, vault_seed: u64) -> (Address, u8) {
    let seed_le = vault_seed.to_le_bytes();
    Address::find_program_address(
        &[VAULT_SEED_PREFIX, owner.as_ref(), &seed_le],
        program_id,
    )
}

struct VaultEnv {
    svm: LiteSVM,
    program_id: Address,
    owner: Keypair,
    broker: Keypair,
    vault: Address,
}

#[allow(clippy::too_many_arguments)]
fn setup_env(
    vault_seed: u64,
    num_assets: u8,
    initial_balances: [u64; MAX_ASSETS],
    hwm_usd: u64,
    max_drawdown_bps: u16,
    epoch_spend_cap: u64,
    pinned_pools: Vec<PinnedPoolEntry>,
    risk_polytope: Vec<PolytopeRowEntry>,
) -> (VaultEnv, u64) {
    let mut svm = LiteSVM::new();
    let program_id = Address::new_unique();
    let so_path = sbf_so_path();
    let elf = std::fs::read(&so_path).unwrap_or_else(|e| {
        panic!(
            "failed to read compiled SBF binary at {}: {e} (run cargo-build-sbf first)",
            so_path.display()
        )
    });
    svm.add_program(program_id, &elf)
        .expect("load dreggference_agent_vault.so into LiteSVM");

    let owner = Keypair::new();
    let broker = Keypair::new();
    svm.airdrop(&owner.pubkey(), 10_000_000_000).unwrap();
    svm.airdrop(&broker.pubkey(), 10_000_000_000).unwrap();

    // Set initial deterministic slot and epoch.
    let mut clock: Clock = svm.get_sysvar();
    clock.slot = 100;
    clock.epoch = 1;
    svm.set_sysvar(&clock);

    let (vault, _bump) = vault_pda(&program_id, &owner.pubkey(), vault_seed);
    if vault_seed == PREFUNDED_SEED {
        svm.airdrop(&vault, 1_000_000).unwrap();
    }
    let init_args = InitVaultArgs {
        vault_seed,
        broker_signer: broker.pubkey().to_bytes(),
        num_assets,
        high_water_mark_usd: hwm_usd,
        max_drawdown_bps,
        epoch_spend_cap,
        initial_balances,
        pinned_pools,
        risk_polytope,
    };
    let ix = Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(owner.pubkey(), true),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
        data: init_args.encode(),
    };
    let init_cu = send_tx(&mut svm, &[ix], &owner, &[&owner]);
    (
        VaultEnv {
            svm,
            program_id,
            owner,
            broker,
            vault,
        },
        init_cu,
    )
}

fn send_tx(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> u64 {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
    let tx = Transaction::new(signers, msg, bh);
    let meta = svm.send_transaction(tx).unwrap_or_else(|e| {
        panic!(
            "transaction failed unexpectedly: {:?}\nlogs:\n{}",
            e.err,
            e.meta.logs.join("\n")
        )
    });
    meta.compute_units_consumed
}

fn send_tx_err(
    svm: &mut LiteSVM,
    ixs: &[Instruction],
    payer: &Keypair,
    signers: &[&Keypair],
) -> litesvm::types::FailedTransactionMetadata {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
    let tx = Transaction::new(signers, msg, bh);
    svm.send_transaction(tx)
        .expect_err("expected transaction to be rejected by SBF program")
}

fn assert_custom_err(failed: &litesvm::types::FailedTransactionMetadata, expected: VaultError) {
    let dbg = format!("{:?}", failed.err);
    let needle = format!("Custom({})", expected as u32);
    assert!(
        dbg.contains(&needle),
        "expected {expected:?} ({needle}), got: {dbg}\nlogs:\n{}",
        failed.meta.logs.join("\n")
    );
}

fn read_vault_config(env: &VaultEnv) -> AgentVaultConfig {
    let acc = env.svm.get_account(&env.vault).expect("vault PDA exists");
    AgentVaultConfig::decode(&acc.data).expect("valid AgentVaultConfig")
}

fn set_clock(svm: &mut LiteSVM, slot: u64, epoch: u64) {
    let mut clock: Clock = svm.get_sysvar();
    clock.slot = slot;
    clock.epoch = epoch;
    svm.set_sysvar(&clock);
}

fn make_execute_ix(
    program_id: Address,
    signer: Address,
    vault: Address,
    args: &ExecuteTypedActionArgs,
) -> Instruction {
    Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(signer, true),
            AccountMeta::new(vault, false),
        ],
        data: args.encode(),
    }
}

fn standard_pools() -> Vec<PinnedPoolEntry> {
    vec![
        PinnedPoolEntry {
            pool_id: [0xA1; 32],
            in_asset: 0, // USDC
            out_asset: 1, // SOL
            max_slippage_bps: 100,
        },
        PinnedPoolEntry {
            pool_id: [0xB2; 32],
            in_asset: 1, // SOL
            out_asset: 0, // USDC
            max_slippage_bps: 100,
        },
    ]
}

fn standard_balances_8() -> [u64; MAX_ASSETS] {
    [
        60_000_000_000, // 0: 60,000 USDC ($60,000)
        300_000_000,    // 1: 300 SOL ($30,000 @ $100)
        200_000,        // 2: 0.2 BTC ($10,000 @ $50,000)
        1_000_000,      // 3: 1 ETH ($3,000)
        500_000_000,    // 4: 500 JUP ($500)
        500_000_000,    // 5: 500 PYTH ($500)
        1_000_000_000,  // 6: 1000 USDT ($1,000)
        1_000_000_000,  // 7: 1000 PYUSD ($1,000)
    ]
}

fn standard_prices_8() -> [u64; MAX_ASSETS] {
    [
        1_000_000,      // USDC $1
        100_000_000,    // SOL $100
        50_000_000_000, // BTC $50,000
        3_000_000_000,  // ETH $3,000
        1_000_000,      // JUP $1
        1_000_000,      // PYTH $1
        1_000_000,      // USDT $1
        1_000_000,      // PYUSD $1
    ]
}

/// Build `n` realistic linear risk-polytope rows (4, 8, or 16) over 8 assets:
/// stablecoin floor, per-asset concentration caps, pairwise caps, and gross exposure caps.
fn build_polytope_rows(n: usize) -> Vec<PolytopeRowEntry> {
    let all = vec![
        // 0: Min USDC floor: USDC >= 20,000
        PolytopeRowEntry::new([-1, 0, 0, 0, 0, 0, 0, 0], -20_000_000_000),
        // 1: Max SOL cap: SOL <= 500
        PolytopeRowEntry::new([0, 1, 0, 0, 0, 0, 0, 0], 500_000_000),
        // 2: Relative SOL vs USDC concentration: 100*SOL - USDC <= 20,000
        PolytopeRowEntry::new([-1, 100, 0, 0, 0, 0, 0, 0], 20_000_000_000),
        // 3: Combined stablecoin floor: -(USDC + USDT + PYUSD) <= -21,000
        PolytopeRowEntry::new([-1, 0, 0, 0, 0, 0, -1, -1], -21_000_000_000),
        // 4: Max BTC cap: BTC <= 1.0
        PolytopeRowEntry::new([0, 0, 1, 0, 0, 0, 0, 0], 1_000_000),
        // 5: Max ETH cap: ETH <= 10.0
        PolytopeRowEntry::new([0, 0, 0, 1, 0, 0, 0, 0], 10_000_000),
        // 6: Max JUP cap: JUP <= 5,000
        PolytopeRowEntry::new([0, 0, 0, 0, 1, 0, 0, 0], 5_000_000_000),
        // 7: Max PYTH cap: PYTH <= 5,000
        PolytopeRowEntry::new([0, 0, 0, 0, 0, 1, 0, 0], 5_000_000_000),
        // 8: Risk-asset weighted exposure: 100*SOL + 50000*BTC + 3000*ETH <= 75,000
        PolytopeRowEntry::new([0, 100, 50_000, 3_000, 0, 0, 0, 0], 75_000_000_000),
        // 9: Altcoin basket cap: JUP + PYTH <= 8,000
        PolytopeRowEntry::new([0, 0, 0, 0, 1, 1, 0, 0], 8_000_000_000),
        // 10: SOL + ETH weighted cap: 100*SOL + 3000*ETH <= 65,000
        PolytopeRowEntry::new([0, 100, 0, 3_000, 0, 0, 0, 0], 65_000_000_000),
        // 11: Min USDT floor: -USDT <= -500
        PolytopeRowEntry::new([0, 0, 0, 0, 0, 0, -1, 0], -500_000_000),
        // 12: Min PYUSD floor: -PYUSD <= -500
        PolytopeRowEntry::new([0, 0, 0, 0, 0, 0, 0, -1], -500_000_000),
        // 13: Leverage / collateral coverage: 100*SOL - 2*USDC <= 0
        PolytopeRowEntry::new([-2, 100, 0, 0, 0, 0, 0, 0], 0),
        // 14: Gross stablecoin cap: USDC + USDT + PYUSD <= 200,000
        PolytopeRowEntry::new([1, 0, 0, 0, 0, 0, 1, 1], 200_000_000_000),
        // 15: Full weighted risk budget across all 8 assets
        PolytopeRowEntry::new([1, 100, 50_000, 3_000, 1, 1, 1, 1], 250_000_000_000),
    ];
    all.into_iter().take(n).collect()
}

#[test]
fn cu_benchmark_init_update_and_execute_4_8_16_polytope_rows() {
    let balances = standard_balances_8();
    let prices = standard_prices_8();
    let nav = compute_nav_usd(&balances, &prices, 8).unwrap();
    assert_eq!(nav, 106_000_000_000);

    let mut summary = Vec::new();

    for &n_rows in &[4usize, 8usize, 16usize] {
        let rows = build_polytope_rows(n_rows);
        let (mut env, init_cu) = setup_env(
            n_rows as u64,
            8,
            balances,
            nav,
            500,
            100_000_000_000,
            standard_pools(),
            rows.clone(),
        );
        assert!(
            init_cu < CU_TARGET_LIMIT,
            "InitVault({n_rows} rows) exceeded {CU_TARGET_LIMIT} CU: {init_cu}"
        );

        // Execute SwapPinned: $10,000 USDC -> 100 SOL
        let mut x_prime1 = balances;
        x_prime1[0] -= 10_000_000_000;
        x_prime1[1] += 100_000_000;
        let dual_w = vec![1u64; n_rows];
        let (slacks1, rhs_d1, lhs_d1) =
            build_polytope_witness(&rows, 8, &x_prime1, &dual_w).unwrap();
        let swap_args = ExecuteTypedActionArgs {
            action_kind: ACTION_SWAP_PINNED,
            pool_idx: 0,
            in_asset: 0,
            out_asset: 1,
            amount_in: 10_000_000_000,
            min_amount_out: 99_500_000,
            executed_amount_out: 100_000_000,
            max_slippage_bps: 50,
            deadline_slot: 150,
            nonce: 1,
            pool_id: [0xA1; 32],
            pre_balances: balances,
            oracle_prices: prices,
            slacks: slacks1,
            dual_weights: dual_w.clone(),
            dual_dot_b_minus_s: rhs_d1,
            dual_dot_at_y_x: lhs_d1,
        };
        let swap_ix = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &swap_args);
        let swap_cu = send_tx(&mut env.svm, &[swap_ix], &env.broker, &[&env.broker]);
        assert!(
            swap_cu < CU_TARGET_LIMIT,
            "ExecuteTypedAction::SwapPinned({n_rows} rows) exceeded {CU_TARGET_LIMIT} CU: {swap_cu}"
        );

        // Execute RebalancePolytope: 50 SOL -> $5,000 USDC
        let mut x_prime2 = x_prime1;
        x_prime2[1] -= 50_000_000;
        x_prime2[0] += 5_000_000_000;
        let (slacks2, rhs_d2, lhs_d2) =
            build_polytope_witness(&rows, 8, &x_prime2, &dual_w).unwrap();
        let rebal_args = ExecuteTypedActionArgs {
            action_kind: ACTION_REBALANCE_POLYTOPE,
            pool_idx: 1,
            in_asset: 1,
            out_asset: 0,
            amount_in: 50_000_000,
            min_amount_out: 4_975_000_000,
            executed_amount_out: 5_000_000_000,
            max_slippage_bps: 50,
            deadline_slot: 150,
            nonce: 2,
            pool_id: [0xB2; 32],
            pre_balances: x_prime1,
            oracle_prices: prices,
            slacks: slacks2,
            dual_weights: dual_w,
            dual_dot_b_minus_s: rhs_d2,
            dual_dot_at_y_x: lhs_d2,
        };
        let rebal_ix = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &rebal_args);
        let rebal_cu = send_tx(&mut env.svm, &[rebal_ix], &env.broker, &[&env.broker]);
        assert!(
            rebal_cu < CU_TARGET_LIMIT,
            "ExecuteTypedAction::RebalancePolytope({n_rows} rows) exceeded {CU_TARGET_LIMIT} CU: {rebal_cu}"
        );

        // Owner-signed UpdatePolicy
        let update_args = UpdatePolicyArgs {
            broker_signer: env.broker.pubkey().to_bytes(),
            max_drawdown_bps: 400,
            epoch_spend_cap: 120_000_000_000,
            paused: 0,
            reset_high_water_mark_usd: 0,
            pinned_pools: standard_pools(),
            risk_polytope: rows.clone(),
        };
        let update_ix = Instruction {
            program_id: env.program_id,
            accounts: vec![
                AccountMeta::new_readonly(env.owner.pubkey(), true),
                AccountMeta::new(env.vault, false),
            ],
            data: update_args.encode(),
        };
        let update_cu = send_tx(&mut env.svm, &[update_ix], &env.owner, &[&env.owner]);
        assert!(
            update_cu < CU_TARGET_LIMIT,
            "UpdatePolicy({n_rows} rows) exceeded {CU_TARGET_LIMIT} CU: {update_cu}"
        );

        let cfg = read_vault_config(&env);
        assert_eq!(cfg.nonce, 2);
        assert_eq!(cfg.policy_version, 2);
        assert_eq!(cfg.max_drawdown_bps, 400);
        assert_eq!(cfg.tracked_balances, x_prime2);
        assert_eq!(cfg.epoch_spent, 15_000_000_000);

        summary.push((n_rows, init_cu, swap_cu, rebal_cu, update_cu));
    }

    println!("=== dreggference-agent-vault SBF CU Benchmarks (8 assets, real .so) ===");
    for (n_rows, init_cu, swap_cu, rebal_cu, update_cu) in summary {
        println!(
            "rows={n_rows:2} | InitVault={init_cu:6} CU | SwapPinned={swap_cu:6} CU | RebalancePolytope={rebal_cu:6} CU | UpdatePolicy={update_cu:6} CU"
        );
    }
}

#[test]
fn rejects_honeypot_pool_not_in_registry() {
    let balances = standard_balances_8();
    let prices = standard_prices_8();
    let nav = compute_nav_usd(&balances, &prices, 8).unwrap();
    let rows = build_polytope_rows(4);
    let (mut env, _) = setup_env(
        101,
        8,
        balances,
        nav,
        500,
        100_000_000_000,
        standard_pools(),
        rows.clone(),
    );

    let mut x_prime = balances;
    x_prime[0] -= 1_000_000_000;
    x_prime[1] += 10_000_000;
    let dual_w = vec![1u64; 4];
    let (slacks, rhs_d, lhs_d) = build_polytope_witness(&rows, 8, &x_prime, &dual_w).unwrap();

    // 1. Valid index 0, but forged honeypot pool_id pubkey (not [0xA1; 32]).
    let honeypot_args = ExecuteTypedActionArgs {
        action_kind: ACTION_SWAP_PINNED,
        pool_idx: 0,
        in_asset: 0,
        out_asset: 1,
        amount_in: 1_000_000_000,
        min_amount_out: 10_000_000,
        executed_amount_out: 10_000_000,
        max_slippage_bps: 50,
        deadline_slot: 150,
        nonce: 1,
        pool_id: [0xEE; 32], // honeypot pool!
        pre_balances: balances,
        oracle_prices: prices,
        slacks: slacks.clone(),
        dual_weights: dual_w.clone(),
        dual_dot_b_minus_s: rhs_d,
        dual_dot_at_y_x: lhs_d,
    };
    let ix1 = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &honeypot_args);
    let err1 = send_tx_err(&mut env.svm, &[ix1], &env.broker, &[&env.broker]);
    assert_custom_err(&err1, VaultError::PoolNotPinned);

    // 2. Out-of-range pool_idx (registry only has 2 pools).
    let mut oob_args = honeypot_args;
    oob_args.pool_idx = 5;
    oob_args.pool_id = [0xA1; 32];
    let ix2 = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &oob_args);
    let err2 = send_tx_err(&mut env.svm, &[ix2], &env.broker, &[&env.broker]);
    assert_custom_err(&err2, VaultError::PoolNotPinned);
}

#[test]
fn rejects_slow_bleed_cumulative_drawdown() {
    let mut balances = [0u64; MAX_ASSETS];
    balances[0] = 60_000_000_000; // $60,000 USDC
    balances[1] = 300_000_000;    // $30,000 SOL
    balances[2] = 200_000;        // $10,000 BTC
    let prices = standard_prices_8();
    let nav = compute_nav_usd(&balances, &prices, 3).unwrap();
    assert_eq!(nav, 100_000_000_000);

    let rows = vec![
        PolytopeRowEntry::new([-1, 0, 0, 0, 0, 0, 0, 0], -20_000_000_000),
        PolytopeRowEntry::new([0, 1, 0, 0, 0, 0, 0, 0], 500_000_000),
    ];
    let (mut env, _) = setup_env(
        102,
        3,
        balances,
        nav,
        500, // 5.00% cumulative drawdown limit -> floor $95,000
        50_000_000_000,
        standard_pools(),
        rows.clone(),
    );

    let mut slot = 100u64;
    let mut epoch = 1u64;
    let mut nonce = 1u64;
    let mut halted_by_drawdown = false;

    for step in 0..40 {
        set_clock(&mut env.svm, slot, epoch);
        let buy_sol = step % 2 == 0;
        let (pool_idx, pool_id, in_asset, out_asset, amount_in, executed_out) = if buy_sol {
            (0u8, [0xA1; 32], 0u8, 1u8, 20_000_000_000u64, 198_200_000u64)
        } else {
            (1u8, [0xB2; 32], 1u8, 0u8, 198_200_000u64, 19_642_000_000u64)
        };

        let mut x_prime = balances;
        x_prime[in_asset as usize] -= amount_in;
        x_prime[out_asset as usize] += executed_out;
        let dual_w = vec![1u64; rows.len()];
        let (slacks, rhs_d, lhs_d) = build_polytope_witness(&rows, 3, &x_prime, &dual_w).unwrap();

        let args = ExecuteTypedActionArgs {
            action_kind: ACTION_SWAP_PINNED,
            pool_idx,
            in_asset,
            out_asset,
            amount_in,
            min_amount_out: executed_out,
            executed_amount_out: executed_out,
            max_slippage_bps: 100,
            deadline_slot: slot + 5,
            nonce,
            pool_id,
            pre_balances: balances,
            oracle_prices: prices,
            slacks,
            dual_weights: dual_w,
            dual_dot_b_minus_s: rhs_d,
            dual_dot_at_y_x: lhs_d,
        };
        let ix = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &args);

        let post_nav = compute_nav_usd(&x_prime, &prices, 3).unwrap();
        if post_nav < 95_000_000_000 {
            let failed = send_tx_err(&mut env.svm, &[ix], &env.broker, &[&env.broker]);
            assert_custom_err(&failed, VaultError::CumulativeDrawdownBreached);
            halted_by_drawdown = true;
            break;
        } else {
            send_tx(&mut env.svm, &[ix], &env.broker, &[&env.broker]);
            balances = x_prime;
            nonce += 1;
            slot += 10;
            epoch += 1; // Advance epoch every step so ONLY cumulative drawdown catches the bleed!
        }
    }

    assert!(
        halted_by_drawdown,
        "slow-bleed cumulative drain MUST be halted on-chain by max_drawdown_bps"
    );
    let cfg = read_vault_config(&env);
    assert_eq!(cfg.high_water_mark_usd, 100_000_000_000);
}

#[test]
fn rejects_polytope_concentration_breach() {
    let balances = standard_balances_8();
    let prices = standard_prices_8();
    let nav = compute_nav_usd(&balances, &prices, 8).unwrap();
    let rows = build_polytope_rows(4);
    let (mut env, _) = setup_env(
        103,
        8,
        balances,
        nav,
        500,
        100_000_000_000,
        standard_pools(),
        rows,
    );

    // Buying 250 SOL puts SOL at 550 > 500 (row 1 cap) -> PolytopeBreached!
    let args = ExecuteTypedActionArgs {
        action_kind: ACTION_SWAP_PINNED,
        pool_idx: 0,
        in_asset: 0,
        out_asset: 1,
        amount_in: 25_000_000_000,
        min_amount_out: 250_000_000,
        executed_amount_out: 250_000_000,
        max_slippage_bps: 50,
        deadline_slot: 150,
        nonce: 1,
        pool_id: [0xA1; 32],
        pre_balances: balances,
        oracle_prices: prices,
        slacks: vec![15_000_000_000, 0, 0, 16_000_000_000],
        dual_weights: vec![1, 1, 1, 1],
        dual_dot_b_minus_s: 0,
        dual_dot_at_y_x: 0,
    };
    let ix = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &args);
    let failed = send_tx_err(&mut env.svm, &[ix], &env.broker, &[&env.broker]);
    assert_custom_err(&failed, VaultError::PolytopeBreached);
}

#[test]
fn rejects_broker_attempting_policy_escalation() {
    let balances = standard_balances_8();
    let prices = standard_prices_8();
    let nav = compute_nav_usd(&balances, &prices, 8).unwrap();
    let rows = build_polytope_rows(4);
    let (mut env, _) = setup_env(
        104,
        8,
        balances,
        nav,
        500,
        100_000_000_000,
        standard_pools(),
        rows,
    );

    // Compromised broker tries to call UpdatePolicy to remove polytope constraints
    // and set max_drawdown_bps = 10_000 (100%). MUST be rejected!
    let escalate_args = UpdatePolicyArgs {
        broker_signer: env.broker.pubkey().to_bytes(),
        max_drawdown_bps: 10_000,
        epoch_spend_cap: u64::MAX,
        paused: 0,
        reset_high_water_mark_usd: 1,
        pinned_pools: vec![PinnedPoolEntry {
            pool_id: [0xEE; 32],
            in_asset: 0,
            out_asset: 1,
            max_slippage_bps: 10_000,
        }],
        risk_polytope: vec![],
    };
    let ix = Instruction {
        program_id: env.program_id,
        accounts: vec![
            AccountMeta::new_readonly(env.broker.pubkey(), true),
            AccountMeta::new(env.vault, false),
        ],
        data: escalate_args.encode(),
    };
    let failed = send_tx_err(&mut env.svm, &[ix], &env.broker, &[&env.broker]);
    assert_custom_err(&failed, VaultError::UnauthorizedOwner);

    // Verify on-chain config is completely unchanged.
    let cfg = read_vault_config(&env);
    assert_eq!(cfg.policy_version, 1);
    assert_eq!(cfg.max_drawdown_bps, 500);
    assert_eq!(cfg.num_polytope_rows, 4);

    // Also verify random third-party signer cannot execute actions on behalf of broker.
    let attacker = Keypair::new();
    env.svm.airdrop(&attacker.pubkey(), 1_000_000_000).unwrap();
    let pause_args = ExecuteTypedActionArgs {
        action_kind: ACTION_EMERGENCY_PAUSE,
        pool_idx: 0,
        in_asset: 0,
        out_asset: 0,
        amount_in: 0,
        min_amount_out: 0,
        executed_amount_out: 0,
        max_slippage_bps: 0,
        deadline_slot: 200,
        nonce: 1,
        pool_id: [0u8; 32],
        pre_balances: balances,
        oracle_prices: prices,
        slacks: vec![],
        dual_weights: vec![],
        dual_dot_b_minus_s: 0,
        dual_dot_at_y_x: 0,
    };
    let ix_att = make_execute_ix(env.program_id, attacker.pubkey(), env.vault, &pause_args);
    let failed_att = send_tx_err(&mut env.svm, &[ix_att], &attacker, &[&attacker]);
    assert_custom_err(&failed_att, VaultError::UnauthorizedBroker);
}

#[test]
fn rejects_forged_slack_or_overflow_witness() {
    let balances = standard_balances_8();
    let prices = standard_prices_8();
    let nav = compute_nav_usd(&balances, &prices, 8).unwrap();
    let rows = build_polytope_rows(4);
    let (mut env, _) = setup_env(
        105,
        8,
        balances,
        nav,
        500,
        100_000_000_000,
        standard_pools(),
        rows.clone(),
    );

    let mut x_prime = balances;
    x_prime[0] -= 5_000_000_000;
    x_prime[1] += 50_000_000;
    let dual_w = vec![1u64; 4];
    let (slacks, rhs_d, lhs_d) = build_polytope_witness(&rows, 8, &x_prime, &dual_w).unwrap();

    let honest = ExecuteTypedActionArgs {
        action_kind: ACTION_REBALANCE_POLYTOPE,
        pool_idx: 0,
        in_asset: 0,
        out_asset: 1,
        amount_in: 5_000_000_000,
        min_amount_out: 50_000_000,
        executed_amount_out: 50_000_000,
        max_slippage_bps: 50,
        deadline_slot: 150,
        nonce: 1,
        pool_id: [0xA1; 32],
        pre_balances: balances,
        oracle_prices: prices,
        slacks,
        dual_weights: dual_w,
        dual_dot_b_minus_s: rhs_d,
        dual_dot_at_y_x: lhs_d,
    };

    // 1. Forged slack witness (+1 on row 0).
    let mut bad_slack = honest.clone();
    bad_slack.slacks[0] += 1;
    let ix1 = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &bad_slack);
    assert_custom_err(
        &send_tx_err(&mut env.svm, &[ix1], &env.broker, &[&env.broker]),
        VaultError::ForgedSlackWitness,
    );

    // 2. Forged dual identity claim.
    let mut bad_dual = honest.clone();
    bad_dual.dual_dot_b_minus_s += 1;
    let ix2 = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &bad_dual);
    assert_custom_err(
        &send_tx_err(&mut env.svm, &[ix2], &env.broker, &[&env.broker]),
        VaultError::ForgedDualWitness,
    );

    // 3. RebalancePolytope with all-zero dual weights rejected.
    let mut zero_dual = honest.clone();
    zero_dual.dual_weights = vec![0, 0, 0, 0];
    zero_dual.dual_dot_b_minus_s = 0;
    zero_dual.dual_dot_at_y_x = 0;
    let ix3 = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &zero_dual);
    assert_custom_err(
        &send_tx_err(&mut env.svm, &[ix3], &env.broker, &[&env.broker]),
        VaultError::MissingDualWeight,
    );

    // 4. Overflow attack via extreme dual weights (`u64::MAX` * large row value).
    // Row 0 has `b - s = -55_000_000_000`; construct a huge-rhs vault row so
    // `y * (b - s)` overflows `i128` cleanly and is rejected with ArithmeticOverflow!
    let huge_rows = vec![PolytopeRowEntry::new(
        [i64::MAX, 0, 0, 0, 0, 0, 0, 0],
        i128::MAX,
    )];
    let (mut ovf_env, _) = setup_env(
        106,
        2,
        [100_000_000_000, 100_000_000, 0, 0, 0, 0, 0, 0],
        110_000_000_000,
        500,
        100_000_000_000,
        standard_pools(),
        huge_rows.clone(),
    );
    let mut ovf_x_prime = [100_000_000_000, 100_000_000, 0, 0, 0, 0, 0, 0];
    ovf_x_prime[0] -= 1_000_000_000;
    ovf_x_prime[1] += 10_000_000;
    let (ovf_slacks, _, _) =
        build_polytope_witness(&huge_rows, 2, &ovf_x_prime, &[1]).unwrap();
    let ovf_args = ExecuteTypedActionArgs {
        action_kind: ACTION_REBALANCE_POLYTOPE,
        pool_idx: 0,
        in_asset: 0,
        out_asset: 1,
        amount_in: 1_000_000_000,
        min_amount_out: 10_000_000,
        executed_amount_out: 10_000_000,
        max_slippage_bps: 50,
        deadline_slot: 150,
        nonce: 1,
        pool_id: [0xA1; 32],
        pre_balances: [100_000_000_000, 100_000_000, 0, 0, 0, 0, 0, 0],
        oracle_prices: prices,
        slacks: ovf_slacks,
        dual_weights: vec![u64::MAX], // (i64::MAX * 99e9) * u64::MAX > i128::MAX!
        dual_dot_b_minus_s: 0,
        dual_dot_at_y_x: 0,
    };
    let ix4 = make_execute_ix(ovf_env.program_id, ovf_env.broker.pubkey(), ovf_env.vault, &ovf_args);
    assert_custom_err(
        &send_tx_err(&mut ovf_env.svm, &[ix4], &ovf_env.broker, &[&ovf_env.broker]),
        VaultError::ArithmeticOverflow,
    );
}

#[test]
fn rejects_expired_deadline_or_replayed_nonce() {
    let balances = standard_balances_8();
    let prices = standard_prices_8();
    let nav = compute_nav_usd(&balances, &prices, 8).unwrap();
    let rows = build_polytope_rows(4);
    let (mut env, _) = setup_env(
        107,
        8,
        balances,
        nav,
        500,
        12_000_000_000, // $12,000 epoch spend cap
        standard_pools(),
        rows.clone(),
    );

    let mut x_prime1 = balances;
    x_prime1[0] -= 5_000_000_000;
    x_prime1[1] += 50_000_000;
    let dual_w = vec![1u64; 4];
    let (slacks1, rhs_d1, lhs_d1) = build_polytope_witness(&rows, 8, &x_prime1, &dual_w).unwrap();

    // 1. Expired deadline (clock.slot = 100 > deadline_slot = 99).
    let expired = ExecuteTypedActionArgs {
        action_kind: ACTION_SWAP_PINNED,
        pool_idx: 0,
        in_asset: 0,
        out_asset: 1,
        amount_in: 5_000_000_000,
        min_amount_out: 50_000_000,
        executed_amount_out: 50_000_000,
        max_slippage_bps: 50,
        deadline_slot: 99,
        nonce: 1,
        pool_id: [0xA1; 32],
        pre_balances: balances,
        oracle_prices: prices,
        slacks: slacks1.clone(),
        dual_weights: dual_w.clone(),
        dual_dot_b_minus_s: rhs_d1,
        dual_dot_at_y_x: lhs_d1,
    };
    let ix_exp = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &expired);
    assert_custom_err(
        &send_tx_err(&mut env.svm, &[ix_exp], &env.broker, &[&env.broker]),
        VaultError::DeadlineExpired,
    );

    // 2. Valid deadline succeeds and consumes nonce 1.
    let mut valid1 = expired;
    valid1.deadline_slot = 150;
    let ix_ok = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &valid1);
    send_tx(&mut env.svm, &[ix_ok], &env.broker, &[&env.broker]);

    // 3. Replaying nonce 1 fails with StaleNonce.
    let mut replay = valid1.clone();
    replay.pre_balances = x_prime1;
    let ix_rep = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &replay);
    assert_custom_err(
        &send_tx_err(&mut env.svm, &[ix_rep], &env.broker, &[&env.broker]),
        VaultError::StaleNonce,
    );

    // 4. Epoch velocity cap breach ($5k spent + $8k > $12k cap in epoch 1).
    let mut x_prime2 = x_prime1;
    x_prime2[0] -= 8_000_000_000;
    x_prime2[1] += 80_000_000;
    let (slacks2, rhs_d2, lhs_d2) = build_polytope_witness(&rows, 8, &x_prime2, &dual_w).unwrap();
    let over_cap = ExecuteTypedActionArgs {
        action_kind: ACTION_SWAP_PINNED,
        pool_idx: 0,
        in_asset: 0,
        out_asset: 1,
        amount_in: 8_000_000_000,
        min_amount_out: 80_000_000,
        executed_amount_out: 80_000_000,
        max_slippage_bps: 50,
        deadline_slot: 200,
        nonce: 2,
        pool_id: [0xA1; 32],
        pre_balances: x_prime1,
        oracle_prices: prices,
        slacks: slacks2,
        dual_weights: dual_w,
        dual_dot_b_minus_s: rhs_d2,
        dual_dot_at_y_x: lhs_d2,
    };
    let ix_cap = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &over_cap);
    assert_custom_err(
        &send_tx_err(&mut env.svm, &[ix_cap], &env.broker, &[&env.broker]),
        VaultError::EpochSpendCapExceeded,
    );

    // 5. Advancing to epoch 2 resets epoch_spent so the $8k swap succeeds cleanly.
    set_clock(&mut env.svm, 150, 2);
    let ix_ep2 = make_execute_ix(env.program_id, env.broker.pubkey(), env.vault, &over_cap);
    send_tx(&mut env.svm, &[ix_ep2], &env.broker, &[&env.broker]);
    let cfg = read_vault_config(&env);
    assert_eq!(cfg.nonce, 2);
    assert_eq!(cfg.last_epoch, 2);
    assert_eq!(cfg.epoch_spent, 8_000_000_000);
}

#[test]
fn owner_policy_updates_preserve_the_high_water_mark() {
    let (mut env, _) = setup_env(205, 2, [0; MAX_ASSETS], 100, 500, 1000, vec![], vec![]);
    let update = |mark| Instruction {
        program_id: env.program_id,
        accounts: vec![
            AccountMeta::new_readonly(env.owner.pubkey(), true),
            AccountMeta::new(env.vault, false),
        ],
        data: UpdatePolicyArgs {
            broker_signer: env.broker.pubkey().to_bytes(),
            max_drawdown_bps: 500,
            epoch_spend_cap: 1000,
            paused: 0,
            reset_high_water_mark_usd: mark,
            pinned_pools: vec![],
            risk_polytope: vec![],
        }
        .encode(),
    };
    let failure = send_tx_err(&mut env.svm, &[update(99)], &env.owner, &[&env.owner]);
    assert_custom_err(&failure, VaultError::InvalidPolicyConfig);
    for mark in [110, 0] {
        send_tx(&mut env.svm, &[update(mark)], &env.owner, &[&env.owner]);
        assert_eq!(read_vault_config(&env).high_water_mark_usd, 110);
    }
}

#[test]
fn spend_cap_charges_fractional_units_and_requires_nonzero_prices() {
    use dreggference_agent_vault::wire::{check_slippage_floor, compute_notional_usd};
    assert_eq!(compute_notional_usd(1, 1), Some(1));
    assert_eq!(compute_notional_usd(1, 1_000_001), Some(2));
    assert_eq!(compute_notional_usd(1, 0), None);
    assert_eq!(check_slippage_floor(1, 1, 1, 0, 100), None);
}

const PREFUNDED_SEED: u64 = 0xffff_0123;

#[test]
fn initializes_a_prefunded_vault() {
    let (env, _) = setup_env(
        PREFUNDED_SEED,
        8,
        standard_balances_8(),
        1_000_000,
        750,
        10_000,
        standard_pools(),
        vec![],
    );
    assert_eq!(read_vault_config(&env).vault_seed, PREFUNDED_SEED);
}

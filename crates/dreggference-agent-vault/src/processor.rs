// SPDX-License-Identifier: Apache-2.0 OR MIT
//! On-chain SBF instruction processor for `dreggference-agent-vault`.

use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::CreateAccountAllowPrefund;

use crate::state::{
    AgentVaultConfig, PinnedPoolEntry, PolytopeRowEntry, BPS_DENOM, MAX_ASSETS, MAX_PINNED_POOLS,
    MAX_POLYTOPE_ROWS, VAULT_SEED_PREFIX, VAULT_VERSION,
};
use crate::wire::{
    check_slippage_floor, compute_nav_usd, compute_notional_usd, min_allowed_nav, row_dot_checked,
    vault_err, ExecuteTypedActionArgs, InitVaultArgs, UpdatePolicyArgs, VaultError,
    ACTION_EMERGENCY_PAUSE, ACTION_REBALANCE_POLYTOPE, ACTION_SWAP_PINNED, IX_EXECUTE_TYPED_ACTION,
    IX_INIT_VAULT, IX_UPDATE_POLICY,
};

pub fn process_instruction(
    program_id: &Address,
    accounts: &mut [AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    let (&op, body) = instruction_data
        .split_first()
        .ok_or(vault_err(VaultError::InvalidInstruction))?;

    match op {
        IX_INIT_VAULT => handle_init_vault(program_id, accounts, body),
        IX_UPDATE_POLICY => handle_update_policy(program_id, accounts, body),
        IX_EXECUTE_TYPED_ACTION => handle_execute_typed_action(program_id, accounts, body),
        _ => Err(vault_err(VaultError::InvalidInstruction)),
    }
}

fn load_vault(vault: &AccountView, program_id: &Address) -> Result<AgentVaultConfig, ProgramError> {
    if !vault.owned_by(program_id) || !vault.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }
    let cfg = AgentVaultConfig::decode(&vault.try_borrow()?)
        .ok_or(vault_err(VaultError::InvalidAccountData))?;
    let (address, bump) = Address::find_program_address(
        &[VAULT_SEED_PREFIX, &cfg.owner, &cfg.vault_seed.to_le_bytes()],
        program_id,
    );
    if vault.address() != &address || cfg.bump != bump {
        return Err(vault_err(VaultError::InvalidPda));
    }
    Ok(cfg)
}

fn validate_pools(pools: &[PinnedPoolEntry], num_assets: u8) -> ProgramResult {
    if pools.len() > MAX_PINNED_POOLS {
        return Err(vault_err(VaultError::InvalidPolicyConfig));
    }
    for pool in pools {
        if pool.pool_id == [0u8; 32]
            || pool.in_asset >= num_assets
            || pool.out_asset >= num_assets
            || pool.in_asset == pool.out_asset
            || (pool.max_slippage_bps as u64) > BPS_DENOM
        {
            return Err(vault_err(VaultError::InvalidPolicyConfig));
        }
    }
    Ok(())
}

fn verify_initial_polytope(
    rows: &[PolytopeRowEntry],
    num_assets: usize,
    balances: &[u64; MAX_ASSETS],
) -> ProgramResult {
    if rows.len() > MAX_POLYTOPE_ROWS {
        return Err(vault_err(VaultError::InvalidPolicyConfig));
    }
    for row in rows {
        let lhs = row_dot_checked(&row.coeffs, balances, num_assets)
            .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
        if lhs > row.rhs {
            return Err(vault_err(VaultError::PolytopeBreached));
        }
    }
    Ok(())
}

#[inline(never)]
fn handle_init_vault(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let (head, tail) = accounts.split_at_mut(1);
    let owner_acc = &head[0];
    let [vault_acc, system, ..] = tail else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };

    if !owner_acc.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !vault_acc.is_writable()
        || !owner_acc.is_writable()
        || system.address() != &pinocchio_system::ID
    {
        return Err(ProgramError::InvalidAccountData);
    }
    if vault_acc.data_len() != 0 {
        return Err(vault_err(VaultError::AlreadyInitialized));
    }

    let args = InitVaultArgs::decode(body).ok_or(vault_err(VaultError::InvalidInstruction))?;
    if args.num_assets == 0
        || (args.num_assets as usize) > MAX_ASSETS
        || args.broker_signer == [0u8; 32]
        || args.high_water_mark_usd == 0
        || (args.max_drawdown_bps as u64) > BPS_DENOM
    {
        return Err(vault_err(VaultError::InvalidPolicyConfig));
    }
    validate_pools(&args.pinned_pools, args.num_assets)?;
    verify_initial_polytope(
        &args.risk_polytope,
        args.num_assets as usize,
        &args.initial_balances,
    )?;

    let owner_bytes = *owner_acc.address().as_array();
    let seed_le = args.vault_seed.to_le_bytes();
    let (derived, bump) = Address::find_program_address(
        &[VAULT_SEED_PREFIX, &owner_bytes, &seed_le],
        program_id,
    );
    if &derived != vault_acc.address() {
        return Err(vault_err(VaultError::InvalidPda));
    }

    if !vault_acc.owned_by(&pinocchio_system::ID) {
        return Err(vault_err(VaultError::InvalidPda));
    }
    let bump_slice = [bump];
    let pda_seeds = [
        Seed::from(VAULT_SEED_PREFIX),
        Seed::from(&owner_bytes[..]),
        Seed::from(&seed_le[..]),
        Seed::from(&bump_slice[..]),
    ];
    let signer = [Signer::from(&pda_seeds)];
    CreateAccountAllowPrefund::with_minimum_balance(
        owner_acc,
        vault_acc,
        AgentVaultConfig::LEN as u64,
        program_id,
        None,
    )?
    .invoke_signed(&signer)?;

    let clock = Clock::get()?;
    let num_pools = args.pinned_pools.len() as u8;
    let num_polytope_rows = args.risk_polytope.len() as u8;

    let cfg = AgentVaultConfig {
        version: VAULT_VERSION,
        bump,
        paused: 0,
        num_assets: args.num_assets,
        num_pools,
        num_polytope_rows,
        max_drawdown_bps: args.max_drawdown_bps,
        vault_seed: args.vault_seed,
        owner: owner_bytes,
        broker_signer: args.broker_signer,
        high_water_mark_usd: args.high_water_mark_usd,
        epoch_spend_cap: args.epoch_spend_cap,
        epoch_spent: 0,
        last_epoch: clock.epoch,
        nonce: 0,
        policy_version: 1,
        last_slot: clock.slot,
        pinned_pools: args.pinned_pools,
        risk_polytope: args.risk_polytope,
        tracked_balances: args.initial_balances,
    };

    let mut data = vault_acc.try_borrow_mut()?;
    cfg.encode(&mut data)
        .ok_or(vault_err(VaultError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_update_policy(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let (head, tail) = accounts.split_at_mut(1);
    let caller_acc = &head[0];
    let vault_acc = &mut tail[0];

    if !caller_acc.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let args = UpdatePolicyArgs::decode(body).ok_or(vault_err(VaultError::InvalidInstruction))?;
    if args.broker_signer == [0u8; 32] || (args.max_drawdown_bps as u64) > BPS_DENOM {
        return Err(vault_err(VaultError::InvalidPolicyConfig));
    }

    let mut cfg = load_vault(vault_acc, program_id)?;
    let mut data = vault_acc.try_borrow_mut()?;

    // Strict owner-only authorization: broker_signer CANNOT escalate or relax policy!
    if caller_acc.address().as_array() != &cfg.owner {
        return Err(vault_err(VaultError::UnauthorizedOwner));
    }

    validate_pools(&args.pinned_pools, cfg.num_assets)?;
    verify_initial_polytope(
        &args.risk_polytope,
        cfg.num_assets as usize,
        &cfg.tracked_balances,
    )?;

    cfg.broker_signer = args.broker_signer;
    cfg.max_drawdown_bps = args.max_drawdown_bps;
    cfg.epoch_spend_cap = args.epoch_spend_cap;
    cfg.paused = args.paused;
    if args.reset_high_water_mark_usd > 0 {
        if args.reset_high_water_mark_usd < cfg.high_water_mark_usd {
            return Err(vault_err(VaultError::InvalidPolicyConfig));
        }
        cfg.high_water_mark_usd = args.reset_high_water_mark_usd;
    }

    cfg.num_pools = args.pinned_pools.len() as u8;
    cfg.pinned_pools = args.pinned_pools;
    cfg.num_polytope_rows = args.risk_polytope.len() as u8;
    cfg.risk_polytope = args.risk_polytope;
    cfg.policy_version = cfg
        .policy_version
        .checked_add(1)
        .ok_or(vault_err(VaultError::ArithmeticOverflow))?;

    cfg.encode(&mut data)
        .ok_or(vault_err(VaultError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_execute_typed_action(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let (head, tail) = accounts.split_at_mut(1);
    let broker_acc = &head[0];
    let vault_acc = &mut tail[0];

    if !broker_acc.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let args =
        ExecuteTypedActionArgs::decode(body).ok_or(vault_err(VaultError::InvalidInstruction))?;

    let mut cfg = load_vault(vault_acc, program_id)?;
    let mut data = vault_acc.try_borrow_mut()?;

    // 1. Verify broker signer identity, paused state, monotonic nonce, and slot deadline.
    if broker_acc.address().as_array() != &cfg.broker_signer {
        return Err(vault_err(VaultError::UnauthorizedBroker));
    }
    if cfg.paused != 0 {
        return Err(vault_err(VaultError::VaultPaused));
    }
    let expected_nonce = cfg
        .nonce
        .checked_add(1)
        .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
    if args.nonce != expected_nonce {
        return Err(vault_err(VaultError::StaleNonce));
    }

    let clock = Clock::get()?;
    if clock.slot > args.deadline_slot {
        return Err(vault_err(VaultError::DeadlineExpired));
    }

    if args.action_kind == ACTION_EMERGENCY_PAUSE {
        cfg.paused = 1;
        cfg.nonce = expected_nonce;
        cfg.last_slot = clock.slot;
        cfg.encode(&mut data)
            .ok_or(vault_err(VaultError::InvalidAccountData))?;
        return Ok(());
    }

    if args.action_kind != ACTION_SWAP_PINNED && args.action_kind != ACTION_REBALANCE_POLYTOPE {
        return Err(vault_err(VaultError::InvalidInstruction));
    }

    // 2. Verify pinned pool registry match (index, pool_id, asset pair, slippage cap).
    let pool_idx = args.pool_idx as usize;
    if pool_idx >= cfg.num_pools as usize {
        return Err(vault_err(VaultError::PoolNotPinned));
    }
    let pool = cfg.pinned_pools[pool_idx];
    if pool.pool_id != args.pool_id {
        return Err(vault_err(VaultError::PoolNotPinned));
    }
    let num_assets = cfg.num_assets as usize;
    if pool.in_asset != args.in_asset
        || pool.out_asset != args.out_asset
        || args.in_asset == args.out_asset
        || (args.in_asset as usize) >= num_assets
        || (args.out_asset as usize) >= num_assets
    {
        return Err(vault_err(VaultError::PoolAssetMismatch));
    }

    if args.pre_balances != cfg.tracked_balances {
        return Err(vault_err(VaultError::PreBalancesMismatch));
    }
    if args.amount_in == 0
        || args.min_amount_out == 0
        || args.executed_amount_out < args.min_amount_out
    {
        return Err(vault_err(VaultError::InvalidTradeAmounts));
    }
    let in_idx = args.in_asset as usize;
    let out_idx = args.out_asset as usize;
    if args.amount_in > cfg.tracked_balances[in_idx] {
        return Err(vault_err(VaultError::InsufficientBalance));
    }
    if args.max_slippage_bps > pool.max_slippage_bps {
        return Err(vault_err(VaultError::SlippageCapExceeded));
    }

    let p_in = args.oracle_prices[in_idx];
    let p_out = args.oracle_prices[out_idx];
    let slip_ok = check_slippage_floor(
        args.amount_in,
        p_in,
        args.min_amount_out,
        p_out,
        args.max_slippage_bps,
    )
    .ok_or(vault_err(VaultError::InvalidOraclePrice))?;
    if !slip_ok {
        return Err(vault_err(VaultError::OracleSlippageFloorBreached));
    }

    // 3. Compute exact post-trade balances x' and verify polytope A x' <= b + Farkas/slack witness.
    let mut x_prime = cfg.tracked_balances;
    x_prime[in_idx] = x_prime[in_idx]
        .checked_sub(args.amount_in)
        .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
    x_prime[out_idx] = x_prime[out_idx]
        .checked_add(args.executed_amount_out)
        .ok_or(vault_err(VaultError::ArithmeticOverflow))?;

    let num_rows = cfg.num_polytope_rows as usize;
    if args.slacks.len() != num_rows || args.dual_weights.len() != num_rows {
        return Err(vault_err(VaultError::ForgedSlackWitness));
    }
    if args.action_kind == ACTION_REBALANCE_POLYTOPE
        && num_rows > 0
        && args.dual_weights.iter().all(|&y| y == 0)
    {
        return Err(vault_err(VaultError::MissingDualWeight));
    }

    let mut rhs_dual: i128 = 0;
    let mut at_y = [0i128; MAX_ASSETS];

    for i in 0..num_rows {
        let row = &cfg.risk_polytope[i];
        let lhs = row_dot_checked(&row.coeffs, &x_prime, num_assets)
            .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
        if lhs > row.rhs {
            return Err(vault_err(VaultError::PolytopeBreached));
        }
        let expected_slack = row
            .rhs
            .checked_sub(lhs)
            .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
        if expected_slack < 0 || args.slacks[i] != expected_slack {
            return Err(vault_err(VaultError::ForgedSlackWitness));
        }

        let y = args.dual_weights[i] as i128;
        if y != 0 {
            let b_minus_s = row
                .rhs
                .checked_sub(expected_slack)
                .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
            let rhs_term = y
                .checked_mul(b_minus_s)
                .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
            rhs_dual = rhs_dual
                .checked_add(rhs_term)
                .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
            for (j, slot) in at_y.iter_mut().enumerate().take(num_assets) {
                let term = y
                    .checked_mul(row.coeffs[j] as i128)
                    .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
                *slot = slot
                    .checked_add(term)
                    .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
            }
        }
    }

    let mut lhs_dual: i128 = 0;
    for j in 0..num_assets {
        let term = at_y[j]
            .checked_mul(x_prime[j] as i128)
            .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
        lhs_dual = lhs_dual
            .checked_add(term)
            .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
    }
    if lhs_dual != rhs_dual
        || args.dual_dot_b_minus_s != rhs_dual
        || args.dual_dot_at_y_x != lhs_dual
    {
        return Err(vault_err(VaultError::ForgedDualWitness));
    }

    // 4. Verify post-trade NAV against cumulative drawdown cap AND epoch spend cap.
    let notional_usd = compute_notional_usd(args.amount_in, p_in)
        .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
    let base_epoch_spent = if clock.epoch > cfg.last_epoch {
        0
    } else {
        cfg.epoch_spent
    };
    let next_epoch_spent = base_epoch_spent
        .checked_add(notional_usd)
        .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
    if next_epoch_spent > cfg.epoch_spend_cap {
        return Err(vault_err(VaultError::EpochSpendCapExceeded));
    }

    let post_nav_usd = compute_nav_usd(&x_prime, &args.oracle_prices, num_assets)
        .ok_or(vault_err(VaultError::InvalidOraclePrice))?;
    let min_allowed = min_allowed_nav(cfg.high_water_mark_usd, cfg.max_drawdown_bps)
        .ok_or(vault_err(VaultError::ArithmeticOverflow))?;
    if post_nav_usd < min_allowed {
        return Err(vault_err(VaultError::CumulativeDrawdownBreached));
    }

    // 5. Commit updated risk state atomically.
    cfg.tracked_balances = x_prime;
    cfg.high_water_mark_usd = cfg.high_water_mark_usd.max(post_nav_usd);
    cfg.epoch_spent = next_epoch_spent;
    cfg.last_epoch = clock.epoch.max(cfg.last_epoch);
    cfg.nonce = expected_nonce;
    cfg.last_slot = clock.slot;

    cfg.encode(&mut data)
        .ok_or(vault_err(VaultError::InvalidAccountData))?;
    Ok(())
}

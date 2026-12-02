// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction processor for `dreggference-program`.

use alloc::vec::Vec;

use dreggference_wire::erasure::{settled_commits_root, ErasureReceipt, ERASURE_RECEIPT_BYTES};
use dreggference_wire::outer_lab::{outer_lab_statement_digest, OuterLabVerifyState};
use dreggference_wire::pouw::{
    merkle_verify, ptq1_block_leaf_hash, ptq1_inadmissible_minor, verify_winning_tile_ptq1,
    verify_winning_tile_registered, Prime, TileDisputeBundle, TileOpeningKind, PRIMES18, TILE,
};
use dreggference_wire::protocol::{
    compute_proof_buffer_digest, compute_reputation_weight, compute_settlement_split,
    derive_committee_entropy, ix, mix_entropy_pool, seeds, select_committee,
    verify_ed25519_batch3_ix_data, BondOperatorArgs, DreggError, InitConfigArgs, JobMode,
    JobStatus, ModelRecord, OperatorBond, OperatorRegistry, PostResponseArgs, PromptJob,
    ProofBufferHeader, ProofKind, ProtocolConfig, RegisterModelArgs, SubmitPromptArgs,
    VerifyStateHeader, BPS_DENOM, ED25519_PROGRAM_ID, MAX_PROOF_BUFFER, MAX_PROOF_CHUNK,
    NATIVE_SOL_MINT,
};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{clock::Clock, instructions::Instructions, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;

use crate::cpi::{
    close_pda_account, create_pda_account, ensure_account_size, err, is_token_2022_program,
    is_valid_token_program, token_initialize_account3, token_transfer_checked,
    transfer_pda_lamports_indexed, verify_pda, MAX_CPI_ALLOC_PER_IX, SPL_TOKEN_ACCOUNT_LEN,
};

pub fn process_instruction(
    program_id: &Address,
    accounts: &mut [AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    let (&op, body) = instruction_data
        .split_first()
        .ok_or(err(DreggError::InvalidInstruction))?;

    let system_index = match op {
        ix::INIT_CONFIG | ix::REGISTER_MODEL | ix::INIT_PROOF_BUFFER => Some(3),
        ix::BOND_OPERATOR => Some(8),
        ix::SUBMIT_PROMPT => Some(5),
        ix::APPEND_PROOF_CHUNK => Some(2),
        ix::VERIFY_RING71_STEP => Some(4),
        _ => None,
    };
    if let Some(index) = system_index {
        let system = accounts
            .get(index)
            .ok_or(ProgramError::NotEnoughAccountKeys)?;
        if system.address() != &pinocchio_system::ID {
            return Err(ProgramError::IncorrectProgramId);
        }
    }

    match op {
        ix::INIT_CONFIG => handle_init_config(program_id, accounts, body),
        ix::REGISTER_MODEL => handle_register_model(program_id, accounts, body),
        ix::BOND_OPERATOR => handle_bond_operator(program_id, accounts, body),
        ix::REQUEST_UNBOND => handle_request_unbond(program_id, accounts, body),
        ix::WITHDRAW_UNBOND => handle_withdraw_unbond(program_id, accounts, body),
        ix::ADVANCE_OPERATOR_EPOCH => handle_advance_operator_epoch(program_id, accounts, body),
        ix::SUBMIT_PROMPT => handle_submit_prompt(program_id, accounts, body),
        ix::POST_RESPONSE => handle_post_response(program_id, accounts, body),
        ix::REFUND_SLASHED_JOB => handle_refund_slashed_job(program_id, accounts, body),
        ix::SETTLE_JOB => handle_settle_job(program_id, accounts, body),
        ix::INIT_PROOF_BUFFER => handle_init_proof_buffer(program_id, accounts, body),
        ix::APPEND_PROOF_CHUNK => handle_append_proof_chunk(program_id, accounts, body),
        ix::VERIFY_RING71_STEP => handle_verify_ring71_step(program_id, accounts, body),
        ix::CLOSE_PROOF_BUFFER => handle_close_proof_buffer(program_id, accounts, body),
        ix::CHALLENGE_ERASURE => handle_challenge_erasure(program_id, accounts, body),
        ix::SUBMIT_ERASURE_RECEIPT => handle_submit_erasure_receipt(program_id, accounts, body),
        ix::SLASH_ERASURE_TIMEOUT => handle_slash_erasure_timeout(program_id, accounts, body),
        ix::DISPUTE_WINNING_TILE => handle_dispute_winning_tile(program_id, accounts, body),
        _ => Err(err(DreggError::InvalidInstruction)),
    }
}

fn require_program_owned(acc: &AccountView, program_id: &Address) -> ProgramResult {
    if !acc.owned_by(program_id) {
        return Err(ProgramError::IncorrectProgramId);
    }
    Ok(())
}

fn check_bump(
    acc: &AccountView,
    program_id: &Address,
    seeds: &[&[u8]],
    stored: u8,
) -> ProgramResult {
    if verify_pda(acc.address(), seeds, program_id)? != stored {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(())
}

fn load_config(
    account: &AccountView,
    program_id: &Address,
) -> Result<ProtocolConfig, ProgramError> {
    require_program_owned(account, program_id)?;
    let state = ProtocolConfig::unpack(&account.try_borrow()?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(account, program_id, &[seeds::CONFIG], state.bump)?;
    Ok(state)
}

fn load_registry(
    account: &AccountView,
    program_id: &Address,
) -> Result<alloc::boxed::Box<OperatorRegistry>, ProgramError> {
    require_program_owned(account, program_id)?;
    let state = OperatorRegistry::unpack_box(&account.try_borrow()?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(account, program_id, &[seeds::REGISTRY], state.bump)?;
    Ok(state)
}

fn load_model(account: &AccountView, program_id: &Address) -> Result<ModelRecord, ProgramError> {
    require_program_owned(account, program_id)?;
    let state =
        ModelRecord::unpack(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(
        account,
        program_id,
        &[seeds::MODEL, &state.model_id.to_le_bytes()],
        state.bump,
    )?;
    Ok(state)
}

fn load_bond(account: &AccountView, program_id: &Address) -> Result<OperatorBond, ProgramError> {
    require_program_owned(account, program_id)?;
    let state =
        OperatorBond::unpack(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(
        account,
        program_id,
        &[seeds::OPERATOR, &state.operator],
        state.bump,
    )?;
    let (vault, bump) =
        Address::find_program_address(&[seeds::OPERATOR_VAULT, &state.operator], program_id);
    if vault.as_array() != &state.vault || bump != state.vault_bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(state)
}

fn load_job(
    account: &AccountView,
    program_id: &Address,
) -> Result<alloc::boxed::Box<PromptJob>, ProgramError> {
    require_program_owned(account, program_id)?;
    let state =
        PromptJob::unpack_box(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(
        account,
        program_id,
        &[seeds::JOB, &state.job_id.to_le_bytes()],
        state.bump,
    )?;
    Ok(state)
}

/// Verify SPL Token / Token-2022 account's `(mint, owner)` fields (bytes `0..32` and `32..64`).
fn verify_token_account(
    acc: &AccountView,
    expected_token_program: &Address,
    expected_mint: &[u8; 32],
    expected_owner: &[u8; 32],
) -> ProgramResult {
    if !acc.owned_by(expected_token_program) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let data = acc.try_borrow()?;
    if data.len() < SPL_TOKEN_ACCOUNT_LEN {
        return Err(err(DreggError::InvalidAccountData));
    }
    if &data[0..32] != expected_mint {
        return Err(err(DreggError::MintMismatch));
    }
    if &data[32..64] != expected_owner {
        return Err(err(DreggError::Unauthorized));
    }
    Ok(())
}

#[inline(never)]
fn handle_init_config(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = InitConfigArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let total_bps = (args.gpu_bps as u64) + (args.custodian_bps as u64) + (args.treasury_bps as u64);
    let min_unbond = args
        .challenge_window_slots
        .checked_add(args.erasure_window_slots)
        .ok_or(err(DreggError::InvalidBpsConfig))?;
    if total_bps != BPS_DENOM
        || args.slash_bps == 0
        || (args.slash_bps as u64) > BPS_DENOM
        || args.max_bond_cap == 0
        || args.min_operator_bond == 0
        || args.min_operator_bond > args.max_bond_cap
        || args.unbond_slots < min_unbond
    {
        return Err(err(DreggError::InvalidBpsConfig));
    }

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if accounts[1].data_len() != 0 || accounts[2].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let cfg_bump = verify_pda(accounts[1].address(), &[seeds::CONFIG], program_id)?;
    let reg_bump = verify_pda(accounts[2].address(), &[seeds::REGISTRY], program_id)?;
    let authority = *accounts[0].address().as_array();
    let clock = Clock::get()?;

    let cfg_bump_s = [cfg_bump];
    create_pda_account(
        &accounts[0],
        &accounts[1],
        ProtocolConfig::LEN,
        program_id,
        &[Seed::from(seeds::CONFIG), Seed::from(&cfg_bump_s)],
    )?;
    let reg_bump_s = [reg_bump];
    create_pda_account(
        &accounts[0],
        &accounts[2],
        OperatorRegistry::LEN,
        program_id,
        &[Seed::from(seeds::REGISTRY), Seed::from(&reg_bump_s)],
    )?;

    let entropy_pool = mix_entropy_pool(
        &[0u8; 32],
        b"init_config",
        clock.slot,
        clock.epoch,
        clock.unix_timestamp,
        &authority,
        &args.dregg_mint,
    );

    let cfg = ProtocolConfig {
        authority,
        dregg_mint: args.dregg_mint,
        builder_treasury: args.builder_treasury,
        entropy_pool,
        gpu_bps: args.gpu_bps,
        custodian_bps: args.custodian_bps,
        treasury_bps: args.treasury_bps,
        slash_bps: args.slash_bps,
        unbond_slots: args.unbond_slots,
        challenge_window_slots: args.challenge_window_slots,
        erasure_window_slots: args.erasure_window_slots,
        max_bond_cap: args.max_bond_cap,
        min_operator_bond: args.min_operator_bond,
        next_job_id: 0,
        active_operator_count: 0,
        dregg_decimals: args.dregg_decimals,
        bump: cfg_bump,
    };
    {
        let mut dst = crate::cpi::writable_data(&mut accounts[1])?;
        cfg.pack(&mut dst).ok_or(err(DreggError::InvalidAccountData))?;
    }

    let reg = OperatorRegistry::empty_box(reg_bump);
    {
        let mut dst = crate::cpi::writable_data(&mut accounts[2])?;
        reg.pack(&mut dst).ok_or(err(DreggError::InvalidAccountData))?;
    }
    Ok(())
}

#[inline(never)]
fn handle_register_model(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = RegisterModelArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if args.royalty_bps > 2_500 || args.dim_r < 16 || args.dim_r % 16 != 0 {
        return Err(err(DreggError::InvalidBpsConfig));
    }

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let _cfg = load_config(&accounts[1], program_id)?;
    if accounts[2].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let id_bytes = args.model_id.to_le_bytes();
    let bump = verify_pda(accounts[2].address(), &[seeds::MODEL, &id_bytes], program_id)?;
    let registrar = *accounts[0].address().as_array();
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[2],
        ModelRecord::LEN,
        program_id,
        &[
            Seed::from(seeds::MODEL),
            Seed::from(&id_bytes),
            Seed::from(&bump_s),
        ],
    )?;

    let rec = ModelRecord {
        model_id: args.model_id,
        registrar,
        ptq1_merkle_root: args.ptq1_merkle_root,
        dim_m: args.dim_m,
        dim_k: args.dim_k,
        dim_n: args.dim_n,
        dim_r: args.dim_r,
        block_admissible_flag: args.block_admissible_flag,
        creator_royalty_pubkey: args.creator_royalty_pubkey,
        royalty_bps: args.royalty_bps,
        bump,
    };
    let mut dst = crate::cpi::writable_data(&mut accounts[2])?;
    rec.pack(&mut dst).ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_bond_operator(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 9 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = BondOperatorArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if args.amount == 0 {
        return Err(err(DreggError::InsufficientBond));
    }

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(&accounts[2], program_id)?;
    if !is_token_2022_program(accounts[7].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let mut cfg = load_config(&accounts[1], program_id)?;
    if accounts[6].address().as_ref() != &cfg.dregg_mint {
        return Err(err(DreggError::MintMismatch));
    }

    let op_pk = *accounts[0].address().as_array();
    let vault_pk = *accounts[4].address().as_array();
    let bond_bump = verify_pda(accounts[3].address(), &[seeds::OPERATOR, &op_pk], program_id)?;
    let vault_bump = verify_pda(
        accounts[4].address(),
        &[seeds::OPERATOR_VAULT, &op_pk],
        program_id,
    )?;

    let mut bond = if accounts[3].data_len() == 0 {
        let bb = [bond_bump];
        create_pda_account(
            &accounts[0],
            &accounts[3],
            OperatorBond::LEN,
            program_id,
            &[
                Seed::from(seeds::OPERATOR),
                Seed::from(&op_pk[..]),
                Seed::from(&bb),
            ],
        )?;
        let vb = [vault_bump];
        create_pda_account(
            &accounts[0],
            &accounts[4],
            SPL_TOKEN_ACCOUNT_LEN,
            accounts[7].address(),
            &[
                Seed::from(seeds::OPERATOR_VAULT),
                Seed::from(&op_pk[..]),
                Seed::from(&vb),
            ],
        )?;
        token_initialize_account3(
            &accounts[7],
            &accounts[4],
            &accounts[6],
            accounts[3].address(),
        )?;
        OperatorBond {
            operator: op_pk,
            vault: vault_pk,
            bonded_amount: 0,
            unbonding_amount: 0,
            unbond_ready_slot: 0,
            locked_until_slot: 0,
            epochs_clean: 0,
            reputation_weight: 0,
            slashed_count: 0,
            auto_compound: args.auto_compound,
            active: 0,
            bump: bond_bump,
            vault_bump,
        }
    } else {
        require_program_owned(&accounts[3], program_id)?;
        let b = load_bond(&accounts[3], program_id)?;
        if b.operator != op_pk || b.vault != vault_pk {
            return Err(err(DreggError::Unauthorized));
        }
        b
    };

    token_transfer_checked(
        &accounts[7],
        &accounts[5],
        &accounts[6],
        &accounts[4],
        &accounts[0],
        args.amount,
        cfg.dregg_decimals,
        &[],
    )?;

    bond.bonded_amount = bond
        .bonded_amount
        .checked_add(args.amount)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    bond.auto_compound = if args.auto_compound != 0 { 1 } else { 0 };
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);

    if bond.bonded_amount >= cfg.min_operator_bond && bond.unbonding_amount == 0 {
        bond.active = 1;
        let mut reg = load_registry(&accounts[2], program_id)?;
        reg.insert(bond.operator).map_err(err)?;
        cfg.active_operator_count = reg.count;
        let mut reg_dst = crate::cpi::writable_data(&mut accounts[2])?;
        reg.pack(&mut reg_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    let clock = Clock::get()?;
    cfg.entropy_pool = mix_entropy_pool(
        &cfg.entropy_pool,
        b"bond_operator",
        clock.slot,
        clock.epoch,
        clock.unix_timestamp,
        &op_pk,
        &bond.bonded_amount.to_le_bytes(),
    );

    {
        let mut b_dst = crate::cpi::writable_data(&mut accounts[3])?;
        bond.pack(&mut b_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }
    {
        let mut c_dst = crate::cpi::writable_data(&mut accounts[1])?;
        cfg.pack(&mut c_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }
    Ok(())
}

#[inline(never)]
fn handle_request_unbond(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 4 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let amount = u64::from_le_bytes(body.try_into().unwrap());
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(&accounts[2], program_id)?;

    let op_pk = *accounts[0].address().as_array();
    let mut cfg = load_config(&accounts[1], program_id)?;
    let mut bond = load_bond(&accounts[3], program_id)?;
    if bond.operator != op_pk {
        return Err(err(DreggError::Unauthorized));
    }
    if bond.unbonding_amount != 0 {
        return Err(err(DreggError::UnbondAlreadyPending));
    }
    if amount == 0 || amount > bond.bonded_amount {
        return Err(err(DreggError::InsufficientBond));
    }

    let clock = Clock::get()?;
    bond.bonded_amount -= amount;
    bond.unbonding_amount = amount;
    bond.unbond_ready_slot = clock
        .slot
        .checked_add(cfg.unbond_slots)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);

    if bond.bonded_amount < cfg.min_operator_bond {
        bond.active = 0;
        let mut reg = load_registry(&accounts[2], program_id)?;
        reg.remove(&bond.operator);
        cfg.active_operator_count = reg.count;
        let mut reg_dst = crate::cpi::writable_data(&mut accounts[2])?;
        reg.pack(&mut reg_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    cfg.entropy_pool = mix_entropy_pool(
        &cfg.entropy_pool,
        b"request_unbond",
        clock.slot,
        clock.epoch,
        clock.unix_timestamp,
        &op_pk,
        &amount.to_le_bytes(),
    );
    {
        let mut cfg_dst = crate::cpi::writable_data(&mut accounts[1])?;
        cfg.pack(&mut cfg_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    let mut b_dst = crate::cpi::writable_data(&mut accounts[3])?;
    bond.pack(&mut b_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_withdraw_unbond(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 7 || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !is_token_2022_program(accounts[6].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let op_pk = *accounts[0].address().as_array();
    let cfg = load_config(&accounts[1], program_id)?;
    let mut bond = load_bond(&accounts[2], program_id)?;
    if bond.operator != op_pk || bond.vault != *accounts[3].address().as_array() {
        return Err(err(DreggError::Unauthorized));
    }
    if accounts[5].address().as_ref() != cfg.dregg_mint {
        return Err(err(DreggError::MintMismatch));
    }
    if bond.unbonding_amount == 0 {
        return Err(err(DreggError::NoPendingUnbond));
    }

    let clock = Clock::get()?;
    if clock.slot < bond.unbond_ready_slot || clock.slot < bond.locked_until_slot {
        return Err(err(DreggError::UnbondCooldownActive));
    }

    let amount = bond.unbonding_amount;
    let bump_s = [bond.bump];
    let signer_seeds = [
        Seed::from(seeds::OPERATOR),
        Seed::from(&op_pk[..]),
        Seed::from(&bump_s),
    ];
    let signers = [Signer::from(&signer_seeds)];
    token_transfer_checked(
        &accounts[6],
        &accounts[3],
        &accounts[5],
        &accounts[4],
        &accounts[2],
        amount,
        cfg.dregg_decimals,
        &signers,
    )?;

    bond.unbonding_amount = 0;
    bond.unbond_ready_slot = 0;
    let mut b_dst = crate::cpi::writable_data(&mut accounts[2])?;
    bond.pack(&mut b_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_advance_operator_epoch(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 3 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let delta = u64::from_le_bytes(body.try_into().unwrap());
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let cfg = load_config(&accounts[1], program_id)?;
    if accounts[0].address().as_ref() != &cfg.authority {
        return Err(err(DreggError::Unauthorized));
    }
    let mut bond = load_bond(&accounts[2], program_id)?;
    bond.epochs_clean = bond
        .epochs_clean
        .checked_add(delta)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);
    let mut b_dst = crate::cpi::writable_data(&mut accounts[2])?;
    bond.pack(&mut b_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_submit_prompt(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 6 && accounts.len() < 10 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = SubmitPromptArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let _mode = JobMode::from_u8(args.mode).ok_or(err(DreggError::InvalidInstruction))?;
    if args.escrow_amount == 0 {
        return Err(err(DreggError::InvalidInstruction));
    }

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(&accounts[2], program_id)?;
    if accounts[4].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let mut cfg = load_config(&accounts[1], program_id)?;
    let model = load_model(&accounts[3], program_id)?;
    if model.model_id != args.model_id {
        return Err(err(DreggError::InvalidAccountData));
    }

    let job_id = cfg.next_job_id;
    let id_bytes = job_id.to_le_bytes();
    let job_bump = verify_pda(accounts[4].address(), &[seeds::JOB, &id_bytes], program_id)?;
    let user_pk = *accounts[0].address().as_array();

    let clock = Clock::get()?;
    let mixed_entropy = derive_committee_entropy(
        &cfg.entropy_pool,
        &cfg.authority,
        &model.ptq1_merkle_root,
        &user_pk,
        job_id,
        clock.slot,
        clock.epoch,
        clock.unix_timestamp,
        &args.slot_entropy,
    );
    let committee = {
        let reg = load_registry(&accounts[2], program_id)?;
        select_committee(reg.active_slice(), clock.slot, &mixed_entropy, job_id)
            .ok_or(err(DreggError::InsufficientOperators))?
    };

    let job_bump_s = [job_bump];
    create_pda_account(
        &accounts[0],
        &accounts[4],
        PromptJob::LEN,
        program_id,
        &[
            Seed::from(seeds::JOB),
            Seed::from(&id_bytes),
            Seed::from(&job_bump_s),
        ],
    )?;

    let (payment_mint, escrow_bump) = if accounts.len() >= 10 {
        if !is_valid_token_program(accounts[9].address()) {
            return Err(ProgramError::IncorrectProgramId);
        }
        let eb = verify_pda(
            accounts[6].address(),
            &[seeds::JOB_ESCROW, &id_bytes],
            program_id,
        )?;
        let eb_s = [eb];
        create_pda_account(
            &accounts[0],
            &accounts[6],
            SPL_TOKEN_ACCOUNT_LEN,
            accounts[9].address(),
            &[
                Seed::from(seeds::JOB_ESCROW),
                Seed::from(&id_bytes),
                Seed::from(&eb_s),
            ],
        )?;
        token_initialize_account3(
            &accounts[9],
            &accounts[6],
            &accounts[8],
            accounts[4].address(),
        )?;
        token_transfer_checked(
            &accounts[9],
            &accounts[7],
            &accounts[8],
            &accounts[6],
            &accounts[0],
            args.escrow_amount,
            args.payment_decimals,
            &[],
        )?;
        (*accounts[8].address().as_array(), eb)
    } else {
        Transfer {
            from: &accounts[0],
            to: &accounts[4],
            lamports: args.escrow_amount,
        }
        .invoke()?;
        (NATIVE_SOL_MINT, 0)
    };

    let mut job = PromptJob::empty_box();
    job.job_id = job_id;
    job.user = user_pk;
    job.model_id = args.model_id;
    job.mode = args.mode;
    job.status = JobStatus::Open as u8;
    job.payment_mint = payment_mint;
    job.payment_decimals = args.payment_decimals;
    job.escrow_amount = args.escrow_amount;
    job.committee = committee;
    job.submit_slot = clock.slot;
    job.prompt_is_cid = args.prompt_is_cid;
    job.prompt_len = args.prompt_payload.len() as u16;
    job.prompt_data[..args.prompt_payload.len()].copy_from_slice(&args.prompt_payload);
    job.bump = job_bump;
    job.escrow_bump = escrow_bump;

    {
        let mut j_dst = crate::cpi::writable_data(&mut accounts[4])?;
        job.pack(&mut j_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }
    cfg.entropy_pool = mixed_entropy;
    cfg.next_job_id = cfg
        .next_job_id
        .checked_add(1)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let mut c_dst = crate::cpi::writable_data(&mut accounts[1])?;
    cfg.pack(&mut c_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_post_response(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = PostResponseArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let member_pk = *accounts[0].address().as_array();
    let mut cfg = load_config(&accounts[1], program_id)?;
    let mut bond = load_bond(&accounts[3], program_id)?;
    if bond.operator != member_pk
        || bond.active == 0
        || bond.bonded_amount < cfg.min_operator_bond
    {
        return Err(err(DreggError::OperatorNotActive));
    }

    let mut job = load_job(&accounts[2], program_id)?;
    if job.job_id != args.job_id || job.status != JobStatus::Open as u8 {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if !job.committee.contains(&member_pk) {
        return Err(err(DreggError::NotCommitteeMember));
    }

    let clock = Clock::get()?;
    let lock_until = clock
        .slot
        .saturating_add(cfg.challenge_window_slots)
        .saturating_add(cfg.erasure_window_slots);
    bond.locked_until_slot = bond.locked_until_slot.max(lock_until);

    cfg.entropy_pool = mix_entropy_pool(
        &cfg.entropy_pool,
        b"post_response",
        clock.slot,
        clock.epoch,
        clock.unix_timestamp,
        &member_pk,
        &args.settled_root,
    );

    job.responder = member_pk;
    job.gpu_worker = args.gpu_worker;
    job.settled_root = args.settled_root;
    job.response_slot = clock.slot;
    job.response_is_cid = args.response_is_cid;
    job.response_len = args.response_payload.len() as u16;
    job.response_data[..args.response_payload.len()].copy_from_slice(&args.response_payload);
    job.status = JobStatus::Responded as u8;

    {
        let mut b_dst = crate::cpi::writable_data(&mut accounts[3])?;
        bond.pack(&mut b_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }
    {
        let mut c_dst = crate::cpi::writable_data(&mut accounts[1])?;
        cfg.pack(&mut c_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }
    let mut j_dst = crate::cpi::writable_data(&mut accounts[2])?;
    job.pack(&mut j_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

/// Return the recorded principal to the original user. Preserve the slashing verdict.
#[inline(never)]
fn handle_refund_slashed_job(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let id_bytes: [u8; 8] = body
        .try_into()
        .map_err(|_| err(DreggError::InvalidInstruction))?;
    if accounts.len() != 2 && accounts.len() != 6 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut job = load_job(&accounts[1], program_id)?;
    if job.job_id != u64::from_le_bytes(id_bytes)
        || job.status != JobStatus::Slashed as u8
        || job.escrow_amount == 0
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if !accounts[0].is_signer() || accounts[0].address().as_array() != &job.user {
        return Err(err(DreggError::Unauthorized));
    }
    if job.payment_mint == NATIVE_SOL_MINT {
        if accounts.len() != 2 {
            return Err(err(DreggError::InvalidInstruction));
        }
        transfer_pda_lamports_indexed(accounts, 1, 0, job.escrow_amount)?;
    } else {
        if accounts.len() != 6 || accounts[4].address().as_array() != &job.payment_mint {
            return Err(err(DreggError::MintMismatch));
        }
        check_bump(
            &accounts[2],
            program_id,
            &[seeds::JOB_ESCROW, &id_bytes],
            job.escrow_bump,
        )?;
        verify_token_account(
            &accounts[2],
            accounts[5].address(),
            &job.payment_mint,
            accounts[1].address().as_array(),
        )?;
        verify_token_account(
            &accounts[3],
            accounts[5].address(),
            &job.payment_mint,
            &job.user,
        )?;
        let bump = [job.bump];
        let seeds = [
            Seed::from(seeds::JOB),
            Seed::from(&id_bytes),
            Seed::from(&bump),
        ];
        token_transfer_checked(
            &accounts[5],
            &accounts[2],
            &accounts[4],
            &accounts[3],
            &accounts[1],
            job.escrow_amount,
            job.payment_decimals,
            &[Signer::from(&seeds)],
        )?;
    }
    job.escrow_amount = 0;
    job.pack(&mut crate::cpi::writable_data(&mut accounts[1])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

#[inline(never)]
fn handle_settle_job(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 12 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body.try_into().unwrap());

    let cfg = load_config(&accounts[0], program_id)?;
    let model = load_model(&accounts[1], program_id)?;
    let mut job = load_job(&accounts[2], program_id)?;
    if job.job_id != job_id
        || job.model_id != model.model_id
        || job.status != JobStatus::Responded as u8
    {
        return Err(err(DreggError::InvalidJobStatus));
    }

    let mode = JobMode::from_u8(job.mode).ok_or(err(DreggError::InvalidAccountData))?;
    let clock = Clock::get()?;
    match mode {
        JobMode::Optimistic => {
            let ready = job
                .response_slot
                .checked_add(cfg.challenge_window_slots)
                .ok_or(err(DreggError::ArithmeticOverflow))?;
            if clock.slot < ready {
                return Err(err(DreggError::ChallengeWindowActive));
            }
        }
        JobMode::EagerPqVfhe => {
            if job.vfhe_verified == 0 {
                return Err(err(DreggError::VfheNotVerified));
            }
        }
    }

    let is_dregg = job.payment_mint == cfg.dregg_mint;
    let split = compute_settlement_split(
        job.escrow_amount,
        is_dregg,
        cfg.custodian_bps,
        cfg.treasury_bps,
        model.royalty_bps,
    )
    .ok_or(err(DreggError::ArithmeticOverflow))?;

    let mut bonds = [
        load_bond(&accounts[9], program_id)?,
        load_bond(&accounts[10], program_id)?,
        load_bond(&accounts[11], program_id)?,
    ];
    for i in 0..3 {
        if bonds[i].operator != job.committee[i] {
            return Err(err(DreggError::NotCommitteeMember));
        }
    }

    if job.payment_mint == NATIVE_SOL_MINT {
        if accounts[3].address().as_ref() != job.gpu_worker {
            return Err(err(DreggError::Unauthorized));
        }
        if split.treasury_payout > 0 && accounts[7].address().as_ref() != cfg.builder_treasury {
            return Err(err(DreggError::Unauthorized));
        }
        if split.creator_royalty > 0
            && accounts[8].address().as_ref() != model.creator_royalty_pubkey
        {
            return Err(err(DreggError::Unauthorized));
        }
        for i in 0..3 {
            if accounts[4 + i].address().as_ref() != job.committee[i] {
                return Err(err(DreggError::Unauthorized));
            }
        }
        transfer_pda_lamports_indexed(accounts, 2, 3, split.gpu_payout)?;
        for i in 0..3 {
            transfer_pda_lamports_indexed(accounts, 2, 4 + i, split.custodian_payouts[i])?;
        }
        transfer_pda_lamports_indexed(accounts, 2, 7, split.treasury_payout)?;
        transfer_pda_lamports_indexed(accounts, 2, 8, split.creator_royalty)?;
    } else {
        if accounts.len() < 15 {
            return Err(ProgramError::NotEnoughAccountKeys);
        }
        if !is_valid_token_program(accounts[14].address()) {
            return Err(ProgramError::IncorrectProgramId);
        }
        if accounts[13].address().as_ref() != job.payment_mint {
            return Err(err(DreggError::MintMismatch));
        }
        let id_bytes = job_id.to_le_bytes();
        check_bump(
            &accounts[12], program_id,
            &[seeds::JOB_ESCROW, &id_bytes],
            job.escrow_bump,
        )?;
        verify_token_account(
            &accounts[3],
            accounts[14].address(),
            &job.payment_mint,
            &job.gpu_worker,
        )?;
        if split.treasury_payout > 0 {
            verify_token_account(
                &accounts[7],
                accounts[14].address(),
                &job.payment_mint,
                &cfg.builder_treasury,
            )?;
        }
        if split.creator_royalty > 0 {
            verify_token_account(
                &accounts[8],
                accounts[14].address(),
                &job.payment_mint,
                &model.creator_royalty_pubkey,
            )?;
        }
        for i in 0..3 {
            if is_dregg && bonds[i].auto_compound != 0 {
                if accounts[4 + i].address().as_ref() != bonds[i].vault {
                    return Err(err(DreggError::Unauthorized));
                }
            } else {
                verify_token_account(
                    &accounts[4 + i],
                    accounts[14].address(),
                    &job.payment_mint,
                    &job.committee[i],
                )?;
            }
        }

        let job_bump_s = [job.bump];
        let job_seeds = [
            Seed::from(seeds::JOB),
            Seed::from(&id_bytes),
            Seed::from(&job_bump_s),
        ];
        let signers = [Signer::from(&job_seeds)];
        token_transfer_checked(
            &accounts[14],
            &accounts[12],
            &accounts[13],
            &accounts[3],
            &accounts[2],
            split.gpu_payout,
            job.payment_decimals,
            &signers,
        )?;
        for i in 0..3 {
            token_transfer_checked(
                &accounts[14],
                &accounts[12],
                &accounts[13],
                &accounts[4 + i],
                &accounts[2],
                split.custodian_payouts[i],
                job.payment_decimals,
                &signers,
            )?;
            if is_dregg && bonds[i].auto_compound != 0 {
                bonds[i].bonded_amount = bonds[i]
                    .bonded_amount
                    .checked_add(split.custodian_payouts[i])
                    .ok_or(err(DreggError::ArithmeticOverflow))?;
            }
        }
        token_transfer_checked(
            &accounts[14],
            &accounts[12],
            &accounts[13],
            &accounts[7],
            &accounts[2],
            split.treasury_payout,
            job.payment_decimals,
            &signers,
        )?;
        token_transfer_checked(
            &accounts[14],
            &accounts[12],
            &accounts[13],
            &accounts[8],
            &accounts[2],
            split.creator_royalty,
            job.payment_decimals,
            &signers,
        )?;
    }

    for i in 0..3 {
        bonds[i].epochs_clean = bonds[i].epochs_clean.saturating_add(1);
        bonds[i].reputation_weight = compute_reputation_weight(
            bonds[i].bonded_amount,
            cfg.max_bond_cap,
            bonds[i].epochs_clean,
        );
        let mut dst = crate::cpi::writable_data(&mut accounts[9 + i])?;
        bonds[i]
            .pack(&mut dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    job.status = JobStatus::Settled as u8;
    let mut j_dst = crate::cpi::writable_data(&mut accounts[2])?;
    job.pack(&mut j_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_init_proof_buffer(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 4 || body.len() != 13 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body[0..8].try_into().unwrap());
    let proof_kind = body[8];
    let _ = ProofKind::from_u8(proof_kind).ok_or(err(DreggError::InvalidInstruction))?;
    let total_len = u32::from_le_bytes(body[9..13].try_into().unwrap()) as usize;
    if total_len == 0 || total_len > MAX_PROOF_BUFFER {
        return Err(err(DreggError::ProofBufferOverflow));
    }

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if load_job(&accounts[1], program_id)?.job_id != job_id {
        return Err(err(DreggError::InvalidPda));
    }
    if accounts[2].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let id_bytes = job_id.to_le_bytes();
    let up_pk = *accounts[0].address().as_array();
    let bump = verify_pda(
        accounts[2].address(),
        &[seeds::PROOF_BUF, &id_bytes, &up_pk],
        program_id,
    )?;

    let init_space = (ProofBufferHeader::HEADER_LEN + total_len).min(MAX_CPI_ALLOC_PER_IX);
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[2],
        init_space,
        program_id,
        &[
            Seed::from(seeds::PROOF_BUF),
            Seed::from(&id_bytes),
            Seed::from(&up_pk[..]),
            Seed::from(&bump_s),
        ],
    )?;

    let hdr = ProofBufferHeader {
        job_id,
        uploader: up_pk,
        proof_kind,
        total_len: total_len as u32,
        written_len: 0,
        bump,
        frozen: 0,
    };
    let mut dst = crate::cpi::writable_data(&mut accounts[2])?;
    hdr.pack(&mut dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_append_proof_chunk(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 3 || body.len() < 12 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body[0..8].try_into().unwrap());
    let offset = u32::from_le_bytes(body[8..12].try_into().unwrap()) as usize;
    let chunk = &body[12..];
    if chunk.is_empty() || chunk.len() > MAX_PROOF_CHUNK {
        return Err(err(DreggError::InvalidPayloadLength));
    }

    let (head, rest) = accounts.split_at_mut(1);
    let uploader = &head[0];
    let buf_acc = &mut rest[0];
    if !uploader.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(buf_acc, program_id)?;

    let mut hdr = ProofBufferHeader::unpack(&buf_acc.try_borrow()?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(
        buf_acc,
        program_id,
        &[seeds::PROOF_BUF, &hdr.job_id.to_le_bytes(), &hdr.uploader],
        hdr.bump,
    )?;
    if hdr.job_id != job_id || hdr.uploader != *uploader.address().as_array() {
        return Err(err(DreggError::Unauthorized));
    }
    if hdr.frozen != 0 {
        return Err(err(DreggError::ProofBufferFrozen));
    }
    if offset != hdr.written_len as usize || offset + chunk.len() > hdr.total_len as usize {
        return Err(err(DreggError::ProofBufferOverflow));
    }

    let needed = ProofBufferHeader::HEADER_LEN + offset + chunk.len();
    if needed > buf_acc.data_len() {
        let target_cap = (ProofBufferHeader::HEADER_LEN + hdr.total_len as usize)
            .min(buf_acc.data_len() + MAX_CPI_ALLOC_PER_IX);
        ensure_account_size(uploader, buf_acc, target_cap)?;
    }

    let mut dst = crate::cpi::writable_data(buf_acc)?;
    let start = ProofBufferHeader::HEADER_LEN + offset;
    dst[start..start + chunk.len()].copy_from_slice(chunk);
    hdr.written_len = (offset + chunk.len()) as u32;
    hdr.pack(&mut dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

// An optional 32-byte trailer is appended only when a complete upload freezes.
// The native hash binds the original transcript commitment and the actual bytes.
fn frozen_payload_tag(root: &[u8; 32], commitment: &[u8; 32], payload: &[u8]) -> [u8; 32] {
    solana_sha256_hasher::hashv(&[b"dreggference/frozen-proof/v1", root, commitment, payload])
        .to_bytes()
}

#[inline(never)]
fn handle_verify_ring71_step(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 5 || body.len() != 9 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body[0..8].try_into().unwrap());
    let work_budget = (body[8] as usize).max(1);

    let (s0, rest1) = accounts.split_at_mut(1);
    let uploader = &s0[0];
    let (s1, rest2) = rest1.split_at_mut(1);
    let job_acc = &mut s1[0];
    let (s2, rest3) = rest2.split_at_mut(1);
    let buf_acc = &mut s2[0];
    let state_acc = &mut rest3[0];

    if !uploader.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(buf_acc, program_id)?;

    let mut job = load_job(job_acc, program_id)?;
    if job.job_id != job_id
        || job.mode != JobMode::EagerPqVfhe as u8
        || job.status != JobStatus::Responded as u8
        || job.vfhe_verified != 0
    {
        return Err(err(DreggError::InvalidJobStatus));
    }

    let up_pk = *uploader.address().as_array();
    let buf_data = buf_acc.try_borrow()?;
    let mut buf_hdr =
        ProofBufferHeader::unpack(&buf_data).ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(
        buf_acc,
        program_id,
        &[
            seeds::PROOF_BUF,
            &buf_hdr.job_id.to_le_bytes(),
            &buf_hdr.uploader,
        ],
        buf_hdr.bump,
    )?;
    if buf_hdr.job_id != job_id
        || buf_hdr.uploader != up_pk
        || buf_hdr.proof_kind != ProofKind::Ring71OuterLab as u8
    {
        return Err(err(DreggError::Unauthorized));
    }
    if buf_hdr.written_len != buf_hdr.total_len {
        return Err(err(DreggError::ProofBufferIncomplete));
    }
    let payload_end = ProofBufferHeader::HEADER_LEN + buf_hdr.total_len as usize;
    if buf_data.len() < payload_end {
        return Err(err(DreggError::InvalidAccountData));
    }
    let payload = &buf_data[ProofBufferHeader::HEADER_LEN..payload_end];

    // A sealed checkpoint binds the originally accepted job root in its native
    // payload tag. Legacy buffers and new uploads still check the full statement.
    if buf_data.len() == payload_end
        && outer_lab_statement_digest(payload) != Some(job.settled_root)
    {
        return Err(err(DreggError::Ring71VerifyFailed));
    }

    let id_bytes = job_id.to_le_bytes();
    let st_bump = verify_pda(
        state_acc.address(),
        &[seeds::VERIFY_STATE, &id_bytes, &up_pk],
        program_id,
    )?;

    let (mut state, cur_digest, new_tag) = if state_acc.data_len() == 0 {
        if buf_hdr.frozen != 0 || buf_data.len() != payload_end {
            return Err(err(DreggError::InvalidAccountData));
        }
        let digest = compute_proof_buffer_digest(job_id, buf_hdr.proof_kind, payload);
        let st =
            OuterLabVerifyState::init(payload).map_err(|_| err(DreggError::Ring71VerifyFailed))?;
        (
            st,
            digest,
            Some(frozen_payload_tag(&job.settled_root, &digest, payload)),
        )
    } else {
        require_program_owned(state_acc, program_id)?;
        let st_data = state_acc.try_borrow()?;
        let st_hdr =
            VerifyStateHeader::unpack(&st_data).ok_or(err(DreggError::InvalidAccountData))?;
        if st_hdr.bump != st_bump {
            return Err(err(DreggError::InvalidPda));
        }
        if st_hdr.job_id != job_id || st_hdr.uploader != up_pk {
            return Err(err(DreggError::Unauthorized));
        }
        if st_hdr.verified != 0 {
            return Err(err(DreggError::InvalidJobStatus));
        }
        let bound = match &buf_data[payload_end..] {
            // Checkpoints created before the trailer was introduced.
            [] => {
                st_hdr.buffer_digest
                    == compute_proof_buffer_digest(job_id, buf_hdr.proof_kind, payload)
            }
            tag if tag.len() == 32 => {
                tag == frozen_payload_tag(&job.settled_root, &st_hdr.buffer_digest, payload)
            }
            _ => false,
        };
        if buf_hdr.frozen != 1 || !bound {
            return Err(err(DreggError::Ring71VerifyFailed));
        }
        let end = VerifyStateHeader::HEADER_LEN + st_hdr.state_len as usize;
        if st_data.len() < end {
            return Err(err(DreggError::InvalidAccountData));
        }
        let st = OuterLabVerifyState::from_bytes(&st_data[VerifyStateHeader::HEADER_LEN..end])
            .map_err(|_| err(DreggError::Ring71VerifyFailed))?;
        (st, st_hdr.buffer_digest, None)
    };

    let done = state
        .step(payload, work_budget)
        .map_err(|_| err(DreggError::Ring71VerifyFailed))?;
    drop(buf_data);

    if let Some(tag) = new_tag {
        buf_hdr.frozen = 1;
        ensure_account_size(uploader, buf_acc, payload_end + tag.len())?;
        let mut buf_dst = crate::cpi::writable_data(buf_acc)?;
        buf_dst[payload_end..].copy_from_slice(&tag);
        buf_hdr
            .pack(&mut buf_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    let encoded = state.to_bytes();
    let needed = VerifyStateHeader::HEADER_LEN + encoded.len();
    if new_tag.is_some() {
        let bump_s = [st_bump];
        create_pda_account(
            uploader,
            state_acc,
            needed,
            program_id,
            &[
                Seed::from(seeds::VERIFY_STATE),
                Seed::from(&id_bytes),
                Seed::from(&up_pk[..]),
                Seed::from(&bump_s),
            ],
        )?;
    } else {
        ensure_account_size(uploader, state_acc, needed)?;
    }

    {
        let st_hdr = VerifyStateHeader {
            job_id,
            uploader: up_pk,
            verified: if done { 1 } else { 0 },
            state_len: encoded.len() as u32,
            bump: st_bump,
            buffer_digest: cur_digest,
        };
        let mut st_dst = crate::cpi::writable_data(state_acc)?;
        st_hdr
            .pack(&mut st_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
        st_dst[VerifyStateHeader::HEADER_LEN..VerifyStateHeader::HEADER_LEN + encoded.len()]
            .copy_from_slice(&encoded);
    }

    if done {
        job.vfhe_verified = 1;
        let mut j_dst = crate::cpi::writable_data(job_acc)?;
        job.pack(&mut j_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }
    Ok(())
}

#[inline(never)]
fn handle_close_proof_buffer(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 3 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body.try_into().unwrap());
    let id_bytes = job_id.to_le_bytes();
    let (s0, rest) = accounts.split_at_mut(1);
    let uploader = &mut s0[0];
    if !uploader.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let up_pk = *uploader.address().as_array();

    let (s1, rest2) = rest.split_at_mut(1);
    let buf_acc = &mut s1[0];
    let state_acc = &mut rest2[0];
    let _ = verify_pda(
        buf_acc.address(),
        &[seeds::PROOF_BUF, &id_bytes, &up_pk],
        program_id,
    )?;
    let _ = verify_pda(
        state_acc.address(),
        &[seeds::VERIFY_STATE, &id_bytes, &up_pk],
        program_id,
    )?;

    require_program_owned(buf_acc, program_id)?;
    {
        let hdr = ProofBufferHeader::unpack(&buf_acc.try_borrow()?)
            .ok_or(err(DreggError::InvalidAccountData))?;
        check_bump(
            buf_acc,
            program_id,
            &[seeds::PROOF_BUF, &hdr.job_id.to_le_bytes(), &hdr.uploader],
            hdr.bump,
        )?;
        if hdr.job_id != job_id || hdr.uploader != up_pk {
            return Err(err(DreggError::Unauthorized));
        }
    }
    close_pda_account(buf_acc, uploader)?;

    if state_acc.data_len() > 0 {
        require_program_owned(state_acc, program_id)?;
        {
            let hdr = VerifyStateHeader::unpack(&state_acc.try_borrow()?)
                .ok_or(err(DreggError::InvalidAccountData))?;
        check_bump(state_acc, program_id, &[seeds::VERIFY_STATE, &hdr.job_id.to_le_bytes(), &hdr.uploader], hdr.bump)?;
            if hdr.job_id != job_id || hdr.uploader != up_pk {
                return Err(err(DreggError::Unauthorized));
            }
        }
        close_pda_account(state_acc, uploader)?;
    }
    Ok(())
}

#[inline(never)]
fn handle_challenge_erasure(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 3 || body.len() != 8 + 32 + 8 + 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body[0..8].try_into().unwrap());
    let target_operator: [u8; 32] = body[8..40].try_into().unwrap();
    let realm = u64::from_le_bytes(body[40..48].try_into().unwrap());
    let target_episode = u64::from_le_bytes(body[48..56].try_into().unwrap());

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let cfg = load_config(&accounts[1], program_id)?;
    let challenger_pk = *accounts[0].address().as_array();
    let mut job = load_job(&accounts[2], program_id)?;
    if job.job_id != job_id
        || job.mode != JobMode::Optimistic as u8
        || job.status != JobStatus::Responded as u8
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if challenger_pk != job.user {
        return Err(err(DreggError::Unauthorized));
    }
    if job.erasure_challenger != [0u8; 32] {
        return Err(err(DreggError::ChallengeAlreadyOpen));
    }
    if !job.committee.contains(&target_operator) {
        return Err(err(DreggError::NotCommitteeMember));
    }

    let clock = Clock::get()?;
    let challenge_deadline = job
        .response_slot
        .checked_add(cfg.challenge_window_slots)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if clock.slot >= challenge_deadline {
        return Err(err(DreggError::ChallengeWindowExpired));
    }

    job.status = JobStatus::Challenged as u8;
    job.erasure_challenger = challenger_pk;
    job.erasure_target_operator = target_operator;
    job.erasure_challenge_slot = clock.slot;
    job.erasure_realm = realm;
    job.erasure_target_episode = target_episode;
    job.erasure_resolved = 0;

    let mut dst = crate::cpi::writable_data(&mut accounts[2])?;
    job.pack(&mut dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_submit_erasure_receipt(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 3 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body[0..8].try_into().unwrap());

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(&accounts[2], program_id)?;

    let submitter_pk = *accounts[0].address().as_array();
    let mut job = load_job(&accounts[1], program_id)?;
    if job.job_id != job_id
        || job.status != JobStatus::Challenged as u8
        || job.erasure_resolved != 0
    {
        return Err(err(DreggError::NoActiveChallenge));
    }

    let receipt = {
        let buf_data = accounts[2].try_borrow()?;
        let hdr =
            ProofBufferHeader::unpack(&buf_data).ok_or(err(DreggError::InvalidAccountData))?;
        check_bump(
            &accounts[2],
            program_id,
            &[seeds::PROOF_BUF, &hdr.job_id.to_le_bytes(), &hdr.uploader],
            hdr.bump,
        )?;
        if hdr.job_id != job_id
            || hdr.uploader != submitter_pk
            || hdr.proof_kind != ProofKind::ErasureReceipt as u8
        {
            return Err(err(DreggError::Unauthorized));
        }
        if hdr.written_len != hdr.total_len {
            return Err(err(DreggError::ProofBufferIncomplete));
        }
        if hdr.total_len as usize != ERASURE_RECEIPT_BYTES {
            return Err(err(DreggError::InvalidErasureReceipt));
        }
        let end = ProofBufferHeader::HEADER_LEN + ERASURE_RECEIPT_BYTES;
        if buf_data.len() < end {
            return Err(err(DreggError::InvalidAccountData));
        }
        ErasureReceipt::from_bytes_box(&buf_data[ProofBufferHeader::HEADER_LEN..end])
            .map_err(|_| err(DreggError::InvalidErasureReceipt))?
    };

    if settled_commits_root(&receipt.prev_commits) != job.settled_root {
        return Err(err(DreggError::InvalidErasureReceipt));
    }
    if receipt.realm != job.erasure_realm || receipt.target != job.erasure_target_episode {
        return Err(err(DreggError::InvalidErasureReceipt));
    }
    // Accept EITHER Solana's native Ed25519SigVerify precompile (`accounts[3] == Instructions` sysvar,
    // ~25k CU on live clusters) OR standalone in-SBF strict Ed25519 verification (`accounts.len() == 3`,
    // zero precompile dependency for in-process `LiteSVM::new()`).
    if accounts.len() >= 4 {
        receipt
            .verify_chained(&receipt.prev_commits)
            .map_err(|_| err(DreggError::InvalidErasureReceipt))?;
        if job.committee.contains(&[0u8; 32])
            || job.committee[0] == job.committee[1]
            || job.committee[1] == job.committee[2]
            || job.committee[0] == job.committee[2]
            || receipt.custodian_pks != job.committee
        {
            return Err(err(DreggError::InvalidErasureReceipt));
        }
        let expected_msg = receipt.attestation_digest();
        let attested_ok = {
            let ixs_sysvar = Instructions::try_from(&accounts[3])?;
            let cur_idx = ixs_sysvar.load_current_index() as usize;
            let total_ixs = ixs_sysvar.num_instructions();
            let mut found = false;
            for idx in 0..total_ixs {
                if idx == cur_idx {
                    continue;
                }
                let intro = ixs_sysvar.load_instruction_at(idx)?;
                if intro.get_program_id().as_array() == &ED25519_PROGRAM_ID
                    && verify_ed25519_batch3_ix_data(
                        intro.get_instruction_data(),
                        &job.committee,
                        &expected_msg,
                        &receipt.signatures,
                    )
                {
                    found = true;
                    break;
                }
            }
            found
        };
        if !attested_ok {
            return Err(err(DreggError::InvalidErasureReceipt));
        }
    } else {
        receipt
            .verify(&job.committee, &receipt.prev_commits)
            .map_err(|_| err(DreggError::InvalidErasureReceipt))?;
    }

    job.settled_root = settled_commits_root(&receipt.commits);
    job.erasure_resolved = 1;
    job.status = JobStatus::Responded as u8;
    let mut dst = crate::cpi::writable_data(&mut accounts[1])?;
    job.pack(&mut dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

/// Shared slashing routine operating directly on indexed accounts slice so borrows stay disjoint.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn slash_operator_bond_indexed(
    program_id: &Address,
    accounts: &mut [AccountView],
    challenger_idx: usize,
    config_idx: usize,
    registry_idx: usize,
    offender_bond_idx: usize,
    offender_vault_idx: usize,
    challenger_dregg_idx: usize,
    treasury_dregg_idx: usize,
    dregg_mint_idx: usize,
    token_2022_idx: usize,
    expected_offender: &[u8; 32],
) -> ProgramResult {
    require_program_owned(&accounts[registry_idx], program_id)?;
    if !is_token_2022_program(accounts[token_2022_idx].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let mut cfg = load_config(&accounts[config_idx], program_id)?;
    if accounts[dregg_mint_idx].address().as_ref() != &cfg.dregg_mint {
        return Err(err(DreggError::MintMismatch));
    }
    let challenger_pk = *accounts[challenger_idx].address().as_array();
    let tok_prog_addr = *accounts[token_2022_idx].address();
    verify_token_account(
        &accounts[challenger_dregg_idx],
        &tok_prog_addr,
        &cfg.dregg_mint,
        &challenger_pk,
    )?;
    verify_token_account(
        &accounts[treasury_dregg_idx],
        &tok_prog_addr,
        &cfg.dregg_mint,
        &cfg.builder_treasury,
    )?;

    let mut bond = load_bond(&accounts[offender_bond_idx], program_id)?;
    if &bond.operator != expected_offender
        || bond.vault != *accounts[offender_vault_idx].address().as_array()
    {
        return Err(err(DreggError::Unauthorized));
    }

    let total_at_risk = bond
        .bonded_amount
        .checked_add(bond.unbonding_amount)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if total_at_risk == 0 {
        return Err(err(DreggError::InsufficientBond));
    }
    let slash_total =
        ((total_at_risk as u128) * (cfg.slash_bps as u128) / (BPS_DENOM as u128)) as u64;
    let challenger_bounty = slash_total / 2;
    let treasury_cut = slash_total - challenger_bounty;

    let bump_s = [bond.bump];
    let signer_seeds = [
        Seed::from(seeds::OPERATOR),
        Seed::from(&bond.operator[..]),
        Seed::from(&bump_s),
    ];
    let signers = [Signer::from(&signer_seeds)];
    token_transfer_checked(
        &accounts[token_2022_idx],
        &accounts[offender_vault_idx],
        &accounts[dregg_mint_idx],
        &accounts[challenger_dregg_idx],
        &accounts[offender_bond_idx],
        challenger_bounty,
        cfg.dregg_decimals,
        &signers,
    )?;
    token_transfer_checked(
        &accounts[token_2022_idx],
        &accounts[offender_vault_idx],
        &accounts[dregg_mint_idx],
        &accounts[treasury_dregg_idx],
        &accounts[offender_bond_idx],
        treasury_cut,
        cfg.dregg_decimals,
        &signers,
    )?;

    let from_bonded = slash_total.min(bond.bonded_amount);
    bond.bonded_amount -= from_bonded;
    bond.unbonding_amount = bond.unbonding_amount.saturating_sub(slash_total - from_bonded);
    if bond.unbonding_amount == 0 {
        bond.unbond_ready_slot = 0;
    }
    bond.epochs_clean = 0;
    bond.slashed_count = bond.slashed_count.saturating_add(1);
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);
    if bond.bonded_amount < cfg.min_operator_bond {
        bond.active = 0;
        let mut reg = load_registry(&accounts[registry_idx], program_id)?;
        reg.remove(&bond.operator);
        cfg.active_operator_count = reg.count;
        {
            let mut reg_dst = crate::cpi::writable_data(&mut accounts[registry_idx])?;
            reg.pack(&mut reg_dst)
                .ok_or(err(DreggError::InvalidAccountData))?;
        }
        {
            let mut cfg_dst = crate::cpi::writable_data(&mut accounts[config_idx])?;
            cfg.pack(&mut cfg_dst)
                .ok_or(err(DreggError::InvalidAccountData))?;
        }
    }

    let mut b_dst = crate::cpi::writable_data(&mut accounts[offender_bond_idx])?;
    bond.pack(&mut b_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_slash_erasure_timeout(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 10 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body.try_into().unwrap());
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let cfg = load_config(&accounts[1], program_id)?;
    let mut job = load_job(&accounts[3], program_id)?;
    if job.job_id != job_id
        || job.status != JobStatus::Challenged as u8
        || job.erasure_resolved != 0
    {
        return Err(err(DreggError::NoActiveChallenge));
    }
    if job.erasure_challenger != *accounts[0].address().as_array() {
        return Err(err(DreggError::Unauthorized));
    }

    let clock = Clock::get()?;
    let deadline = job
        .erasure_challenge_slot
        .checked_add(cfg.erasure_window_slots)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if clock.slot < deadline {
        return Err(err(DreggError::ErasureWindowNotExpired));
    }

    let target_op = job.erasure_target_operator;
    slash_operator_bond_indexed(
        program_id,
        accounts,
        0,
        1,
        2,
        4,
        5,
        6,
        7,
        8,
        9,
        &target_op,
    )?;

    job.status = JobStatus::Slashed as u8;
    let mut j_dst = crate::cpi::writable_data(&mut accounts[3])?;
    job.pack(&mut j_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_dispute_winning_tile(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 6 || body.len() != 40 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body[0..8].try_into().unwrap());
    let offender_pk: [u8; 32] = body[8..40].try_into().unwrap();

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(&accounts[1], program_id)?;
    require_program_owned(&accounts[2], program_id)?;
    require_program_owned(&accounts[5], program_id)?;

    let submitter_pk = *accounts[0].address().as_array();
    let model = load_model(&accounts[3], program_id)?;
    let mut job = load_job(&accounts[4], program_id)?;
    if job.job_id != job_id
        || job.model_id != model.model_id
        || (job.status != JobStatus::Responded as u8 && job.status != JobStatus::Challenged as u8)
    {
        return Err(err(DreggError::InvalidJobStatus));
    }

    let bundle = {
        let buf_data = accounts[5].try_borrow()?;
        let hdr =
            ProofBufferHeader::unpack(&buf_data).ok_or(err(DreggError::InvalidAccountData))?;
        check_bump(
            &accounts[5],
            program_id,
            &[seeds::PROOF_BUF, &hdr.job_id.to_le_bytes(), &hdr.uploader],
            hdr.bump,
        )?;
        if hdr.job_id != job_id
            || hdr.uploader != submitter_pk
            || hdr.proof_kind != ProofKind::WinningTileDispute as u8
        {
            return Err(err(DreggError::Unauthorized));
        }
        if hdr.written_len != hdr.total_len {
            return Err(err(DreggError::ProofBufferIncomplete));
        }
        let end = ProofBufferHeader::HEADER_LEN + hdr.total_len as usize;
        TileDisputeBundle::from_bytes(buf_data.get(ProofBufferHeader::HEADER_LEN..end).ok_or(err(DreggError::InvalidAccountData))?)
            .ok_or(err(DreggError::TileDisputeFailed))?
    };

    if bundle.dims.m != model.dim_m as usize
        || bundle.dims.k != model.dim_k as usize
        || bundle.dims.n != model.dim_n as usize
        || bundle.dims.r != model.dim_r as usize
    {
        return Err(err(DreggError::TileDisputeFailed));
    }

    let primes: Vec<Prime> = (0..bundle.num_primes as usize)
        .map(|i| Prime::new(PRIMES18[i]))
        .collect();

    match &bundle.opening {
        TileOpeningKind::Registered(wo) => {
            let pf = bundle
                .proof
                .as_ref()
                .ok_or(err(DreggError::TileDisputeFailed))?;
            let ok = verify_winning_tile_registered(
                &bundle.header,
                &bundle.dims,
                &primes,
                pf,
                bundle.digest_mode,
                bundle.target,
                &model.ptq1_merkle_root,
                wo,
            );
            if !ok {
                return Err(err(DreggError::TileDisputeFailed));
            }
            Ok(())
        }
        TileOpeningKind::Ptq1(po) => {
            let pf = bundle
                .proof
                .as_ref()
                .ok_or(err(DreggError::TileDisputeFailed))?;
            let ok = verify_winning_tile_ptq1(
                &bundle.header,
                &bundle.dims,
                &primes,
                pf,
                bundle.digest_mode,
                bundle.target,
                &model.ptq1_merkle_root,
                po,
            );
            if !ok {
                return Err(err(DreggError::TileDisputeFailed));
            }
            Ok(())
        }
        TileOpeningKind::InadmissiblePtq1Block {
            prime_idx,
            bl,
            bj,
            off_diag_idx,
            opening,
        } => {
            if accounts.len() < 12 {
                return Err(ProgramError::NotEnoughAccountKeys);
            }
            if job.responder == [0u8; 32] || offender_pk != job.responder {
                return Err(err(DreggError::Unauthorized));
            }
            if !job.committee.contains(&offender_pk) {
                return Err(err(DreggError::NotCommitteeMember));
            }
            if bundle.dims.r != TILE
                || bundle.dims.k % TILE != 0
                || bundle.dims.n % TILE != 0
                || (*bl as usize) >= bundle.dims.k / TILE
                || (*bj as usize) >= bundle.dims.n / TILE
                || opening.blocks.len() != TILE * 28
                || opening.q.len() != TILE
                || (*prime_idx as usize) >= primes.len()
            {
                return Err(err(DreggError::TileDisputeFailed));
            }
            let leaf = ptq1_block_leaf_hash(*bl as usize, *bj as usize, &opening.blocks, &opening.q);
            let idx = (*bl as usize) * (bundle.dims.n / TILE) + (*bj as usize);
            if !merkle_verify(&model.ptq1_merkle_root, leaf, idx, &opening.path) {
                return Err(err(DreggError::TileDisputeFailed));
            }
            let f = primes[*prime_idx as usize];
            if !ptq1_inadmissible_minor(&opening.blocks, &opening.q, &f, *off_diag_idx) {
                return Err(err(DreggError::TileDisputeFailed));
            }
            slash_operator_bond_indexed(
                program_id,
                accounts,
                0,
                1,
                2,
                6,
                7,
                8,
                9,
                10,
                11,
                &offender_pk,
            )?;
            job.status = JobStatus::Slashed as u8;
            let mut j_dst = crate::cpi::writable_data(&mut accounts[4])?;
            job.pack(&mut j_dst)
                .ok_or(err(DreggError::InvalidAccountData))?;
            Ok(())
        }
    }
}

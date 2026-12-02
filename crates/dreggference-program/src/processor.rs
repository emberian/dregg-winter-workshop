// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction processor for `dreggference-program`.

use alloc::vec::Vec;
use pinocchio::Resize;

use dreggference_wire::erasure::{settled_commits_root, ErasureReceipt, ERASURE_RECEIPT_BYTES};
use dreggference_wire::outer_lab::{outer_lab_statement_digest, OuterLabVerifyState};
use dreggference_wire::pouw::{
    merkle_verify, ptq1_block_leaf_hash, ptq1_inadmissible_minor, verify_winning_tile_ptq1,
    verify_winning_tile_registered, Prime, TileDisputeBundle, TileOpeningKind, PRIMES18, TILE,
};
use dreggference_wire::protocol::{
    compute_proof_buffer_digest, compute_reputation_weight, compute_settlement_split, ix,
    response_digest, seeds, select_committee, verify_ed25519_batch3_ix_data, BondOperatorArgs,
    DreggError, InitConfigArgs, JobMode, JobStatus, ModelRecord, OperatorBond, OperatorRegistry,
    PostResponseArgs, PromptJob, ProofBufferHeader, ProofKind, ProtocolConfig, RegisterModelArgs,
    SubmitPromptArgs, VerifyStateHeader, BPS_DENOM, COLUMN_BOND_LAMPORTS, COLUMN_REVIEW_SLOTS,
    COMMITTEE_DELAY_SLOTS, ED25519_PROGRAM_ID, JOB_EXPIRY_SLOTS, LOADER_ID, MAX_PROOF_BUFFER,
    MAX_PROOF_CHUNK, NATIVE_SOL_MINT, SLOT_HASHES_ID,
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
        ix::APPEND_PROOF_CHUNK | ix::MIGRATE_ACCOUNT => Some(2),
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
        ix::MIGRATE_ACCOUNT => migrate_account(program_id, accounts, body),
        ix::INIT_CONFIG => handle_init_config(program_id, accounts, body),
        ix::REGISTER_MODEL => handle_register_model(program_id, accounts, body),
        ix::BOND_OPERATOR => handle_bond_operator(program_id, accounts, body),
        ix::REQUEST_UNBOND => handle_request_unbond(program_id, accounts, body),
        ix::WITHDRAW_UNBOND => handle_withdraw_unbond(program_id, accounts, body),
        ix::ADVANCE_OPERATOR_EPOCH => handle_advance_operator_epoch(program_id, accounts, body),
        ix::SUBMIT_PROMPT => handle_submit_prompt(program_id, accounts, body),
        ix::POST_RESPONSE => handle_post_response(program_id, accounts, body),
        ix::REFUND_SLASHED_JOB | ix::CANCEL_EXPIRED_JOB => {
            handle_refund_job(program_id, accounts, body, op == ix::CANCEL_EXPIRED_JOB)
        }
        ix::ASSIGN_COMMITTEE => handle_assign_committee(program_id, accounts, body),
        ix::ATTACH_PROMPT => handle_attach_prompt(program_id, accounts, body),
        ix::POST_LIVENESS => handle_post_liveness(program_id, accounts, body),
        ix::RELEASE_COLUMN_CASE => handle_release_case(program_id, accounts, body),
        ix::CLOSE_JOB => handle_close_job(program_id, accounts, body),
        ix::OPEN_COLUMN_CASE => handle_open_column_case(program_id, accounts, body),
        ix::SLASH_FROM_COL_DISPUTE => handle_col_verdict(program_id, accounts, body),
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

/// Migrate a pre-upgrade bond or job after its outstanding disputes have drained.
#[inline(never)]
fn migrate_account(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    use dreggference_wire::protocol::disc;
    let [payer, target, _system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !body.is_empty()
        || !payer.is_signer()
        || !payer.is_writable()
        || !target.is_writable()
        || payer.address() == target.address()
    {
        return Err(ProgramError::InvalidArgument);
    }
    require_program_owned(target, program)?;
    let size = target.data_len();
    let prior_job = PromptJob::LEN - 1;
    let old = target.try_borrow()?;
    let tag = old.get(..8).ok_or(ProgramError::InvalidAccountData)?;
    if tag == disc::OPERATOR || tag == disc::JOB {
        return Ok(());
    }
    let bond = tag == b"DRGOPBD2" && size == OperatorBond::LEN - 32;
    let job =
        tag == b"DRGJOB02" && (size == prior_job || size == prior_job + OperatorRegistry::LEN);
    if !bond && !job {
        return Err(ProgramError::InvalidAccountData);
    }
    drop(old);
    ensure_account_size(payer, target, size + if bond { 32 } else { 1 })?;
    {
        let mut dst = target.try_borrow_mut()?;
        if bond {
            dst[..8].copy_from_slice(&disc::OPERATOR);
            dst.copy_within(8..40, size);
        } else {
            dst.copy_within(prior_job..size, prior_job + 1);
            dst[..8].copy_from_slice(&disc::JOB);
            dst[prior_job] = if dst[57] == JobStatus::Slashed as u8 {
                7
            } else {
                0
            };
        }
    }
    if bond {
        if load_bond(target, program)?.active_challenges != 0 {
            return Err(err(DreggError::ChallengeAlreadyOpen));
        }
    } else {
        let job = load_job(target, program)?;
        if job.column_case != [0; 32]
            || job.status == JobStatus::Challenged as u8
            || job.status == JobStatus::Responded as u8
        {
            return Err(err(DreggError::InvalidJobStatus));
        }
    }
    Ok(())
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
    let loader = Address::new_from_array(LOADER_ID);
    let program_data = accounts.get(4).ok_or(ProgramError::NotEnoughAccountKeys)?;
    let (expected, _) = Address::find_program_address(&[program_id.as_ref()], &loader);
    let authorized = {
        let bytes = program_data.try_borrow()?;
        program_data.address() == &expected
            && program_data.owned_by(&loader)
            && bytes.get(..4) == Some(&3u32.to_le_bytes())
            && bytes.get(12) == Some(&1)
            && bytes.get(13..45) == Some(accounts[0].address().as_ref())
    };
    if !authorized {
        return Err(err(DreggError::Unauthorized));
    }
    let args = InitConfigArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let court = accounts.get(5).ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !court.executable()
        || court.address().as_array() != &args.col_dispute_program_id
        || args.col_dispute_program_id == [0; 32]
        || court.address() == program_id
    {
        return Err(ProgramError::IncorrectProgramId);
    }
    let total_bps =
        (args.gpu_bps as u64) + (args.custodian_bps as u64) + (args.treasury_bps as u64);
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

    let cfg = ProtocolConfig {
        authority,
        dregg_mint: args.dregg_mint,
        builder_treasury: args.builder_treasury,
        col_dispute_program_id: args.col_dispute_program_id,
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
        cfg.pack(&mut dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    let reg = OperatorRegistry::empty_box(reg_bump);
    {
        let mut dst = crate::cpi::writable_data(&mut accounts[2])?;
        reg.pack(&mut dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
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
    let cfg = load_config(&accounts[1], program_id)?;
    if accounts[0].address().as_array() != &cfg.authority {
        return Err(err(DreggError::Unauthorized));
    }
    if args.dim_m == 0
        || args.dim_k == 0
        || args.dim_n == 0
        || args.dim_r == 0
        || args.dim_k % args.dim_r != 0
        || args.dim_n % args.dim_r != 0
        || args.ptq1_merkle_root == [0; 32]
    {
        return Err(err(DreggError::InvalidInstruction));
    }
    if accounts[2].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let id_bytes = args.model_id.to_le_bytes();
    let bump = verify_pda(
        accounts[2].address(),
        &[seeds::MODEL, &id_bytes],
        program_id,
    )?;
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
    rec.pack(&mut dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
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
    let bond_bump = verify_pda(
        accounts[3].address(),
        &[seeds::OPERATOR, &op_pk],
        program_id,
    )?;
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
            active_challenges: 0,
            last_clean_epoch: Clock::get()?.epoch,
            last_custody_commit: op_pk,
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

    if bond.bonded_amount >= cfg.min_operator_bond
        && (bond.unbonding_amount == 0 || bond.active != 0)
    {
        if bond.active == 0 { bond.last_clean_epoch = Clock::get()?.epoch; }
        bond.active = 1;
        let mut reg = load_registry(&accounts[2], program_id)?;
        reg.insert(bond.operator, bond.reputation_weight)
            .map_err(err)?;
        cfg.active_operator_count = reg.count;
        let mut reg_dst = crate::cpi::writable_data(&mut accounts[2])?;
        reg.pack(&mut reg_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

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

    if bond.active != 0 && bond.bonded_amount >= cfg.min_operator_bond {
        update_registry_weight(&mut accounts[2], program_id, &bond)?;
    }
    if bond.bonded_amount < cfg.min_operator_bond {
        bond.active = 0;
        let mut reg = load_registry(&accounts[2], program_id)?;
        reg.remove(&bond.operator);
        cfg.active_operator_count = reg.count;
        let mut reg_dst = crate::cpi::writable_data(&mut accounts[2])?;
        reg.pack(&mut reg_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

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
    if bond.active_challenges > 0
        || clock.slot < bond.unbond_ready_slot
        || clock.slot < bond.locked_until_slot
    {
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
    if accounts.len() < 4 || body.len() != 8 {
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
    let epoch = Clock::get()?.epoch;
    if delta == 0
        || !matches!(bond.active, 1)
        || delta > epoch.saturating_sub(bond.last_clean_epoch)
    {
        return Err(ProgramError::InvalidArgument);
    }
    bond.last_clean_epoch = bond
        .last_clean_epoch
        .checked_add(delta)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    bond.epochs_clean = bond.epochs_clean.saturating_add(delta).min(15);
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);
    update_registry_weight(&mut accounts[3], program_id, &bond)?;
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
    let mode = JobMode::from_u8(args.mode).ok_or(err(DreggError::InvalidInstruction))?;
    if (mode == JobMode::EagerPqVfhe) != (args.escrow_amount == 0) {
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
    let snapshot = load_registry(&accounts[2], program_id)?;
    if snapshot.count < 3 {
        return Err(err(DreggError::InsufficientOperators));
    }

    let job_bump_s = [job_bump];
    create_pda_account(
        &accounts[0],
        &accounts[4],
        PromptJob::LEN + OperatorRegistry::LEN,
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

    job.submit_slot = clock.slot;
    job.prompt_is_cid = args.prompt_is_cid;
    job.prompt_len = args.prompt_payload.len() as u16;
    job.prompt_data[..args.prompt_payload.len()].copy_from_slice(&args.prompt_payload);
    job.bump = job_bump;
    job.escrow_bump = escrow_bump;

    {
        let mut j_dst = crate::cpi::writable_data(&mut accounts[4])?;
        snapshot
            .pack(&mut j_dst[PromptJob::LEN..])
            .ok_or(ProgramError::InvalidAccountData)?;
        job.pack(&mut j_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    cfg.next_job_id = cfg
        .next_job_id
        .checked_add(1)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let mut c_dst = crate::cpi::writable_data(&mut accounts[1])?;
    cfg.pack(&mut c_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

fn update_registry_weight(
    account: &mut AccountView,
    program: &Address,
    bond: &OperatorBond,
) -> ProgramResult {
    if bond.active != 0 {
        let mut reg = load_registry(account, program)?;
        reg.insert(bond.operator, bond.reputation_weight)
            .map_err(err)?;
        reg.pack(&mut crate::cpi::writable_data(account)?)
            .ok_or(ProgramError::InvalidAccountData)?;
    }
    Ok(())
}

#[inline(never)]
fn handle_assign_committee(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let [job_acc, hashes] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !body.is_empty() || hashes.address().as_array() != &SLOT_HASHES_ID {
        return Err(ProgramError::InvalidArgument);
    }
    let mut job = load_job(job_acc, program)?;
    if job.status != JobStatus::Open as u8 || job.committee != [[0; 32]; 3] {
        return Err(err(DreggError::InvalidJobStatus));
    }
    let target = job
        .submit_slot
        .checked_add(COMMITTEE_DELAY_SLOTS)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    let data = hashes.try_borrow()?;
    let count = u64::from_le_bytes(
        data.get(..8)
            .ok_or(ProgramError::InvalidAccountData)?
            .try_into()
            .unwrap(),
    );
    let entries = data.get(8..).ok_or(ProgramError::InvalidAccountData)?;
    if count > 512 || count as usize > entries.len() / 40 {
        return Err(ProgramError::InvalidAccountData);
    }
    // Pick the first produced slot at or after the delay. An older retained entry
    // must establish that no earlier eligible beacon has fallen out of history.
    let history = &entries[..count as usize * 40];
    let slot = |row: &[u8]| u64::from_le_bytes(row[..8].try_into().unwrap());
    let beacon = history
        .chunks_exact(40)
        .rev()
        .find(|row| slot(row) >= target)
        .ok_or(err(DreggError::InvalidJobStatus))?;
    if slot(beacon) != target && !history.chunks_exact(40).any(|row| slot(row) < target) {
        return Err(err(DreggError::InvalidJobStatus));
    }
    let reg = OperatorRegistry::unpack_box(&job_acc.try_borrow()?[PromptJob::LEN..])
        .ok_or(ProgramError::InvalidAccountData)?;
    job.committee = select_committee(
        reg.active_slice(),
        &reg.weights[..reg.count as usize],
        (&beacon[8..40]).try_into().unwrap(),
        job.job_id,
    )
    .ok_or(err(DreggError::InsufficientOperators))?;
    drop(data);
    job_acc.resize(PromptJob::LEN)?;
    job.pack(&mut crate::cpi::writable_data(job_acc)?)
        .ok_or(ProgramError::InvalidAccountData)
}

fn handle_attach_prompt(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let [owner, account] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let mut job = load_job(account, program)?;
    if !owner.is_signer() || owner.address().as_array() != &job.user {
        return Err(err(DreggError::Unauthorized));
    }
    if job.status != JobStatus::Open as u8
        || job.committee[0] == [0; 32]
        || job.prompt_len != 0
        || body.is_empty()
        || body.len() > job.prompt_data.len()
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if job.prompt_is_cid != 0 && body.len() != 32 {
        return Err(ProgramError::InvalidInstructionData);
    }
    job.prompt_len = body.len() as u16;
    job.prompt_data[..body.len()].copy_from_slice(body);
    job.pack(&mut crate::cpi::writable_data(account)?)
        .ok_or(ProgramError::InvalidAccountData)
}

fn committee_bond(
    account: &AccountView,
    program: &Address,
    expected: &[u8; 32],
) -> Result<OperatorBond, ProgramError> {
    let bond = load_bond(account, program)?;
    if &bond.operator != expected {
        return Err(err(DreggError::NotCommitteeMember));
    }
    Ok(bond)
}

fn store_bond(account: &mut AccountView, bond: &OperatorBond) -> ProgramResult {
    bond.pack(&mut crate::cpi::writable_data(account)?)
        .ok_or(ProgramError::InvalidAccountData)
}

#[inline(never)]
fn handle_post_response(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 7 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = PostResponseArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let member_pk = *accounts[0].address().as_array();
    let cfg = load_config(&accounts[1], program_id)?;
    let mut job = load_job(&accounts[2], program_id)?;
    if job.job_id != args.job_id || job.status != JobStatus::Open as u8 {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if !job.committee.contains(&member_pk) {
        return Err(err(DreggError::NotCommitteeMember));
    }

    let clock = Clock::get()?;
    if clock.slot > job.submit_slot.saturating_add(JOB_EXPIRY_SLOTS) || job.prompt_len == 0 {
        return Err(err(DreggError::InvalidJobStatus));
    }
    let heads = custody_heads(&accounts[3..6], program_id, &job)?;
    let message = response_digest(program_id.as_array(), &job, &args, &heads);
    let instructions = Instructions::try_from(&accounts[6])?;
    let previous = instructions
        .load_current_index()
        .checked_sub(1)
        .ok_or(err(DreggError::Unauthorized))?;
    let precompile = instructions.load_instruction_at(previous as usize)?;
    let data = precompile.get_instruction_data();
    if precompile.get_program_id().as_array() != &ED25519_PROGRAM_ID
        || data.len() != 364
        || data[0] != 3
    {
        return Err(err(DreggError::Unauthorized));
    }
    let signatures = core::array::from_fn(|i| data[172 + i * 64..236 + i * 64].try_into().unwrap());
    if !verify_ed25519_batch3_ix_data(data, &job.committee, &message, &signatures) {
        return Err(err(DreggError::Unauthorized));
    }
    drop(instructions);
    let until = clock.slot.saturating_add(cfg.challenge_window_slots);
    for (i, account) in accounts[3..6].iter_mut().enumerate() {
        let mut bond = committee_bond(account, program_id, &job.committee[i])?;
        if bond.active == 0 || bond.bonded_amount < cfg.min_operator_bond {
            return Err(err(DreggError::OperatorNotActive));
        }
        if job.mode == JobMode::Optimistic as u8 && clock.slot < bond.locked_until_slot {
            return Err(err(DreggError::ChallengeAlreadyOpen));
        }
        bond.locked_until_slot = bond.locked_until_slot.max(until);
        store_bond(account, &bond)?;
    }
    if args.gpu_worker == accounts[2].address().to_bytes()
        || args.realm != job.job_id
        || args.target_episode != job.job_id
    {
        return Err(err(DreggError::InvalidInstruction));
    }
    job.erasure_realm = args.realm;
    job.erasure_target_episode = args.target_episode;
    job.responder = member_pk;
    job.gpu_worker = args.gpu_worker;
    job.settled_root = args.settled_root;
    job.response_slot = clock.slot;
    job.response_is_cid = args.response_is_cid;
    job.response_len = args.response_payload.len() as u16;
    job.response_data[..args.response_payload.len()].copy_from_slice(&args.response_payload);
    job.status = JobStatus::Responded as u8;

    let mut j_dst = crate::cpi::writable_data(&mut accounts[2])?;
    job.pack(&mut j_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

/// Return the recorded principal to the original user. Preserve the slashing verdict.
#[inline(never)]
fn handle_refund_job(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
    expired: bool,
) -> ProgramResult {
    let id_bytes: [u8; 8] = body
        .try_into()
        .map_err(|_| err(DreggError::InvalidInstruction))?;
    if accounts.len() != 2 && accounts.len() != 6 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut job = load_job(&accounts[1], program_id)?;
    if expired {
        let unpaid = job.status == JobStatus::Open as u8
            || (job.mode == JobMode::EagerPqVfhe as u8 && job.status == JobStatus::Responded as u8);
        if !unpaid || Clock::get()?.slot <= job.submit_slot.saturating_add(JOB_EXPIRY_SLOTS) {
            return Err(err(DreggError::InvalidJobStatus));
        }
        job.status = JobStatus::Cancelled as u8;
    }
    if job.job_id != u64::from_le_bytes(id_bytes)
        || (!expired
            && job.status != JobStatus::Slashed as u8
            && job.status != JobStatus::Cancelled as u8)
        || (job.escrow_amount == 0 && !(expired && job.mode == JobMode::EagerPqVfhe as u8))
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
    if job.column_case != [0; 32] {
        return Err(err(DreggError::InvalidJobStatus));
    }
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
            if job.vfhe_verified != 1 || job.escrow_amount != 0 { return Err(err(DreggError::VfheNotVerified)); }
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
            &accounts[12],
            program_id,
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

    let reg_idx = if job.payment_mint == NATIVE_SOL_MINT {
        12
    } else {
        15
    };
    if accounts.len() <= reg_idx {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    for i in 0..3 {
        bonds[i].reputation_weight = compute_reputation_weight(
            bonds[i].bonded_amount,
            cfg.max_bond_cap,
            bonds[i].epochs_clean,
        );
        update_registry_weight(&mut accounts[reg_idx], program_id, &bonds[i])?;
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
    solana_sha256_hasher::hashv(&[b"dreggference/frozen-proof/v2", root, commitment, payload])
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
            check_bump(
                state_acc,
                program_id,
                &[
                    seeds::VERIFY_STATE,
                    &hdr.job_id.to_le_bytes(),
                    &hdr.uploader,
                ],
                hdr.bump,
            )?;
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
    if accounts.len() != 6 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body[0..8].try_into().unwrap());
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
    let deadline = clock.slot.saturating_add(cfg.erasure_window_slots);
    for (i, account) in accounts[3..6].iter_mut().enumerate() {
        let mut b = committee_bond(account, program_id, &job.committee[i])?;
        b.active_challenges = b
            .active_challenges
            .checked_add(1)
            .ok_or(ProgramError::ArithmeticOverflow)?;
        b.locked_until_slot = b.locked_until_slot.max(deadline);
        store_bond(account, &b)?;
    }
    job.erasure_challenge_slot = clock.slot;

    job.erasure_resolved = 0;

    let mut dst = crate::cpi::writable_data(&mut accounts[2])?;
    job.pack(&mut dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_post_liveness(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let [signer, cfg_acc, job_acc, bonds @ ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    // Core, three previous heads and this engine's signature fit in one transaction.
    const CORE: usize = dreggference_wire::erasure::ERASURE_RECEIPT_CORE_BYTES;
    if bonds.len() != 3 || body.len() != CORE + 64 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let mut job = load_job(job_acc, program)?;
    let cfg = load_config(cfg_acc, program)?;
    let i = job
        .committee
        .iter()
        .position(|pk| pk == signer.address().as_array())
        .ok_or(err(DreggError::NotCommitteeMember))?;
    if !signer.is_signer()
        || job.status != JobStatus::Challenged as u8
        || job.liveness_commitments[i] != [0; 32]
        || Clock::get()?.slot
            >= job
                .erasure_challenge_slot
                .saturating_add(cfg.erasure_window_slots)
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    let invalid = || err(DreggError::InvalidErasureReceipt);
    let mut r = ErasureReceipt::from_core_bytes_box(&body[..CORE]).map_err(|_| invalid())?;
    let heads = custody_heads(bonds, program, &job)?;
    r.prev_commits = heads;
    let digest = r.attestation_digest(program.as_array(), job.job_id);
    if digest != job.settled_root
        || r.realm != job.job_id
        || r.target != job.job_id
    {
        return Err(invalid());
    }
    r.verify_chained(&heads).map_err(|_| invalid())?;
    dreggference_wire::ed25519_strict::verify_ed25519_strict(
        &job.committee[i],
        &digest,
        body[CORE..].try_into().unwrap(),
    )
    .map_err(|_| invalid())?;
    release_challenge(&mut bonds[i], program, &job.committee[i])?;
    job.liveness_commitments[i] = r.commits[i];
    if !job.liveness_commitments.contains(&[0; 32]) {
        // Every engine signed the identical complete transition. There is no final signer to withhold.
        advance_custody_heads(bonds, program, &job, &r.commits)?;
        job.settled_root = settled_commits_root(&job.liveness_commitments);
        job.erasure_resolved = 1;
        job.status = JobStatus::Responded as u8;
    }
    job.pack(&mut crate::cpi::writable_data(job_acc)?)
        .ok_or(ProgramError::InvalidAccountData)
}

fn custody_heads(
    accounts: &[AccountView],
    program: &Address,
    job: &PromptJob,
) -> Result<[[u8; 32]; 3], ProgramError> {
    let mut heads = [[0; 32]; 3];
    for i in 0..3 {
        heads[i] = committee_bond(&accounts[i], program, &job.committee[i])?.last_custody_commit;
    }
    Ok(heads)
}

fn advance_custody_heads(
    accounts: &mut [AccountView],
    program: &Address,
    job: &PromptJob,
    commits: &[[u8; 32]; 3],
) -> ProgramResult {
    for i in 0..3 {
        let mut bond = committee_bond(&accounts[i], program, &job.committee[i])?;
        bond.last_custody_commit = commits[i];
        store_bond(&mut accounts[i], &bond)?;
    }
    Ok(())
}

fn release_challenge(
    account: &mut AccountView,
    program: &Address,
    member: &[u8; 32],
) -> ProgramResult {
    let mut bond = committee_bond(account, program, member)?;
    bond.active_challenges = bond
        .active_challenges
        .checked_sub(1)
        .ok_or(ProgramError::InvalidAccountData)?;
    store_bond(account, &bond)
}

#[inline(never)]
fn handle_submit_erasure_receipt(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !matches!(accounts.len(), 7 | 8) || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body[0..8].try_into().unwrap());

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(&accounts[2], program_id)?;

    let submitter_pk = *accounts[0].address().as_array();
    let cfg = load_config(accounts.last().unwrap(), program_id)?;
    let mut job = load_job(&accounts[1], program_id)?;
    if job.job_id != job_id
        || job.status != JobStatus::Challenged as u8
        || Clock::get()?.slot
            >= job
                .erasure_challenge_slot
                .saturating_add(cfg.erasure_window_slots)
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

    let first = accounts.len() - 4;
    let heads = custody_heads(&accounts[first..first + 3], program_id, &job)?;
    let expected_msg = receipt.attestation_digest(program_id.as_array(), job.job_id);
    if expected_msg != job.settled_root {
        return Err(err(DreggError::InvalidErasureReceipt));
    }
    if receipt.realm != job.job_id || receipt.target != job.job_id {
        return Err(err(DreggError::InvalidErasureReceipt));
    }
    // Accept EITHER Solana's native Ed25519SigVerify precompile (`accounts[3] == Instructions` sysvar,
    // ~25k CU on live clusters) OR standalone in-SBF strict Ed25519 verification (`accounts.len() == 3`,
    // zero precompile dependency for in-process `LiteSVM::new()`).
    if accounts.len() == 8 {
        receipt
            .verify_chained(&heads)
            .map_err(|_| err(DreggError::InvalidErasureReceipt))?;
        if job.committee.contains(&[0u8; 32])
            || job.committee[0] == job.committee[1]
            || job.committee[1] == job.committee[2]
            || job.committee[0] == job.committee[2]
            || receipt.custodian_pks != job.committee
        {
            return Err(err(DreggError::InvalidErasureReceipt));
        }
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
    } else if accounts.len() == 7 {
        receipt
            .verify(program_id.as_array(), job.job_id, &job.committee, &heads)
            .map_err(|_| err(DreggError::InvalidErasureReceipt))?;
    }

    advance_custody_heads(
        &mut accounts[first..first + 3],
        program_id,
        &job,
        &receipt.commits,
    )?;
    for (i, account) in accounts[first..first + 3].iter_mut().enumerate() {
        if job.liveness_commitments[i] == [0; 32] {
            release_challenge(account, program_id, &job.committee[i])?;
        }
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
        return Ok(());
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
    bond.unbonding_amount = bond
        .unbonding_amount
        .saturating_sub(slash_total - from_bonded);
    if bond.unbonding_amount == 0 {
        bond.unbond_ready_slot = 0;
    }
    bond.epochs_clean = 0;
    bond.last_clean_epoch = Clock::get()?.epoch;
    bond.slashed_count = bond.slashed_count.saturating_add(1);
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);
    if bond.active != 0 && bond.bonded_amount >= cfg.min_operator_bond {
        update_registry_weight(&mut accounts[registry_idx], program_id, &bond)?;
    }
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
    if accounts.len() != 14 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body.try_into().unwrap());
    // Permissionless resolution pays only the recorded challenger.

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

    let mut missing = false;
    for i in 0..3 {
        if job.liveness_commitments[i] != [0; 32] {
            continue;
        }
        missing = true;
        let bond = 4 + 2 * i;
        release_challenge(&mut accounts[bond], program_id, &job.committee[i])?;
        if job.slashed_mask & (1 << i) != 0 { continue; }
        job.slashed_mask |= 1 << i;
        slash_operator_bond_indexed(
            program_id,
            accounts,
            0,
            1,
            2,
            bond,
            bond + 1,
            10,
            11,
            12,
            13,
            &job.committee[i],
        )?;
    }
    job.status = if missing {
        JobStatus::Slashed
    } else {
        JobStatus::Cancelled
    } as u8;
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
    let cfg = load_config(&accounts[1], program_id)?;
    if Clock::get()?.slot >= job.response_slot.saturating_add(cfg.challenge_window_slots) {
        return Err(err(DreggError::ChallengeWindowExpired));
    }
    if job.column_case != [0; 32] || model.block_admissible_flag != 1 || job.job_id != job_id
        || job.model_id != model.model_id
        || job.status != JobStatus::Responded as u8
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
        TileDisputeBundle::from_bytes(
            buf_data
                .get(ProofBufferHeader::HEADER_LEN..end)
                .ok_or(err(DreggError::InvalidAccountData))?,
        )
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
            let i = job.committee.iter().position(|pk| pk == &offender_pk).ok_or(err(DreggError::NotCommitteeMember))?;
            if job.slashed_mask & (1 << i) != 0 { return Err(err(DreggError::InvalidJobStatus)); }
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
            let leaf =
                ptq1_block_leaf_hash(*bl as usize, *bj as usize, &opening.blocks, &opening.q);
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
            job.slashed_mask |= 1 << i;
            job.status = JobStatus::Slashed as u8;
            let mut j_dst = crate::cpi::writable_data(&mut accounts[4])?;
            job.pack(&mut j_dst)
                .ok_or(err(DreggError::InvalidAccountData))?;
            Ok(())
        }
    }
}

/// Consume a column court verdict for the attested matrix input and output roots.
#[inline(never)]
fn handle_col_verdict(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 17 || !body.is_empty() || !accounts[0].is_signer() {
        return Err(ProgramError::InvalidArgument);
    }
    let cfg = load_config(&accounts[1], program)?;
    let mut job = load_job(&accounts[3], program)?;
    let model = load_model(&accounts[10], program)?;
    if !matches!(
        JobStatus::from_u8(job.status),
        Some(
            JobStatus::Responded
                | JobStatus::Challenged
                | JobStatus::Slashed
                | JobStatus::Cancelled
        )
    ) || job.column_case == [0; 32]
        || job.column_case != accounts[11].address().to_bytes()
        || job.column_opener != accounts[16].address().to_bytes()
        || model.model_id != job.model_id
        || job.prompt_is_cid != 1
        || job.response_is_cid != 1
        || model.dim_k != 5120
        || model.dim_r != 128
        || cfg.col_dispute_program_id == [0; 32]
        || !accounts[11].owned_by(&Address::new_from_array(cfg.col_dispute_program_id))
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    {
        let v = accounts[11].try_borrow()?;
        if v.len() != 198
            || &v[..4] != b"PTJ1"
            || v[140..142] != [2, 3]
            || v[166..198] != *accounts[3].address().as_array()
            || v[76..108] != job.responder
            || v[4..36] != model.ptq1_merkle_root
            || v[36..40] != model.dim_n.to_le_bytes()
            || v[40..44] != model.dim_m.to_le_bytes()
            || v[44..76] != job.prompt_data[..32]
            || v[108..140] != job.response_data[..32]
        {
            return Err(err(DreggError::TileDisputeFailed));
        }
    }
    for (i, (bi, vi)) in [(4, 5), (12, 13), (14, 15)].into_iter().enumerate() {
        release_challenge(&mut accounts[bi], program, &job.committee[i])?;
        if job.status == JobStatus::Challenged as u8 && job.liveness_commitments[i] == [0; 32] {
            release_challenge(&mut accounts[bi], program, &job.committee[i])?;
        }
        if job.slashed_mask & (1 << i) != 0 { continue; }
        job.slashed_mask |= 1 << i;
        slash_operator_bond_indexed(
            program,
            accounts,
            16, // Award the bounty to the recorded case opener, even when another signer relays it.
            1,
            2,
            bi,
            vi,
            6,
            7,
            8,
            9,
            &job.committee[i],
        )?;
    }
    transfer_pda_lamports_indexed(accounts, 3, 16, COLUMN_BOND_LAMPORTS)?;
    job.column_case = [0; 32];
    job.status = JobStatus::Slashed as u8;
    job.pack(&mut crate::cpi::writable_data(&mut accounts[3])?)
        .ok_or(ProgramError::InvalidAccountData)
}

#[inline(never)]
fn handle_open_column_case(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    use pinocchio::instruction::{InstructionAccount, InstructionView};
    let [cfg_acc, job_acc, model_acc, case, court, opener, system, b0, b1, b2] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let cfg = load_config(cfg_acc, program)?;
    let mut job = load_job(job_acc, program)?;
    let slot = Clock::get()?.slot;
    let model = load_model(model_acc, program)?;
    if !body.is_empty()
        || !opener.is_signer()
        || *system.address() != pinocchio_system::ID
        || job.column_case != [0; 32]
        || slot >= job.response_slot.saturating_add(cfg.challenge_window_slots)
        || !case.is_signer()
        || !case.is_writable()
        || !court.executable()
        || !case.owned_by(court.address())
        || cfg.col_dispute_program_id != *court.address().as_array()
        || model.model_id != job.model_id
        || model.dim_k != 5120
        || model.dim_r != 128
        || !matches!(
            JobStatus::from_u8(job.status),
            Some(JobStatus::Responded | JobStatus::Challenged)
        )
        || job.prompt_is_cid != 1
        || job.response_is_cid != 1
        || job.prompt_len != 32
        || job.response_len != 32
    {
        return Err(ProgramError::InvalidArgument);
    }
    let mut data = [0u8; 137];
    data[0] = 6;
    data[1..33].copy_from_slice(&model.ptq1_merkle_root);
    data[33..37].copy_from_slice(&model.dim_n.to_le_bytes());
    data[37..41].copy_from_slice(&model.dim_m.to_le_bytes());
    data[41..73].copy_from_slice(&job.prompt_data[..32]);
    data[73..105].copy_from_slice(&job.responder);
    data[105..137].copy_from_slice(&job.response_data[..32]);
    let metas = [
        InstructionAccount::writable_signer(case.address()),
        InstructionAccount::readonly_signer(job_acc.address()),
    ];
    let ix = InstructionView {
        program_id: court.address(),
        accounts: &metas,
        data: &data,
    };
    let id = job.job_id.to_le_bytes();
    let bump = [job.bump];
    let seeds = [Seed::from(seeds::JOB), Seed::from(&id), Seed::from(&bump)];
    pinocchio::cpi::invoke_signed(&ix, &[&*case, &*job_acc], &[Signer::from(&seeds)])?;
    Transfer {
        from: opener,
        to: job_acc,
        lamports: COLUMN_BOND_LAMPORTS,
    }
    .invoke()?;
    job.column_case = case.address().to_bytes();
    job.column_opener = opener.address().to_bytes();
    job.column_deadline = slot.saturating_add(COLUMN_REVIEW_SLOTS);
    for (i, acc) in [b0, b1, b2].into_iter().enumerate() {
        let mut bond = committee_bond(acc, program, &job.committee[i])?;
        bond.locked_until_slot = bond.locked_until_slot.max(job.column_deadline);
        bond.active_challenges = bond
            .active_challenges
            .checked_add(1)
            .ok_or(ProgramError::ArithmeticOverflow)?;
        store_bond(acc, &bond)?;
    }
    job.pack(&mut crate::cpi::writable_data(job_acc)?)
        .ok_or(ProgramError::InvalidAccountData)
}

#[inline(never)]
fn handle_release_case(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !body.is_empty() || accounts.len() != 7 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let cfg = load_config(&accounts[0], program)?;
    let mut job = load_job(&accounts[1], program)?;
    if job.column_case == [0; 32]
        || job.column_case != accounts[2].address().to_bytes()
        || job.user != accounts[3].address().to_bytes()
        || Clock::get()?.slot < job.column_deadline
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if accounts[2].owned_by(&Address::new_from_array(cfg.col_dispute_program_id)) {
        let data = accounts[2].try_borrow()?;
        if data.get(140..142) == Some(&[2, 3]) {
            return Err(err(DreggError::InvalidJobStatus));
        }
    }
    for i in 0..3 {
        release_challenge(&mut accounts[4 + i], program, &job.committee[i])?;
    }
    // An unproven or abandoned challenge compensates the owner for the delayed escrow.
    transfer_pda_lamports_indexed(accounts, 1, 3, COLUMN_BOND_LAMPORTS)?;
    job.column_case = [0; 32];
    job.pack(&mut crate::cpi::writable_data(&mut accounts[1])?)
        .ok_or(ProgramError::InvalidAccountData)
}

#[inline(never)]
fn handle_close_job(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if !body.is_empty() || !matches!(accounts.len(), 2 | 6) {
        return Err(ProgramError::InvalidInstructionData);
    }
    let job = load_job(&accounts[1], program)?;
    if !accounts[0].is_signer()
        || job.user != accounts[0].address().to_bytes()
        || job.column_case != [0; 32]
        || !(job.status == JobStatus::Settled as u8
            || (job.escrow_amount == 0
                && matches!(
                    JobStatus::from_u8(job.status),
                    Some(JobStatus::Slashed | JobStatus::Cancelled)
                )))
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if job.payment_mint != NATIVE_SOL_MINT {
        if accounts.len() != 6
            || accounts[4].address().as_array() != &job.payment_mint
            || !is_valid_token_program(accounts[5].address())
        {
            return Err(ProgramError::InvalidArgument);
        }
        check_bump(
            &accounts[2],
            program,
            &[seeds::JOB_ESCROW, &job.job_id.to_le_bytes()],
            job.escrow_bump,
        )?;
        verify_token_account(
            &accounts[3],
            accounts[5].address(),
            &job.payment_mint,
            &job.user,
        )?;
        let id = job.job_id.to_le_bytes();
        let bump = [job.bump];
        let seeds = [Seed::from(seeds::JOB), Seed::from(&id), Seed::from(&bump)];
        let signer = [Signer::from(&seeds)];
        let balance = u64::from_le_bytes(
            accounts[2]
                .try_borrow()?
                .get(64..72)
                .ok_or(ProgramError::InvalidAccountData)?
                .try_into()
                .unwrap(),
        );
        if balance > 0 {
            token_transfer_checked(
                &accounts[5],
                &accounts[2],
                &accounts[4],
                &accounts[3],
                &accounts[1],
                balance,
                job.payment_decimals,
                &signer,
            )?;
        }
        use pinocchio::instruction::{InstructionAccount, InstructionView};
        let metas = [
            InstructionAccount::writable(accounts[2].address()),
            InstructionAccount::writable(accounts[0].address()),
            InstructionAccount::readonly_signer(accounts[1].address()),
        ];
        pinocchio::cpi::invoke_signed(
            &InstructionView {
                program_id: accounts[5].address(),
                accounts: &metas,
                data: &[9],
            },
            &[&accounts[2], &accounts[0], &accounts[1]],
            &signer,
        )?;
    }
    let (user, rest) = accounts.split_at_mut(1);
    close_pda_account(&mut rest[0], &mut user[0])
}

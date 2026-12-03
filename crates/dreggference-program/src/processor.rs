// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction processor for `dreggference-program`.

use alloc::vec::Vec;
use pinocchio::Resize;

use dreggference_wire::col_dispute::{
    COL_DISPUTE_JOB_SIZE, COL_DISPUTE_JOB_SIZE_EXT, COL_DISPUTE_MAX_N, COL_DISPUTE_SBF_K,
    COL_DISPUTE_WIDTHS,
};
use dreggference_wire::erasure::{
    settled_commits_root, ErasureReceipt, ErasureScope, ERASURE_RECEIPT_BYTES,
};
use dreggference_wire::fp::Q5;
use dreggference_wire::outer_lab::{
    BPSC_STATE_LEN, BPSC_STATE_MAGIC, FBA_BONDED_STATE_SIZE, FBA_OFF_BOND_PROGRAM,
    FBA_OFF_BOOK_ROOT, FBA_OFF_DUAL, FBA_OFF_FILL_ROOT, FBA_OFF_MAGIC, FBA_OFF_NUM_ORDERS,
    FBA_OFF_PRICE, FBA_OFF_REQUIRE_BONDED, FBA_OFF_SETTLED, FBA_OFF_SOURCE_RECORD, FBA_OFF_VOLUME,
    FBA_STATE_MAGIC, FIXED_HEADER_LEN, MAX_SUMCHECK_VARS, MODE_STANDALONE_OLAB,
    MODE_STATIC_WEIGHT_OPENING, OFF_MAGIC, OFF_MODE, OFF_PHASE, OFF_R_PT, OFF_STMT_DIGEST,
    OFF_TRANSCRIPT_VERSION, OFF_VERIFIED, OFF_V_W, OFF_W_EVAL, PHASE_VERIFIED, SC_OFF_BATCH_B_ROOT,
    SC_OFF_BATCH_Y_ROOT, SC_OFF_IO_VERIFIED, SC_OFF_MAGIC, SC_OFF_Q_MOD, SC_OFF_RANGE_VERSION,
    SC_OFF_R_PT, SC_OFF_VERIFIED, SC_OFF_V_K, SC_OFF_V_M, SC_OFF_V_N, SC_OFF_V_P,
    SC_OFF_WEIGHT_ROOT, SC_OFF_W_EVAL, ZCLB_STATE_MAGIC,
};
use dreggference_wire::pouw::{
    merkle_verify, ptq1_block_leaf_hash, ptq1_inadmissible_minor, Prime, TileDisputeBundle,
    TileOpeningKind, PRIMES18, TILE,
};
use dreggference_wire::protocol::{
    compute_fba_fee_split, compute_reputation_weight, compute_settlement_split,
    compute_zero_custodian_split, fba_freeze_digest, ix, response_digest, seeds, select_committee,
    verify_ed25519_batch3_ix_data, BondOperatorArgs, DreggError, FbaBatchRecord, FbaBatchStatus,
    FreezeBondedFbaArgs, InitConfigArgs, JobMode, JobStatus, ModelRecord, OperatorBond,
    OperatorRegistry, PostResponseArgs, PromptJob, ProofBufferHeader, ProofKind, ProtocolConfig,
    RegisterModelArgs, SubmitPromptArgs, ATTACH_WINDOW_SLOTS, BPS_DENOM, COLUMN_BOND_LAMPORTS,
    COLUMN_REVIEW_SLOTS, COMMITTEE_DELAY_SLOTS, ED25519_PROGRAM_ID, JOB_EXPIRY_SLOTS, LOADER_ID,
    MAX_PROOF_BUFFER, MAX_PROOF_CHUNK, NATIVE_SOL_MINT, SLOT_HASHES_ID, TOKEN_2022_PROGRAM_ID,
    VFHE_PROOF_WINDOW_SLOTS,
};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{clock::Clock, instructions::Instructions, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;

use crate::channel;
use crate::shielded_fba;
use dreggference_wire::channel::ix as chan;
use dreggference_wire::shielded_fba::ix as sfba;

use crate::cpi::{
    close_pda_account, create_pda_account, ensure_account_size, err, is_token_2022_program,
    is_valid_token_program, token_initialize_account3, token_transfer_checked,
    transfer_pda_lamports_indexed, validate_transfer_mint, verify_pda, MAX_CPI_ALLOC_PER_IX,
    SPL_TOKEN_ACCOUNT_LEN,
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
        ix::FREEZE_BONDED_FBA_BATCH => Some(10),
        chan::OPEN_CHANNEL => Some(5),
        chan::DISPUTE_CHANNEL_PROJECTION => Some(8),
        chan::SLASH_FROM_CHANNEL_DISPUTE => Some(13),
        sfba::FREEZE_SHIELDED_FBA_BATCH => Some(8),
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
        ix::SETTLE_FROM_BATCH_SUMCHECK => {
            handle_settle_from_batch_sumcheck(program_id, accounts, body)
        }
        ix::INIT_PROOF_BUFFER => handle_init_proof_buffer(program_id, accounts, body),
        ix::APPEND_PROOF_CHUNK => handle_append_proof_chunk(program_id, accounts, body),
        ix::VERIFY_ZCLB_DIAGNOSTIC => handle_verify_zclb_diagnostic(program_id, accounts, body),
        ix::CLOSE_PROOF_BUFFER => handle_close_proof_buffer(program_id, accounts, body),
        ix::CHALLENGE_ERASURE => handle_challenge_erasure(program_id, accounts, body),
        ix::SUBMIT_ERASURE_RECEIPT => handle_submit_erasure_receipt(program_id, accounts, body),
        ix::SLASH_ERASURE_TIMEOUT => handle_slash_erasure_timeout(program_id, accounts, body),
        ix::DISPUTE_WINNING_TILE => handle_dispute_winning_tile(program_id, accounts, body),
        ix::FREEZE_BONDED_FBA_BATCH => handle_freeze_bonded_fba_batch(program_id, accounts, body),
        ix::SETTLE_BONDED_FBA_BATCH => handle_settle_bonded_fba_batch(program_id, accounts, body),
        ix::SLASH_BONDED_FBA_TIMEOUT => handle_slash_bonded_fba_timeout(program_id, accounts, body),
        chan::OPEN_CHANNEL => channel::open(program_id, accounts, body),
        chan::CHECKPOINT_OR_CLOSE_CHANNEL => {
            channel::checkpoint_or_close(program_id, accounts, body)
        }
        chan::FORCE_CLOSE_INIT => channel::force_close_init(program_id, accounts, body),
        chan::FORCE_CLOSE_FINALIZE => channel::force_close_finalize(program_id, accounts, body),
        chan::DISPUTE_CHANNEL_PROJECTION => channel::dispute(program_id, accounts, body),
        chan::SLASH_FROM_CHANNEL_DISPUTE => channel::slash(program_id, accounts, body),
        chan::RELEASE_CHANNEL_DISPUTE => channel::release(program_id, accounts, body),
        sfba::FREEZE_SHIELDED_FBA_BATCH => shielded_fba::freeze(program_id, accounts, body),
        sfba::CONSENT_SHIELDED_FBA_BATCH => shielded_fba::consent(program_id, accounts, body),
        sfba::SETTLE_SHIELDED_FBA_BATCH => shielded_fba::settle(program_id, accounts, body),
        sfba::POST_SHIELDED_ABORT_COMMIT => {
            shielded_fba::post_abort_commit(program_id, accounts, body)
        }
        sfba::SLASH_SHIELDED_FBA_ABORT => shielded_fba::slash_abort(program_id, accounts, body),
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
    let prior_job = PromptJob::LEN - 97;
    let old = target.try_borrow()?;
    let tag = old.get(..8).ok_or(ProgramError::InvalidAccountData)?;
    if tag == disc::OPERATOR || (tag == disc::JOB && size >= PromptJob::LEN) {
        return Ok(());
    }
    let bond = tag == b"DRGOPBD2" && size == OperatorBond::LEN - 32;
    let job =
        tag == b"DRGJOB02" && (size == prior_job || size == prior_job + OperatorRegistry::LEN);
    if !bond && !job {
        return Err(ProgramError::InvalidAccountData);
    }
    drop(old);
    ensure_account_size(payer, target, size + if bond { 32 } else { 97 })?;
    {
        let mut dst = target.try_borrow_mut()?;
        if bond {
            dst[..8].copy_from_slice(&disc::OPERATOR);
            dst.copy_within(8..40, size);
        } else {
            dst.copy_within(prior_job..size, prior_job + 97);
            dst[..8].copy_from_slice(&disc::JOB);
            dst[prior_job] = if dst[57] == JobStatus::Slashed as u8 {
                7
            } else {
                0
            };
            dst[prior_job + 1..prior_job + 97].fill(0);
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

pub(crate) fn require_program_owned(acc: &AccountView, program_id: &Address) -> ProgramResult {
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

pub(crate) fn load_config(
    account: &AccountView,
    program_id: &Address,
) -> Result<ProtocolConfig, ProgramError> {
    require_program_owned(account, program_id)?;
    let state = ProtocolConfig::unpack(&account.try_borrow()?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(account, program_id, &[seeds::CONFIG], state.bump)?;
    Ok(state)
}

pub(crate) fn load_registry(
    account: &AccountView,
    program_id: &Address,
) -> Result<alloc::boxed::Box<OperatorRegistry>, ProgramError> {
    require_program_owned(account, program_id)?;
    let state = OperatorRegistry::unpack_box(&account.try_borrow()?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(account, program_id, &[seeds::REGISTRY], state.bump)?;
    Ok(state)
}

pub(crate) fn load_model(account: &AccountView, program_id: &Address) -> Result<ModelRecord, ProgramError> {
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
pub(crate) fn verify_token_account(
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
    let batch_verifier = accounts.get(6).ok_or(ProgramError::NotEnoughAccountKeys)?;
    let darkfba = accounts.get(7).ok_or(ProgramError::NotEnoughAccountKeys)?;
    for (acc, expected_id) in [
        (court, &args.col_dispute_program_id),
        (batch_verifier, &args.batch_sumcheck_program_id),
        (darkfba, &args.darkfba_program_id),
    ] {
        if !acc.executable()
            || acc.address().as_array() != expected_id
            || *expected_id == [0; 32]
            || acc.address() == program_id
        {
            return Err(ProgramError::IncorrectProgramId);
        }
    }
    if args.col_dispute_program_id == args.batch_sumcheck_program_id
        || args.col_dispute_program_id == args.darkfba_program_id
        || args.batch_sumcheck_program_id == args.darkfba_program_id
    {
        return Err(ProgramError::IncorrectProgramId);
    }
    // Validate `dregg_mint` on-chain at config initialization (Token-2022 owned, matching decimals,
    // no freeze_authority, and custody-safe extensions only).
    let dregg_mint_acc = accounts.get(8).ok_or(ProgramError::NotEnoughAccountKeys)?;
    if dregg_mint_acc.address().as_array() != &args.dregg_mint
        || !dregg_mint_acc.owned_by(&Address::new_from_array(TOKEN_2022_PROGRAM_ID))
    {
        return Err(err(DreggError::MintMismatch));
    }
    validate_transfer_mint(&dregg_mint_acc.try_borrow()?, args.dregg_decimals)?;
    let total_bps =
        (args.gpu_bps as u64) + (args.custodian_bps as u64) + (args.treasury_bps as u64);
    let min_unbond = args
        .challenge_window_slots
        .checked_add(args.erasure_window_slots)
        .ok_or(err(DreggError::InvalidBpsConfig))?;
    if args.dregg_mint == NATIVE_SOL_MINT || total_bps != BPS_DENOM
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
        batch_sumcheck_program_id: args.batch_sumcheck_program_id,
        darkfba_program_id: args.darkfba_program_id,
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
    if args.block_admissible_flag > 1 || args.dim_m == 0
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
        batch_sumcheck_weight_root: args.batch_sumcheck_weight_root,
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
            withdraw_locked_until_slot: 0,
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
    if bond.active == 0 {
        bond.epochs_clean = 0;
    }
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
    if bond.bonded_amount < cfg.min_operator_bond {
        bond.epochs_clean = 0;
    }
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
        || clock.slot < bond.withdraw_locked_until_slot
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
    // Paid EagerPqVfhe jobs require prompt_is_cid == 1 so SETTLE_FROM_BATCH_SUMCHECK binds
    // (batch_sumcheck_weight_root, prompt_root, response_root). Unbound inline diagnostics require zero escrow.
    if mode == JobMode::EagerPqVfhe && args.prompt_is_cid == 0 && args.escrow_amount != 0 {
        return Err(err(DreggError::InvalidInstruction));
    }
    if mode == JobMode::Optimistic && args.escrow_amount == 0 {
        return Err(err(DreggError::InvalidInstruction));
    }
    if mode == JobMode::ZeroCustodian
        && (args.escrow_amount == 0
            || args.prompt_is_cid != 1
            || args.prompt_payload.len() != 32)
    {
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
    // Reject deactivated models for Optimistic and ZeroCustodian jobs, and ensure every
    // paid PTJ1 matrix job (prompt_is_cid == 1) targets a column-disputable model shape.
    if matches!(mode, JobMode::Optimistic | JobMode::ZeroCustodian) {
        if model.block_admissible_flag == 0 {
            return Err(err(DreggError::InvalidAccountData));
        }
        if args.prompt_is_cid == 1
            && (!COL_DISPUTE_WIDTHS.contains(&(model.dim_k as usize))
                || model.dim_n as usize > COL_DISPUTE_MAX_N
                || model.dim_r != 128)
        {
            return Err(err(DreggError::InvalidInstruction));
        }
    }
    if mode == JobMode::EagerPqVfhe
        && args.prompt_is_cid == 1
        && model.batch_sumcheck_weight_root == [0; 32]
    {
        return Err(err(DreggError::InvalidAccountData));
    }

    let job_id = cfg.next_job_id;
    let id_bytes = job_id.to_le_bytes();
    let job_bump = verify_pda(accounts[4].address(), &[seeds::JOB, &id_bytes], program_id)?;
    let user_pk = *accounts[0].address().as_array();

    let clock = Clock::get()?;
    let snapshot = load_registry(&accounts[2], program_id)?;
    let min_ops = if mode == JobMode::ZeroCustodian { 1 } else { 3 };
    if snapshot.count < min_ops {
        return Err(err(DreggError::InsufficientOperators));
    }

    let job_space = if mode == JobMode::ZeroCustodian {
        PromptJob::LEN
    } else {
        PromptJob::LEN + OperatorRegistry::LEN
    };
    let job_bump_s = [job_bump];
    create_pda_account(
        &accounts[0],
        &accounts[4],
        job_space,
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
        if mode != JobMode::ZeroCustodian {
            snapshot
                .pack(&mut j_dst[PromptJob::LEN..])
                .ok_or(ProgramError::InvalidAccountData)?;
        }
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

pub(crate) fn update_registry_weight(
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
    if job.is_zero_custodian() || job.status != JobStatus::Open as u8 || job.committee != [[0; 32]; 3] {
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
        program.as_array(),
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
    if job.is_zero_custodian()
        || job.status != JobStatus::Open as u8
        || job.committee[0] == [0; 32]
        || job.prompt_len != 0
        || body.is_empty()
        || body.len() > job.prompt_data.len()
        || Clock::get()?.slot > job.submit_slot.saturating_add(ATTACH_WINDOW_SLOTS)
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

pub(crate) fn committee_bond(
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

pub(crate) fn store_bond(account: &mut AccountView, bond: &OperatorBond) -> ProgramResult {
    bond.pack(&mut crate::cpi::writable_data(account)?)
        .ok_or(ProgramError::InvalidAccountData)
}

#[inline(never)]
fn handle_post_response(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 4 && accounts.len() != 7 {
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
    if args.response_is_cid != job.prompt_is_cid
        || (job.prompt_is_cid == 1 && args.response_payload.len() != 32)
    {
        return Err(err(DreggError::InvalidInstruction));
    }

    let clock = Clock::get()?;
    if clock.slot > job.submit_slot.saturating_add(JOB_EXPIRY_SLOTS) || job.prompt_len == 0 {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if args.gpu_worker == accounts[2].address().to_bytes()
        || args.realm != job.job_id
        || args.target_episode != job.job_id
    {
        return Err(err(DreggError::InvalidInstruction));
    }

    if job.is_zero_custodian() {
        // Direct Zero-Custodian Sovereign Mode: single active `$DREGG`-bonded GPU operator
        // signs this tx directly (0 custodians, 0 Ed25519 precompile, 0 slot-beacon wait),
        // locking its own bond for `challenge_window_slots`.
        if accounts.len() != 4 || args.gpu_worker != member_pk {
            return Err(err(DreggError::Unauthorized));
        }
        let until = clock.slot.saturating_add(cfg.challenge_window_slots);
        let mut bond = committee_bond(&accounts[3], program_id, &member_pk)?;
        if bond.active == 0 || bond.bonded_amount < cfg.min_operator_bond {
            return Err(err(DreggError::OperatorNotActive));
        }
        bond.active_challenges = bond
            .active_challenges
            .checked_add(1)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        bond.withdraw_locked_until_slot = bond.withdraw_locked_until_slot.max(until);
        store_bond(&mut accounts[3], &bond)?;

        job.erasure_realm = args.realm;
        job.erasure_target_episode = args.target_episode;
        job.responder = member_pk;
        job.gpu_worker = member_pk;
        job.settled_root = args.settled_root;
        job.custody_heads = [[0; 32]; 3];
        job.response_slot = clock.slot;
        job.response_is_cid = args.response_is_cid;
        job.response_len = args.response_payload.len() as u16;
        job.response_data[..args.response_payload.len()].copy_from_slice(&args.response_payload);
        job.status = JobStatus::Responded as u8;

        let mut j_dst = crate::cpi::writable_data(&mut accounts[2])?;
        job.pack(&mut j_dst)
            .ok_or(err(DreggError::InvalidAccountData))?;
        return Ok(());
    }

    if accounts.len() != 7 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !job.committee.contains(&member_pk) {
        return Err(err(DreggError::NotCommitteeMember));
    }
    if job.mode == JobMode::Optimistic as u8 {
        let ch = &args.custody_heads;
        if ch.contains(&[0u8; 32]) || ch[0] == ch[1] || ch[1] == ch[2] || ch[0] == ch[2] {
            return Err(err(DreggError::InvalidInstruction));
        }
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
        if job.mode == JobMode::Optimistic as u8 {
            let mut checkpoint = dreggference_wire::keccak::TurboShake256::new(0x35);
            checkpoint.absorb(b"dreggference/custody-checkpoint/v1")
                .absorb(&message).absorb(&bond.operator);
            bond.last_custody_commit = checkpoint.digest32();
            bond.withdraw_locked_until_slot = bond.withdraw_locked_until_slot.max(until);
            store_bond(account, &bond)?;
        }
    }
    job.erasure_realm = args.realm;
    job.erasure_target_episode = args.target_episode;
    job.responder = member_pk;
    job.gpu_worker = args.gpu_worker;
    job.settled_root = args.settled_root;
    job.custody_heads = args.custody_heads;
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
        let now = Clock::get()?.slot;
        let can_cancel = if job.status == JobStatus::Open as u8 {
            now > job.submit_slot.saturating_add(JOB_EXPIRY_SLOTS)
        } else if job.mode == JobMode::EagerPqVfhe as u8
            && job.status == JobStatus::Responded as u8
        {
            // Measure EagerPqVfhe proof expiry strictly from `response_slot` so delayed
            // `ATTACH_PROMPT` cannot trigger a free-inference cancel race before BPS2+ZCLB finishes.
            now > job.response_slot.saturating_add(VFHE_PROOF_WINDOW_SLOTS)
        } else {
            false
        };
        if !can_cancel {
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
fn execute_job_settlement(
    program_id: &Address,
    accounts: &mut [AccountView],
    cfg: &ProtocolConfig,
    model: &ModelRecord,
    job: &mut PromptJob,
) -> ProgramResult {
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
        if accounts.len() < 16 {
            return Err(ProgramError::NotEnoughAccountKeys);
        }
        if !is_valid_token_program(accounts[14].address()) {
            return Err(ProgramError::IncorrectProgramId);
        }
        if accounts[13].address().as_ref() != job.payment_mint {
            return Err(err(DreggError::MintMismatch));
        }
        let id_bytes = job.job_id.to_le_bytes();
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
            if is_dregg && bonds[i].can_compound() {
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
            if is_dregg && bonds[i].can_compound() {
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

/// Settle a `JobMode::ZeroCustodian` job: releases the single GPU worker's `$DREGG` bond lock
/// and routes the 15% custodian share straight to the GPU worker (`85%` GPU / `15%` Treasury in
/// SOL/SPL, or `100%` GPU / `0%` surcharge in `$DREGG`, net of any creator royalty).
#[inline(never)]
fn execute_zero_custodian_settlement(
    program_id: &Address,
    accounts: &mut [AccountView],
    cfg: &ProtocolConfig,
    model: &ModelRecord,
    job: &mut PromptJob,
) -> ProgramResult {
    let is_dregg = job.payment_mint == cfg.dregg_mint;
    let split = compute_zero_custodian_split(
        job.escrow_amount,
        is_dregg,
        cfg.treasury_bps,
        model.royalty_bps,
    )
    .ok_or(err(DreggError::ArithmeticOverflow))?;

    let mut gpu_bond = committee_bond(&accounts[6], program_id, &job.gpu_worker)?;
    gpu_bond.active_challenges = gpu_bond
        .active_challenges
        .checked_sub(1)
        .ok_or(err(DreggError::InvalidAccountData))?;

    if job.payment_mint == NATIVE_SOL_MINT {
        if accounts.len() != 8 {
            return Err(ProgramError::NotEnoughAccountKeys);
        }
        if accounts[3].address().as_ref() != job.gpu_worker {
            return Err(err(DreggError::Unauthorized));
        }
        if split.treasury_payout > 0 && accounts[4].address().as_ref() != cfg.builder_treasury {
            return Err(err(DreggError::Unauthorized));
        }
        if split.creator_royalty > 0
            && accounts[5].address().as_ref() != model.creator_royalty_pubkey
        {
            return Err(err(DreggError::Unauthorized));
        }
        transfer_pda_lamports_indexed(accounts, 2, 3, split.gpu_payout)?;
        transfer_pda_lamports_indexed(accounts, 2, 4, split.treasury_payout)?;
        transfer_pda_lamports_indexed(accounts, 2, 5, split.creator_royalty)?;
    } else {
        if accounts.len() != 11 {
            return Err(ProgramError::NotEnoughAccountKeys);
        }
        if !is_valid_token_program(accounts[9].address()) {
            return Err(ProgramError::IncorrectProgramId);
        }
        if accounts[8].address().as_ref() != job.payment_mint {
            return Err(err(DreggError::MintMismatch));
        }
        let id_bytes = job.job_id.to_le_bytes();
        check_bump(
            &accounts[7],
            program_id,
            &[seeds::JOB_ESCROW, &id_bytes],
            job.escrow_bump,
        )?;
        if is_dregg && gpu_bond.can_compound() {
            if accounts[3].address().as_ref() != gpu_bond.vault {
                return Err(err(DreggError::Unauthorized));
            }
        } else {
            verify_token_account(
                &accounts[3],
                accounts[9].address(),
                &job.payment_mint,
                &job.gpu_worker,
            )?;
        }
        if split.treasury_payout > 0 {
            verify_token_account(
                &accounts[4],
                accounts[9].address(),
                &job.payment_mint,
                &cfg.builder_treasury,
            )?;
        }
        if split.creator_royalty > 0 {
            verify_token_account(
                &accounts[5],
                accounts[9].address(),
                &job.payment_mint,
                &model.creator_royalty_pubkey,
            )?;
        }

        let job_bump_s = [job.bump];
        let job_seeds = [
            Seed::from(seeds::JOB),
            Seed::from(&id_bytes),
            Seed::from(&job_bump_s),
        ];
        let signers = [Signer::from(&job_seeds)];
        token_transfer_checked(
            &accounts[9],
            &accounts[7],
            &accounts[8],
            &accounts[3],
            &accounts[2],
            split.gpu_payout,
            job.payment_decimals,
            &signers,
        )?;
        if is_dregg && gpu_bond.can_compound() {
            gpu_bond.bonded_amount = gpu_bond
                .bonded_amount
                .checked_add(split.gpu_payout)
                .ok_or(err(DreggError::ArithmeticOverflow))?;
        }
        token_transfer_checked(
            &accounts[9],
            &accounts[7],
            &accounts[8],
            &accounts[4],
            &accounts[2],
            split.treasury_payout,
            job.payment_decimals,
            &signers,
        )?;
        token_transfer_checked(
            &accounts[9],
            &accounts[7],
            &accounts[8],
            &accounts[5],
            &accounts[2],
            split.creator_royalty,
            job.payment_decimals,
            &signers,
        )?;
    }

    let reg_idx = if job.payment_mint == NATIVE_SOL_MINT {
        7
    } else {
        10
    };
    gpu_bond.reputation_weight = compute_reputation_weight(
        gpu_bond.bonded_amount,
        cfg.max_bond_cap,
        gpu_bond.epochs_clean,
    );
    update_registry_weight(&mut accounts[reg_idx], program_id, &gpu_bond)?;
    store_bond(&mut accounts[6], &gpu_bond)?;

    job.status = JobStatus::Settled as u8;
    let mut j_dst = crate::cpi::writable_data(&mut accounts[2])?;
    job.pack(&mut j_dst)
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(())
}

#[inline(never)]
fn handle_settle_job(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 8 || body.len() != 8 {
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
        JobMode::Optimistic | JobMode::ZeroCustodian => {
            let ready = job
                .response_slot
                .checked_add(cfg.challenge_window_slots)
                .ok_or(err(DreggError::ArithmeticOverflow))?;
            if clock.slot < ready {
                return Err(err(DreggError::ChallengeWindowActive));
            }
        }
        JobMode::EagerPqVfhe => {
            if job.vfhe_verified != 1 || job.escrow_amount != 0 {
                return Err(err(DreggError::VfheNotVerified));
            }
        }
    }

    if mode == JobMode::ZeroCustodian {
        return execute_zero_custodian_settlement(program_id, accounts, &cfg, &model, &mut job);
    }
    if accounts.len() < 13 {
        return Err(err(DreggError::InvalidInstruction));
    }
    execute_job_settlement(program_id, accounts, &cfg, &model, &mut job)
}

/// Atomically settle an `EagerPqVfhe` job (paid or zero-escrow) by verifying chained
/// `BPS2` (`BatchSumcheckSession`) + `ZCLB` (`ZeroCopyOuterLabState`, `0 B` heap) accounts
/// owned by `cfg.batch_sumcheck_program_id` and bound to `(model_root, prompt_root, response_root)`.
#[inline(never)]
fn handle_settle_from_batch_sumcheck(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if body.len() != 8 || accounts.len() < 15 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body.try_into().unwrap());

    let cfg = load_config(&accounts[0], program_id)?;
    let model = load_model(&accounts[1], program_id)?;
    let mut job = load_job(&accounts[2], program_id)?;
    if job.job_id != job_id
        || job.model_id != model.model_id
        || job.mode != JobMode::EagerPqVfhe as u8
        || job.status != JobStatus::Responded as u8
        || job.column_case != [0; 32]
        || job.prompt_is_cid != 1
        || job.prompt_len != 32
        || job.response_is_cid != 1
        || job.response_len != 32
        || cfg.batch_sumcheck_program_id == [0; 32]
    {
        return Err(err(DreggError::InvalidJobStatus));
    }

    let base_len = if job.payment_mint == NATIVE_SOL_MINT {
        13
    } else {
        16
    };
    if accounts.len() != base_len + 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }

    let verifier_id = Address::new_from_array(cfg.batch_sumcheck_program_id);
    let bpsc_acc = &accounts[base_len];
    let zclb_acc = &accounts[base_len + 1];
    if !bpsc_acc.owned_by(&verifier_id) || !zclb_acc.owned_by(&verifier_id) {
        return Err(err(DreggError::BatchSumcheckInvalid));
    }

    {
        let bpsc = bpsc_acc.try_borrow()?;
        let zclb = zclb_acc.try_borrow()?;
        if bpsc.len() < BPSC_STATE_LEN
            || bpsc[SC_OFF_MAGIC..SC_OFF_MAGIC + 4] != BPSC_STATE_MAGIC
            || bpsc[SC_OFF_VERIFIED] != 1
            || bpsc[SC_OFF_IO_VERIFIED] != 1
            || bpsc[SC_OFF_RANGE_VERSION] != 1
            || bpsc[SC_OFF_Q_MOD..SC_OFF_Q_MOD + 8] != Q5.to_le_bytes()
        {
            return Err(err(DreggError::BatchSumcheckInvalid));
        }

        let v_p = bpsc[SC_OFF_V_P] as usize;
        let v_m = bpsc[SC_OFF_V_M] as usize;
        let v_k = bpsc[SC_OFF_V_K] as usize;
        let v_n = bpsc[SC_OFF_V_N] as usize;
        let v_w = v_p + v_k + v_n;
        // Support zero-padded power-of-2 dimensions (e.g. real Bonsai K = 5120 -> 8192 = 2^13)
        // alongside power-of-2 test models, binding strictly to `model.batch_sumcheck_weight_root`.
        let pad_m = model.dim_m.checked_next_power_of_two();
        let pad_k = model.dim_k.checked_next_power_of_two();
        let pad_n = model.dim_n.checked_next_power_of_two();
        if v_w == 0
            || v_w > MAX_SUMCHECK_VARS
            || model.batch_sumcheck_weight_root == [0; 32]
            || 1u32.checked_shl(v_m as u32) != pad_m
            || 1u32.checked_shl(v_k as u32) != pad_k
            || 1u32.checked_shl(v_n as u32) != pad_n
        {
            return Err(err(DreggError::BatchSumcheckInvalid));
        }

        // Exact cryptographic binding to (batch_sumcheck_weight_root, prompt_root, response_root).
        if bpsc[SC_OFF_WEIGHT_ROOT..SC_OFF_WEIGHT_ROOT + 32] != model.batch_sumcheck_weight_root
            || bpsc[SC_OFF_BATCH_B_ROOT..SC_OFF_BATCH_B_ROOT + 32] != job.prompt_data[..32]
            || bpsc[SC_OFF_BATCH_Y_ROOT..SC_OFF_BATCH_Y_ROOT + 32] != job.response_data[..32]
        {
            return Err(err(DreggError::BatchSumcheckInvalid));
        }

        // Verify chained zero-copy succinct Ring71+OuterLab static weight opening (`ZCLB` v3,
        // zero plaintext weights uploaded on-chain).
        if zclb.len() < FIXED_HEADER_LEN
            || zclb[OFF_MAGIC..OFF_MAGIC + 4] != ZCLB_STATE_MAGIC
            || zclb[OFF_MODE] != MODE_STATIC_WEIGHT_OPENING
            || zclb[OFF_PHASE] != PHASE_VERIFIED
            || zclb[OFF_VERIFIED] != 1
            || zclb[OFF_TRANSCRIPT_VERSION] != 3
            || zclb[OFF_V_W] as usize != v_w
            || zclb[OFF_STMT_DIGEST..OFF_STMT_DIGEST + 32]
                != bpsc[SC_OFF_WEIGHT_ROOT..SC_OFF_WEIGHT_ROOT + 32]
            || zclb[OFF_W_EVAL..OFF_W_EVAL + 40] != bpsc[SC_OFF_W_EVAL..SC_OFF_W_EVAL + 40]
            || zclb[OFF_R_PT..OFF_R_PT + v_w * 40] != bpsc[SC_OFF_R_PT..SC_OFF_R_PT + v_w * 40]
        {
            return Err(err(DreggError::BatchSumcheckInvalid));
        }
    }

    job.vfhe_verified = 1;
    execute_job_settlement(program_id, &mut accounts[..base_len], &cfg, &model, &mut job)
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

/// Consume a verified standalone zero-copy `ZCLB` account (`r1` or full `r2` `n0 = 900`, `0 B` heap)
/// owned by `cfg.batch_sumcheck_program_id` for a zero-escrow diagnostic `EagerPqVfhe` job.
#[inline(never)]
fn handle_verify_zclb_diagnostic(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let [cfg_acc, job_acc, zclb_acc] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let job_id = u64::from_le_bytes(body.try_into().unwrap());
    let cfg = load_config(cfg_acc, program_id)?;
    let mut job = load_job(job_acc, program_id)?;
    if job.job_id != job_id
        || job.mode != JobMode::EagerPqVfhe as u8
        || job.status != JobStatus::Responded as u8
        || job.vfhe_verified != 0
        || job.escrow_amount != 0
        || job.prompt_is_cid != 0
        || cfg.batch_sumcheck_program_id == [0; 32]
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if !zclb_acc.owned_by(&Address::new_from_array(cfg.batch_sumcheck_program_id)) {
        return Err(err(DreggError::Ring71VerifyFailed));
    }
    {
        let zclb = zclb_acc.try_borrow()?;
        if zclb.len() < FIXED_HEADER_LEN
            || zclb[OFF_MAGIC..OFF_MAGIC + 4] != ZCLB_STATE_MAGIC
            || zclb[OFF_MODE] != MODE_STANDALONE_OLAB
            || zclb[OFF_PHASE] != PHASE_VERIFIED
            || zclb[OFF_VERIFIED] != 1
            || zclb[OFF_TRANSCRIPT_VERSION] != 1
            || zclb[OFF_STMT_DIGEST..OFF_STMT_DIGEST + 32] != job.settled_root
        {
            return Err(err(DreggError::Ring71VerifyFailed));
        }
    }
    job.vfhe_verified = 1;
    let mut j_dst = crate::cpi::writable_data(job_acc)?;
    job.pack(&mut j_dst)
        .ok_or(err(DreggError::InvalidAccountData))
}

#[inline(never)]
fn handle_close_proof_buffer(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 2 || body.len() != 8 {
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

    let buf_acc = &mut rest[0];
    let _ = verify_pda(
        buf_acc.address(),
        &[seeds::PROOF_BUF, &id_bytes, &up_pk],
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
    close_pda_account(buf_acc, uploader)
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
        b.withdraw_locked_until_slot = b.withdraw_locked_until_slot.max(deadline);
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
    if bonds.len() != 3 || body.len() != CORE + 96 + 64 {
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
    let heads =
        core::array::from_fn(|j| body[CORE + j * 32..CORE + (j + 1) * 32].try_into().unwrap());
    r.prev_commits = heads;
    let scope = ErasureScope {
        program: *program.as_array(),
        job_id: job.job_id,
    };
    let digest = r.attestation_digest(&scope);
    if digest != job.settled_root
        || r.realm != job.job_id
        || r.target != job.job_id
    {
        return Err(invalid());
    }
    // Enforce chaining against the real pre-erasure custody heads anchored on `PromptJob`
    // at `POST_RESPONSE` (never self-comparing `r.prev_commits` against itself).
    r.verify_chained(&job.custody_heads).map_err(|_| invalid())?;
    dreggference_wire::ed25519_strict::verify_ed25519_strict(
        &job.committee[i],
        &digest,
        body[CORE + 96..].try_into().unwrap(),
    )
    .map_err(|_| invalid())?;
    release_challenge(&mut bonds[i], program, &job.committee[i])?;
    job.liveness_commitments[i] = r.commits[i];
    if !job.liveness_commitments.contains(&[0; 32]) {
        // Every engine signed the identical complete transition. Advance all 3 operators'
        // persisted `last_custody_commit` heads to the newly verified post-erasure commitments.
        for (j, acc) in bonds.iter_mut().enumerate() {
            let mut bond = committee_bond(acc, program, &job.committee[j])?;
            bond.last_custody_commit = job.liveness_commitments[j];
            store_bond(acc, &bond)?;
        }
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

pub(crate) fn release_challenge(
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
    // Anchor expected pre-erasure heads strictly to `job.custody_heads` persisted on-chain at
    // `POST_RESPONSE` (never self-comparing `receipt.prev_commits` against itself).
    let expected_heads = job.custody_heads;
    let scope = ErasureScope {
        program: *program_id.as_array(),
        job_id: job.job_id,
    };
    let expected_msg = receipt.attestation_digest(&scope);
    if expected_msg != job.settled_root {
        return Err(err(DreggError::InvalidErasureReceipt));
    }
    if receipt.realm != job.job_id || receipt.target != job.job_id {
        return Err(err(DreggError::InvalidErasureReceipt));
    }
    // Accept EITHER Solana's native Ed25519SigVerify precompile (`accounts[3] == Instructions` sysvar,
    // ~25k CU on live clusters) OR standalone in-SBF strict Ed25519 verification (`accounts.len() == 7`,
    // zero precompile dependency for in-process `LiteSVM::new()`).
    if accounts.len() == 8 {
        receipt
            .verify_chained(&expected_heads)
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
            .verify_settlement(&scope, &job.committee, &expected_heads)
            .map_err(|_| err(DreggError::InvalidErasureReceipt))?;
    }

    for (i, account) in accounts[first..first + 3].iter_mut().enumerate() {
        let mut bond = committee_bond(account, program_id, &job.committee[i])?;
        if job.liveness_commitments[i] == [0; 32] {
            bond.active_challenges = bond
                .active_challenges
                .checked_sub(1)
                .ok_or(ProgramError::InvalidAccountData)?;
        }
        bond.last_custody_commit = receipt.commits[i];
        store_bond(account, &bond)?;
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
pub(crate) fn slash_operator_bond_indexed(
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
    let slash_total =
        ((total_at_risk as u128) * (cfg.slash_bps as u128) / (BPS_DENOM as u128)) as u64;
    // Even when `total_at_risk == 0` (or `slash_total == 0`), always update bond state
    // (`slashed_count`, `epochs_clean = 0`, `active = 0`, registry eviction); skip only token CPIs.
    if slash_total > 0 {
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
    let _offender_pk: [u8; 32] = body[8..40].try_into().unwrap();

    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    require_program_owned(&accounts[1], program_id)?;
    require_program_owned(&accounts[2], program_id)?;
    require_program_owned(&accounts[5], program_id)?;

    let submitter_pk = *accounts[0].address().as_array();
    let mut model = load_model(&accounts[3], program_id)?;
    let mut job = load_job(&accounts[4], program_id)?;
    let cfg = load_config(&accounts[1], program_id)?;
    if Clock::get()?.slot >= job.response_slot.saturating_add(cfg.challenge_window_slots) {
        return Err(err(DreggError::ChallengeWindowExpired));
    }
    if job.mode != JobMode::Optimistic as u8 || job.column_case != [0; 32] || model.block_admissible_flag != 1 || job.job_id != job_id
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
        TileOpeningKind::Registered(_) | TileOpeningKind::Ptq1(_) => Err(err(DreggError::TileDisputeFailed)),
        TileOpeningKind::InadmissiblePtq1Block {
            prime_idx,
            bl,
            bj,
            off_diag_idx,
            opening,
        } => {
            // An inadmissible registered PTQ1 block is a model-registration defect (`cfg.authority`
            // registered the bad weights), NOT responder fraud. Deactivate the bad model and cancel
            // the job (returning 100% escrow to the user) without slashing honest responders!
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
            model.block_admissible_flag = 0;
            model.pack(&mut crate::cpi::writable_data(&mut accounts[3])?)
                .ok_or(err(DreggError::InvalidAccountData))?;
            job.status = JobStatus::Cancelled as u8;
            let mut j_dst = crate::cpi::writable_data(&mut accounts[4])?;
            job.pack(&mut j_dst)
                .ok_or(err(DreggError::InvalidAccountData))?;
            Ok(())
        }
    }
}

/// Consume a column court verdict for the attested matrix input and output roots.
/// Supports both 3-custodian `Optimistic` jobs (17 accounts, slashing all 3 custodians) and
/// direct `ZeroCustodian` jobs (13 accounts, slashing the single bonded GPU worker 50/50).
#[inline(never)]
fn handle_col_verdict(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !matches!(accounts.len(), 13 | 17) || !body.is_empty() || !accounts[0].is_signer() {
        return Err(ProgramError::InvalidArgument);
    }
    let cfg = load_config(&accounts[1], program)?;
    let mut job = load_job(&accounts[3], program)?;
    let model = load_model(&accounts[10], program)?;
    let is_zc = job.is_zero_custodian();
    let opener_idx = if is_zc { 12 } else { 16 };
    if (is_zc && accounts.len() != 13) || (!is_zc && accounts.len() != 17) {
        return Err(ProgramError::InvalidArgument);
    }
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
        || job.column_opener != accounts[opener_idx].address().to_bytes()
        || model.model_id != job.model_id
        || job.prompt_is_cid != 1
        || job.response_is_cid != 1
        || !COL_DISPUTE_WIDTHS.contains(&(model.dim_k as usize))
        || model.dim_n as usize > COL_DISPUTE_MAX_N
        || model.dim_r != 128
        || cfg.col_dispute_program_id == [0; 32]
        || !accounts[11].owned_by(&Address::new_from_array(cfg.col_dispute_program_id))
    {
        return Err(err(DreggError::InvalidJobStatus));
    }
    {
        let v = accounts[11].try_borrow()?;
        let width_matches = if model.dim_k as usize == COL_DISPUTE_SBF_K {
            v.len() == COL_DISPUTE_JOB_SIZE
        } else {
            v.len() == COL_DISPUTE_JOB_SIZE_EXT && v[198..202] == model.dim_k.to_le_bytes()
        };
        if !width_matches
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
    if is_zc {
        // Release both `POST_RESPONSE` and `OPEN_COLUMN_CASE` bond locks on the single GPU worker.
        release_challenge(&mut accounts[4], program, &job.gpu_worker)?;
        release_challenge(&mut accounts[4], program, &job.gpu_worker)?;
        if job.slashed_mask & 1 == 0 {
            job.slashed_mask |= 1;
            slash_operator_bond_indexed(
                program,
                accounts,
                12, // Award the 50% bounty to the recorded case opener.
                1,
                2,
                4,
                5,
                6,
                7,
                8,
                9,
                &job.gpu_worker,
            )?;
        }
    } else {
        for (i, (bi, vi)) in [(4, 5), (12, 13), (14, 15)].into_iter().enumerate() {
            release_challenge(&mut accounts[bi], program, &job.committee[i])?;
            if job.status == JobStatus::Challenged as u8 && job.liveness_commitments[i] == [0; 32] {
                release_challenge(&mut accounts[bi], program, &job.committee[i])?;
            }
            if job.slashed_mask & (1 << i) != 0 {
                continue;
            }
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
    }
    transfer_pda_lamports_indexed(accounts, 3, opener_idx, COLUMN_BOND_LAMPORTS)?;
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
    if accounts.len() != 8 && accounts.len() != 10 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let (head, bond_accs) = accounts.split_at_mut(7);
    let [cfg_acc, job_acc, model_acc, case, court, opener, system] = head else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let cfg = load_config(cfg_acc, program)?;
    let mut job = load_job(job_acc, program)?;
    let slot = Clock::get()?.slot;
    let model = load_model(model_acc, program)?;
    let is_zc = job.is_zero_custodian();
    let expected_bonds = if is_zc { 1 } else { 3 };
    if !body.is_empty()
        || !matches!(
            JobMode::from_u8(job.mode),
            Some(JobMode::Optimistic | JobMode::ZeroCustodian)
        )
        || bond_accs.len() != expected_bonds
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
        || !COL_DISPUTE_WIDTHS.contains(&(model.dim_k as usize))
        || model.dim_n as usize > COL_DISPUTE_MAX_N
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
    let mut data_buf = [0u8; 141];
    data_buf[0] = 6;
    data_buf[1..33].copy_from_slice(&model.ptq1_merkle_root);
    data_buf[33..37].copy_from_slice(&model.dim_n.to_le_bytes());
    data_buf[37..41].copy_from_slice(&model.dim_m.to_le_bytes());
    data_buf[41..73].copy_from_slice(&job.prompt_data[..32]);
    data_buf[73..105].copy_from_slice(&job.responder);
    data_buf[105..137].copy_from_slice(&job.response_data[..32]);
    let data: &[u8] = if model.dim_k as usize == COL_DISPUTE_SBF_K {
        &data_buf[..137]
    } else {
        data_buf[137..141].copy_from_slice(&model.dim_k.to_le_bytes());
        &data_buf[..141]
    };
    let metas = [
        InstructionAccount::writable_signer(case.address()),
        InstructionAccount::readonly_signer(job_acc.address()),
    ];
    let ix = InstructionView {
        program_id: court.address(),
        accounts: &metas,
        data,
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
    if is_zc {
        let mut bond = committee_bond(&bond_accs[0], program, &job.gpu_worker)?;
        bond.withdraw_locked_until_slot = bond.withdraw_locked_until_slot.max(job.column_deadline);
        bond.active_challenges = bond
            .active_challenges
            .checked_add(1)
            .ok_or(ProgramError::ArithmeticOverflow)?;
        store_bond(&mut bond_accs[0], &bond)?;
    } else {
        for (i, acc) in bond_accs.iter_mut().enumerate() {
            let mut bond = committee_bond(acc, program, &job.committee[i])?;
            bond.withdraw_locked_until_slot =
                bond.withdraw_locked_until_slot.max(job.column_deadline);
            bond.active_challenges = bond
                .active_challenges
                .checked_add(1)
                .ok_or(ProgramError::ArithmeticOverflow)?;
            store_bond(acc, &bond)?;
        }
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
    if !body.is_empty() || !matches!(accounts.len(), 5 | 7) {
        return Err(ProgramError::InvalidInstructionData);
    }
    let cfg = load_config(&accounts[0], program)?;
    let mut job = load_job(&accounts[1], program)?;
    let is_zc = job.is_zero_custodian();
    if (is_zc && accounts.len() != 5) || (!is_zc && accounts.len() != 7) {
        return Err(ProgramError::InvalidInstructionData);
    }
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
    if is_zc {
        release_challenge(&mut accounts[4], program, &job.gpu_worker)?;
    } else {
        for i in 0..3 {
            release_challenge(&mut accounts[4 + i], program, &job.committee[i])?;
        }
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

fn load_fba_record(
    account: &AccountView,
    program_id: &Address,
) -> Result<FbaBatchRecord, ProgramError> {
    require_program_owned(account, program_id)?;
    let state =
        FbaBatchRecord::unpack(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(account, program_id, &[seeds::FBA_BATCH, &state.batch], state.bump)?;
    Ok(state)
}

/// Freeze a Dark FBA (`FBA1`, `142 B` bonded layout) batch via PDA-signed CPI to
/// `cfg.darkfba_program_id` opcode 6, requiring **3-of-3 Ed25519 committee consent** over
/// `(program_id, fba_batch, num_orders, book_root, clearing_fee, deadline_slot)`, a non-zero
/// `clearing_fee`, and pinning `(require_bonded = 1, bond_program, source_record)` inside `FBA1`.
#[inline(never)]
fn handle_freeze_bonded_fba_batch(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    use pinocchio::instruction::{InstructionAccount, InstructionView};
    let [creator, cfg_acc, reg_acc, fba_batch, fba_record, darkfba_prog, b0, b1, b2, hashes, _system, ixs_acc] =
        accounts
    else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let args = FreezeBondedFbaArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !creator.is_signer()
        || !creator.is_writable()
        || !fba_batch.is_signer()
        || !fba_batch.is_writable()
        || !darkfba_prog.executable()
        || fba_record.data_len() != 0
        || hashes.address().as_array() != &SLOT_HASHES_ID
        || args.clearing_fee == 0
    {
        return Err(err(DreggError::InvalidInstruction));
    }

    let cfg = load_config(cfg_acc, program_id)?;
    if cfg.darkfba_program_id == [0; 32]
        || darkfba_prog.address().as_array() != &cfg.darkfba_program_id
        || !fba_batch.owned_by(darkfba_prog.address())
        || fba_batch.data_len() != FBA_BONDED_STATE_SIZE
    {
        return Err(err(DreggError::FbaSettlementInvalid));
    }

    let reg = load_registry(reg_acc, program_id)?;
    if reg.count < 3 {
        return Err(err(DreggError::InsufficientOperators));
    }

    let clock = Clock::get()?;
    if args.beacon_slot > clock.slot || clock.slot.saturating_sub(args.beacon_slot) > 64 {
        return Err(err(DreggError::InvalidJobStatus));
    }
    let min_deadline = clock
        .slot
        .checked_add(cfg.erasure_window_slots)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let max_deadline = clock
        .slot
        .saturating_add(cfg.erasure_window_slots.saturating_mul(4));
    if args.deadline_slot < min_deadline || args.deadline_slot > max_deadline {
        return Err(err(DreggError::InvalidInstruction));
    }
    let beacon_hash: [u8; 32] = {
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
        let history = &entries[..count as usize * 40];
        let row = history
            .chunks_exact(40)
            .find(|r| u64::from_le_bytes(r[..8].try_into().unwrap()) == args.beacon_slot)
            .ok_or(err(DreggError::InvalidJobStatus))?;
        row[8..40].try_into().unwrap()
    };

    let batch_pk = *fba_batch.address().as_array();
    let batch_seed = u64::from_le_bytes(batch_pk[..8].try_into().unwrap());
    let committee = select_committee(
        program_id.as_array(),
        reg.active_slice(),
        &reg.weights[..reg.count as usize],
        &beacon_hash,
        batch_seed,
    )
    .ok_or(err(DreggError::InsufficientOperators))?;

    // Require explicit 3-of-3 Ed25519 committee consent over
    // `(program_id, fba_batch, num_orders, book_root, clearing_fee, deadline_slot)` via the
    // immediately preceding `Ed25519SigVerify` precompile instruction.
    let consent_msg = fba_freeze_digest(
        program_id.as_array(),
        &batch_pk,
        args.num_orders,
        &args.book_root,
        args.clearing_fee,
        args.deadline_slot,
    );
    {
        let instructions = Instructions::try_from(&*ixs_acc)?;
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
        let signatures =
            core::array::from_fn(|i| data[172 + i * 64..236 + i * 64].try_into().unwrap());
        if !verify_ed25519_batch3_ix_data(data, &committee, &consent_msg, &signatures) {
            return Err(err(DreggError::Unauthorized));
        }
    }

    let deadline_slot = args.deadline_slot;
    for (i, acc) in [b0, b1, b2].into_iter().enumerate() {
        let mut bond = committee_bond(acc, program_id, &committee[i])?;
        if bond.active == 0 || bond.bonded_amount < cfg.min_operator_bond {
            return Err(err(DreggError::OperatorNotActive));
        }
        bond.active_challenges = bond
            .active_challenges
            .checked_add(1)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        bond.withdraw_locked_until_slot = bond.withdraw_locked_until_slot.max(deadline_slot);
        store_bond(acc, &bond)?;
    }

    let rec_bump = verify_pda(
        fba_record.address(),
        &[seeds::FBA_BATCH, &batch_pk],
        program_id,
    )?;
    let bump_s = [rec_bump];
    let rec_seeds = [
        Seed::from(seeds::FBA_BATCH),
        Seed::from(&batch_pk[..]),
        Seed::from(&bump_s),
    ];
    create_pda_account(
        creator,
        fba_record,
        FbaBatchRecord::LEN,
        program_id,
        &rec_seeds,
    )?;
    Transfer {
        from: creator,
        to: fba_record,
        lamports: args.clearing_fee,
    }
    .invoke()?;

    let rec = FbaBatchRecord {
        batch: batch_pk,
        creator: *creator.address().as_array(),
        committee,
        num_orders: args.num_orders,
        book_root: args.book_root,
        clearing_fee: args.clearing_fee,
        freeze_slot: clock.slot,
        deadline_slot,
        status: FbaBatchStatus::Frozen as u8,
        price: 0,
        dual: 0,
        volume: 0,
        fill_root: [0; 32],
        bump: rec_bump,
    };
    {
        rec.pack(&mut crate::cpi::writable_data(fba_record)?)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    // CPI into `dreggference-darkfba` opcode 6 (PDA-signed by `fba_record`) to freeze the
    // 142-byte bonded `FBA1` batch state pinning `require_bonded = 1`, `bond_program`, and
    // `source_record` (blocks opcodes 1/2, pins bond_program, and blocks closure while Frozen).
    let mut cpi_data = [0u8; 67];
    cpi_data[0] = 6;
    cpi_data[1..3].copy_from_slice(&args.num_orders.to_le_bytes());
    cpi_data[3..35].copy_from_slice(&args.book_root);
    cpi_data[35..67].copy_from_slice(program_id.as_ref());
    let metas = [
        InstructionAccount::writable_signer(fba_batch.address()),
        InstructionAccount::readonly_signer(fba_record.address()),
    ];
    let ix = InstructionView {
        program_id: darkfba_prog.address(),
        accounts: &metas,
        data: &cpi_data,
    };
    pinocchio::cpi::invoke_signed(&ix, &[&*fba_batch, &*fba_record], &[Signer::from(&rec_seeds)])
}

/// Settle a `$DREGG`-bonded Dark FBA batch once `dreggference-darkfba` marks `FBA1.settled == 1`,
/// releasing the 3 custodians' bond locks and distributing the escrowed clearing fee (85/15).
#[inline(never)]
fn handle_settle_bonded_fba_batch(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 10 || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[0], program_id)?;
    let mut rec = load_fba_record(&accounts[1], program_id)?;
    if rec.status != FbaBatchStatus::Frozen as u8
        || cfg.darkfba_program_id == [0; 32]
        || accounts[2].address().as_array() != &rec.batch
        || !accounts[2].owned_by(&Address::new_from_array(cfg.darkfba_program_id))
    {
        return Err(err(DreggError::FbaSettlementInvalid));
    }

    let (price, dual, volume, fill_root) = {
        let fba = accounts[2].try_borrow()?;
        if fba.len() != FBA_BONDED_STATE_SIZE
            || fba[FBA_OFF_MAGIC..FBA_OFF_MAGIC + 4] != FBA_STATE_MAGIC
            || fba[FBA_OFF_NUM_ORDERS..FBA_OFF_NUM_ORDERS + 2] != rec.num_orders.to_le_bytes()
            || fba[FBA_OFF_BOOK_ROOT..FBA_OFF_BOOK_ROOT + 32] != rec.book_root
            || fba[FBA_OFF_SETTLED] != 1
            || fba[FBA_OFF_REQUIRE_BONDED] != 1
            || fba[FBA_OFF_BOND_PROGRAM..FBA_OFF_BOND_PROGRAM + 32] != *program_id.as_ref()
            || fba[FBA_OFF_SOURCE_RECORD..FBA_OFF_SOURCE_RECORD + 32]
                != *accounts[1].address().as_ref()
        {
            return Err(err(DreggError::FbaSettlementInvalid));
        }
        let price = fba[FBA_OFF_PRICE];
        let dual = fba[FBA_OFF_DUAL];
        let volume = u32::from_le_bytes(fba[FBA_OFF_VOLUME..FBA_OFF_VOLUME + 4].try_into().unwrap());
        let fill_root: [u8; 32] = fba[FBA_OFF_FILL_ROOT..FBA_OFF_FILL_ROOT + 32]
            .try_into()
            .unwrap();
        (price, dual, volume, fill_root)
    };

    for i in 0..3 {
        if accounts[6 + i].address().as_array() != &rec.committee[i] {
            return Err(err(DreggError::Unauthorized));
        }
    }
    let (cust_payouts, treasury_payout) =
        compute_fba_fee_split(rec.clearing_fee, cfg.treasury_bps)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
    if treasury_payout > 0 && accounts[9].address().as_array() != &cfg.builder_treasury {
        return Err(err(DreggError::Unauthorized));
    }

    for i in 0..3 {
        release_challenge(&mut accounts[3 + i], program_id, &rec.committee[i])?;
    }
    for i in 0..3 {
        transfer_pda_lamports_indexed(accounts, 1, 6 + i, cust_payouts[i])?;
    }
    transfer_pda_lamports_indexed(accounts, 1, 9, treasury_payout)?;

    rec.price = price;
    rec.dual = dual;
    rec.volume = volume;
    rec.fill_root = fill_root;
    rec.status = FbaBatchStatus::Settled as u8;
    rec.pack(&mut crate::cpi::writable_data(&mut accounts[1])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// Slash the 3 `$DREGG`-bonded custodians if their frozen Dark FBA batch remains unsettled
/// past `deadline_slot`, refunding the escrowed clearing fee to the batch creator.
#[inline(never)]
fn handle_slash_bonded_fba_timeout(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 16 || !body.is_empty() || !accounts[0].is_signer() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[1], program_id)?;
    let mut rec = load_fba_record(&accounts[3], program_id)?;
    if rec.status != FbaBatchStatus::Frozen as u8
        || cfg.darkfba_program_id == [0; 32]
        || accounts[4].address().as_array() != &rec.batch
        || !accounts[4].owned_by(&Address::new_from_array(cfg.darkfba_program_id))
        || accounts[5].address().as_array() != &rec.creator
    {
        return Err(err(DreggError::FbaSettlementInvalid));
    }
    if Clock::get()?.slot < rec.deadline_slot {
        return Err(err(DreggError::ErasureWindowNotExpired));
    }
    {
        let fba = accounts[4].try_borrow()?;
        if fba.len() != FBA_BONDED_STATE_SIZE
            || fba[FBA_OFF_MAGIC..FBA_OFF_MAGIC + 4] != FBA_STATE_MAGIC
            || fba[FBA_OFF_SETTLED] != 0
            || fba[FBA_OFF_REQUIRE_BONDED] != 1
            || fba[FBA_OFF_BOND_PROGRAM..FBA_OFF_BOND_PROGRAM + 32] != *program_id.as_ref()
            || fba[FBA_OFF_SOURCE_RECORD..FBA_OFF_SOURCE_RECORD + 32]
                != *accounts[3].address().as_ref()
        {
            return Err(err(DreggError::FbaSettlementInvalid));
        }
    }

    for i in 0..3 {
        let bond_idx = 6 + 2 * i;
        release_challenge(&mut accounts[bond_idx], program_id, &rec.committee[i])?;
        slash_operator_bond_indexed(
            program_id,
            accounts,
            0,
            1,
            2,
            bond_idx,
            bond_idx + 1,
            12,
            13,
            14,
            15,
            &rec.committee[i],
        )?;
    }

    transfer_pda_lamports_indexed(accounts, 3, 5, rec.clearing_fee)?;
    rec.clearing_fee = 0;
    rec.status = FbaBatchStatus::Slashed as u8;
    rec.pack(&mut crate::cpi::writable_data(&mut accounts[3])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

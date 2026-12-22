// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc instruction processor for `dreggference-program` (opcodes `0..=11`, `14..=34`, `45..=48`,
//! `64..=71` and `80..=90`, `0 B` heap).

use dreggference_wire::anon_pool::{
    decode_qsag_spend_atomic_1tx, AnonPoolHeader, AnonPoolParams, AnonPoolState,
    DepositAnonPoolLeafArgs, InitAnonPoolArgs, PoolVaultState,
    ANON_POOL_STATE_LEN, DEPOSIT_MODE_DIRECT_SIGNER, DEPOSIT_MODE_QSAG_ATOMIC_1TX,
    POOL_VAULT_STATE_LEN, QSAG_PROFILE_CAT1_1TX, QSAG_PROFILE_EV80_1TX, QSAG_VAULT_BYTES,
    QSAG_VAULT_MAGIC, QSAG_VAULT_PROFILE_OFFSET, SEED_ANON_POOL, SEED_ANON_POOL_VAULT,
};
use dreggference_wire::pool_spend::POOL_QUAD_DEPTH;
use dreggference_wire::receipt::{
    dispute58_width, expected_manifest_depth, ix as dispute_ix, manifest_root_from_path_bytes,
    ManifestEntry,
};
use dreggference_wire::col_dispute::{
    ptq1_block_leaf_hash, COL_DISPUTE_MAX_N, PTQ1_BLOCK_BYTES, TILE,
};
use dreggference_wire::protocol::{
    compute_reputation_weight, compute_slash_split, ix,
    ptq1_check_defect_noalloc, seeds, BondOperatorArgs, DisputeWinningTileArgs,
    DreggError, InitConfigArgs, ModelRecord, OperatorBond, ProtocolConfig, RegisterModelArgs,
    RegisterStreamModelArgs, UpdateConfigArgs, UpdateModelRecordArgs, BPS_DENOM, LOADER_ID, MAX_CLEAN_EPOCHS,
    MAX_MANIFEST_MATRICES, MAX_ROYALTY_BPS, MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS, NATIVE_SOL_MINT,
    TOKEN_2022_PROGRAM_ID,
};
use dreggference_wire::{node_hash, Prime, PRIMES18};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{clock::Clock, instructions::Instructions, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;
use solana_sha256_hasher::hashv;

use crate::bond_dispute;
use crate::coreceipt_flash;
use crate::ed448_slash;
use crate::pay_channel;
use crate::pool5_memo;
use dreggference_wire::pool5_memo::{accounts as memo_accounts, ix as memo_ix};
use crate::pq_tab;
use crate::scan_slash;
use crate::spine_vault;
use dreggference_wire::coreceipt_flash::{accounts as cf_accounts, ix as cf_ix};
use dreggference_wire::pool5_association as association;
use dreggference_wire::spine_vault::{accounts as spine_accounts, ix as spine_ix};
use dreggference_wire::ed448_slash::ix as ed448_ix;
use dreggference_wire::pq_receipt::ix as mldsa_ix;
use dreggference_wire::pay_channel::{accounts as vault_accounts, ix as vault_ix};
use dreggference_wire::hop_slash::{accounts as hop_accounts, ix as hop_ix};
use dreggference_wire::scan_slash::{accounts as scan_accounts, ix as scan_ix};
use dreggference_wire::tab_escrow::{accounts as tab_accounts, ix as tab_ix};
use dreggference_wire::pool5_ledger::{ix as ledger_ix, retain_accounts as ledger_retain};
use crate::cpi::{
    close_pda_account, create_pda_account, err, is_token_2022_program, token_account_amount,
    token_close_account, token_initialize_account3, token_transfer_checked,
    validate_transfer_mint, verify_pda, writable_data, SPL_TOKEN_ACCOUNT_LEN,
};

pub fn process_instruction(
    program_id: &Address,
    accounts: &mut [AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    let (&op, body) = instruction_data
        .split_first()
        .ok_or(err(DreggError::InvalidInstruction))?;

    use dreggference_wire::solana_fill::origin as xc;
    let system_index = match op {
        dreggference_wire::pool5_short::OP => Some(3),
        xc::RESERVE => Some(2),
        ix::INIT_CONFIG => Some(2),
        ix::REGISTER_MODEL => Some(3),
        ix::BOND_OPERATOR => Some(7),
        dreggference_wire::operator_endpoint::PUBLISH_OPERATOR_ENDPOINT => Some(3),
        dispute_ix::OPEN_BOND_DISPUTE => Some(6),
        dispute_ix::SETTLE_BOND_SLASH => Some(11),
        ix::INIT_ANON_POOL => Some(4),
        ix::OPEN_ANON_POOL_TAB => Some(tab_accounts::POOL_OPEN_LEN - 1),
        ed448_ix::REGISTER_OPERATOR_NODE_ID => Some(4),
        ed448_ix::ROTATE_OPERATOR_NODE_ID => Some(3),
        ed448_ix::OPEN_ED448_FRAUD_SLASH => Some(5),
        tab_ix::OPEN_PQ_TAB => Some(tab_accounts::OPEN_SYSTEM),
        mldsa_ix::PREPARE_MLDSA_KEY => Some(2),
        mldsa_ix::OPEN_MLDSA_RECEIPT_JOB | mldsa_ix::OPEN_MLDSA_FRAUD_STMT_JOB => Some(3),
        ledger_ix::OPEN_MLDSA_LEDGER_JOB | hop_ix::OPEN_MLDSA_LAYER_JOB => Some(3),
        ledger_ix::RETAIN_POOL5_PAYWORD => Some(ledger_retain::SYSTEM),
        ledger_ix::SPEND_POOL5_TICKET => Some(cf_accounts::SPEND_SYSTEM),
        scan_ix::INSTANT_SCAN_COLUMN_SLASH => Some(scan_accounts::SLASH_SYSTEM),
        hop_ix::SINGLE_HOP_COLUMN_SLASH => Some(hop_accounts::SYSTEM),
        vault_ix::OPEN_VAULT => Some(vault_accounts::OPEN_VAULT_SYSTEM),
        vault_ix::OPEN_PAY_CHANNEL => Some(vault_accounts::OPEN_CHANNEL_SYSTEM),
        spine_ix::INIT_ZK_SPINE_VAULT => Some(spine_accounts::INIT_SYSTEM),
        spine_ix::ASSERT_SPINE_TIP => Some(spine_accounts::ASSERT_SYSTEM),
        spine_ix::CHALLENGE_SPINE_TIP => Some(spine_accounts::CHALLENGE_SYSTEM),
        spine_ix::CLAIM_ZK_SPINE_OUTBOX => Some(spine_accounts::CLAIM_SYSTEM),
        spine_ix::DEPOSIT_DOMAIN_INFLOW => Some(spine_accounts::DEPOSIT_DOMAIN_SYSTEM),
        spine_ix::POWERCALL_CONSUME_PORT => Some(spine_accounts::PC_CONSUME_SYSTEM),
        spine_ix::POWERCALL_SEND_ASYNC => Some(spine_accounts::PC_SEND_SYSTEM),
        spine_ix::FULFILL_POWERCALL => Some(spine_accounts::PC_FULFILL_SYSTEM),
        spine_ix::EXECUTE_ANCHORCALL => Some(spine_accounts::ANCHORCALL_SYSTEM),
        cf_ix::INIT_POOL5 => Some(cf_accounts::INIT_SYSTEM),
        cf_ix::DEPOSIT_POOL5_NOTE => Some(cf_accounts::DEPOSIT_SYSTEM),
        cf_ix::SPEND_POOL5_PRIVATE => Some(cf_accounts::SPEND_SYSTEM),
        cf_ix::FLASH_BEGIN_CORECEIPT_FILL => Some(cf_accounts::FLASH_BEGIN_SYSTEM),
        cf_ix::FLASH_SETTLE_CORECEIPT_FILL => Some(cf_accounts::FLASH_SETTLE_SYSTEM),
        cf_ix::CANCEL_OR_RECLAIM_CORECEIPT => Some(cf_accounts::CANCEL_SYSTEM),
        cf_ix::SETTLE_OR_REFUND_POOL5_PAYWORD => Some(cf_accounts::PAYWORD_SYSTEM),
        cf_ix::EXECUTE_POOL5_JOINSPLIT => Some(cf_accounts::JOINSPLIT_SYSTEM),
        cf_ix::EXECUTE_POOL5_RFQ => Some(cf_accounts::RFQ_SYSTEM),
        association::ix::PUBLISH_POOL5_ASSOCIATION_ROOTS => Some(association::accounts::PUBLISH_SYSTEM),
        memo_ix::WRITE_POOL5_MEMO => Some(memo_accounts::WRITE_SYSTEM),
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
        dreggference_wire::pool5_short::OP => {
            coreceipt_flash::pool5_short::close(program_id, accounts, body)
        }
        ix::INIT_CONFIG => handle_init_config(program_id, accounts, body),
        ix::REGISTER_MODEL => handle_register_model(program_id, accounts, body),
        ix::BOND_OPERATOR => handle_bond_operator(program_id, accounts, body),
        ix::REQUEST_UNBOND => handle_request_unbond(program_id, accounts, body),
        ix::WITHDRAW_UNBOND => handle_withdraw_unbond(program_id, accounts, body),
        ix::ADVANCE_OPERATOR_EPOCH => handle_advance_operator_epoch(program_id, accounts, body),
        ix::DISPUTE_WINNING_TILE => handle_dispute_winning_tile(program_id, accounts, body),
        ix::UPDATE_CONFIG => handle_update_config(program_id, accounts, body),
        ix::UPDATE_MODEL_RECORD => handle_update_model_record(program_id, accounts, body),
        ix::DISPUTE_UNDECODABLE_SCALE => handle_dispute_undecodable_scale(program_id, accounts, body),
        ix::CLOSE_OPERATOR => handle_close_operator(program_id, accounts, body),
        dreggference_wire::operator_endpoint::PUBLISH_OPERATOR_ENDPOINT => {
            crate::operator_endpoint::publish(program_id, accounts, body)
        }
        dispute_ix::OPEN_BOND_DISPUTE => {
            bond_dispute::open_bond_dispute(program_id, accounts, body)
        }
        dispute_ix::SETTLE_BOND_SLASH => {
            bond_dispute::settle_bond_slash(program_id, accounts, body)
        }
        dispute_ix::RELEASE_BOND_DISPUTE => {
            bond_dispute::release_bond_dispute(program_id, accounts, body)
        }
        ix::INIT_ANON_POOL => handle_init_anon_pool(program_id, accounts, body),
        ix::DEPOSIT_ANON_POOL_LEAF => handle_deposit_anon_pool_leaf(program_id, accounts, body),
        ix::OPEN_ANON_POOL_TAB => pq_tab::open_anon_pool_tab(program_id, accounts, body),
        ed448_ix::REGISTER_OPERATOR_NODE_ID => {
            ed448_slash::register_node_id(program_id, accounts, body)
        }
        ed448_ix::ROTATE_OPERATOR_NODE_ID => ed448_slash::rotate_node_id(program_id, accounts, body),
        ed448_ix::OPEN_ED448_FRAUD_SLASH => ed448_slash::open_fraud(program_id, accounts, body),
        ed448_ix::STEP_ED448_FRAUD_SLASH => ed448_slash::step(program_id, accounts, body),
        ed448_ix::FINALIZE_ED448_FRAUD_SLASH => ed448_slash::finalize(program_id, accounts, body),
        tab_ix::OPEN_PQ_TAB => pq_tab::open(program_id, accounts, body),
        tab_ix::CLAIM_PQ_TAB_TICKS => pq_tab::claim(program_id, accounts, body),
        tab_ix::INITIATE_TAB_EXPIRY => pq_tab::initiate_expiry(program_id, accounts, body),
        tab_ix::FINALIZE_TAB_EXPIRY => pq_tab::finalize_expiry(program_id, accounts, body),
        mldsa_ix::PREPARE_MLDSA_KEY => crate::pq_receipt::prepare_key(program_id, accounts, body),
        mldsa_ix::CLOSE_MLDSA_KEY => crate::pq_receipt::close_key(program_id, accounts, body),
        mldsa_ix::OPEN_MLDSA_RECEIPT_JOB => crate::pq_receipt::open(program_id, accounts, body),
        mldsa_ix::WRITE_MLDSA_RECEIPT_JOB => crate::pq_receipt::write(program_id, accounts, body),
        mldsa_ix::STEP_MLDSA_RECEIPT_JOB => crate::pq_receipt::step(program_id, accounts, body),
        mldsa_ix::CLOSE_MLDSA_RECEIPT_JOB => crate::pq_receipt::close(program_id, accounts, body),
        mldsa_ix::OPEN_MLDSA_FRAUD_STMT_JOB => {
            crate::pq_receipt::open_fraud_stmt(program_id, accounts, body)
        }
        ledger_ix::OPEN_MLDSA_LEDGER_JOB => crate::pq_receipt::open_ledger(program_id, accounts, body),
        ledger_ix::RETAIN_POOL5_PAYWORD => {
            coreceipt_flash::pool5_ledger::retain_payword(program_id, accounts, body)
        }
        ledger_ix::SPEND_POOL5_TICKET => {
            coreceipt_flash::pool5_ledger::spend_ticket(program_id, accounts, body)
        }
        scan_ix::INIT_SCAN_EVIDENCE => scan_slash::init(program_id, accounts, body),
        scan_ix::WRITE_SCAN_EVIDENCE => scan_slash::write(program_id, accounts, body),
        scan_ix::INSTANT_SCAN_COLUMN_SLASH => scan_slash::slash(program_id, accounts, body),
        scan_ix::CLOSE_SCAN_EVIDENCE => scan_slash::close(program_id, accounts, body),
        hop_ix::OPEN_MLDSA_LAYER_JOB => crate::pq_receipt::open_layer(program_id, accounts, body),
        hop_ix::SINGLE_HOP_COLUMN_SLASH => crate::hop_slash::slash(program_id, accounts, body),
        vault_ix::OPEN_VAULT => pay_channel::open_vault(program_id, accounts, body),
        vault_ix::TOP_UP_VAULT => pay_channel::top_up(program_id, accounts, body),
        vault_ix::WITHDRAW_VAULT_FREE => pay_channel::withdraw_free(program_id, accounts, body),
        vault_ix::CLOSE_VAULT => pay_channel::close_vault(program_id, accounts, body),
        vault_ix::OPEN_PAY_CHANNEL => pay_channel::open_channel(program_id, accounts, body),
        vault_ix::SETTLE_PAY_CHANNEL => pay_channel::settle(program_id, accounts, body),
        vault_ix::REQUEST_CHANNEL_CLOSE => pay_channel::request_close(program_id, accounts, body),
        vault_ix::CLOSE_PAY_CHANNEL => pay_channel::close_channel(program_id, accounts, body),
        spine_ix::INIT_ZK_SPINE_VAULT => spine_vault::init_vault(program_id, accounts, body),
        spine_ix::ASSERT_SPINE_TIP => spine_vault::assert_tip(program_id, accounts, body),
        spine_ix::CHALLENGE_SPINE_TIP => spine_vault::challenge(program_id, accounts, body),
        spine_ix::RESPOND_SPINE_HEADER_FOLD => {
            spine_vault::respond_header_fold(program_id, accounts, body)
        }
        spine_ix::RESPOND_SPINE_NFT_GAP => spine_vault::respond_nft_gap(program_id, accounts, body),
        spine_ix::RESPOND_SPINE_OUTBOX_APPEND => {
            spine_vault::respond_outbox_append(program_id, accounts, body)
        }
        spine_ix::RESPOND_SPINE_OBJECT_ZK => {
            spine_vault::respond_object_zk(program_id, accounts, body)
        }
        spine_ix::SLASH_UNANSWERED_SPINE_TIP => {
            spine_vault::slash_unanswered(program_id, accounts, body)
        }
        spine_ix::FINALIZE_SPINE_TIP => spine_vault::finalize_tip(program_id, accounts, body),
        spine_ix::CLAIM_ZK_SPINE_OUTBOX => spine_vault::claim_outbox(program_id, accounts, body),
        spine_ix::CLOSE_SPINE_CHALLENGE => spine_vault::close_challenge(program_id, accounts, body),
        spine_ix::SETTLE_SPINE_TIP_VERIFIED => {
            spine_vault::settle_tip_verified(program_id, accounts, body)
        }
        spine_ix::DEPOSIT_DOMAIN_INFLOW => {
            spine_vault::deposit_domain_inflow(program_id, accounts, body)
        }
        spine_ix::POWERCALL_CONSUME_PORT => {
            spine_vault::powercall_consume_port(program_id, accounts, body)
        }
        spine_ix::POWERCALL_SEND_ASYNC => {
            spine_vault::powercall_send_async(program_id, accounts, body)
        }
        spine_ix::FULFILL_POWERCALL => spine_vault::fulfill_powercall(program_id, accounts, body),
        spine_ix::REFUND_EXPIRED_POWERCALL => {
            spine_vault::refund_expired_powercall(program_id, accounts, body)
        }
        spine_ix::EXECUTE_ANCHORCALL => {
            spine_vault::execute_anchorcall(program_id, accounts, body)
        }
        xc::RESERVE | xc::CLAIM | xc::REQUEST | xc::REFUND => {
            crate::origin::process(program_id, accounts, op, body)
        }
        cf_ix::INIT_POOL5 => coreceipt_flash::init_pool5(program_id, accounts, body),
        cf_ix::DEPOSIT_POOL5_NOTE => coreceipt_flash::deposit_pool5_note(program_id, accounts, body),
        cf_ix::SPEND_POOL5_PRIVATE => {
            coreceipt_flash::spend_pool5_private(program_id, accounts, body)
        }
        cf_ix::FLASH_BEGIN_CORECEIPT_FILL => {
            coreceipt_flash::flash_begin_coreceipt_fill(program_id, accounts, body)
        }
        cf_ix::FLASH_SETTLE_CORECEIPT_FILL => {
            coreceipt_flash::flash_settle_coreceipt_fill(program_id, accounts, body)
        }
        cf_ix::CANCEL_OR_RECLAIM_CORECEIPT => {
            coreceipt_flash::cancel_or_reclaim_coreceipt(program_id, accounts, body)
        }
        cf_ix::SETTLE_OR_REFUND_POOL5_PAYWORD => {
            coreceipt_flash::settle_or_refund_pool5_payword(program_id, accounts, body)
        }
        cf_ix::EXECUTE_POOL5_RFQ => {
            coreceipt_flash::execute_pool5_rfq(program_id, accounts, body)
        }
        memo_ix::WRITE_POOL5_MEMO => pool5_memo::write_pool5_memo(program_id, accounts, body),
        memo_ix::PUBLISH_POOL5_MEMO => pool5_memo::publish_pool5_memo(program_id, accounts, body),
        cf_ix::EXECUTE_POOL5_JOINSPLIT => {
            coreceipt_flash::execute_pool5_joinsplit(program_id, accounts, body)
        }
        association::ix::PUBLISH_POOL5_ASSOCIATION_ROOTS => {
            coreceipt_flash::pool5_association::publish(program_id, accounts, body)
        }
        association::ix::VERIFY_POOL5_ASSOCIATION => {
            coreceipt_flash::pool5_association::verify(program_id, accounts, body)
        }
        coreceipt_flash::fiat_escrow::OP => coreceipt_flash::fiat_escrow::process(program_id, accounts, body),
        _ => Err(err(DreggError::InvalidInstruction)),
    }
}

pub(crate) fn require_program_owned(acc: &AccountView, program_id: &Address) -> ProgramResult {
    if !acc.owned_by(program_id) {
        return Err(ProgramError::IncorrectProgramId);
    }
    Ok(())
}

pub(crate) fn check_bump(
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

pub(crate) fn load_model(
    account: &AccountView,
    program_id: &Address,
) -> Result<ModelRecord, ProgramError> {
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

pub(crate) fn load_bond(
    account: &AccountView,
    program_id: &Address,
) -> Result<OperatorBond, ProgramError> {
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

pub(crate) fn operator_bond_for(
    account: &AccountView,
    program: &Address,
    expected: &[u8; 32],
) -> Result<OperatorBond, ProgramError> {
    let bond = load_bond(account, program)?;
    if &bond.operator != expected {
        return Err(err(DreggError::Unauthorized));
    }
    Ok(bond)
}

pub(crate) fn store_bond(account: &mut AccountView, bond: &OperatorBond) -> ProgramResult {
    bond.pack(&mut writable_data(account)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

pub(crate) fn release_bond_dispute_count(
    account: &mut AccountView,
    program: &Address,
    member: &[u8; 32],
) -> ProgramResult {
    let mut bond = operator_bond_for(account, program, member)?;
    bond.active_disputes = bond
        .active_disputes
        .checked_sub(1)
        .ok_or(ProgramError::InvalidAccountData)?;
    store_bond(account, &bond)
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

/// Accounts: authority(signer), config, system, program_data, col_dispute_prog, dregg_mint.
#[inline(never)]
fn handle_init_config(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 6 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let loader = Address::new_from_array(LOADER_ID);
    let (expected, _) = Address::find_program_address(&[program_id.as_ref()], &loader);
    let authorized = {
        let bytes = accounts[3].try_borrow()?;
        accounts[3].address() == &expected
            && accounts[3].owned_by(&loader)
            && bytes.get(..4) == Some(&3u32.to_le_bytes())
            && bytes.get(12) == Some(&1)
            && bytes.get(13..45) == Some(accounts[0].address().as_ref())
    };
    if !authorized {
        return Err(err(DreggError::Unauthorized));
    }
    let args = InitConfigArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let court = &accounts[4];
    if !court.executable()
        || court.address().as_array() != &args.col_dispute_program_id
        || args.col_dispute_program_id == [0; 32]
        || court.address() == program_id
    {
        return Err(ProgramError::IncorrectProgramId);
    }
    let dregg_mint_acc = &accounts[5];
    if dregg_mint_acc.address().as_array() != &args.dregg_mint
        || !dregg_mint_acc.owned_by(&Address::new_from_array(TOKEN_2022_PROGRAM_ID))
    {
        return Err(err(DreggError::MintMismatch));
    }
    validate_transfer_mint(&dregg_mint_acc.try_borrow()?, args.dregg_decimals)?;
    if args.dregg_mint == NATIVE_SOL_MINT
        || !config_params_valid(
            &args.builder_treasury,
            args.treasury_bps,
            args.slash_bps,
            args.unbond_slots,
            args.challenge_window_slots,
            args.max_bond_cap,
            args.min_operator_bond,
        )
    {
        return Err(err(DreggError::InvalidBpsConfig));
    }
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if accounts[1].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let cfg_bump = verify_pda(accounts[1].address(), &[seeds::CONFIG], program_id)?;
    let authority = *accounts[0].address().as_array();
    let cfg_bump_s = [cfg_bump];
    create_pda_account(
        &accounts[0],
        &accounts[1],
        ProtocolConfig::LEN,
        program_id,
        &[Seed::from(seeds::CONFIG), Seed::from(&cfg_bump_s)],
    )?;

    let cfg = ProtocolConfig {
        authority,
        dregg_mint: args.dregg_mint,
        builder_treasury: args.builder_treasury,
        col_dispute_program_id: args.col_dispute_program_id,
        treasury_bps: args.treasury_bps,
        slash_bps: args.slash_bps,
        unbond_slots: args.unbond_slots,
        challenge_window_slots: args.challenge_window_slots,
        max_bond_cap: args.max_bond_cap,
        min_operator_bond: args.min_operator_bond,
        dregg_decimals: args.dregg_decimals,
        bump: cfg_bump,
    };
    cfg.pack(&mut writable_data(&mut accounts[1])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// The bounds `INIT_CONFIG` and `UPDATE_CONFIG` both hold the operational parameters to: shares
/// within `100%`, a nonzero treasury and slash, `0 < min_operator_bond <= max_bond_cap`, a challenge window of
/// at least [`MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS`], and an unbonding delay that outlasts the
/// window plus the longest court case.
fn config_params_valid(
    builder_treasury: &[u8; 32],
    treasury_bps: u16,
    slash_bps: u16,
    unbond_slots: u64,
    challenge_window_slots: u64,
    max_bond_cap: u64,
    min_operator_bond: u64,
) -> bool {
    let Some(min_unbond) = ProtocolConfig::min_required_unbond_slots(challenge_window_slots) else {
        return false;
    };
    *builder_treasury != [0; 32]
        && u64::from(treasury_bps) <= BPS_DENOM
        && slash_bps != 0
        && u64::from(slash_bps) <= BPS_DENOM
        && max_bond_cap != 0
        && min_operator_bond != 0
        && min_operator_bond <= max_bond_cap
        && challenge_window_slots >= MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS
        && unbond_slots >= min_unbond
}

/// `UPDATE_CONFIG`, body [`UpdateConfigArgs`]: `[authority (signer), config (w)]`. Replaces the
/// operational parameters under the bounds of `INIT_CONFIG`, rotates the authority, and leaves
/// `dregg_mint`, `col_dispute_program_id`, `dregg_decimals` and the bump unchanged. An unbond
/// already requested keeps the ready slot it was given.
#[inline(never)]
fn handle_update_config(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = UpdateConfigArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let mut cfg = load_config(&accounts[1], program_id)?;
    if accounts[0].address().as_array() != &cfg.authority {
        return Err(err(DreggError::Unauthorized));
    }
    if args.new_authority == [0u8; 32]
        || !config_params_valid(
            &args.builder_treasury,
            args.treasury_bps,
            args.slash_bps,
            args.unbond_slots,
            args.challenge_window_slots,
            args.max_bond_cap,
            args.min_operator_bond,
        )
    {
        return Err(err(DreggError::InvalidBpsConfig));
    }
    cfg.authority = args.new_authority;
    cfg.builder_treasury = args.builder_treasury;
    cfg.treasury_bps = args.treasury_bps;
    cfg.slash_bps = args.slash_bps;
    cfg.unbond_slots = args.unbond_slots;
    cfg.challenge_window_slots = args.challenge_window_slots;
    cfg.max_bond_cap = args.max_bond_cap;
    cfg.min_operator_bond = args.min_operator_bond;
    cfg.pack(&mut writable_data(&mut accounts[1])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

fn royalty_valid(recipient: &[u8; 32], bps: u16) -> bool {
    bps <= MAX_ROYALTY_BPS && (bps == 0 || *recipient != [0; 32])
}

/// `UPDATE_MODEL_RECORD`, body [`UpdateModelRecordArgs`]: `[signer, config, model (w)]`. Only the
/// royalty terms change. The config authority sets any rate up to `MAX_ROYALTY_BPS`; the current
/// `creator_royalty_pubkey` may move its royalty to another key at a rate no higher than today's.
#[inline(never)]
fn handle_update_model_record(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = UpdateModelRecordArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let cfg = load_config(&accounts[1], program_id)?;
    let mut model = load_model(&accounts[2], program_id)?;
    let signer = accounts[0].address().as_array();
    let allowed = if signer == &cfg.authority {
        true
    } else if signer == &model.creator_royalty_pubkey && model.creator_royalty_pubkey != [0u8; 32] {
        args.royalty_bps <= model.royalty_bps
    } else {
        return Err(err(DreggError::Unauthorized));
    };
    if !allowed || !royalty_valid(&args.creator_royalty_pubkey, args.royalty_bps) {
        return Err(err(DreggError::InvalidBpsConfig));
    }
    model.creator_royalty_pubkey = args.creator_royalty_pubkey;
    model.royalty_bps = args.royalty_bps;
    model
        .pack(&mut writable_data(&mut accounts[2])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

#[inline(never)]
fn handle_register_model(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let is_stream_model = body.len() == RegisterStreamModelArgs::BODY_LEN;
    let (args, w_mat_root, h_mat_root, case_a_len, scale_mode, scale_shift_s) =
        if is_stream_model {
            let s = RegisterStreamModelArgs::decode(body)
                .ok_or(err(DreggError::InvalidInstruction))?;
            if s.scale_mode > 2
                || s.w_mat_root == [0u8; 32]
                || (s.h_mat_root == [0u8; 32]) != (s.case_a_len == 0)
                || (s.case_a_len != 0
                    && (s.case_a_len % 16 != 0 || s.case_a_len > 64 * 32 * 16))
            {
                return Err(err(DreggError::InvalidInstruction));
            }
            (
                s.base,
                s.w_mat_root,
                s.h_mat_root,
                s.case_a_len,
                s.scale_mode,
                s.scale_shift_s,
            )
        } else {
            let b = RegisterModelArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
            (b, [0u8; 32], [0u8; 32], 0u32, 0u8, 0i8)
        };
    if !royalty_valid(&args.creator_royalty_pubkey, args.royalty_bps) || args.dim_r != TILE as u32 {
        return Err(err(DreggError::InvalidBpsConfig));
    }
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let cfg = load_config(&accounts[1], program_id)?;
    if accounts[0].address().as_array() != &cfg.authority {
        return Err(err(DreggError::Unauthorized));
    }
    let k_valid = dispute58_width;
    let dims_valid = if args.num_layers == 1 {
        k_valid(args.dim_k)
            && args.dim_n > 0
            && args.dim_n % (TILE as u32) == 0
            && (args.dim_n as usize) <= COL_DISPUTE_MAX_N
    } else if args.num_layers > 1 && args.num_layers <= MAX_MANIFEST_MATRICES {
        (args.dim_k == 0 || k_valid(args.dim_k))
            && (args.dim_n == 0
                || (args.dim_n % (TILE as u32) == 0 && (args.dim_n as usize) <= COL_DISPUTE_MAX_N))
    } else {
        false
    };
    if args.block_admissible_flag > 1
        || args.dim_m == 0
        || !dims_valid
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
        num_layers: args.num_layers,
        block_admissible_flag: args.block_admissible_flag,
        creator_royalty_pubkey: args.creator_royalty_pubkey,
        royalty_bps: args.royalty_bps,
        bump,
        w_mat_root,
        h_mat_root,
        case_a_len,
        scale_mode,
        scale_shift_s,
    };
    rec.pack(&mut writable_data(&mut accounts[2])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// `DISPUTE_UNDECODABLE_SCALE` (FPASS-2-03), accounts `[model (w)]`: anyone proves one weight
/// block of the model's committed matrix whose scale does not decode under the model's
/// `(scale_mode, scale_shift_s)`. Such a block makes `RESOLVE_CASE_B_STEP` (and the scan slash)
/// fail with `InvalidScale` for every step over its column, so a worker lying about it could
/// never be convicted. Registration commits only roots, so the check cannot run there; a proven
/// block clears `block_admissible_flag` and no new `DRGTAB01` escrow opens on the model.
#[inline(never)]
fn handle_dispute_undecodable_scale(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let [model_acc] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let mut model = load_model(model_acc, program_id)?;
    let scale_mode = dreggference_wire::col_dispute::dispute58::ScaleMode::from_u8(model.scale_mode)
        .ok_or(err(DreggError::TileDisputeFailed))?;
    if model.block_admissible_flag != 1 || model.w_mat_root == [0u8; 32] || body.len() < 12 + PTQ1_BLOCK_BYTES {
        return Err(err(DreggError::TileDisputeFailed));
    }
    let sha_fn = |parts: &[&[u8]]| hashv(parts).to_bytes();
    let matrix_idx = u32::from_le_bytes(body[0..4].try_into().unwrap());
    let col_j = u32::from_le_bytes(body[4..8].try_into().unwrap());
    let g = u32::from_le_bytes(body[8..12].try_into().unwrap());
    let w_block: &[u8; PTQ1_BLOCK_BYTES] = body[12..12 + PTQ1_BLOCK_BYTES].try_into().unwrap();
    let mut rest = &body[12 + PTQ1_BLOCK_BYTES..];
    let (w_root, dim_k, dim_n) = if model.num_layers == 1 {
        if matrix_idx != 0 {
            return Err(err(DreggError::TileDisputeFailed));
        }
        (model.w_mat_root, model.dim_k, model.dim_n)
    } else {
        let entry = ManifestEntry::decode(rest).ok_or(err(DreggError::TileDisputeFailed))?;
        let path_len = expected_manifest_depth(model.num_layers) * 32;
        let path = rest
            .get(ManifestEntry::LEN..ManifestEntry::LEN + path_len)
            .ok_or(err(DreggError::TileDisputeFailed))?;
        if entry.matrix_idx != matrix_idx
            || manifest_root_from_path_bytes(sha_fn, model.num_layers, &entry, path) != Some(model.w_mat_root)
        {
            return Err(err(DreggError::TileDisputeFailed));
        }
        rest = &rest[ManifestEntry::LEN + path_len..];
        (entry.matrix_ptq1_root, entry.dim_k, entry.dim_n)
    };
    if !dispute58_width(dim_k) || dim_n == 0 || dim_n % (TILE as u32) != 0 || (dim_n as usize) > COL_DISPUTE_MAX_N {
        return Err(err(DreggError::TileDisputeFailed));
    }
    let d_w = dreggference_wire::col_dispute::dispute58::tree_depth(dim_k as usize / TILE) * 32;
    if rest.len() < d_w {
        return Err(err(DreggError::TileDisputeFailed));
    }
    dreggference_wire::col_dispute::dispute58::verify_undecodable_block_scale(
        sha_fn,
        &w_root,
        dim_k as usize,
        dim_n as usize,
        scale_mode,
        model.scale_shift_s,
        col_j,
        g,
        w_block,
        &rest[..d_w],
        &rest[d_w..],
    )
    .map_err(|_| err(DreggError::TileDisputeFailed))?;
    model.block_admissible_flag = 0;
    model
        .pack(&mut writable_data(model_acc)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// Permissionless zero-alloc admissibility dispute against a registered `ModelRecord`:
/// proves that a `128 x 128` `PTQ1_0` weight block committed under `model.ptq1_merkle_root`
/// fails the Kronecker / off-diagonal rank admissibility predicate, setting
/// `model.block_admissible_flag = 0` so no new `DRGTAB01` escrow can open on the defective model.
///
/// Accounts: `model` (writable), `witness` (readonly, caller-staged buffer containing
/// `blocks(3584 B) || q(128 B) || merkle_path(path_len * 32 B)` at `args.witness_offset`).
#[inline(never)]
fn handle_dispute_winning_tile(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let [model_acc, witness_acc] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let args = DisputeWinningTileArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let mut model = load_model(model_acc, program_id)?;
    if model.block_admissible_flag != 1
        || model.dim_r as usize != TILE
        || model.num_layers == 0
        || model.num_layers > MAX_MANIFEST_MATRICES
        || usize::from(args.prime_idx) >= PRIMES18.len()
        || usize::from(args.path_len) > DisputeWinningTileArgs::MAX_PATH_LEN
    {
        return Err(err(DreggError::TileDisputeFailed));
    }
    let tile_depth = usize::from(args.path_len);
    let manifest_depth = expected_manifest_depth(model.num_layers);
    let manifest_extra = if model.num_layers > 1 {
        12 + manifest_depth * 32
    } else {
        0
    };
    let off = args.witness_offset as usize;
    let total_len = DisputeWinningTileArgs::TILE_WITNESS_PREFIX + tile_depth * 32 + manifest_extra;
    let verified_inadmissible = {
        let data = witness_acc.try_borrow()?;
        let slice = data
            .get(off..off.saturating_add(total_len))
            .ok_or(err(DreggError::TileDisputeFailed))?;
        let blocks = &slice[..TILE * PTQ1_BLOCK_BYTES];
        let q_bytes = &slice[TILE * PTQ1_BLOCK_BYTES..DisputeWinningTileArgs::TILE_WITNESS_PREFIX];
        let mut q = [0i8; TILE];
        for i in 0..TILE {
            q[i] = q_bytes[i] as i8;
        }
        let tile_path_end = DisputeWinningTileArgs::TILE_WITNESS_PREFIX + tile_depth * 32;
        let path_bytes = &slice[DisputeWinningTileArgs::TILE_WITNESS_PREFIX..tile_path_end];

        let (matrix_idx, dim_k, dim_n, manifest_path) = if model.num_layers > 1 {
            let tail = &slice[tile_path_end..];
            let m_idx = u32::from_le_bytes(tail[0..4].try_into().unwrap());
            let dk = u32::from_le_bytes(tail[4..8].try_into().unwrap());
            let dn = u32::from_le_bytes(tail[8..12].try_into().unwrap());
            if !dispute58_width(dk) || dn == 0 || dn % (TILE as u32) != 0 || (dn as usize) > COL_DISPUTE_MAX_N {
                return Err(err(DreggError::TileDisputeFailed));
            }
            (m_idx, dk, dn, &tail[12..])
        } else {
            (0u32, model.dim_k, model.dim_n, &[][..])
        };

        let k_tiles = (dim_k as usize) / TILE;
        let n_tiles = (dim_n as usize) / TILE;
        let bl = args.bl as usize;
        let bj = args.bj as usize;
        if bl >= k_tiles || bj >= n_tiles {
            return Err(err(DreggError::TileDisputeFailed));
        }
        let total_tiles = k_tiles
            .checked_mul(n_tiles)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        let expected_depth = total_tiles.next_power_of_two().trailing_zeros() as usize;
        if tile_depth != expected_depth {
            return Err(err(DreggError::TileDisputeFailed));
        }
        let mut acc = ptq1_block_leaf_hash(bl, bj, blocks, &q);
        let mut idx = bl * n_tiles + bj;
        for d in 0..expected_depth {
            let sib: &[u8; 32] = path_bytes[d * 32..(d + 1) * 32].try_into().unwrap();
            acc = if idx & 1 == 0 {
                node_hash(&acc, sib)
            } else {
                node_hash(sib, &acc)
            };
            idx >>= 1;
        }
        if idx != 0 {
            return Err(err(DreggError::TileDisputeFailed));
        }
        if model.num_layers == 1 {
            if acc != model.ptq1_merkle_root {
                return Err(err(DreggError::TileDisputeFailed));
            }
        } else {
            let entry = ManifestEntry {
                matrix_idx,
                dim_k,
                dim_n,
                matrix_ptq1_root: acc,
            };
            let sha_fn = |parts: &[&[u8]]| hashv(parts).to_bytes();
            if manifest_root_from_path_bytes(sha_fn, model.num_layers, &entry, manifest_path)
                != Some(model.ptq1_merkle_root)
            {
                return Err(err(DreggError::TileDisputeFailed));
            }
        }
        let prime = Prime::new(PRIMES18[usize::from(args.prime_idx)]);
        ptq1_check_defect_noalloc(blocks, &q, &prime, args.off_diag_idx)
    };
    if !verified_inadmissible {
        return Err(err(DreggError::TileDisputeFailed));
    }
    model.block_admissible_flag = 0;
    model
        .pack(&mut writable_data(model_acc)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// Accounts: operator(signer, w), config, bond(w), vault(w), operator_token(w), dregg_mint,
/// token_2022_program, system.
#[inline(never)]
fn handle_bond_operator(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 8 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = BondOperatorArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if args.amount == 0 {
        return Err(err(DreggError::InsufficientBond));
    }
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !is_token_2022_program(accounts[6].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let cfg = load_config(&accounts[1], program_id)?;
    if accounts[5].address().as_ref() != &cfg.dregg_mint {
        return Err(err(DreggError::MintMismatch));
    }

    let op_pk = *accounts[0].address().as_array();
    let vault_pk = *accounts[3].address().as_array();
    let bond_bump = verify_pda(
        accounts[2].address(),
        &[seeds::OPERATOR, &op_pk],
        program_id,
    )?;
    let vault_bump = verify_pda(
        accounts[3].address(),
        &[seeds::OPERATOR_VAULT, &op_pk],
        program_id,
    )?;

    let mut bond = if accounts[2].data_len() == 0 {
        let bb = [bond_bump];
        create_pda_account(
            &accounts[0],
            &accounts[2],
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
            &accounts[3],
            SPL_TOKEN_ACCOUNT_LEN,
            accounts[6].address(),
            &[
                Seed::from(seeds::OPERATOR_VAULT),
                Seed::from(&op_pk[..]),
                Seed::from(&vb),
            ],
        )?;
        token_initialize_account3(
            &accounts[6],
            &accounts[3],
            &accounts[5],
            accounts[2].address(),
        )?;
        OperatorBond {
            operator: op_pk,
            vault: vault_pk,
            bonded_amount: 0,
            unbonding_amount: 0,
            unbond_requested_slot: 0,
            unbond_ready_slot: 0,
            withdraw_locked_until_slot: 0,
            epochs_clean: 0,
            reputation_weight: 0,
            slashed_count: 0,
            active_challenges: 0,
            active_disputes: 0,
            total_slashed: 0,
            auto_compound: args.auto_compound,
            active: 0,
            bump: bond_bump,
            vault_bump,
            last_clean_epoch: Clock::get()?.epoch,
        }
    } else {
        let b = load_bond(&accounts[2], program_id)?;
        if b.operator != op_pk || b.vault != vault_pk {
            return Err(err(DreggError::Unauthorized));
        }
        b
    };

    token_transfer_checked(
        &accounts[6],
        &accounts[4],
        &accounts[5],
        &accounts[3],
        &accounts[0],
        args.amount,
        cfg.dregg_decimals,
        &[],
    )?;

    bond.auto_compound = if args.auto_compound != 0 { 1 } else { 0 };
    credit_bond_stake(&mut accounts[2], &cfg, &mut bond, args.amount)
}

/// Credit `amount` of `$DREGG` already moved into an operator's bond vault to its stake, and
/// store the bond. An operator whose stake reaches `min_operator_bond` (and is not unbonding)
/// becomes active.
#[inline(never)]
pub(crate) fn credit_bond_stake(
    bond_account: &mut AccountView,
    cfg: &ProtocolConfig,
    bond: &mut OperatorBond,
    amount: u64,
) -> ProgramResult {
    bond.bonded_amount = bond
        .bonded_amount
        .checked_add(amount)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if bond.active == 0 {
        bond.epochs_clean = 0;
    }
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);

    if bond.active == 0
        && bond.bonded_amount >= cfg.min_operator_bond
        && bond.unbonding_amount == 0
    {
        bond.last_clean_epoch = Clock::get()?.epoch;
        bond.active = 1;
    }
    store_bond(bond_account, bond)
}

/// Accounts: operator(signer), config, bond(w).
#[inline(never)]
fn handle_request_unbond(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 3 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let amount = u64::from_le_bytes(body.try_into().unwrap());
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let op_pk = *accounts[0].address().as_array();
    let cfg = load_config(&accounts[1], program_id)?;
    let mut bond = load_bond(&accounts[2], program_id)?;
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
    bond.unbond_requested_slot = clock.slot;
    // Never shorter than the window plus the longest court case, even under a config written
    // before the protocol floor last rose.
    let floor = ProtocolConfig::min_required_unbond_slots(cfg.challenge_window_slots)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    bond.unbond_ready_slot = clock
        .slot
        .checked_add(cfg.unbond_slots.max(floor))
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);

    if bond.bonded_amount < cfg.min_operator_bond {
        bond.active = 0;
    }
    store_bond(&mut accounts[2], &bond)
}

#[inline(never)]
fn handle_withdraw_unbond(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 7 || !body.is_empty() {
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
        || bond.active_disputes > 0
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
    bond.unbond_requested_slot = 0;
    bond.unbond_ready_slot = 0;
    store_bond(&mut accounts[2], &bond)
}

/// `CLOSE_OPERATOR` (`10`), accounts
/// [`close_operator_accounts`](dreggference_wire::protocol::close_operator_accounts), empty body.
///
/// The bond's operator closes a bond that holds and owes nothing, once
/// [`OperatorBond::close_block`] is `None` at the current slot: no stake bonded or unbonding, no
/// open dispute or fraud job (each pins `active_disputes`), past every tab / court withdraw lock,
/// and past the slashing window of the node keys its last rotation replaced. The vault's
/// unaccounted balance moves to `operator_dregg`, then the vault, the `OperatorNodeIdentity` and
/// the operator's own pending proof-of-possession jobs are closed and the bond last, every
/// lamport of their rent going to the operator.
#[inline(never)]
fn handle_close_operator(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    use dreggference_wire::protocol::close_operator_accounts as acc;
    if accounts.len() != acc::LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    if !accounts[acc::OPERATOR].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !is_token_2022_program(accounts[acc::TOKEN_2022].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let op_pk = *accounts[acc::OPERATOR].address().as_array();
    let cfg = load_config(&accounts[acc::CONFIG], program_id)?;
    let bond = load_bond(&accounts[acc::BOND], program_id)?;
    if bond.operator != op_pk || bond.vault != *accounts[acc::VAULT].address().as_array() {
        return Err(err(DreggError::Unauthorized));
    }
    if accounts[acc::DREGG_MINT].address().as_ref() != cfg.dregg_mint {
        return Err(err(DreggError::MintMismatch));
    }
    let replaced_keys_until = ed448_slash::replaced_keys_valid_until(program_id, accounts, &op_pk)?;
    if bond.close_block(replaced_keys_until, Clock::get()?.slot).is_some() {
        return Err(err(DreggError::OperatorNotClosable));
    }

    let bump_s = [bond.bump];
    let signer_seeds = [
        Seed::from(seeds::OPERATOR),
        Seed::from(&op_pk[..]),
        Seed::from(&bump_s),
    ];
    let signers = [Signer::from(&signer_seeds)];
    let residual = token_account_amount(&accounts[acc::VAULT], accounts[acc::TOKEN_2022].address())?;
    if residual > 0 {
        token_transfer_checked(
            &accounts[acc::TOKEN_2022],
            &accounts[acc::VAULT],
            &accounts[acc::DREGG_MINT],
            &accounts[acc::OPERATOR_DREGG],
            &accounts[acc::BOND],
            residual,
            cfg.dregg_decimals,
            &signers,
        )?;
    }
    token_close_account(
        &accounts[acc::TOKEN_2022],
        &accounts[acc::VAULT],
        &accounts[acc::OPERATOR],
        &accounts[acc::BOND],
        &signers,
    )?;
    ed448_slash::close_operator_identity(program_id, accounts, &op_pk)?;
    let (head, tail) = accounts.split_at_mut(acc::BOND);
    close_pda_account(&mut tail[0], &mut head[acc::OPERATOR])
}

/// Accounts: authority(signer), config, bond(w).
#[inline(never)]
fn handle_advance_operator_epoch(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 3 || body.len() != 8 {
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
    if delta == 0 || bond.active != 1 || delta > epoch.saturating_sub(bond.last_clean_epoch) {
        return Err(ProgramError::InvalidArgument);
    }
    bond.last_clean_epoch = bond
        .last_clean_epoch
        .checked_add(delta)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    bond.epochs_clean = bond.epochs_clean.saturating_add(delta).min(MAX_CLEAN_EPOCHS);
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);
    store_bond(&mut accounts[2], &bond)
}

/// Shared bond slashing routine of every conviction path (`bond_dispute`, `scan_slash`, and
/// `ed448_slash`). With a `finder`, the slash splits `10%` to the `$DREGG` account at
/// `finder_dregg_idx`, which that key must own, and `90%` to the treasury; with none the treasury
/// takes all of it and the account at `finder_dregg_idx` is not read.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(crate) fn slash_operator_bond_indexed(
    program_id: &Address,
    accounts: &mut [AccountView],
    finder: Option<&[u8; 32]>,
    config_idx: usize,
    offender_bond_idx: usize,
    offender_vault_idx: usize,
    finder_dregg_idx: usize,
    treasury_dregg_idx: usize,
    dregg_mint_idx: usize,
    token_2022_idx: usize,
    expected_offender: &[u8; 32],
) -> ProgramResult {
    if !is_token_2022_program(accounts[token_2022_idx].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let cfg = load_config(&accounts[config_idx], program_id)?;
    if accounts[dregg_mint_idx].address().as_ref() != &cfg.dregg_mint {
        return Err(err(DreggError::MintMismatch));
    }
    let tok_prog_addr = accounts[token_2022_idx].address().clone();
    if let Some(finder) = finder {
        if finder == expected_offender {
            return Err(err(DreggError::OffenderCannotSelfChallenge));
        }
        verify_token_account(
            &accounts[finder_dregg_idx],
            &tok_prog_addr,
            &cfg.dregg_mint,
            finder,
        )?;
    }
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
    let (slash_total, finder_bounty, treasury_cut) =
        compute_slash_split(total_at_risk, cfg.slash_bps)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
    let (finder_bounty, treasury_cut) = if finder.is_some() {
        (finder_bounty, treasury_cut)
    } else {
        (0, slash_total)
    };
    if slash_total > 0 {
        let bump_s = [bond.bump];
        let signer_seeds = [
            Seed::from(seeds::OPERATOR),
            Seed::from(&bond.operator[..]),
            Seed::from(&bump_s),
        ];
        let signers = [Signer::from(&signer_seeds)];
        if finder_bounty > 0 {
            token_transfer_checked(
                &accounts[token_2022_idx],
                &accounts[offender_vault_idx],
                &accounts[dregg_mint_idx],
                &accounts[finder_dregg_idx],
                &accounts[offender_bond_idx],
                finder_bounty,
                cfg.dregg_decimals,
                &signers,
            )?;
        }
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
        bond.total_slashed = bond.total_slashed.saturating_add(slash_total);
        if bond.unbonding_amount == 0 {
            bond.unbond_requested_slot = 0;
            bond.unbond_ready_slot = 0;
        }
    }
    bond.epochs_clean = 0;
    bond.last_clean_epoch = Clock::get()?.epoch;
    bond.slashed_count = bond.slashed_count.saturating_add(1);
    bond.reputation_weight =
        compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);
    if bond.bonded_amount < cfg.min_operator_bond {
        bond.active = 0;
    }

    store_bond(&mut accounts[offender_bond_idx], &bond)
}

// =================================================================================================
// `DRGPOOL4` Anonymous 4-ary `TurboSHAKE256` Merkle Pool (`INIT_ANON_POOL`, `DEPOSIT_ANON_POOL_LEAF`)
// =================================================================================================

pub(crate) fn load_anon_pool_header(
    account: &AccountView,
    program_id: &Address,
) -> Result<AnonPoolHeader, ProgramError> {
    require_program_owned(account, program_id)?;
    let data = account.try_borrow()?;
    let pool = AnonPoolState::load(&*data).ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(
        account,
        program_id,
        &[SEED_ANON_POOL, pool.pool_id()],
        pool.bump(),
    )?;
    Ok(pool.header())
}

/// Run `f` over the zero-copy `DRGPVLT4` vault in `account` after checking its owner, layout,
/// pool id and canonical bump.
pub(crate) fn read_pool_vault<R>(
    account: &AccountView,
    program_id: &Address,
    expected_pool_id: &[u8; 32],
    f: impl FnOnce(&PoolVaultState<&[u8]>) -> Result<R, ProgramError>,
) -> Result<R, ProgramError> {
    require_program_owned(account, program_id)?;
    let data = account.try_borrow()?;
    let vault = PoolVaultState::load(&*data).ok_or(err(DreggError::InvalidAccountData))?;
    if vault.pool_id() != expected_pool_id {
        return Err(err(DreggError::AnonPoolIdMismatch));
    }
    check_bump(
        account,
        program_id,
        &[SEED_ANON_POOL_VAULT, vault.pool_id()],
        vault.bump(),
    )?;
    f(&vault)
}

/// The vault's `liability_lamports`.
pub(crate) fn live_pool_vault_liability(
    account: &AccountView,
    program_id: &Address,
    expected_pool_id: &[u8; 32],
) -> Result<u64, ProgramError> {
    read_pool_vault(account, program_id, expected_pool_id, |v| Ok(v.liability_lamports()))
}

/// Run `f` over the writable zero-copy vault (already checked by [`read_pool_vault`]).
pub(crate) fn update_pool_vault(
    account: &mut AccountView,
    f: impl FnOnce(&mut PoolVaultState<&mut [u8]>) -> ProgramResult,
) -> ProgramResult {
    let mut data = writable_data(account)?;
    let mut vault = PoolVaultState::load(&mut *data).ok_or(err(DreggError::InvalidAccountData))?;
    f(&mut vault)
}

pub(crate) fn init_anon_pool_accounts_in_place(
    pool_acc: &mut AccountView,
    vault_acc: &mut AccountView,
    args: &InitAnonPoolArgs,
    pool_bump: u8,
    vault_bump: u8,
) -> ProgramResult {
    {
        let mut pool_data = writable_data(pool_acc)?;
        AnonPoolState::init(
            &mut *pool_data,
            &AnonPoolParams {
                pool_id: args.pool_id,
                payment_mint: args.payment_mint,
                denomination: args.denomination,
                qsag_vault: args.qsag_vault,
                qsag_program: args.qsag_program,
                depth: args.depth,
                bump: pool_bump,
            },
        )
        .map_err(|e| err(DreggError::from(e)))?;
    }
    let mut vault_data = writable_data(vault_acc)?;
    PoolVaultState::init(&mut *vault_data, &args.pool_id, vault_bump, &args.gate)
        .map(|_| ())
        .map_err(|e| err(DreggError::from(e)))
}

/// Accounts (`5`):
/// `0: authority(s,w) | 1: config(ro) | 2: anon_pool(w) | 3: pool_vault(w) | 4: system_program(ro)`.
#[inline(never)]
fn handle_init_anon_pool(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 5 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = InitAnonPoolArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let cfg = load_config(&accounts[1], program_id)?;
    if accounts[0].address().as_array() != &cfg.authority {
        return Err(err(DreggError::Unauthorized));
    }
    if args.payment_mint != NATIVE_SOL_MINT {
        return Err(err(DreggError::MintMismatch));
    }
    args.gate
        .validate()
        .map_err(|e| err(DreggError::from(e)))?;
    // The pool is the tree the pool-spend circuit proves membership in: 4-ary, exactly
    // `POOL_QUAD_DEPTH` levels. A pool of any other shape could take deposits and never open.
    if args.pool_id == [0u8; 32]
        || args.denomination == 0
        || usize::from(args.depth) != POOL_QUAD_DEPTH
        || &args.qsag_program == program_id.as_array()
    {
        return Err(err(DreggError::AnonPoolInvalidConfig));
    }
    if accounts[2].data_len() != 0 || accounts[3].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let pool_bump = verify_pda(
        accounts[2].address(),
        &[SEED_ANON_POOL, &args.pool_id],
        program_id,
    )?;
    let vault_bump = verify_pda(
        accounts[3].address(),
        &[SEED_ANON_POOL_VAULT, &args.pool_id],
        program_id,
    )?;

    let pool_bump_s = [pool_bump];
    create_pda_account(
        &accounts[0],
        &accounts[2],
        ANON_POOL_STATE_LEN,
        program_id,
        &[
            Seed::from(SEED_ANON_POOL),
            Seed::from(&args.pool_id[..]),
            Seed::from(&pool_bump_s),
        ],
    )?;
    let vault_bump_s = [vault_bump];
    create_pda_account(
        &accounts[0],
        &accounts[3],
        POOL_VAULT_STATE_LEN,
        program_id,
        &[
            Seed::from(SEED_ANON_POOL_VAULT),
            Seed::from(&args.pool_id[..]),
            Seed::from(&vault_bump_s),
        ],
    )?;

    let (head, tail) = accounts.split_at_mut(3);
    init_anon_pool_accounts_in_place(&mut head[2], &mut tail[0], &args, pool_bump, vault_bump)
}

/// Verify atomic co-execution with an immediately preceding `SPEND_ATOMIC_1TX_POOL` instruction
/// (`Ev80-1TX` or `Cat1-1TX`) of the pool's pinned `qsag` program, transferring exactly
/// `pool_hdr.denomination` lamports from `pool_hdr.qsag_vault` to `pool_vault_addr` under a
/// signature that covers this pool's id and `id_leaf`. The QSAG program reciprocally requires this
/// deposit as the next top-level instruction, so neither half can execute without the other.
pub(crate) fn verify_qsag_spend_atomic_1tx_ix(
    pool_hdr: &AnonPoolHeader,
    id_leaf: &[u8; 32],
    pool_vault_addr: &Address,
    qsag_vault: &AccountView,
    qsag_program: &AccountView,
    instructions_sysvar: &AccountView,
    program_id: &Address,
) -> ProgramResult {
    if pool_hdr.qsag_vault == [0u8; 32] || pool_hdr.qsag_program == [0u8; 32] {
        return Err(err(DreggError::Unauthorized));
    }
    if qsag_vault.address().as_array() != &pool_hdr.qsag_vault
        || qsag_program.address().as_array() != &pool_hdr.qsag_program
        || !qsag_program.executable()
        || qsag_program.address() == program_id
        || !qsag_vault.owned_by(qsag_program.address())
    {
        return Err(err(DreggError::AnonPoolInvalidFunding));
    }
    let profile = {
        let vdata = qsag_vault.try_borrow()?;
        if vdata.len() != QSAG_VAULT_BYTES || vdata[..8] != QSAG_VAULT_MAGIC {
            return Err(err(DreggError::AnonPoolInvalidFunding));
        }
        let p = vdata[QSAG_VAULT_PROFILE_OFFSET];
        if p != QSAG_PROFILE_EV80_1TX && p != QSAG_PROFILE_CAT1_1TX {
            return Err(err(DreggError::AnonPoolInvalidFunding));
        }
        p
    };
    let instructions = Instructions::try_from(instructions_sysvar)?;
    let cur_idx = instructions.load_current_index();
    let cur_ix = instructions.load_instruction_at(usize::from(cur_idx))?;
    // Require top-level invocation so a malicious CPI wrapper cannot replay one `qsag` spend
    // in a loop to drain surplus/donated lamports from `pool_vault`.
    if cur_ix.get_program_id() != program_id {
        return Err(err(DreggError::Unauthorized));
    }
    let prev_idx = cur_idx
        .checked_sub(1)
        .ok_or(err(DreggError::AnonPoolInvalidFunding))?;
    let prev = instructions.load_instruction_at(usize::from(prev_idx))?;
    if prev.get_program_id() != qsag_program.address() || prev.num_account_metas() != 3 {
        return Err(err(DreggError::AnonPoolInvalidFunding));
    }
    let acc0 = prev.get_instruction_account_at(0)?;
    let acc1 = prev.get_instruction_account_at(1)?;
    let acc2 = prev.get_instruction_account_at(2)?;
    if !acc0.is_writable()
        || &acc0.key != qsag_vault.address()
        || !acc1.is_writable()
        || &acc1.key != pool_vault_addr
        || acc2.is_writable()
        || acc2.is_signer()
        || &acc2.key != instructions_sysvar.address()
    {
        return Err(err(DreggError::AnonPoolInvalidFunding));
    }
    let decoded = decode_qsag_spend_atomic_1tx(prev.get_instruction_data(), profile)
        .ok_or(err(DreggError::AnonPoolInvalidFunding))?;
    if decoded.pool_id != pool_hdr.pool_id || &decoded.id_leaf != id_leaf {
        return Err(err(DreggError::AnonPoolInvalidFunding));
    }
    if decoded.amount != pool_hdr.denomination {
        return Err(err(DreggError::AnonPoolDenominationMismatch));
    }
    Ok(())
}

pub(crate) fn commit_deposit_anon_pool_leaf(
    pool_acc: &mut AccountView,
    vault_acc: &mut AccountView,
    pool_hdr: &AnonPoolHeader,
    liability_lamports: u64,
    id_leaf: [u8; 32],
    vault_rent_min: u64,
) -> ProgramResult {
    let new_liability = liability_lamports
        .checked_add(pool_hdr.denomination)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let min_required = vault_rent_min
        .checked_add(new_liability)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if vault_acc.lamports() < min_required {
        return Err(err(DreggError::AnonPoolInsufficientVaultFunds));
    }
    {
        let mut pool_data = writable_data(pool_acc)?;
        let mut pool =
            AnonPoolState::load(&mut *pool_data).ok_or(err(DreggError::InvalidAccountData))?;
        pool.insert_leaf(id_leaf)
            .map_err(|e| err(DreggError::from(e)))?;
    }
    update_pool_vault(vault_acc, |v| {
        let deposits = v
            .total_deposits()
            .checked_add(1)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        v.set_liability_lamports(new_liability);
        v.set_total_deposits(deposits);
        Ok(())
    })
}

/// Deposit `id_leaf` into `AnonPoolState` funded by `pool.denomination` lamports:
/// - Mode `0` (`DirectSigner`, `4` accounts):
///   `0: depositor(s,w) | 1: anon_pool(w) | 2: pool_vault(w) | 3: system_program(ro)`
/// - Mode `1` (`QsagAtomic1Tx`, `5` accounts, immediately preceded by `qsag::SPEND_ATOMIC_1TX_POOL`):
///   `0: anon_pool(w) | 1: pool_vault(w) | 2: qsag_vault(ro) | 3: qsag_program(ro) | 4: instructions_sysvar(ro)`
#[inline(never)]
fn handle_deposit_anon_pool_leaf(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let args = DepositAnonPoolLeafArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if args.id_leaf == [0u8; 32] {
        return Err(err(DreggError::AnonPoolZeroLeaf));
    }

    match args.funding_mode {
        DEPOSIT_MODE_DIRECT_SIGNER => {
            if accounts.len() != 4 {
                return Err(ProgramError::NotEnoughAccountKeys);
            }
            if accounts[3].address() != &pinocchio_system::ID {
                return Err(ProgramError::IncorrectProgramId);
            }
            if !accounts[0].is_signer() {
                return Err(ProgramError::MissingRequiredSignature);
            }
            let hdr = load_anon_pool_header(&accounts[1], program_id)?;
            if hdr.payment_mint != NATIVE_SOL_MINT {
                return Err(err(DreggError::MintMismatch));
            }
            if hdr.next_leaf_index >= hdr.capacity() {
                return Err(err(DreggError::AnonPoolFull));
            }
            let liability = live_pool_vault_liability(&accounts[2], program_id, &hdr.pool_id)?;
            Transfer {
                from: &accounts[0],
                to: &accounts[2],
                lamports: hdr.denomination,
            }
            .invoke()?;
            let vault_rent_min = Rent::get()?.try_minimum_balance(POOL_VAULT_STATE_LEN)?;
            let (head, tail) = accounts.split_at_mut(2);
            commit_deposit_anon_pool_leaf(
                &mut head[1],
                &mut tail[0],
                &hdr,
                liability,
                args.id_leaf,
                vault_rent_min,
            )
        }
        DEPOSIT_MODE_QSAG_ATOMIC_1TX => {
            if accounts.len() != 5 {
                return Err(ProgramError::NotEnoughAccountKeys);
            }
            let hdr = load_anon_pool_header(&accounts[0], program_id)?;
            if hdr.payment_mint != NATIVE_SOL_MINT {
                return Err(err(DreggError::MintMismatch));
            }
            if hdr.next_leaf_index >= hdr.capacity() {
                return Err(err(DreggError::AnonPoolFull));
            }
            let liability = live_pool_vault_liability(&accounts[1], program_id, &hdr.pool_id)?;
            verify_qsag_spend_atomic_1tx_ix(
                &hdr,
                &args.id_leaf,
                accounts[1].address(),
                &accounts[2],
                &accounts[3],
                &accounts[4],
                program_id,
            )?;
            let vault_rent_min = Rent::get()?.try_minimum_balance(POOL_VAULT_STATE_LEN)?;
            let (head, tail) = accounts.split_at_mut(1);
            commit_deposit_anon_pool_leaf(
                &mut head[0],
                &mut tail[0],
                &hdr,
                liability,
                args.id_leaf,
                vault_rent_min,
            )
        }
        _ => Err(err(DreggError::InvalidInstruction)),
    }
}

#[cfg(test)]
mod config_tests {
    use super::*;

    #[test]
    fn treasury_and_royalty_bounds_apply_on_create_and_update() {
        let w = MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS;
        let delay = ProtocolConfig::min_required_unbond_slots(w).unwrap();
        let valid = |recipient| config_params_valid(&recipient, 300, 5_000, delay, w, 1_000_000, 1_000);
        assert!(!valid([0; 32]));
        assert!(valid([1; 32]));
        assert!(royalty_valid(&[0; 32], 0));
        for bps in [1, MAX_ROYALTY_BPS] {
            assert!(!royalty_valid(&[0; 32], bps));
            assert!(royalty_valid(&[1; 32], bps));
        }
        assert!(!royalty_valid(&[1; 32], MAX_ROYALTY_BPS + 1));
    }

    /// GLM-PE-A-2b: `INIT_CONFIG` / `UPDATE_CONFIG` refuse a challenge window under the on-chain
    /// floor (a `0`/`1`-slot window leaves no time to open a dispute) and accept the floor.
    #[test]
    fn challenge_window_floor_is_enforced_on_chain() {
        let ok = |w: u64| {
            config_params_valid(&[1; 32], 300, 5_000, ProtocolConfig::min_required_unbond_slots(w).unwrap(), w, 1_000_000, 1_000)
        };
        for w in [0, 1, 2, MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS - 1] {
            assert!(!ok(w), "window {w} must be refused");
        }
        assert!(ok(MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS));
        assert!(ok(dreggference_wire::protocol::MIN_DISPUTE_WINDOW_SLOTS));
        assert!(ok(dreggference_wire::protocol::DEFAULT_DISPUTE_OPEN_SLOTS));
    }
}

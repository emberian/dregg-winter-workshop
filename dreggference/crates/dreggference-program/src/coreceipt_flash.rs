// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc `#![no_std]` Solana SBF handlers for `DRGPOOL5` multi-asset variable-amount shielded
//! notes, rolling partial-fill atomic flash-settled `CoReceipt`s, `DRGPAYW/v1` shielded PayWord
//! channel settlement & post-expiry refund, and `PQMMRA02` multi-ZKP `DRGLINK/BUS/v1` bus-port
//! linking, and gasless `Pool5JoinSplit` relayer payout (opcodes `96..=103`, `0 B` heap).

use dreggference_wire::anon_pool::{
    check_zk_receipt_batch, PoolNullifierRecord, SEED_POOL_NULLIFIER,
    ZK_OP_FINALIZE_EPHEMERAL_CLOSE,
};
use dreggference_wire::coreceipt_flash::{
    accounts as acc, coreceipt_cancel_statements_root, coreceipt_fill_statements_root, ix as cf_ix,
    CancelOrReclaimCoReceiptHead, CoReceiptFlashError, DepositPool5NoteArgs,
    FlashBeginCoReceiptFillHead, FlashFillLock, FlashSettleCoReceiptFillArgs, InitPool5Args,
    LinkedMmrLinkArgs, SettleOrRefundPool5PayWordArgs, ShieldedCoReceiptTerms,
    SpendPool5PrivateArgs, CANCEL_MODE_OWNER_CANCEL, CANCEL_MODE_POST_EXPIRY_RECLAIM,
    MAX_MMR_SIBLINGS, SCHEMA_CORECEIPT_FILL_V1, SEED_CORECEIPT_FLASH, ZK_MMR_BYTES, ZK_MMR_MAGIC,
    ZK_MMR_PINNED_VK_OFF,
};
use dreggference_wire::pool5::refresh::{split_spend_body, split_rfq_body};
use dreggference_wire::pool5::{
    pool5_spend_binding, Pool5AssetVault, Pool5Error, Pool5State, POOL5_QUAD_DEPTH,
    POOL5_STATE_LEN, SEED_POOL5, SEED_POOL5_TOKEN_VAULT, SEED_POOL5_VAULT,
};
use dreggference_wire::pool5_payword::{pool5_payword_binding, Pool5PayWordError};
use dreggference_wire::pool5_joinsplit::{
    pool5_joinsplit_binding, ExecutePool5JoinSplitArgs, Pool5JoinSplitPublic, POOL5_JS_DISCOVERY_EVENT_TAG,
};
use dreggference_wire::protocol::{DreggError, NATIVE_SOL_MINT};
use dreggference_d12::{Facts, Kind};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::Clock, instructions::Instructions, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;

use crate::cpi::{
    close_pda_account, create_pda_account, err, is_valid_token_program, token_account_amount,
    token_initialize_account3, token_transfer_checked, transfer_pda_lamports, verify_pda,
    writable_data, SPL_TOKEN_ACCOUNT_LEN,
};
use crate::processor::{check_bump, load_config, require_program_owned, verify_token_account};

pub(crate) mod fiat_escrow;
pub(crate) mod pool5_association;
pub(crate) mod pool5_ledger;
pub(crate) mod pool5_short;

#[inline]
fn cerr(e: CoReceiptFlashError) -> ProgramError {
    err(DreggError::from(e))
}

#[inline]
fn perr(e: Pool5Error) -> ProgramError {
    err(DreggError::from(e))
}

#[inline]
fn pwerr(e: Pool5PayWordError) -> ProgramError {
    err(DreggError::from(e))
}

/// Compact `DRGPOOL5` header copy safe on SBF stack across borrow boundaries.
struct Pool5Meta {
    pool_id: [u8; 32],
    pool_scope: [u8; 32],
    verifier_program: [u8; 32],
    spend_vk_digest: [u8; 32],
    coreceipt_fill_vk_digest: [u8; 32],
    payword_vk_digest: [u8; 32],
    joinsplit_vk_digest: [u8; 32],
    association_vk_digest: [u8; 32],
    min_security_tier: u8,
}

#[inline]
fn load_pool5_meta(
    account: &AccountView,
    program_id: &Address,
    check_root: Option<&[u8; 32]>,
) -> Result<Pool5Meta, ProgramError> {
    match check_root {
        Some(root) => load_pool5_meta_with_prefix(account, program_id, &[(root, &[])]),
        None => load_pool5_meta_with_prefix(account, program_id, &[]),
    }
}

#[inline(never)]
fn load_pool5_meta_with_prefix(
    account: &AccountView,
    program_id: &Address,
    roots: &[(&[u8; 32], &[u8])],
) -> Result<Pool5Meta, ProgramError> {
    require_program_owned(account, program_id)?;
    let data = account.try_borrow()?;
    let pool = Pool5State::load(&*data).ok_or(err(DreggError::Pool5Invalid))?;
    check_bump(account, program_id, &[SEED_POOL5, pool.pool_id()], pool.bump())?;
    for &(root, prefix) in roots {
        pool.check_spend_root(root, prefix).map_err(|_| perr(Pool5Error::UnknownRoot))?;
    }
    Ok(Pool5Meta {
        pool_id: *pool.pool_id(),
        pool_scope: pool.pool_scope(program_id.as_array()),
        verifier_program: *pool.verifier_program(),
        spend_vk_digest: *pool.spend_vk_digest(),
        coreceipt_fill_vk_digest: *pool.coreceipt_fill_vk_digest(),
        payword_vk_digest: *pool.payword_vk_digest(),
        joinsplit_vk_digest: *pool.joinsplit_vk_digest(),
        association_vk_digest: *pool.association_vk_digest(),
        min_security_tier: pool.min_security_tier(),
    })
}

#[inline(never)]
fn insert_pool5_leaf(pool_acc: &mut AccountView, cm: [u8; 32]) -> Result<u32, ProgramError> {
    let mut data = writable_data(pool_acc)?;
    let mut pool = Pool5State::load(&mut *data).ok_or(err(DreggError::Pool5Invalid))?;
    let (idx, _) = pool.insert_leaf(cm).map_err(perr)?;
    emit_pool5_event(&[dreggference_wire::pool5_memo::POOL5_LEAF_EVENT_TAG, &idx.to_le_bytes(), &cm]);
    Ok(idx)
}

/// Log a pool event with `sol_log_data`: `[DRGLEAF1, leaf_index_le4, commitment]` for every
/// append and `[DRGNULL1, nullifier]` for every spent marker, so the pool's history alone gives
/// its leaves at their indices and its spent nullifiers (`dreggference_wire::pool5_memo`).
#[inline(never)]
fn emit_pool5_event(fields: &[&[u8]]) {
    #[cfg(target_os = "solana")]
    // SAFETY: `fields` is a live array of `&[u8]` fat pointers, the `(addr, len)` layout the
    // `sol_log_data` syscall reads; it is only read for the duration of the call.
    unsafe {
        pinocchio::syscalls::sol_log_data(fields.as_ptr() as *const u8, fields.len() as u64);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = fields;
}

#[inline(never)]
fn consume_pool5_receipt(
    writer: &AccountView,
    zk_stage: &AccountView,
    verifier: &AccountView,
    verifier_program: &[u8; 32],
    vk_digest: &[u8; 32],
    statements_root: &[u8; 32],
    min_security_tier: u8,
) -> ProgramResult {
    consume_batch(writer, zk_stage, verifier, verifier_program, vk_digest, statements_root, min_security_tier, 1)
}

#[inline(never)]
fn consume_batch(
    writer: &AccountView,
    zk_stage: &AccountView,
    verifier: &AccountView,
    verifier_program: &[u8; 32],
    vk_digest: &[u8; 32],
    statements_root: &[u8; 32],
    min_security_tier: u8,
    count: u16,
) -> ProgramResult {
    if verifier.address().as_array() != verifier_program {
        return Err(err(DreggError::AnonPoolUnprovenOpen));
    }
    if !writer.is_signer() || !writer.is_writable() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let metas = [
        InstructionAccount::writable_signer(writer.address()),
        InstructionAccount::writable(zk_stage.address()),
    ];
    pinocchio::cpi::invoke(
        &InstructionView {
            program_id: verifier.address(),
            accounts: &metas,
            data: &[ZK_OP_FINALIZE_EPHEMERAL_CLOSE],
        },
        &[writer, zk_stage],
    )?;
    let returned =
        pinocchio::cpi::get_return_data().ok_or(err(DreggError::AnonPoolUnprovenOpen))?;
    check_zk_receipt_batch(
        verifier_program,
        vk_digest,
        statements_root,
        count,
        min_security_tier,
        returned.program_id().as_array(),
        returned.as_slice(),
    )
    .map(|_| ())
    .map_err(|e| err(DreggError::from(e)))
}

#[inline(never)]
fn compute_fill_stmts_root(
    program_id: &[u8; 32],
    meta: &Pool5Meta,
    ev: &EvaluatedFlashTerms,
    head: &FlashBeginCoReceiptFillHead<'_>,
    bus_schema: u64,
    solver: &[u8; 32],
) -> [u8; 32] {
    coreceipt_fill_statements_root(
        program_id,
        &meta.pool_id,
        &meta.pool_scope,
        head.pool_root,
        head.nullifier,
        &ev.app_tag,
        &ev.sell_mint,
        head.rem_sell_before,
        head.sold_amount,
        head.remainder_cm,
        bus_schema,
        &ev.buy_mint,
        ev.min_buy_required,
        head.buy_delivered,
        &ev.receive_precommit,
        head.buy_proceeds_cm,
        head.bus_port_commit,
        solver,
    )
}

#[inline(never)]
fn compute_cancel_stmts_root(
    program_id: &[u8; 32],
    meta: &Pool5Meta,
    ev: &EvaluatedCancelTerms,
    head: &CancelOrReclaimCoReceiptHead<'_>,
    recipient: &[u8; 32],
    recipient_tok: &[u8; 32],
) -> [u8; 32] {
    coreceipt_cancel_statements_root(
        program_id,
        &meta.pool_id,
        &meta.pool_scope,
        head.pool_root,
        head.nullifier,
        &ev.app_tag,
        &ev.sell_mint,
        head.mode,
        ev.expiry_slot,
        head.rem_sell_before,
        head.refund_cm,
        head.public_out,
        recipient,
        recipient_tok,
        head.decimals,
    )
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn verify_mmr_link_raw_cpi(
    verifier: &AccountView,
    mmr_acc: &AccountView,
    verifier_program: &[u8; 32],
    min_security_tier: u8,
    mmr_raw: &[u8],
    required_pin: Option<(&[u8; 32], &[u8; 32])>,
    bus_port_commit: &[u8; 32],
) -> ProgramResult {
    if *bus_port_commit == [0u8; 32] {
        return Err(cerr(CoReceiptFlashError::InvalidMmrLink));
    }
    let mut ix_buf = [0u8; 1 + 76 + MAX_MMR_SIBLINGS * 32];
    let (vk_digest, linked_context_digest, security_tier, len) =
        LinkedMmrLinkArgs::encode_mmr_verify_ix_from_raw(mmr_raw, bus_port_commit, &mut ix_buf)
            .ok_or(cerr(CoReceiptFlashError::InvalidMmrLink))?;
    if security_tier < min_security_tier {
        return Err(err(DreggError::ZkTierDowngrade));
    }
    if let Some((req_vk, req_ctx)) = required_pin {
        if &vk_digest != req_vk || &linked_context_digest != req_ctx {
            return Err(cerr(CoReceiptFlashError::LinkedVkMismatch));
        }
    }
    if verifier.address().as_array() != verifier_program
        || !mmr_acc.owned_by(verifier.address())
        || mmr_acc.data_len() != ZK_MMR_BYTES
    {
        return Err(cerr(CoReceiptFlashError::InvalidMmrLink));
    }
    {
        let m = mmr_acc.try_borrow()?;
        if &m[0..8] != ZK_MMR_MAGIC
            || &m[ZK_MMR_PINNED_VK_OFF..ZK_MMR_PINNED_VK_OFF + 32] != &vk_digest
        {
            return Err(cerr(CoReceiptFlashError::LinkedVkMismatch));
        }
    }
    let metas = [InstructionAccount::readonly(mmr_acc.address())];
    pinocchio::cpi::invoke(
        &InstructionView {
            program_id: verifier.address(),
            accounts: &metas,
            data: &ix_buf[..len],
        },
        &[mmr_acc],
    )
    .map_err(|_| cerr(CoReceiptFlashError::InvalidMmrLink))
}

struct EvaluatedFlashTerms {
    sell_mint: [u8; 32],
    buy_mint: [u8; 32],
    receive_precommit: [u8; 32],
    predicate_vk_digest: [u8; 32],
    linked_context_digest: [u8; 32],
    app_tag: [u8; 32],
    min_buy_required: u64,
    rem_after: u64,
    requires_mmr: bool,
}

#[inline(never)]
fn evaluate_flash_terms(
    terms_bytes: &[u8],
    rem_sell_before: u64,
    sold_amount: u64,
    now_slot: u64,
) -> Result<EvaluatedFlashTerms, ProgramError> {
    let terms = ShieldedCoReceiptTerms::decode(terms_bytes)
        .ok_or(err(DreggError::InvalidInstruction))?;
    terms.validate().map_err(cerr)?;
    if now_slot > terms.expiry_slot {
        return Err(cerr(CoReceiptFlashError::OrderExpired));
    }
    if rem_sell_before == 0
        || rem_sell_before > terms.total_sell
        || sold_amount == 0
        || sold_amount > rem_sell_before
    {
        return Err(cerr(CoReceiptFlashError::InvalidFillAmount));
    }
    if sold_amount < rem_sell_before && sold_amount < terms.min_lot {
        return Err(cerr(CoReceiptFlashError::BelowMinLot));
    }
    let min_buy_required = terms.min_buy_for_fill(sold_amount, now_slot).map_err(cerr)?;
    let rem_after = rem_sell_before - sold_amount;
    Ok(EvaluatedFlashTerms {
        sell_mint: terms.sell_mint,
        buy_mint: terms.buy_mint,
        receive_precommit: terms.receive_precommit,
        predicate_vk_digest: terms.predicate_vk_digest,
        linked_context_digest: terms.linked_context_digest,
        app_tag: terms.app_tag(),
        min_buy_required,
        rem_after,
        requires_mmr: terms.requires_mmr_link(),
    })
}

struct EvaluatedCancelTerms {
    sell_mint: [u8; 32],
    expiry_slot: u64,
    app_tag: [u8; 32],
}

#[inline(never)]
fn evaluate_cancel_terms(
    head: &CancelOrReclaimCoReceiptHead<'_>,
    now_slot: u64,
) -> Result<EvaluatedCancelTerms, ProgramError> {
    let terms = ShieldedCoReceiptTerms::decode(head.terms_bytes)
        .ok_or(err(DreggError::InvalidInstruction))?;
    terms.validate().map_err(cerr)?;
    match head.mode {
        CANCEL_MODE_OWNER_CANCEL => {
            if now_slot > terms.expiry_slot {
                return Err(cerr(CoReceiptFlashError::OrderExpired));
            }
        }
        CANCEL_MODE_POST_EXPIRY_RECLAIM => {
            if now_slot <= terms.expiry_slot {
                return Err(cerr(CoReceiptFlashError::NotYetExpired));
            }
        }
        _ => return Err(err(DreggError::InvalidInstruction)),
    }
    if head.rem_sell_before == 0
        || head.rem_sell_before > terms.total_sell
        || head.public_out > head.rem_sell_before
    {
        return Err(cerr(CoReceiptFlashError::InvalidFillAmount));
    }
    let rem_after = head.rem_sell_before - head.public_out;
    if (rem_after == 0) != (*head.refund_cm == [0u8; 32]) {
        return Err(cerr(CoReceiptFlashError::RemainderCommitmentMismatch));
    }
    Ok(EvaluatedCancelTerms {
        sell_mint: terms.sell_mint,
        expiry_slot: terms.expiry_slot,
        app_tag: terms.app_tag(),
    })
}

#[inline(never)]
fn create_flash_lock_pda(
    program_id: &Address,
    solver: &AccountView,
    lock_acc: &mut AccountView,
    pool_id: &[u8; 32],
    ev: &EvaluatedFlashTerms,
    head: &FlashBeginCoReceiptFillHead<'_>,
) -> ProgramResult {
    let solver_key = *solver.address().as_array();
    let lock_bump = verify_pda(
        lock_acc.address(),
        &[SEED_CORECEIPT_FLASH, pool_id, head.nullifier],
        program_id,
    )?;
    let lb_s = [lock_bump];
    create_pda_account(
        solver,
        lock_acc,
        FlashFillLock::LEN,
        program_id,
        &[
            Seed::from(SEED_CORECEIPT_FLASH),
            Seed::from(&pool_id[..]),
            Seed::from(&head.nullifier[..]),
            Seed::from(&lb_s),
        ],
    )?;
    let lock = FlashFillLock {
        pool_id: *pool_id,
        nullifier: *head.nullifier,
        solver: solver_key,
        sell_mint: ev.sell_mint,
        buy_mint: ev.buy_mint,
        sold_amount: head.sold_amount,
        rem_after: ev.rem_after,
        min_buy_required: ev.min_buy_required,
        buy_delivered: head.buy_delivered,
        buy_proceeds_cm: *head.buy_proceeds_cm,
        remainder_cm: *head.remainder_cm,
        bus_port_commit: *head.bus_port_commit,
        bump: lock_bump,
    };
    lock.pack(&mut writable_data(lock_acc)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

#[inline(never)]
fn create_pool5_nullifier(
    program_id: &Address,
    fee_payer: &AccountView,
    nf_acc: &mut AccountView,
    pool_id: &[u8; 32],
    nullifier: &[u8; 32],
    slot: u64,
) -> ProgramResult {
    if *nullifier == [0u8; 32] {
        return Err(perr(Pool5Error::ZeroNullifier));
    }
    if nf_acc.data_len() != 0 || !nf_acc.owned_by(&pinocchio_system::ID) {
        return Err(perr(Pool5Error::NullifierAlreadySpent));
    }
    let bump = verify_pda(
        nf_acc.address(),
        &[SEED_POOL_NULLIFIER, pool_id, nullifier],
        program_id,
    )?;
    let bump_s = [bump];
    create_pda_account(
        fee_payer,
        nf_acc,
        PoolNullifierRecord::LEN,
        program_id,
        &[
            Seed::from(SEED_POOL_NULLIFIER),
            Seed::from(&pool_id[..]),
            Seed::from(&nullifier[..]),
            Seed::from(&bump_s),
        ],
    )?;
    let rec = PoolNullifierRecord {
        pool_id: *pool_id,
        nullifier: *nullifier,
        chan_nym: [0u8; 32],
        channel_pda: [0u8; 32],
        spent_slot: slot,
        bump,
    };
    rec.pack(&mut writable_data(nf_acc)?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    emit_pool5_event(&[dreggference_wire::pool5_memo::POOL5_NULLIFIER_EVENT_TAG, nullifier]);
    Ok(())
}

/// Lazily initialize or load `Pool5AssetVault` for `(pool_id, asset_mint)`, transfer `amount` IN
/// from `payer` (SOL) or `payer_tok` (SPL/Token-2022), verify backing balance, and credit liability.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn credit_asset_vault(
    program_id: &Address,
    payer: &AccountView,
    vault_acc: &mut AccountView,
    spl_accounts: Option<(&AccountView, &AccountView, &AccountView, &AccountView)>,
    pool_id: &[u8; 32],
    asset_mint: &[u8; 32],
    amount: u64,
    decimals: u8,
) -> ProgramResult {
    let is_sol = *asset_mint == NATIVE_SOL_MINT;
    if is_sol == spl_accounts.is_some() {
        return Err(err(DreggError::MintMismatch));
    }

    let vault_bump = verify_pda(
        vault_acc.address(),
        &[SEED_POOL5_VAULT, pool_id, asset_mint],
        program_id,
    )?;

    let mut vault = if vault_acc.data_len() == 0 {
        let vb_s = [vault_bump];
        create_pda_account(
            payer,
            vault_acc,
            Pool5AssetVault::LEN,
            program_id,
            &[
                Seed::from(SEED_POOL5_VAULT),
                Seed::from(&pool_id[..]),
                Seed::from(&asset_mint[..]),
                Seed::from(&vb_s),
            ],
        )?;
        let token_vault_bump = if let Some((mint_acc, _, vault_tok, token_prog)) = spl_accounts {
            if !is_valid_token_program(token_prog.address())
                || mint_acc.address().as_array() != asset_mint
            {
                return Err(err(DreggError::MintMismatch));
            }
            let tvb = verify_pda(
                vault_tok.address(),
                &[SEED_POOL5_TOKEN_VAULT, pool_id, asset_mint],
                program_id,
            )?;
            let tvb_s = [tvb];
            create_pda_account(
                payer,
                vault_tok,
                SPL_TOKEN_ACCOUNT_LEN,
                token_prog.address(),
                &[
                    Seed::from(SEED_POOL5_TOKEN_VAULT),
                    Seed::from(&pool_id[..]),
                    Seed::from(&asset_mint[..]),
                    Seed::from(&tvb_s),
                ],
            )?;
            token_initialize_account3(token_prog, vault_tok, mint_acc, vault_acc.address())?;
            tvb
        } else {
            0
        };
        Pool5AssetVault {
            pool_id: *pool_id,
            asset_mint: *asset_mint,
            liability: 0,
            total_inflow: 0,
            total_outflow: 0,
            decimals: if is_sol { 0 } else { decimals },
            bump: vault_bump,
            token_vault_bump,
        }
    } else {
        require_program_owned(vault_acc, program_id)?;
        let v = Pool5AssetVault::unpack(&vault_acc.try_borrow()?)
            .ok_or(err(DreggError::Pool5Invalid))?;
        if &v.pool_id != pool_id || &v.asset_mint != asset_mint || v.bump != vault_bump {
            return Err(err(DreggError::Pool5Invalid));
        }
        if !is_sol && v.decimals != decimals {
            return Err(err(DreggError::MintMismatch));
        }
        v
    };

    vault.credit(amount).map_err(perr)?;

    if let Some((mint_acc, payer_tok, vault_tok, token_prog)) = spl_accounts {
        if !is_valid_token_program(token_prog.address())
            || mint_acc.address().as_array() != asset_mint
        {
            return Err(err(DreggError::MintMismatch));
        }
        let tvb = verify_pda(
            vault_tok.address(),
            &[SEED_POOL5_TOKEN_VAULT, pool_id, asset_mint],
            program_id,
        )?;
        if tvb != vault.token_vault_bump {
            return Err(err(DreggError::InvalidPda));
        }
        verify_token_account(
            vault_tok,
            token_prog.address(),
            asset_mint,
            vault_acc.address().as_array(),
        )?;
        token_transfer_checked(
            token_prog,
            payer_tok,
            mint_acc,
            vault_tok,
            payer,
            amount,
            vault.decimals,
            &[],
        )?;
        let actual = token_account_amount(vault_tok, token_prog.address())?;
        if actual < vault.liability {
            return Err(perr(Pool5Error::InsufficientVaultFunds));
        }
    } else {
        Transfer {
            from: payer,
            to: vault_acc,
            lamports: amount,
        }
        .invoke()?;
        let rent_min = Rent::get()?.try_minimum_balance(Pool5AssetVault::LEN)?;
        let min_bal = rent_min
            .checked_add(vault.liability)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        if vault_acc.lamports() < min_bal {
            return Err(perr(Pool5Error::InsufficientVaultFunds));
        }
    }

    vault
        .pack(&mut writable_data(vault_acc)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// Debit `Pool5AssetVault` for `(pool_id, asset_mint)` and transfer `amount` OUT to `recipient`
/// (SOL) or `recipient_tok` (SPL/Token-2022 signed by `vault_acc` PDA).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn debit_asset_vault(
    program_id: &Address,
    vault_acc: &mut AccountView,
    recipient: &mut AccountView,
    spl_accounts: Option<(&AccountView, &AccountView, &AccountView, &AccountView)>,
    pool_id: &[u8; 32],
    asset_mint: &[u8; 32],
    amount: u64,
    decimals: u8,
) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let is_sol = *asset_mint == NATIVE_SOL_MINT;
    if is_sol == spl_accounts.is_some() {
        return Err(err(DreggError::MintMismatch));
    }
    require_program_owned(vault_acc, program_id)?;
    let mut vault = Pool5AssetVault::unpack(&vault_acc.try_borrow()?)
        .ok_or(err(DreggError::Pool5Invalid))?;
    if &vault.pool_id != pool_id || &vault.asset_mint != asset_mint {
        return Err(err(DreggError::Pool5Invalid));
    }
    check_bump(
        vault_acc,
        program_id,
        &[SEED_POOL5_VAULT, pool_id, asset_mint],
        vault.bump,
    )?;
    if !is_sol && vault.decimals != decimals {
        return Err(err(DreggError::MintMismatch));
    }

    vault.debit(amount).map_err(perr)?;

    if let Some((mint_acc, vault_tok, recipient_tok, token_prog)) = spl_accounts {
        if !is_valid_token_program(token_prog.address())
            || mint_acc.address().as_array() != asset_mint
        {
            return Err(err(DreggError::MintMismatch));
        }
        let tvb = verify_pda(
            vault_tok.address(),
            &[SEED_POOL5_TOKEN_VAULT, pool_id, asset_mint],
            program_id,
        )?;
        if tvb != vault.token_vault_bump {
            return Err(err(DreggError::InvalidPda));
        }
        verify_token_account(
            vault_tok,
            token_prog.address(),
            asset_mint,
            vault_acc.address().as_array(),
        )?;
        let bump_s = [vault.bump];
        let signer_seeds = [
            Seed::from(SEED_POOL5_VAULT),
            Seed::from(&pool_id[..]),
            Seed::from(&asset_mint[..]),
            Seed::from(&bump_s),
        ];
        let signers = [Signer::from(&signer_seeds)];
        token_transfer_checked(
            token_prog,
            vault_tok,
            mint_acc,
            recipient_tok,
            vault_acc,
            amount,
            vault.decimals,
            &signers,
        )?;
        let actual = token_account_amount(vault_tok, token_prog.address())?;
        if actual < vault.liability {
            return Err(perr(Pool5Error::InsufficientVaultFunds));
        }
    } else {
        let rent_min = Rent::get()?.try_minimum_balance(Pool5AssetVault::LEN)?;
        let min_remaining = rent_min
            .checked_add(vault.liability)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        let after = vault_acc
            .lamports()
            .checked_sub(amount)
            .ok_or(perr(Pool5Error::InsufficientVaultFunds))?;
        if after < min_remaining {
            return Err(perr(Pool5Error::InsufficientVaultFunds));
        }
        transfer_pda_lamports(vault_acc, recipient, amount)?;
    }

    vault
        .pack(&mut writable_data(vault_acc)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// Enforce that `FLASH_BEGIN_CORECEIPT_FILL` executes top-level and is paired with a later
/// top-level `FLASH_SETTLE_CORECEIPT_FILL` instruction in the SAME transaction targeting the exact
/// same `(solver, pool5, flash_lock)` accounts.
#[inline(never)]
fn verify_atomic_settle_present(
    program_id: &Address,
    instructions_sysvar: &AccountView,
    solver: &Address,
    pool5: &Address,
    flash_lock: &Address,
) -> ProgramResult {
    let instructions = Instructions::try_from(instructions_sysvar)?;
    let cur_idx = instructions.load_current_index();
    let cur_ix = instructions.load_instruction_at(usize::from(cur_idx))?;
    if cur_ix.get_program_id() != program_id {
        return Err(err(DreggError::Unauthorized));
    }
    let total = instructions.num_instructions();
    let mut i = usize::from(cur_idx) + 1;
    while i < total {
        let next = instructions.load_instruction_at(i)?;
        if next.get_program_id() == program_id
            && next.get_instruction_data().first() == Some(&cf_ix::FLASH_SETTLE_CORECEIPT_FILL)
            && next.num_account_metas() >= acc::FLASH_SETTLE_SOL_LEN
        {
            let m_solver = next.get_instruction_account_at(acc::FLASH_SETTLE_SOLVER)?;
            let m_pool = next.get_instruction_account_at(acc::FLASH_SETTLE_POOL5)?;
            let m_lock = next.get_instruction_account_at(acc::FLASH_SETTLE_LOCK)?;
            if m_solver.is_signer()
                && &m_solver.key == solver
                && m_pool.is_writable()
                && &m_pool.key == pool5
                && m_lock.is_writable()
                && &m_lock.key == flash_lock
            {
                return Ok(());
            }
        }
        i += 1;
    }
    Err(cerr(CoReceiptFlashError::MissingAtomicSettleInstruction))
}

// -------------------------------------------------------------------------------------------------
// Instruction Handlers (`96..=101`)
// -------------------------------------------------------------------------------------------------

/// `INIT_POOL5` (opcode `96`): `[authority(s,w), config(ro), pool5(w), system(ro)]`.
#[inline(never)]
pub(crate) fn init_pool5(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::INIT_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = InitPool5Args::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    args.check_vk_digests().map_err(perr)?;
    if !accounts[acc::INIT_AUTHORITY].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let cfg = load_config(&accounts[acc::INIT_CONFIG], program_id)?;
    if accounts[acc::INIT_AUTHORITY].address().as_array() != &cfg.authority {
        return Err(err(DreggError::Unauthorized));
    }
    if args.depth == 0 || usize::from(args.depth) > POOL5_QUAD_DEPTH {
        return Err(perr(Pool5Error::InvalidDepth));
    }
    if accounts[acc::INIT_POOL5].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }
    let bump = verify_pda(
        accounts[acc::INIT_POOL5].address(),
        &[SEED_POOL5, &args.pool_id],
        program_id,
    )?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[acc::INIT_AUTHORITY],
        &accounts[acc::INIT_POOL5],
        POOL5_STATE_LEN,
        program_id,
        &[
            Seed::from(SEED_POOL5),
            Seed::from(&args.pool_id[..]),
            Seed::from(&bump_s),
        ],
    )?;
    let mut data = writable_data(&mut accounts[acc::INIT_POOL5])?;
    Pool5State::init(&mut *data, &args.to_params(bump)).map_err(perr)?;
    Ok(())
}

/// `DEPOSIT_POOL5_NOTE` (opcode `97`).
#[inline(never)]
pub(crate) fn deposit_pool5_note(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let (accounts, ledger) = pool5_ledger::split_ledger(accounts)?;
    let spl = if accounts.len() == acc::DEPOSIT_SOL_LEN {
        false
    } else if accounts.len() == acc::DEPOSIT_SPL_LEN {
        true
    } else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let args = DepositPool5NoteArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[acc::DEPOSIT_PAYER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let meta = load_pool5_meta(&accounts[acc::DEPOSIT_POOL5], program_id, None)?;
    let cm = args.note.commitment();
    pool5_ledger::admit_append(program_id, ledger, &accounts[acc::DEPOSIT_POOL5], None, 0, Facts {
        positive: args.note.amount != 0,
        cms: cm != [0; 32],
        n: 1,
        bal: pool5_ledger::liability(program_id, &accounts[acc::DEPOSIT_VAULT], &meta.pool_id, &args.note.asset_id)?,
        amount: args.note.amount.into(),
        ..pool5_ledger::facts(Kind::Credit)
    })?;

    let (head, tail) = accounts.split_at_mut(acc::DEPOSIT_VAULT);
    let payer = &head[acc::DEPOSIT_PAYER];
    let (vault_slice, rest) = tail.split_at_mut(1);
    let vault_acc = &mut vault_slice[0];
    let spl_refs = if spl {
        Some((
            &rest[acc::DEPOSIT_MINT - acc::DEPOSIT_SYSTEM],
            &rest[acc::DEPOSIT_PAYER_TOK - acc::DEPOSIT_SYSTEM],
            &rest[acc::DEPOSIT_VAULT_TOK - acc::DEPOSIT_SYSTEM],
            &rest[acc::DEPOSIT_TOKEN_PROG - acc::DEPOSIT_SYSTEM],
        ))
    } else {
        None
    };
    credit_asset_vault(
        program_id,
        payer,
        vault_acc,
        spl_refs,
        &meta.pool_id,
        &args.note.asset_id,
        args.note.amount,
        args.decimals,
    )?;
    insert_pool5_leaf(&mut head[acc::DEPOSIT_POOL5], cm).map(|_| ())
}

/// `SPEND_POOL5_PRIVATE` (opcode `98`): `2-in / 3-out` multi-asset shielded spend.
#[inline(never)]
pub(crate) fn spend_pool5_private(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let (accounts, ledger) = pool5_ledger::split_ledger(accounts)?;
    let spl = if accounts.len() == acc::SPEND_SOL_LEN {
        false
    } else if accounts.len() == acc::SPEND_SPL_LEN {
        true
    } else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let (body, prefix) = split_spend_body(body, SpendPool5PrivateArgs::BODY_LEN)
        .ok_or(err(DreggError::InvalidInstruction))?;
    let args = SpendPool5PrivateArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let meta = load_pool5_meta(&accounts[acc::SPEND_POOL5], program_id, None)?;
    pool5_ledger::admit_append(program_id, ledger, &accounts[acc::SPEND_POOL5], Some((&args.pool_root, prefix)), 0, Facts {
        nonzero: args.nf0 != [0; 32] && args.nf1 != [0; 32],
        distinct: args.nf0 != args.nf1,
        unspent: pool5_ledger::unspent(&accounts[acc::SPEND_NF0]) && pool5_ledger::unspent(&accounts[acc::SPEND_NF1]),
        n: args.cm_out.iter().filter(|cm| **cm != [0; 32]).count() as u64,
        bal: if args.pub_out == 0 { 0 } else { pool5_ledger::liability(program_id, &accounts[acc::SPEND_VAULT], &meta.pool_id, &args.pub_asset)? },
        amount: args.pub_out.into(),
        ..pool5_ledger::facts(Kind::Spend)
    })?;
    let recipient_tok_key = if spl {
        *accounts[acc::SPEND_RECIPIENT_TOK].address().as_array()
    } else {
        [0u8; 32]
    };
    let expected_binding = pool5_spend_binding(
        program_id.as_array(),
        &meta.pool_id,
        accounts[acc::SPEND_RECIPIENT].address().as_array(),
        &recipient_tok_key,
        args.decimals,
        &args.memo_hash,
    );
    let stmts_root = args
        .to_public(meta.pool_scope, expected_binding)
        .statements_root();
    consume_pool5_receipt(
        &accounts[acc::SPEND_FEE_PAYER],
        &accounts[acc::SPEND_ZK_STAGE],
        &accounts[acc::SPEND_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.spend_vk_digest,
        &stmts_root,
        meta.min_security_tier,
    )?;
    apply_spend(program_id, accounts, spl, &meta, &args)
}

/// The effects of a verified `2-in / 3-out` spend over the `SPEND_POOL5_PRIVATE` accounts: burn
/// both nullifiers, append the nonzero outputs and pay `pub_out` to the bound recipient.
#[inline(never)]
fn apply_spend(
    program_id: &Address,
    accounts: &mut [AccountView],
    spl: bool,
    meta: &Pool5Meta,
    args: &SpendPool5PrivateArgs,
) -> ProgramResult {
    let slot = Clock::get()?.slot;
    {
        let (left, right) = accounts.split_at_mut(acc::SPEND_NF0);
        let (nf0_s, nf1_rest) = right.split_at_mut(1);
        create_pool5_nullifier(
            program_id,
            &left[acc::SPEND_FEE_PAYER],
            &mut nf0_s[0],
            &meta.pool_id,
            &args.nf0,
            slot,
        )?;
        create_pool5_nullifier(
            program_id,
            &left[acc::SPEND_FEE_PAYER],
            &mut nf1_rest[0],
            &meta.pool_id,
            &args.nf1,
            slot,
        )?;
    }

    for cm in args.cm_out {
        if cm != [0u8; 32] {
            insert_pool5_leaf(&mut accounts[acc::SPEND_POOL5], cm)?;
        }
    }

    if args.pub_out > 0 {
        let (left, right) = accounts.split_at_mut(acc::SPEND_RECIPIENT);
        let vault_acc = &mut left[acc::SPEND_VAULT];
        let (recip_s, rest) = right.split_at_mut(1);
        let recipient = &mut recip_s[0];
        let spl_refs = if spl {
            Some((
                &rest[acc::SPEND_MINT - acc::SPEND_ZK_VERIFIER],
                &rest[acc::SPEND_VAULT_TOK - acc::SPEND_ZK_VERIFIER],
                &rest[acc::SPEND_RECIPIENT_TOK - acc::SPEND_ZK_VERIFIER],
                &rest[acc::SPEND_TOKEN_PROG - acc::SPEND_ZK_VERIFIER],
            ))
        } else {
            None
        };
        debit_asset_vault(
            program_id,
            vault_acc,
            recipient,
            spl_refs,
            &meta.pool_id,
            &args.pub_asset,
            args.pub_out,
            args.decimals,
        )?;
    }
    Ok(())
}

/// `FLASH_BEGIN_CORECEIPT_FILL` (opcode `99`): atomic rolling partial-fill step 1 + `PQMMRA02`
/// `DRGLINK/BUS/v1` multi-ZKP linking.
#[inline(never)]
pub(crate) fn flash_begin_coreceipt_fill(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let head =
        FlashBeginCoReceiptFillHead::parse(body).ok_or(err(DreggError::InvalidInstruction))?;
    let now_slot = Clock::get()?.slot;
    let ev = evaluate_flash_terms(
        head.terms_bytes,
        head.rem_sell_before,
        head.sold_amount,
        now_slot,
    )?;
    if head.buy_delivered < ev.min_buy_required {
        return Err(cerr(CoReceiptFlashError::ShortfallBuyDelivered));
    }
    if *head.buy_proceeds_cm == [0u8; 32] {
        return Err(cerr(CoReceiptFlashError::ProceedsCommitmentMismatch));
    }
    if (ev.rem_after == 0) != (*head.remainder_cm == [0u8; 32]) {
        return Err(cerr(CoReceiptFlashError::RemainderCommitmentMismatch));
    }

    let has_mmr = head.mmr_raw.is_some();
    if ev.requires_mmr && !has_mmr {
        return Err(cerr(CoReceiptFlashError::MissingLinkedMmrFact));
    }
    let sell_is_spl = ev.sell_mint != NATIVE_SOL_MINT;
    let mmr_extra = usize::from(has_mmr);
    let spl_extra = if sell_is_spl { 4 } else { 0 };
    if accounts.len() != acc::FLASH_BEGIN_BASE_LEN + mmr_extra + spl_extra {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[acc::FLASH_BEGIN_SOLVER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let meta = load_pool5_meta(
        &accounts[acc::FLASH_BEGIN_POOL5],
        program_id,
        Some(head.pool_root),
    )?;

    // Enforce atomic pairing with a later `FLASH_SETTLE_CORECEIPT_FILL` in this SAME transaction.
    verify_atomic_settle_present(
        program_id,
        &accounts[acc::FLASH_BEGIN_IX_SYSVAR],
        accounts[acc::FLASH_BEGIN_SOLVER].address(),
        accounts[acc::FLASH_BEGIN_POOL5].address(),
        accounts[acc::FLASH_BEGIN_LOCK].address(),
    )?;

    // Verify `PQVERF02` fill proof receipt (`OP_FINALIZE_EPHEMERAL_CLOSE`, 0 net rent),
    // enforcing `meta.min_security_tier` (`Standard128` rejects `Everyday80` downgrade!).
    let bus_schema = if *head.bus_port_commit != [0u8; 32] {
        SCHEMA_CORECEIPT_FILL_V1
    } else {
        0
    };
    let fill_stmts_root = compute_fill_stmts_root(
        program_id.as_array(),
        &meta,
        &ev,
        &head,
        bus_schema,
        // The signer checked above: a proof staged for another solver does not verify here.
        accounts[acc::FLASH_BEGIN_SOLVER].address().as_array(),
    );
    consume_pool5_receipt(
        &accounts[acc::FLASH_BEGIN_SOLVER],
        &accounts[acc::FLASH_BEGIN_ZK_STAGE],
        &accounts[acc::FLASH_BEGIN_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.coreceipt_fill_vk_digest,
        &fill_stmts_root,
        meta.min_security_tier,
    )?;

    // Verify linked `.zolean` theorem / `pqtlsn` oracle fact in `PQMMRA02` bound to `bus_port_commit`!
    if let Some(mmr_raw) = head.mmr_raw {
        let pin = if ev.requires_mmr {
            Some((&ev.predicate_vk_digest, &ev.linked_context_digest))
        } else {
            None
        };
        verify_mmr_link_raw_cpi(
            &accounts[acc::FLASH_BEGIN_ZK_VERIFIER],
            &accounts[acc::FLASH_BEGIN_BASE_LEN],
            &meta.verifier_program,
            meta.min_security_tier,
            mmr_raw,
            pin,
            head.bus_port_commit,
        )?;
    }

    // Spend input `ShieldedCoReceipt` note nullifier (`DRGPNUL1`).
    {
        let (left, right) = accounts.split_at_mut(acc::FLASH_BEGIN_NULLIFIER);
        create_pool5_nullifier(
            program_id,
            &left[acc::FLASH_BEGIN_SOLVER],
            &mut right[0],
            &meta.pool_id,
            head.nullifier,
            now_slot,
        )?;
    }

    // Create ephemeral `FlashFillLock` PDA (`DRGFLSH1`, 304 B, blinded proceeds, closed in `FLASH_SETTLE`).
    {
        let (left, right) = accounts.split_at_mut(acc::FLASH_BEGIN_LOCK);
        create_flash_lock_pda(
            program_id,
            &left[acc::FLASH_BEGIN_SOLVER],
            &mut right[0],
            &meta.pool_id,
            &ev,
            &head,
        )?;
    }

    // Flash-transfer `sold_amount` of `sell_mint` to the solver.
    let spl_start = acc::FLASH_BEGIN_BASE_LEN + mmr_extra;
    let (solver_s, rest) = accounts.split_at_mut(acc::FLASH_BEGIN_SELL_VAULT);
    let (vault_s, after_vault) = rest.split_at_mut(1);
    let spl_refs = if sell_is_spl {
        let base = spl_start - (acc::FLASH_BEGIN_SELL_VAULT + 1);
        Some((
            &after_vault[base],
            &after_vault[base + 1],
            &after_vault[base + 2],
            &after_vault[base + 3],
        ))
    } else {
        None
    };
    debit_asset_vault(
        program_id,
        &mut vault_s[0],
        &mut solver_s[acc::FLASH_BEGIN_SOLVER],
        spl_refs,
        &meta.pool_id,
        &ev.sell_mint,
        head.sold_amount,
        head.sell_decimals,
    )
}

/// `FLASH_SETTLE_CORECEIPT_FILL` (opcode `100`): atomic rolling partial-fill step 2.
///
/// Enforces `buy_delivered >= lock.min_buy_required` (reverting the entire transaction on any
/// shortfall!), credits `buy_vault`, inserts `BuyProceedsNote` (+ `RemainderCoReceiptNote` when
/// `rem_after > 0`) into `DRGPOOL5`, and closes `FlashFillLock` back to `solver` (`0` rent!).
#[inline(never)]
pub(crate) fn flash_settle_coreceipt_fill(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let (accounts, ledger) = pool5_ledger::split_ledger(accounts)?;
    let spl = if accounts.len() == acc::FLASH_SETTLE_SOL_LEN {
        false
    } else if accounts.len() == acc::FLASH_SETTLE_SPL_LEN {
        true
    } else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let args =
        FlashSettleCoReceiptFillArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[acc::FLASH_SETTLE_SOLVER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    require_program_owned(&accounts[acc::FLASH_SETTLE_LOCK], program_id)?;
    let lock = FlashFillLock::unpack(&accounts[acc::FLASH_SETTLE_LOCK].try_borrow()?)
        .ok_or(cerr(CoReceiptFlashError::FlashLockMismatch))?;
    check_bump(
        &accounts[acc::FLASH_SETTLE_LOCK],
        program_id,
        &[SEED_CORECEIPT_FLASH, &lock.pool_id, &lock.nullifier],
        lock.bump,
    )?;
    if accounts[acc::FLASH_SETTLE_SOLVER].address().as_array() != &lock.solver {
        return Err(err(DreggError::Unauthorized));
    }
    let meta = load_pool5_meta(&accounts[acc::FLASH_SETTLE_POOL5], program_id, None)?;
    if meta.pool_id != lock.pool_id {
        return Err(cerr(CoReceiptFlashError::FlashLockMismatch));
    }
    // Enforce >= Phi_min(sold, now_slot) AND exact agreement with ZK-proven `lock.buy_delivered`!
    if args.buy_delivered < lock.min_buy_required {
        return Err(cerr(CoReceiptFlashError::ShortfallBuyDelivered));
    }
    if args.buy_delivered != lock.buy_delivered {
        return Err(cerr(CoReceiptFlashError::ProceedsCommitmentMismatch));
    }
    pool5_ledger::admit_append(program_id, ledger, &accounts[acc::FLASH_SETTLE_POOL5], None, 0, Facts {
        positive: args.buy_delivered != 0,
        cms: lock.buy_proceeds_cm != [0; 32] && (lock.rem_after == 0 || lock.remainder_cm != [0; 32]),
        n: 1 + u64::from(lock.rem_after > 0),
        bal: pool5_ledger::liability(program_id, &accounts[acc::FLASH_SETTLE_BUY_VAULT], &lock.pool_id, &lock.buy_mint)?,
        amount: args.buy_delivered.into(),
        ..pool5_ledger::facts(Kind::Credit)
    })?;

    // Pull `buy_delivered` of `buy_mint` into `Pool5AssetVault(buy_mint)`.
    {
        let (head, tail) = accounts.split_at_mut(acc::FLASH_SETTLE_BUY_VAULT);
        let solver = &head[acc::FLASH_SETTLE_SOLVER];
        let (vault_s, rest) = tail.split_at_mut(1);
        let spl_refs = if spl {
            let base = acc::FLASH_SETTLE_BUY_MINT - (acc::FLASH_SETTLE_BUY_VAULT + 1);
            Some((
                &rest[base],
                &rest[base + 1],
                &rest[base + 2],
                &rest[base + 3],
            ))
        } else {
            None
        };
        credit_asset_vault(
            program_id,
            solver,
            &mut vault_s[0],
            spl_refs,
            &lock.pool_id,
            &lock.buy_mint,
            args.buy_delivered,
            args.buy_decimals,
        )?;
    }

    // Insert blinded ZK-proven `BuyProceedsNote` commitment directly into `DRGPOOL5` (no cleartext
    // `proceeds_salt` on-chain!).
    insert_pool5_leaf(&mut accounts[acc::FLASH_SETTLE_POOL5], lock.buy_proceeds_cm)?;

    // Rolling partial fill: atomically mint `RemainderCoReceiptNote` if `rem_after > 0`!
    if lock.rem_after > 0 {
        insert_pool5_leaf(&mut accounts[acc::FLASH_SETTLE_POOL5], lock.remainder_cm)?;
    }

    // Close ephemeral `FlashFillLock` back to `solver` (`0` permanent rent!).
    let (solver_s, tail) = accounts.split_at_mut(acc::FLASH_SETTLE_LOCK);
    close_pda_account(&mut tail[0], &mut solver_s[acc::FLASH_SETTLE_SOLVER])
}

/// `CANCEL_OR_RECLAIM_CORECEIPT` (opcode `101`): instant private owner cancel (`mode = 0`,
/// `now_slot <= terms.expiry_slot`) or post-expiry owner reclaim (`mode = 1`,
/// `now_slot > terms.expiry_slot`), verified under `meta.coreceipt_fill_vk_digest` against the
/// **exact same** canonical `fill_key` nullifier as `FLASH_BEGIN_CORECEIPT_FILL`.
#[inline(never)]
pub(crate) fn cancel_or_reclaim_coreceipt(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let (accounts, ledger) = pool5_ledger::split_ledger(accounts)?;
    let spl = if accounts.len() == acc::CANCEL_SOL_LEN {
        false
    } else if accounts.len() == acc::CANCEL_SPL_LEN {
        true
    } else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let head =
        CancelOrReclaimCoReceiptHead::parse(body).ok_or(err(DreggError::InvalidInstruction))?;
    if *head.refund_cm == [0u8; 32] && head.public_out == 0 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let now_slot = Clock::get()?.slot;
    let ev = evaluate_cancel_terms(&head, now_slot)?;

    let meta = load_pool5_meta(&accounts[acc::CANCEL_POOL5], program_id, None)?;
    pool5_ledger::admit_append(program_id, ledger, &accounts[acc::CANCEL_POOL5], Some((head.pool_root, &[])), 0, Facts {
        nonzero: *head.nullifier != [0; 32],
        unspent: pool5_ledger::unspent(&accounts[acc::CANCEL_NULLIFIER]),
        n: u64::from(*head.refund_cm != [0; 32]),
        bal: if head.public_out == 0 { 0 } else { pool5_ledger::liability(program_id, &accounts[acc::CANCEL_VAULT], &meta.pool_id, &ev.sell_mint)? },
        amount: head.public_out.into(),
        ..pool5_ledger::facts(Kind::Spend)
    })?;
    let recipient_tok_key = if spl {
        *accounts[acc::CANCEL_RECIPIENT_TOK].address().as_array()
    } else {
        [0u8; 32]
    };
    let cancel_stmts_root = compute_cancel_stmts_root(
        program_id.as_array(),
        &meta,
        &ev,
        &head,
        accounts[acc::CANCEL_RECIPIENT].address().as_array(),
        &recipient_tok_key,
    );
    consume_pool5_receipt(
        &accounts[acc::CANCEL_FEE_PAYER],
        &accounts[acc::CANCEL_ZK_STAGE],
        &accounts[acc::CANCEL_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.coreceipt_fill_vk_digest,
        &cancel_stmts_root,
        meta.min_security_tier,
    )?;

    {
        let (left, right) = accounts.split_at_mut(acc::CANCEL_NULLIFIER);
        create_pool5_nullifier(
            program_id,
            &left[acc::CANCEL_FEE_PAYER],
            &mut right[0],
            &meta.pool_id,
            head.nullifier,
            now_slot,
        )?;
    }

    if *head.refund_cm != [0u8; 32] {
        insert_pool5_leaf(&mut accounts[acc::CANCEL_POOL5], *head.refund_cm)?;
    }

    if head.public_out > 0 {
        let (left, right) = accounts.split_at_mut(acc::CANCEL_RECIPIENT);
        let vault_acc = &mut left[acc::CANCEL_VAULT];
        let (recip_s, rest) = right.split_at_mut(1);
        let spl_refs = if spl {
            let base = acc::CANCEL_MINT - (acc::CANCEL_RECIPIENT + 1);
            Some((
                &rest[base],
                &rest[base + 1],
                &rest[base + 2],
                &rest[base + 3],
            ))
        } else {
            None
        };
        debit_asset_vault(
            program_id,
            vault_acc,
            &mut recip_s[0],
            spl_refs,
            &meta.pool_id,
            &ev.sell_mint,
            head.public_out,
            head.decimals,
        )?;
    }
    Ok(())
}

/// `SETTLE_OR_REFUND_POOL5_PAYWORD` (opcode `102`): shielded `DRGPAYW/v1` PayWord channel tick
/// settlement (`settle_mode = 0`, `k > 0`, payee-authenticated) or post-expiry refund
/// (`settle_mode = 1`, `k == 0`, `now_slot >= expiry_slot`, payer-authenticated), verified against
/// the pool's distinct `meta.payword_vk_digest`.
///
/// Enforces `Pool5PayWordSettlePublic::check_onchain_invariants(now_slot)` (rejecting premature
/// `k == 0` payer refunds before `expiry_slot`), binds `(recipient, recipient_tok, memo_hash)`
/// deterministically into `pool5_payword_binding`, burns the canonical 1-Note-1-Nullifier PDA, and
/// inserts the shielded `payee_proceeds_cm` and/or `payer_refund_cm` notes into `DRGPOOL5`.
#[inline(never)]
pub(crate) fn settle_or_refund_pool5_payword(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let (accounts, ledger) = pool5_ledger::split_ledger(accounts)?;
    let spl = if accounts.len() == acc::PAYWORD_SOL_LEN {
        false
    } else if accounts.len() == acc::PAYWORD_SPL_LEN {
        true
    } else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let (body, prefix) = split_spend_body(body, SettleOrRefundPool5PayWordArgs::BODY_LEN)
        .ok_or(err(DreggError::InvalidInstruction))?;
    let args = SettleOrRefundPool5PayWordArgs::decode(body)
        .ok_or(err(DreggError::InvalidInstruction))?;
    let now_slot = Clock::get()?.slot;
    let meta = load_pool5_meta(&accounts[acc::PAYWORD_POOL5], program_id, None)?;
    pool5_ledger::admit_append(program_id, ledger, &accounts[acc::PAYWORD_POOL5], Some((&args.pool_root, prefix)), 0, Facts {
        nonzero: args.nullifier != [0; 32],
        unspent: pool5_ledger::unspent(&accounts[acc::PAYWORD_NULLIFIER]),
        n: [args.payee_proceeds_cm, args.payer_refund_cm].iter().filter(|cm| **cm != [0; 32]).count() as u64,
        ..pool5_ledger::facts(Kind::Collect)
    })?;
    let recipient_tok_key = if spl {
        *accounts[acc::PAYWORD_RECIPIENT_TOK].address().as_array()
    } else {
        [0u8; 32]
    };
    let expected_binding = pool5_payword_binding(
        program_id.as_array(),
        &meta.pool_id,
        &meta.pool_scope,
        args.expiry_slot,
        args.settle_mode,
        accounts[acc::PAYWORD_RECIPIENT].address().as_array(),
        &recipient_tok_key,
        &args.memo_hash,
    );
    let stmt = args.to_public(meta.pool_scope, expected_binding);
    stmt.check_onchain_invariants(now_slot).map_err(pwerr)?;
    let stmts_root = stmt.statements_root();

    consume_pool5_receipt(
        &accounts[acc::PAYWORD_FEE_PAYER],
        &accounts[acc::PAYWORD_ZK_STAGE],
        &accounts[acc::PAYWORD_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.payword_vk_digest,
        &stmts_root,
        meta.min_security_tier,
    )?;

    {
        let (left, right) = accounts.split_at_mut(acc::PAYWORD_NULLIFIER);
        create_pool5_nullifier(
            program_id,
            &left[acc::PAYWORD_FEE_PAYER],
            &mut right[0],
            &meta.pool_id,
            &args.nullifier,
            now_slot,
        )?;
    }

    if args.payee_proceeds_cm != [0u8; 32] {
        insert_pool5_leaf(&mut accounts[acc::PAYWORD_POOL5], args.payee_proceeds_cm)?;
    }
    if args.payer_refund_cm != [0u8; 32] {
        insert_pool5_leaf(&mut accounts[acc::PAYWORD_POOL5], args.payer_refund_cm)?;
    }
    Ok(())
}

/// `PQVERF02` statement of an `EXECUTE_POOL5_JOINSPLIT` receipt, with the relayer binding
/// recomputed from the transaction's actual `(recipient, relayer)` accounts and the pool scope.
#[inline(never)]
fn joinsplit_statement(
    meta: &Pool5Meta,
    args: &ExecutePool5JoinSplitArgs,
    recipient: &[u8; 32],
    relayer: &[u8; 32],
) -> Pool5JoinSplitPublic {
    let binding = pool5_joinsplit_binding(
        recipient,
        relayer,
        args.relayer_fee,
        args.public_withdraw_amount,
        &meta.pool_scope,
        &args.memo_hash,
    );
    args.to_public(meta.pool_scope, binding)
}

/// Emit the `DRGDISC2` discovery event of an executed `Pool5JoinSplit` (`sol_log_data`).
#[inline(never)]
fn emit_joinsplit_discovery(args: &ExecutePool5JoinSplitArgs, leaf_idx0: u32) {
    let idx = leaf_idx0.to_le_bytes();
    let fields: [&[u8]; 9] = [
        POOL5_JS_DISCOVERY_EVENT_TAG,
        &args.memo_hash,
        &args.cm_out0,
        &args.cm_out1,
        &idx,
        &args.nf0,
        &args.nf1,
        &args.poi_link_commit0,
        &args.poi_link_commit1,
    ];
    #[cfg(target_os = "solana")]
    // SAFETY: `fields` is a live array of `&[u8]` fat pointers, the `(addr, len)` layout the
    // `sol_log_data` syscall reads; it is only read for the duration of the call.
    unsafe {
        pinocchio::syscalls::sol_log_data(fields.as_ptr() as *const u8, fields.len() as u64);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = fields;
}

/// `EXECUTE_POOL5_JOINSPLIT` (opcode `103`): gasless `2-in / 2-out` `Pool5JoinSplit`.
///
/// Verifies a `PQVERF02` receipt under the pool's `joinsplit_vk_digest` for the statement rebuilt
/// from `args`, the pool's own scope, and `relayer_recipient_binding` recomputed from the actual
/// `(recipient, relayer)` accounts (`target_chain_scope = pool_scope`). Requires `pool_root` to be a
/// known root and `nf0 != nf1`, burns both nullifier PDAs (rejecting either if already spent),
/// inserts `cm_out0` and `cm_out1` into the 4-ary tree, pays `public_withdraw_amount` to
/// `recipient` and `relayer_fee` to `relayer` from the asset vault (SPL payouts go to token
/// accounts owned by those keys), and emits the `DRGDISC2` discovery event.
#[inline(never)]
pub(crate) fn execute_pool5_joinsplit(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    // A pair adds NF0, NF1, recipient and optionally recipient-token.
    // Neither note is reserved during proving. Single execution stays
    // available, and conflicting spends compete for the same markers.
    let (accounts, ledger) = pool5_ledger::split_ledger(accounts)?;
    let width = ExecutePool5JoinSplitArgs::BODY_LEN;
    let pair = body.len() == 2 * width
        || body.len() == 2 * width + dreggference_wire::pool5::refresh::PREFIX_PROOF_BYTES;
    let (body, prefix) = split_spend_body(body, if pair { 2 * width } else { width })
        .ok_or(err(DreggError::InvalidInstruction))?;
    let spl = match (pair, accounts.len()) {
        (false, acc::JOINSPLIT_SOL_LEN) => false,
        (false, acc::JOINSPLIT_SPL_LEN) => true,
        (true, n) if n == acc::JOINSPLIT_SOL_LEN + 3 => false,
        (true, n) if n == acc::JOINSPLIT_SPL_LEN + 4 => true,
        _ => return Err(ProgramError::NotEnoughAccountKeys),
    };
    let base = if spl { acc::JOINSPLIT_SPL_LEN } else { acc::JOINSPLIT_SOL_LEN };
    let invalid = || err(DreggError::InvalidInstruction);
    let args = ExecutePool5JoinSplitArgs::decode(body.get(..width).ok_or_else(invalid)?)
        .ok_or_else(invalid)?;
    let outflow = args.public_outflow().ok_or(err(DreggError::ArithmeticOverflow))?;
    let meta = load_pool5_meta(&accounts[acc::JOINSPLIT_POOL5], program_id, None)?;
    let vault = pool5_ledger::liability(program_id, &accounts[acc::JOINSPLIT_VAULT], &meta.pool_id, &args.pub_asset)?;
    // Each leg is one append of two outputs. The second is admitted after the first: its tree is
    // two positions longer, its vault lower by the first outflow, and the first leg's nullifiers
    // count as spent.
    let leg = |a: &ExecutePool5JoinSplitArgs, markers: [&AccountView; 2], burned: &[[u8; 32]], extra, bal| {
        pool5_ledger::admit_append(program_id, ledger, &accounts[acc::JOINSPLIT_POOL5], Some((&a.pool_root, prefix)), extra, Facts {
            nonzero: a.nf0 != [0; 32] && a.nf1 != [0; 32],
            distinct: a.nf0 != a.nf1,
            unspent: markers.iter().all(|m| pool5_ledger::unspent(m))
                && !burned.iter().any(|b| b == &a.nf0 || b == &a.nf1),
            cms: a.cm_out0 != [0; 32] && a.cm_out1 != [0; 32],
            n: 2,
            bal,
            amount: a.public_outflow().map_or(u128::MAX, u128::from),
            ..pool5_ledger::facts(Kind::Spend)
        })
    };
    leg(&args, [&accounts[acc::JOINSPLIT_NF0], &accounts[acc::JOINSPLIT_NF1]], &[], 0, vault)?;
    let relayer = accounts[acc::JOINSPLIT_RELAYER].address().as_array();
    let first = joinsplit_statement(&meta, &args, accounts[acc::JOINSPLIT_RECIPIENT].address().as_array(), relayer);
    let second = if pair {
        let other = ExecutePool5JoinSplitArgs::decode(&body[width..]).ok_or_else(invalid)?;
        if args.pool_root != other.pool_root || args.pub_asset != other.pub_asset || args.decimals != other.decimals {
            return Err(invalid());
        }
        outflow.checked_add(other.public_outflow().ok_or(err(DreggError::ArithmeticOverflow))?)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        leg(&other, [&accounts[base], &accounts[base + 1]], &[args.nf0, args.nf1], 2, vault.saturating_sub(outflow))?;
        Some(other)
    } else { None };
    let root = match &second {
        None => first.statements_root(),
        Some(other) => first.pair_root(&joinsplit_statement(
            &meta, other, accounts[base + 2].address().as_array(), relayer,
        )),
    };
    consume_batch(
        &accounts[acc::JOINSPLIT_RELAYER], &accounts[acc::JOINSPLIT_ZK_STAGE],
        &accounts[acc::JOINSPLIT_ZK_VERIFIER], &meta.verifier_program,
        &meta.joinsplit_vk_digest, &root, meta.min_security_tier, if pair { 2 } else { 1 },
    )?;
    apply_joinsplit(program_id, accounts, &meta, &args, spl)?;
    if let Some(other) = second {
        // Reuse the exact ordinary debit path. A failure rolls back
        // the first debit, markers, appends and receipt consumption.
        accounts.swap(acc::JOINSPLIT_NF0, base);
        accounts.swap(acc::JOINSPLIT_NF1, base + 1);
        accounts.swap(acc::JOINSPLIT_RECIPIENT, base + 2);
        if spl { accounts.swap(acc::JOINSPLIT_RECIPIENT_TOK, base + 3); }
        apply_joinsplit(program_id, accounts, &meta, &other, spl)?;
    }
    Ok(())
}

/// Private effects shared by a single transfer, ordered batch and RFQ.
/// Asset debits, where authorized, are handled separately by apply_joinsplit.
#[inline(never)]
fn mark_and_append(
    program_id: &Address,
    writer: &AccountView,
    pool: &mut AccountView,
    markers: [&mut AccountView; 2],
    meta: &Pool5Meta,
    args: &ExecutePool5JoinSplitArgs,
) -> Result<u32, ProgramError> {
    let slot = Clock::get()?.slot;
    let [nf0, nf1] = markers;
    create_pool5_nullifier(program_id, writer, nf0, &meta.pool_id, &args.nf0, slot)?;
    create_pool5_nullifier(program_id, writer, nf1, &meta.pool_id, &args.nf1, slot)?;
    let first = insert_pool5_leaf(pool, args.cm_out0)?;
    insert_pool5_leaf(pool, args.cm_out1)?;
    Ok(first)
}

/// Opcode 115. A writer sponsors two separate public proof uploads.
/// Both statements are bound to the same ordered quote, with no public
/// outflow. Only the wallets know the agreed assets and quantities.
#[inline(never)]
pub(crate) fn execute_pool5_rfq(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    use dreggference_wire::pool5_joinsplit::rfq;
    let (accounts, ledger) = pool5_ledger::split_ledger(accounts)?;
    let [writer, sa, sb, pool, a0, a1, b0, b1, verifier, _system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let invalid = || err(DreggError::InvalidInstruction);
    let width = ExecutePool5JoinSplitArgs::BODY_LEN;
    let (body, [pa, pb]) = split_rfq_body(body).ok_or_else(invalid)?;
    if sa.address() == sb.address() {
        return Err(invalid());
    }
    let expiry = u64::from_le_bytes(body[..8].try_into().map_err(|_| invalid())?);
    if Clock::get()?.slot > expiry {
        return Err(err(DreggError::ReceiptExpiredOrSkewed));
    }
    let a = ExecutePool5JoinSplitArgs::decode(&body[8..8 + width]).ok_or_else(invalid)?;
    let b = ExecutePool5JoinSplitArgs::decode(&body[8 + width..]).ok_or_else(invalid)?;
    let capsules = [rfq::capsule(&a).ok_or_else(invalid)?, rfq::capsule(&b).ok_or_else(invalid)?];
    // Both legs are admitted against the same pre-state, so a boundary eviction during the first
    // append cannot change either decision. Legs on one root share whichever refresh suffix was
    // supplied. The second leg counts the first leg's nullifiers as spent and its tree as two
    // positions longer. Neither leg moves value.
    let same = a.pool_root == b.pool_root;
    let pa = if pa.is_empty() && same { pb } else { pa };
    let pb = if pb.is_empty() && same { pa } else { pb };
    let meta = load_pool5_meta(pool, program_id, None)?;
    for (leg, prefix, markers, burned, extra) in [
        (&a, pa, [&*a0, &*a1], &[][..], 0),
        (&b, pb, [&*b0, &*b1], &[a.nf0, a.nf1][..], 2),
    ] {
        pool5_ledger::admit_append(program_id, ledger, pool, Some((&leg.pool_root, prefix)), extra, Facts {
            nonzero: leg.nf0 != [0; 32] && leg.nf1 != [0; 32],
            distinct: leg.nf0 != leg.nf1,
            unspent: markers.iter().all(|m| pool5_ledger::unspent(m))
                && !burned.iter().any(|x| x == &leg.nf0 || x == &leg.nf1),
            cms: leg.cm_out0 != [0; 32] && leg.cm_out1 != [0; 32],
            n: 2,
            ..pool5_ledger::facts(Kind::Spend)
        })?;
    }
    let quote = rfq::quote(&meta.pool_scope, expiry, &capsules).ok_or_else(invalid)?;
    for (leg, stage) in [(&a, &*sa), (&b, &*sb)] {
        let stmt = rfq::statement(&meta.pool_scope, &quote, leg).ok_or_else(invalid)?;
        consume_pool5_receipt(
            writer, stage, verifier, &meta.verifier_program, &meta.joinsplit_vk_digest,
            &stmt.statements_root(), meta.min_security_tier,
        )?;
    }
    let first = mark_and_append(program_id, writer, pool, [a0, a1], &meta, &a)?;
    let second = mark_and_append(program_id, writer, pool, [b0, b1], &meta, &b)?;
    // Only emit after both applications succeeded. No private mint or
    // amount is used to select a vault, and all liabilities are unchanged.
    emit_joinsplit_discovery(&a, first);
    emit_joinsplit_discovery(&b, second);
    Ok(())
}

#[inline(never)]
fn apply_joinsplit(
    program_id: &Address, accounts: &mut [AccountView], meta: &Pool5Meta,
    args: &ExecutePool5JoinSplitArgs, spl: bool,
) -> ProgramResult {
    let recipient_key = *accounts[acc::JOINSPLIT_RECIPIENT].address().as_array();
    let relayer_key = *accounts[acc::JOINSPLIT_RELAYER].address().as_array();
    let (left, right) = accounts.split_at_mut(acc::JOINSPLIT_NF0);
    let (head, rest) = left.split_at_mut(acc::JOINSPLIT_POOL5);
    let [nf0, nf1, ..] = right else { return Err(ProgramError::NotEnoughAccountKeys) };
    let leaf_idx0 = mark_and_append(
        program_id, &head[acc::JOINSPLIT_RELAYER], &mut rest[0], [nf0, nf1], meta, args,
    )?;

    if args.relayer_fee != 0 || args.public_withdraw_amount != 0 {
        if spl {
            let token_prog = accounts[acc::JOINSPLIT_TOKEN_PROG].address();
            verify_token_account(
                &accounts[acc::JOINSPLIT_RECIPIENT_TOK],
                token_prog,
                &args.pub_asset,
                &recipient_key,
            )?;
            verify_token_account(
                &accounts[acc::JOINSPLIT_RELAYER_TOK],
                token_prog,
                &args.pub_asset,
                &relayer_key,
            )?;
        }
        // Public withdrawal to the proof-bound recipient.
        {
            let (left, right) = accounts.split_at_mut(acc::JOINSPLIT_RECIPIENT);
            let vault_acc = &mut left[acc::JOINSPLIT_VAULT];
            let (recip_s, rest) = right.split_at_mut(1);
            let base = acc::JOINSPLIT_RECIPIENT + 1;
            let spl_refs = if spl {
                Some((
                    &rest[acc::JOINSPLIT_MINT - base],
                    &rest[acc::JOINSPLIT_VAULT_TOK - base],
                    &rest[acc::JOINSPLIT_RECIPIENT_TOK - base],
                    &rest[acc::JOINSPLIT_TOKEN_PROG - base],
                ))
            } else {
                None
            };
            debit_asset_vault(
                program_id,
                vault_acc,
                &mut recip_s[0],
                spl_refs,
                &meta.pool_id,
                &args.pub_asset,
                args.public_withdraw_amount,
                args.decimals,
            )?;
        }
        // In-circuit relayer fee to the proof-bound relayer.
        {
            let (left, right) = accounts.split_at_mut(acc::JOINSPLIT_VAULT);
            let relayer = &mut left[acc::JOINSPLIT_RELAYER];
            let (vault_s, rest) = right.split_at_mut(1);
            let base = acc::JOINSPLIT_VAULT + 1;
            let spl_refs = if spl {
                Some((
                    &rest[acc::JOINSPLIT_MINT - base],
                    &rest[acc::JOINSPLIT_VAULT_TOK - base],
                    &rest[acc::JOINSPLIT_RELAYER_TOK - base],
                    &rest[acc::JOINSPLIT_TOKEN_PROG - base],
                ))
            } else {
                None
            };
            debit_asset_vault(
                program_id,
                &mut vault_s[0],
                relayer,
                spl_refs,
                &meta.pool_id,
                &args.pub_asset,
                args.relayer_fee,
                args.decimals,
            )?;
        }
    }

    emit_joinsplit_discovery(args, leaf_idx0);
    Ok(())
}

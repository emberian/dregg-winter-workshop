// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc `#![no_std]` Solana SBF handlers for `DRGPOOL5` multi-asset variable-amount shielded
//! notes, rolling partial-fill atomic flash-settled `CoReceipt`s, and `PQMMRA02` multi-ZKP
//! `DRGLINK/BUS/v1` bus-port linking (opcodes `96..=101`, `0 B` heap).

use dreggference_wire::anon_pool::{
    check_zk_receipt, PoolNullifierRecord, SEED_POOL_NULLIFIER, ZK_OP_FINALIZE_EPHEMERAL_CLOSE,
};
use dreggference_wire::coreceipt_flash::{
    accounts as acc, coreceipt_cancel_statements_root, coreceipt_fill_statements_root, ix as cf_ix,
    CancelOrReclaimCoReceiptArgs, CoReceiptFlashError, DepositPool5NoteArgs,
    FlashBeginCoReceiptFillArgs, FlashFillLock, FlashSettleCoReceiptFillArgs, InitPool5Args,
    LinkedMmrLinkArgs, SpendPool5PrivateArgs, CANCEL_MODE_OWNER_CANCEL,
    CANCEL_MODE_POST_EXPIRY_RECLAIM, MAX_MMR_SIBLINGS, SEED_CORECEIPT_FLASH, ZK_MMR_BYTES,
    ZK_MMR_MAGIC, ZK_MMR_PINNED_VK_OFF,
};
use dreggference_wire::pool5::{
    DrgPool5Note, Pool5AssetVault, Pool5Error, Pool5State, POOL5_QUAD_DEPTH, POOL5_STATE_LEN,
    SEED_POOL5, SEED_POOL5_TOKEN_VAULT, SEED_POOL5_VAULT,
};
use dreggference_wire::protocol::{DreggError, NATIVE_SOL_MINT};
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

#[inline]
fn cerr(e: CoReceiptFlashError) -> ProgramError {
    err(DreggError::from(e))
}

#[inline]
fn perr(e: Pool5Error) -> ProgramError {
    err(DreggError::from(e))
}

/// Compact `DRGPOOL5` header copy safe on SBF stack across borrow boundaries.
struct Pool5Meta {
    pool_id: [u8; 32],
    pool_scope: [u8; 32],
    verifier_program: [u8; 32],
    spend_vk_digest: [u8; 32],
    coreceipt_fill_vk_digest: [u8; 32],
}

#[inline(never)]
fn load_pool5_meta(
    account: &AccountView,
    program_id: &Address,
    check_root: Option<&[u8; 32]>,
) -> Result<Pool5Meta, ProgramError> {
    require_program_owned(account, program_id)?;
    let data = account.try_borrow()?;
    let pool = Pool5State::load(&*data).ok_or(err(DreggError::Pool5Invalid))?;
    check_bump(account, program_id, &[SEED_POOL5, pool.pool_id()], pool.bump())?;
    if let Some(root) = check_root {
        if !pool.is_known_root(root) {
            return Err(perr(Pool5Error::UnknownRoot));
        }
    }
    Ok(Pool5Meta {
        pool_id: *pool.pool_id(),
        pool_scope: pool.pool_scope(program_id.as_array()),
        verifier_program: *pool.verifier_program(),
        spend_vk_digest: *pool.spend_vk_digest(),
        coreceipt_fill_vk_digest: *pool.coreceipt_fill_vk_digest(),
    })
}

#[inline(never)]
fn insert_pool5_leaf(pool_acc: &mut AccountView, cm: [u8; 32]) -> ProgramResult {
    let mut data = writable_data(pool_acc)?;
    let mut pool = Pool5State::load(&mut *data).ok_or(err(DreggError::Pool5Invalid))?;
    pool.insert_leaf(cm).map_err(perr)?;
    Ok(())
}

#[inline(never)]
fn consume_pool5_receipt(
    writer: &AccountView,
    zk_stage: &AccountView,
    verifier: &AccountView,
    verifier_program: &[u8; 32],
    vk_digest: &[u8; 32],
    statements_root: &[u8; 32],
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
    check_zk_receipt(
        verifier_program,
        vk_digest,
        statements_root,
        returned.program_id().as_array(),
        returned.as_slice(),
    )
    .map_err(|e| err(DreggError::from(e)))
}

#[inline(never)]
fn verify_mmr_link_cpi(
    verifier: &AccountView,
    mmr_acc: &AccountView,
    verifier_program: &[u8; 32],
    link: &LinkedMmrLinkArgs,
    bus_port_commit: &[u8; 32],
) -> ProgramResult {
    if verifier.address().as_array() != verifier_program
        || !mmr_acc.owned_by(verifier.address())
        || mmr_acc.data_len() != ZK_MMR_BYTES
    {
        return Err(cerr(CoReceiptFlashError::InvalidMmrLink));
    }
    {
        let m = mmr_acc.try_borrow()?;
        if &m[0..8] != ZK_MMR_MAGIC
            || &m[ZK_MMR_PINNED_VK_OFF..ZK_MMR_PINNED_VK_OFF + 32] != &link.vk_digest
        {
            return Err(cerr(CoReceiptFlashError::LinkedVkMismatch));
        }
    }
    let mut ix_buf = [0u8; 1 + 76 + MAX_MMR_SIBLINGS * 32];
    let len = link
        .encode_mmr_verify_ix(bus_port_commit, &mut ix_buf)
        .ok_or(cerr(CoReceiptFlashError::InvalidMmrLink))?;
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
        .ok_or(err(DreggError::InvalidAccountData))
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
    if amount == 0 {
        return Err(err(DreggError::InvalidInstruction));
    }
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
    insert_pool5_leaf(&mut head[acc::DEPOSIT_POOL5], cm)
}

/// `SPEND_POOL5_PRIVATE` (opcode `98`): `2-in / 3-out` multi-asset shielded spend.
#[inline(never)]
pub(crate) fn spend_pool5_private(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let spl = if accounts.len() == acc::SPEND_SOL_LEN {
        false
    } else if accounts.len() == acc::SPEND_SPL_LEN {
        true
    } else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let args = SpendPool5PrivateArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if args.nf0 == args.nf1 {
        return Err(perr(Pool5Error::DuplicateNullifier));
    }
    let meta = load_pool5_meta(&accounts[acc::SPEND_POOL5], program_id, Some(&args.pool_root))?;
    let stmts_root = args.to_public(meta.pool_scope).statements_root();
    consume_pool5_receipt(
        &accounts[acc::SPEND_FEE_PAYER],
        &accounts[acc::SPEND_ZK_STAGE],
        &accounts[acc::SPEND_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.spend_vk_digest,
        &stmts_root,
    )?;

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
    let args =
        FlashBeginCoReceiptFillArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    args.terms.validate().map_err(cerr)?;

    let has_mmr = args.mmr_link.is_some();
    if args.terms.requires_mmr_link() && !has_mmr {
        return Err(cerr(CoReceiptFlashError::MissingLinkedMmrFact));
    }
    let sell_is_spl = args.terms.sell_mint != NATIVE_SOL_MINT;
    let mmr_extra = usize::from(has_mmr);
    let spl_extra = if sell_is_spl { 4 } else { 0 };
    if accounts.len() != acc::FLASH_BEGIN_BASE_LEN + mmr_extra + spl_extra {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[acc::FLASH_BEGIN_SOLVER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let now_slot = Clock::get()?.slot;
    if now_slot > args.terms.expiry_slot {
        return Err(cerr(CoReceiptFlashError::OrderExpired));
    }
    if args.rem_sell_before == 0
        || args.rem_sell_before > args.terms.total_sell
        || args.sold_amount == 0
        || args.sold_amount > args.rem_sell_before
    {
        return Err(cerr(CoReceiptFlashError::InvalidFillAmount));
    }
    if args.sold_amount < args.rem_sell_before && args.sold_amount < args.terms.min_lot {
        return Err(cerr(CoReceiptFlashError::BelowMinLot));
    }
    let min_buy_required = args
        .terms
        .min_buy_for_fill(args.sold_amount, now_slot)
        .map_err(cerr)?;
    let rem_after = args.rem_sell_before - args.sold_amount;
    let remainder_cm = if rem_after > 0 {
        args.terms.remainder_note(rem_after, &args.nullifier).commitment()
    } else {
        [0u8; 32]
    };

    let meta = load_pool5_meta(
        &accounts[acc::FLASH_BEGIN_POOL5],
        program_id,
        Some(&args.pool_root),
    )?;

    // Enforce atomic pairing with a later `FLASH_SETTLE_CORECEIPT_FILL` in this SAME transaction.
    verify_atomic_settle_present(
        program_id,
        &accounts[acc::FLASH_BEGIN_IX_SYSVAR],
        accounts[acc::FLASH_BEGIN_SOLVER].address(),
        accounts[acc::FLASH_BEGIN_POOL5].address(),
        accounts[acc::FLASH_BEGIN_LOCK].address(),
    )?;

    // Verify `PQVERF02` fill proof receipt (`OP_FINALIZE_EPHEMERAL_CLOSE`, 0 net rent).
    let fill_stmts_root = coreceipt_fill_statements_root(
        program_id.as_array(),
        &meta.pool_id,
        &meta.pool_scope,
        &args.pool_root,
        &args.nullifier,
        &args.terms.app_tag(),
        args.rem_sell_before,
        args.sold_amount,
        &remainder_cm,
        &args.bus_port_commit,
    );
    consume_pool5_receipt(
        &accounts[acc::FLASH_BEGIN_SOLVER],
        &accounts[acc::FLASH_BEGIN_ZK_STAGE],
        &accounts[acc::FLASH_BEGIN_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.coreceipt_fill_vk_digest,
        &fill_stmts_root,
    )?;

    // Verify linked `.zolean` theorem / `pqtlsn` oracle fact in `PQMMRA02` bound to `bus_port_commit`!
    if let Some(link) = &args.mmr_link {
        if args.bus_port_commit == [0u8; 32] {
            return Err(cerr(CoReceiptFlashError::InvalidMmrLink));
        }
        if args.terms.requires_mmr_link()
            && (link.vk_digest != args.terms.predicate_vk_digest
                || link.linked_context_digest != args.terms.linked_context_digest)
        {
            return Err(cerr(CoReceiptFlashError::LinkedVkMismatch));
        }
        verify_mmr_link_cpi(
            &accounts[acc::FLASH_BEGIN_ZK_VERIFIER],
            &accounts[acc::FLASH_BEGIN_BASE_LEN],
            &meta.verifier_program,
            link,
            &args.bus_port_commit,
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
            &args.nullifier,
            now_slot,
        )?;
    }

    // Create ephemeral `FlashFillLock` PDA (`DRGFLSH1`, 320 B, closed in `FLASH_SETTLE`).
    let solver_key = *accounts[acc::FLASH_BEGIN_SOLVER].address().as_array();
    let lock_bump = verify_pda(
        accounts[acc::FLASH_BEGIN_LOCK].address(),
        &[SEED_CORECEIPT_FLASH, &meta.pool_id, &args.nullifier],
        program_id,
    )?;
    let lb_s = [lock_bump];
    create_pda_account(
        &accounts[acc::FLASH_BEGIN_SOLVER],
        &accounts[acc::FLASH_BEGIN_LOCK],
        FlashFillLock::LEN,
        program_id,
        &[
            Seed::from(SEED_CORECEIPT_FLASH),
            Seed::from(&meta.pool_id[..]),
            Seed::from(&args.nullifier[..]),
            Seed::from(&lb_s),
        ],
    )?;
    let lock = FlashFillLock {
        pool_id: meta.pool_id,
        nullifier: args.nullifier,
        solver: solver_key,
        sell_mint: args.terms.sell_mint,
        buy_mint: args.terms.buy_mint,
        sold_amount: args.sold_amount,
        rem_after,
        min_buy_required,
        buy_proceeds_owner: args.terms.receive_precommit,
        proceeds_salt: args.proceeds_salt,
        remainder_cm,
        bus_port_commit: args.bus_port_commit,
        bump: lock_bump,
    };
    lock.pack(&mut writable_data(&mut accounts[acc::FLASH_BEGIN_LOCK])?)
        .ok_or(err(DreggError::InvalidAccountData))?;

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
        &args.terms.sell_mint,
        args.sold_amount,
        args.sell_decimals,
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
    // Enforce >= Phi_min(sold, now_slot); ANY shortfall reverts the entire atomic transaction!
    if args.buy_delivered < lock.min_buy_required {
        return Err(cerr(CoReceiptFlashError::ShortfallBuyDelivered));
    }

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

    // Mint `BuyProceedsNote` directly into `DRGPOOL5` (passing 100% of any price improvement!).
    let buy_note = DrgPool5Note::standard(
        lock.buy_mint,
        args.buy_delivered,
        lock.buy_proceeds_owner,
        lock.proceeds_salt,
    );
    insert_pool5_leaf(&mut accounts[acc::FLASH_SETTLE_POOL5], buy_note.commitment())?;

    // Rolling partial fill: atomically mint `RemainderCoReceiptNote` if `rem_after > 0`!
    if lock.rem_after > 0 {
        if lock.remainder_cm == [0u8; 32] {
            return Err(cerr(CoReceiptFlashError::RemainderCommitmentMismatch));
        }
        insert_pool5_leaf(&mut accounts[acc::FLASH_SETTLE_POOL5], lock.remainder_cm)?;
    }

    // Close ephemeral `FlashFillLock` back to `solver` (`0` permanent rent!).
    let (solver_s, tail) = accounts.split_at_mut(acc::FLASH_SETTLE_LOCK);
    close_pda_account(&mut tail[0], &mut solver_s[acc::FLASH_SETTLE_SOLVER])
}

/// `CANCEL_OR_RECLAIM_CORECEIPT` (opcode `101`): instant private owner cancel (`mode = 0`,
/// `now_slot <= expiry_slot`) or post-expiry owner reclaim (`mode = 1`, `now_slot > expiry_slot`)
/// authorized strictly by `owner_root` ZKP (`PQVERF02`).
#[inline(never)]
pub(crate) fn cancel_or_reclaim_coreceipt(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let spl = if accounts.len() == acc::CANCEL_SOL_LEN {
        false
    } else if accounts.len() == acc::CANCEL_SPL_LEN {
        true
    } else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let args =
        CancelOrReclaimCoReceiptArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if args.refund_cm == [0u8; 32] && args.public_out == 0 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let now_slot = Clock::get()?.slot;
    match args.mode {
        CANCEL_MODE_OWNER_CANCEL => {
            if now_slot > args.expiry_slot {
                return Err(cerr(CoReceiptFlashError::OrderExpired));
            }
        }
        CANCEL_MODE_POST_EXPIRY_RECLAIM => {
            if now_slot <= args.expiry_slot {
                return Err(cerr(CoReceiptFlashError::NotYetExpired));
            }
        }
        _ => return Err(err(DreggError::InvalidInstruction)),
    }

    let meta = load_pool5_meta(
        &accounts[acc::CANCEL_POOL5],
        program_id,
        Some(&args.pool_root),
    )?;
    let cancel_stmts_root = coreceipt_cancel_statements_root(
        program_id.as_array(),
        &meta.pool_id,
        &meta.pool_scope,
        &args.pool_root,
        &args.nullifier,
        args.mode,
        args.expiry_slot,
        &args.refund_cm,
        args.public_out,
        &args.public_mint,
        accounts[acc::CANCEL_RECIPIENT].address().as_array(),
    );
    consume_pool5_receipt(
        &accounts[acc::CANCEL_FEE_PAYER],
        &accounts[acc::CANCEL_ZK_STAGE],
        &accounts[acc::CANCEL_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.spend_vk_digest,
        &cancel_stmts_root,
    )?;

    {
        let (left, right) = accounts.split_at_mut(acc::CANCEL_NULLIFIER);
        create_pool5_nullifier(
            program_id,
            &left[acc::CANCEL_FEE_PAYER],
            &mut right[0],
            &meta.pool_id,
            &args.nullifier,
            now_slot,
        )?;
    }

    if args.refund_cm != [0u8; 32] {
        insert_pool5_leaf(&mut accounts[acc::CANCEL_POOL5], args.refund_cm)?;
    }

    if args.public_out > 0 {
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
            &args.public_mint,
            args.public_out,
            args.decimals,
        )?;
    }
    Ok(())
}

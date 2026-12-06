// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc `DRGCHN01` inference payment channels (instructions `7..=16`, `19`, `0 B` heap).

use dreggference_wire::anon_pool::{
    check_verified_open_attestation, AnonPoolState, OpenAnonPoolChannelArgs, OpenAttestation,
    PoolNullifierRecord, PoolOpenClaim, PoolVaultState, POOL_VAULT_STATE_LEN, SEED_ANON_POOL,
    SEED_POOL_NULLIFIER,
};
use dreggference_wire::channel::{
    attest_message, channel_nonce, court_width, ed25519_ix_covers_with,
    manifest_root_from_path_bytes, mmr_root_from_path_bytes, nonce_open_slot,
    stream_attest_message, BondDisputeRecord, Channel, ChannelState, ChannelStatus,
    DisputeArgsRef, DisputeRecord, DisputedReceiptRef, OpenBondDisputeArgsRef, ReceiptSourceRef,
    StreamReceipt, MAX_MANIFEST_MATRICES, OPEN_WINDOW_SLOTS, OPSLASH_DISC, SEED_BONDCASE,
    SEED_CASE, SEED_CHANNEL, SEED_CHANNEL_ESCROW, SEED_OPSLASH, SEED_SLASHED, SLASHED_DISC,
};
use dreggference_wire::col_dispute::dispute58::{
    off as d58_off, op as d58_op, Dispute58Status, DISPUTE58_MAGIC, DISPUTE58_STATE_LEN,
    MAX_STREAM_ROWS,
};
use dreggference_wire::col_dispute::{COL_DISPUTE_MAX_K, COL_DISPUTE_MAX_N, TILE};
use dreggference_wire::protocol::{
    compute_channel_split, compute_reputation_weight, DreggError, ProtocolConfig,
    COLUMN_BOND_LAMPORTS, COLUMN_REVIEW_SLOTS, COURT_WINDOW_SLOTS, ED25519_PROGRAM_ID,
    MAX_RECEIPT_FUTURE_SKEW_SLOTS, NATIVE_SOL_MINT,
};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::Clock, instructions::Instructions, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;
use solana_sha256_hasher::hashv;

use crate::cpi::{
    close_pda_account, create_pda_account, err, is_token_2022_program, is_valid_token_program,
    strict_ed25519_point, token_initialize_account3, token_transfer_checked,
    transfer_pda_lamports_indexed, verify_pda, writable_data, SPL_TOKEN_ACCOUNT_LEN,
};
use crate::processor::{
    check_bump, load_config, load_model, operator_bond_for, read_pool_vault,
    release_bond_dispute_count, release_challenge, require_program_owned,
    slash_operator_bond_indexed, store_bond, update_pool_vault, update_registry_weight,
    verify_token_account,
};

fn sha(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
}

#[inline]
fn dispute58_width(dim_k: u32) -> bool {
    dim_k > 0 && dim_k % (TILE as u32) == 0 && (dim_k as usize) <= COL_DISPUTE_MAX_K
}

fn load_channel(account: &AccountView, program: &Address) -> Result<Channel, ProgramError> {
    require_program_owned(account, program)?;
    Channel::unpack(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))
}

fn store_channel(account: &mut AccountView, channel: &Channel) -> ProgramResult {
    channel
        .pack(&mut writable_data(account)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

fn check_nonce(
    account: &AccountView,
    program: &Address,
    channel: &Channel,
    nonce: &[u8; 32],
) -> ProgramResult {
    let bump = verify_pda(
        account.address(),
        &[SEED_CHANNEL, &channel.user, &channel.worker, nonce],
        program,
    )?;
    if bump != channel.bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(())
}

fn check_owner(owner: &AccountView, nonce: &[u8; 32]) -> ProgramResult {
    if channel_nonce(sha, nonce_open_slot(nonce), owner.address().as_array()) != *nonce {
        return Err(err(DreggError::Unauthorized));
    }
    Ok(())
}

/// The instruction immediately before this one must be an `Ed25519SigVerify` precompile
/// proving exactly `expected`.
fn require_signed(
    program: &Address,
    sysvar: &AccountView,
    expected: &[(&[u8; 32], &[u8])],
) -> ProgramResult {
    let instructions = Instructions::try_from(sysvar)?;
    let current = instructions.load_current_index();
    let cur_ix = instructions.load_instruction_at(usize::from(current))?;
    if cur_ix.get_program_id() != program {
        return Err(err(DreggError::Unauthorized));
    }
    let previous = current
        .checked_sub(1)
        .ok_or(err(DreggError::Unauthorized))?;
    let precompile = instructions.load_instruction_at(usize::from(previous))?;
    if precompile.get_program_id().as_array() != &ED25519_PROGRAM_ID
        || !ed25519_ix_covers_with(
            precompile.get_instruction_data(),
            expected,
            strict_ed25519_point,
        )
    {
        return Err(err(DreggError::Unauthorized));
    }
    Ok(())
}

/// The instruction immediately before this one must be the `Ed25519SigVerify` precompile
/// carrying the vault's `k` vendor-diverse pinned attesters' `VERIFIED_OPEN` signatures over the
/// claim this instruction carries in place (`check_verified_open_attestation`).
#[inline(never)]
fn require_verified_open(
    program: &Address,
    sysvar: &AccountView,
    vault: &PoolVaultState<&[u8]>,
    claim: &PoolOpenClaim,
) -> ProgramResult {
    let instructions = Instructions::try_from(sysvar)?;
    let current = instructions.load_current_index();
    let open = instructions.load_instruction_at(usize::from(current))?;
    if open.get_program_id() != program {
        return Err(err(DreggError::AnonPoolUnattestedOpen));
    }
    let previous = current
        .checked_sub(1)
        .ok_or(err(DreggError::AnonPoolUnattestedOpen))?;
    let precompile = instructions.load_instruction_at(usize::from(previous))?;
    let attestation = OpenAttestation {
        ed25519_program_id: precompile.get_program_id().as_array(),
        ed25519_ix_data: precompile.get_instruction_data(),
        open_ix_index: current,
        open_ix_data: open.get_instruction_data(),
    };
    check_verified_open_attestation(vault, claim, &attestation, strict_ed25519_point)
        .map_err(|e| err(DreggError::from(e)))?;
    Ok(())
}

const fn settle_len(spl: bool) -> usize {
    if spl {
        10
    } else {
        7
    }
}

/// Verify a co-signed state and pay the worker the increase in cumulative fee:
/// `100%` GPU worker / `0%` treasury in `$DREGG` (net of royalty, auto-compounding into vault),
/// `85/15` in SOL/SPL.
#[inline(never)]
fn apply_state(
    program: &Address,
    accounts: &mut [AccountView],
    cfg: &ProtocolConfig,
    channel: &mut Channel,
    nonce: &[u8; 32],
    state: &ChannelState,
    at: usize,
) -> ProgramResult {
    if state.seq <= channel.settled_seq
        || state.cum_fee < channel.settled_cum_fee
        || state.cum_fee > channel.deposit_cap
    {
        return Err(err(DreggError::ChannelStateInvalid));
    }
    let message = state.message(accounts[0].address().as_array());
    require_signed(
        program,
        &accounts[at + 1],
        &[(&channel.user, &message), (&channel.worker, &message)],
    )?;
    let delta = state.cum_fee - channel.settled_cum_fee;
    channel.settled_seq = state.seq;
    channel.settled_cum_fee = state.cum_fee;
    channel.settled_mmr_root = state.settled_mmr_root;
    if delta == 0 {
        return Ok(());
    }

    let model = load_model(&accounts[at], program)?;
    if model.model_id != channel.model_id {
        return Err(err(DreggError::InvalidAccountData));
    }
    let is_dregg = channel.payment_mint == cfg.dregg_mint;
    let split = compute_channel_split(delta, is_dregg, cfg.treasury_bps, model.royalty_bps)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let (worker_pay, treasury_pay, royalty_pay) = (at + 4, at + 5, at + 6);

    if channel.payment_mint == NATIVE_SOL_MINT {
        let payees = [
            (worker_pay, channel.worker, split.worker_payout),
            (treasury_pay, cfg.builder_treasury, split.treasury_payout),
            (
                royalty_pay,
                model.creator_royalty_pubkey,
                split.creator_royalty,
            ),
        ];
        for (index, key, amount) in payees {
            if amount == 0 {
                continue;
            }
            if accounts[index].address().as_array() != &key {
                return Err(err(DreggError::Unauthorized));
            }
            transfer_pda_lamports_indexed(accounts, 0, index, amount)?;
        }
        return Ok(());
    }

    let (escrow, mint, token) = (at + 7, at + 8, at + 9);
    if !is_valid_token_program(accounts[token].address())
        || accounts[mint].address().as_array() != &channel.payment_mint
    {
        return Err(err(DreggError::MintMismatch));
    }
    check_escrow(program, accounts, channel, escrow, token)?;
    let mut bond = operator_bond_for(&accounts[at + 2], program, &channel.worker)?;
    let compound = is_dregg && bond.can_compound();
    let token_program = accounts[token].address().clone();
    if compound {
        if accounts[worker_pay].address().as_array() != &bond.vault {
            return Err(err(DreggError::Unauthorized));
        }
    } else {
        verify_token_account(
            &accounts[worker_pay],
            &token_program,
            &channel.payment_mint,
            &channel.worker,
        )?;
    }
    let bump = [channel.bump];
    let seeds = [
        Seed::from(SEED_CHANNEL),
        Seed::from(&channel.user[..]),
        Seed::from(&channel.worker[..]),
        Seed::from(&nonce[..]),
        Seed::from(&bump),
    ];
    let signer = [Signer::from(&seeds)];
    for (index, key, amount) in [
        (worker_pay, None, split.worker_payout),
        (
            treasury_pay,
            Some(cfg.builder_treasury),
            split.treasury_payout,
        ),
        (
            royalty_pay,
            Some(model.creator_royalty_pubkey),
            split.creator_royalty,
        ),
    ] {
        if amount == 0 {
            continue;
        }
        if let Some(key) = key {
            verify_token_account(
                &accounts[index],
                &token_program,
                &channel.payment_mint,
                &key,
            )?;
        }
        token_transfer_checked(
            &accounts[token],
            &accounts[escrow],
            &accounts[mint],
            &accounts[index],
            &accounts[0],
            amount,
            channel.payment_decimals,
            &signer,
        )?;
    }
    if compound {
        bond.bonded_amount = bond
            .bonded_amount
            .checked_add(split.worker_payout)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        bond.reputation_weight =
            compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);
        update_registry_weight(&mut accounts[at + 3], program, &bond)?;
        store_bond(&mut accounts[at + 2], &bond)?;
    }
    Ok(())
}

fn check_escrow(
    program: &Address,
    accounts: &[AccountView],
    channel: &Channel,
    escrow: usize,
    token: usize,
) -> ProgramResult {
    let bump = verify_pda(
        accounts[escrow].address(),
        &[SEED_CHANNEL_ESCROW, accounts[0].address().as_ref()],
        program,
    )?;
    if bump != channel.escrow_bump {
        return Err(err(DreggError::InvalidPda));
    }
    verify_token_account(
        &accounts[escrow],
        accounts[token].address(),
        &channel.payment_mint,
        accounts[0].address().as_array(),
    )
}

#[inline(never)]
fn close_channel(
    program: &Address,
    accounts: &mut [AccountView],
    channel: &Channel,
    nonce: &[u8; 32],
    owner: usize,
    token_accounts: Option<[usize; 4]>,
) -> ProgramResult {
    if Clock::get()?.slot <= nonce_open_slot(nonce).saturating_add(OPEN_WINDOW_SLOTS) {
        return Err(err(DreggError::ChannelWindow));
    }
    check_owner(&accounts[owner], nonce)?;
    if let Some([escrow, mint, token, owner_ta]) = token_accounts {
        if !is_valid_token_program(accounts[token].address())
            || accounts[mint].address().as_array() != &channel.payment_mint
        {
            return Err(err(DreggError::MintMismatch));
        }
        check_escrow(program, accounts, channel, escrow, token)?;
        verify_token_account(
            &accounts[owner_ta],
            accounts[token].address(),
            &channel.payment_mint,
            accounts[owner].address().as_array(),
        )?;
        let balance = u64::from_le_bytes(
            accounts[escrow]
                .try_borrow()?
                .get(64..72)
                .ok_or(ProgramError::InvalidAccountData)?
                .try_into()
                .expect("8"),
        );
        let bump = [channel.bump];
        let seeds = [
            Seed::from(SEED_CHANNEL),
            Seed::from(&channel.user[..]),
            Seed::from(&channel.worker[..]),
            Seed::from(&nonce[..]),
            Seed::from(&bump),
        ];
        let signer = [Signer::from(&seeds)];
        if balance > 0 {
            token_transfer_checked(
                &accounts[token],
                &accounts[escrow],
                &accounts[mint],
                &accounts[owner_ta],
                &accounts[0],
                balance,
                channel.payment_decimals,
                &signer,
            )?;
        }
        let metas = [
            InstructionAccount::writable(accounts[escrow].address()),
            InstructionAccount::writable(accounts[owner].address()),
            InstructionAccount::readonly_signer(accounts[0].address()),
        ];
        pinocchio::cpi::invoke_signed(
            &InstructionView {
                program_id: accounts[token].address(),
                accounts: &metas,
                data: &[9], // CloseAccount
            },
            &[&accounts[escrow], &accounts[owner], &accounts[0]],
            &signer,
        )?;
    }
    let (head, tail) = accounts.split_at_mut(owner);
    close_pda_account(&mut head[0], &mut tail[0])
}

#[inline(never)]
pub(crate) fn open(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if !matches!(accounts.len(), 6 | 10) || body.len() != 73 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let nonce: [u8; 32] = body[..32].try_into().expect("32");
    let user: [u8; 32] = body[32..64].try_into().expect("32");
    let deposit = u64::from_le_bytes(body[64..72].try_into().expect("8"));
    let decimals = body[72];
    let spl = accounts.len() == 10;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    check_owner(&accounts[0], &nonce)?;
    let slot = Clock::get()?.slot;
    let opened = nonce_open_slot(&nonce);
    if opened > slot || slot - opened > OPEN_WINDOW_SLOTS {
        return Err(err(DreggError::ChannelWindow));
    }
    let cfg = load_config(&accounts[2], program)?;
    let model = load_model(&accounts[3], program)?;
    if model.block_admissible_flag != 1
        || model.dim_r != 128
        || model.num_layers == 0
        || model.num_layers > MAX_MANIFEST_MATRICES
        || (model.num_layers == 1
            && !if model.w_mat_root != [0; 32] {
                dispute58_width(model.dim_k)
            } else {
                court_width(model.dim_k)
            })
    {
        return Err(err(DreggError::ChannelDisputeInvalid));
    }
    require_program_owned(&accounts[4], program)?;
    let worker: [u8; 32] = accounts[4]
        .try_borrow()?
        .get(8..40)
        .ok_or(err(DreggError::InvalidAccountData))?
        .try_into()
        .expect("32");
    let bond = operator_bond_for(&accounts[4], program, &worker)?;
    if bond.unbonding_amount > 0 {
        return Err(err(DreggError::OperatorUnbonding));
    }
    if bond.active == 0 {
        return Err(err(DreggError::OperatorNotActive));
    }
    if bond.bonded_amount < cfg.slash_penalty_floor() {
        return Err(err(DreggError::InsufficientBond));
    }
    if deposit == 0 || user == [0; 32] || user == worker {
        return Err(err(DreggError::InvalidInstruction));
    }

    let bump = verify_pda(
        accounts[1].address(),
        &[SEED_CHANNEL, &user, &worker, &nonce],
        program,
    )?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[1],
        Channel::LEN,
        program,
        &[
            Seed::from(SEED_CHANNEL),
            Seed::from(&user[..]),
            Seed::from(&worker[..]),
            Seed::from(&nonce[..]),
            Seed::from(&bump_s),
        ],
    )?;

    let (payment_mint, payment_decimals, escrow_bump) = if spl {
        if !is_valid_token_program(accounts[9].address()) {
            return Err(ProgramError::IncorrectProgramId);
        }
        let mint = *accounts[6].address().as_array();
        if mint == NATIVE_SOL_MINT {
            return Err(err(DreggError::MintMismatch));
        }
        let channel_key = accounts[1].address().clone();
        let escrow_bump = verify_pda(
            accounts[8].address(),
            &[SEED_CHANNEL_ESCROW, channel_key.as_ref()],
            program,
        )?;
        let escrow_bump_s = [escrow_bump];
        create_pda_account(
            &accounts[0],
            &accounts[8],
            SPL_TOKEN_ACCOUNT_LEN,
            accounts[9].address(),
            &[
                Seed::from(SEED_CHANNEL_ESCROW),
                Seed::from(channel_key.as_ref()),
                Seed::from(&escrow_bump_s),
            ],
        )?;
        token_initialize_account3(&accounts[9], &accounts[8], &accounts[6], &channel_key)?;
        token_transfer_checked(
            &accounts[9],
            &accounts[7],
            &accounts[6],
            &accounts[8],
            &accounts[0],
            deposit,
            decimals,
            &[],
        )?;
        (mint, decimals, escrow_bump)
    } else {
        Transfer {
            from: &accounts[0],
            to: &accounts[1],
            lamports: deposit,
        }
        .invoke()?;
        (NATIVE_SOL_MINT, 9, 0)
    };

    store_channel(
        &mut accounts[1],
        &Channel {
            user,
            worker,
            model_id: model.model_id,
            payment_mint,
            deposit_cap: deposit,
            settled_seq: 0,
            settled_cum_fee: 0,
            settled_mmr_root: [0; 32],
            close_deadline_slot: 0,
            last_dispute_case: [0; 32],
            status: ChannelStatus::Open as u8,
            bump,
            payment_decimals,
            escrow_bump,
        },
    )
}

#[inline(never)]
pub(crate) fn checkpoint_or_close(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if body.len() != 32 + ChannelState::LEN + 1 || accounts.len() < 2 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let nonce: [u8; 32] = body[..32].try_into().expect("32");
    let state = ChannelState::decode(&body[32..112]).expect("80");
    let close = match body[112] {
        0 => false,
        1 => true,
        _ => return Err(err(DreggError::InvalidInstruction)),
    };
    let mut channel = load_channel(&accounts[0], program)?;
    check_nonce(&accounts[0], program, &channel, &nonce)?;
    let spl = channel.payment_mint != NATIVE_SOL_MINT;
    let closing_at = 2 + settle_len(spl);
    let expected = closing_at + if close { 2 + usize::from(spl) } else { 0 };
    if accounts.len() != expected {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let cfg = load_config(&accounts[1], program)?;
    let settled = close
        && state.seq == channel.settled_seq
        && state.cum_fee == channel.settled_cum_fee
        && state.settled_mmr_root == channel.settled_mmr_root;
    if !settled {
        apply_state(program, accounts, &cfg, &mut channel, &nonce, &state, 2)?;
    }
    store_channel(&mut accounts[0], &channel)?;
    if close {
        let worker = &accounts[closing_at + 1];
        if !worker.is_signer() || worker.address().as_array() != &channel.worker {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let tokens = spl.then_some([9, 10, 11, closing_at + 2]);
        close_channel(program, accounts, &channel, &nonce, closing_at, tokens)?;
    }
    Ok(())
}

#[inline(never)]
pub(crate) fn force_close_init(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let with_state = match (body.len(), body.get(32)) {
        (33, Some(0)) => false,
        (113, Some(1)) => true,
        _ => return Err(err(DreggError::InvalidInstruction)),
    };
    if accounts.len() < 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let nonce: [u8; 32] = body[..32].try_into().expect("32");
    let mut channel = load_channel(&accounts[0], program)?;
    check_nonce(&accounts[0], program, &channel, &nonce)?;
    check_owner(&accounts[3], &nonce)?;
    let spl = channel.payment_mint != NATIVE_SOL_MINT;
    if accounts.len() != 4 + if with_state { settle_len(spl) } else { 0 } {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let actor = accounts[2].address().as_array();
    if !accounts[2].is_signer()
        || (actor != &channel.user
            && actor != &channel.worker
            && actor != accounts[3].address().as_array())
    {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if channel.status != ChannelStatus::Open as u8 {
        return Err(err(DreggError::ChannelStateInvalid));
    }
    let cfg = load_config(&accounts[1], program)?;
    if with_state {
        let state = ChannelState::decode(&body[33..]).expect("80");
        apply_state(program, accounts, &cfg, &mut channel, &nonce, &state, 4)?;
    }
    channel.status = ChannelStatus::Closing as u8;
    channel.close_deadline_slot = Clock::get()?
        .slot
        .saturating_add(cfg.challenge_window_slots);
    store_channel(&mut accounts[0], &channel)
}

#[inline(never)]
pub(crate) fn force_close_finalize(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let nonce: [u8; 32] = body
        .try_into()
        .map_err(|_| err(DreggError::InvalidInstruction))?;
    if accounts.len() < 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let channel = load_channel(&accounts[0], program)?;
    check_nonce(&accounts[0], program, &channel, &nonce)?;
    let spl = channel.payment_mint != NATIVE_SOL_MINT;
    if accounts.len() != if spl { 6 } else { 2 } {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if channel.status != ChannelStatus::Closing as u8
        || Clock::get()?.slot < channel.close_deadline_slot
    {
        return Err(err(DreggError::ChallengeWindowActive));
    }
    close_channel(
        program,
        accounts,
        &channel,
        &nonce,
        1,
        spl.then_some([2, 3, 4, 5]),
    )
}

/// `d58_op::OPEN_FROM_PROGRAM` CPI payload with distinct real `(query_root, ksk_root, y_root, b_star_root)`.
struct Dispute58OpenCpi<'a> {
    scale_mode: u8,
    scale_shift_s: i8,
    receipt_digest: &'a [u8; 32],
    worker: &'a [u8; 32],
    w_mat_root: &'a [u8; 32],
    h_mat_root: &'a [u8; 32],
    receipt: &'a StreamReceipt,
    dim_k: u32,
    dim_n: u32,
    case_a_len: u32,
    b_star_opening: Option<(u32, u32, u64, &'a [u8])>,
}

impl Dispute58OpenCpi<'_> {
    /// Largest payload: `292 B` header + `28`-level `b_star` path.
    const MAX_LEN: usize = 1188;

    fn pack(&self, cpi_buf: &mut [u8]) -> Option<usize> {
        if cpi_buf.len() < 276 {
            return None;
        }
        cpi_buf[0] = d58_op::OPEN_FROM_PROGRAM;
        cpi_buf[2] = self.scale_mode;
        cpi_buf[3] = self.scale_shift_s as u8;
        cpi_buf[4..36].copy_from_slice(self.receipt_digest);
        cpi_buf[36..68].copy_from_slice(self.worker);
        cpi_buf[68..100].copy_from_slice(self.w_mat_root);
        cpi_buf[100..132].copy_from_slice(self.h_mat_root);
        cpi_buf[132..164].copy_from_slice(&self.receipt.query_root);
        cpi_buf[164..196].copy_from_slice(&self.receipt.ksk_root);
        cpi_buf[196..228].copy_from_slice(&self.receipt.y_root);
        cpi_buf[228..260].copy_from_slice(&self.receipt.b_star_root);
        cpi_buf[260..264].copy_from_slice(&self.receipt.m_rows.to_le_bytes());
        cpi_buf[264..268].copy_from_slice(&self.dim_k.to_le_bytes());
        cpi_buf[268..272].copy_from_slice(&self.dim_n.to_le_bytes());
        cpi_buf[272..276].copy_from_slice(&self.case_a_len.to_le_bytes());
        if let Some((row_t, col_j, b_star_val, path_bytes)) = self.b_star_opening {
            let need = 292 + path_bytes.len();
            if need > cpi_buf.len() {
                return None;
            }
            cpi_buf[1] = 1;
            cpi_buf[276..280].copy_from_slice(&row_t.to_le_bytes());
            cpi_buf[280..284].copy_from_slice(&col_j.to_le_bytes());
            cpi_buf[284..292].copy_from_slice(&b_star_val.to_le_bytes());
            cpi_buf[292..need].copy_from_slice(path_bytes);
            Some(need)
        } else {
            cpi_buf[1] = 0;
            Some(276)
        }
    }

    /// Pack and invoke `OPEN_FROM_PROGRAM` on the court, signed by the opening record PDA.
    ///
    /// Kept out of line so the `1,188 B` payload buffer lives in its own `4 KiB` SBF frame
    /// instead of on top of the caller's decoded accounts and receipt.
    #[inline(never)]
    fn invoke(
        &self,
        court: &AccountView,
        [opener, d58_pda, record, system]: [&AccountView; 4],
        record_signer: Signer,
    ) -> ProgramResult {
        let mut cpi_buf = [0u8; Self::MAX_LEN];
        let cpi_len = self
            .pack(&mut cpi_buf)
            .ok_or(err(DreggError::InvalidInstruction))?;
        let metas = [
            InstructionAccount::writable_signer(opener.address()),
            InstructionAccount::writable(d58_pda.address()),
            InstructionAccount::readonly_signer(record.address()),
            InstructionAccount::readonly(system.address()),
        ];
        pinocchio::cpi::invoke_signed(
            &InstructionView {
                program_id: court.address(),
                accounts: &metas,
                data: &cpi_buf[..cpi_len],
            },
            &[opener, d58_pda, record, system],
            &[record_signer],
        )
    }
}

#[inline(never)]
pub(crate) fn dispute(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let args = DisputeArgsRef::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let attested = matches!(args.source, ReceiptSourceRef::Attested { .. });
    if accounts.len() != 9 + usize::from(attested) || !accounts[0].is_signer() {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let cfg = load_config(&accounts[1], program)?;
    let mut channel = load_channel(&accounts[2], program)?;
    let model = load_model(&accounts[3], program)?;
    if accounts[0].address().as_array() == &channel.worker {
        return Err(err(DreggError::Unauthorized));
    }
    // Channel-path Dispute58 strictly requires a 58-bit `StreamReceipt` (`Stream` or `LayeredStream`)
    // carrying distinct real `(query_root, ksk_root, y_root, b_star_root)` (never legacy Q5 roots!).
    let Some(sr) = args.receipt.stream_receipt() else {
        return Err(err(DreggError::ChannelDisputeInvalid));
    };
    let projection = *args.receipt.projection();
    if args.receipt.channel_model_id() != channel.model_id
        || sr.channel != *accounts[2].address().as_array()
        || sr.worker != channel.worker
        || sr.model_id != model.model_id
        || sr.m_rows == 0
        || (sr.m_rows as usize) > MAX_STREAM_ROWS
        || sr.query_root == [0u8; 32]
        || sr.y_root == [0u8; 32]
        || sr.b_star_root == [0u8; 32]
        || sr.y_root == sr.b_star_root
        || model.w_mat_root == [0u8; 32]
        || model.dim_r != 128
        || model.num_layers == 0
        || model.num_layers > MAX_MANIFEST_MATRICES
    {
        return Err(err(DreggError::ChannelDisputeInvalid));
    }
    let (w_mat_root, h_mat_root, dim_k, dim_n, cpi_case_a_len) = if model.num_layers == 1 {
        if sr.matrix_idx != 0
            || args.manifest.is_some()
            || args.h_manifest.is_some()
            || projection.n != model.dim_n
            || !dispute58_width(model.dim_k)
        {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
        if model.h_mat_root != [0u8; 32] && sr.ksk_root == [0u8; 32] {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
        (
            model.w_mat_root,
            model.h_mat_root,
            model.dim_k,
            model.dim_n,
            model.case_a_len,
        )
    } else {
        let Some(mp) = args.manifest else {
            return Err(err(DreggError::ChannelDisputeInvalid));
        };
        if model.model_id != channel.model_id
            || mp.entry.matrix_idx != sr.matrix_idx
            || !dispute58_width(mp.entry.dim_k)
            || mp.entry.dim_n == 0
            || mp.entry.dim_n % (TILE as u32) != 0
            || (mp.entry.dim_n as usize) > COL_DISPUTE_MAX_N
            || mp.entry.matrix_ptq1_root == [0; 32]
            || projection.n != mp.entry.dim_n
        {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
        if let DisputedReceiptRef::LayeredStream { index, .. } = args.receipt {
            if index != sr.matrix_idx {
                return Err(err(DreggError::ChannelDisputeInvalid));
            }
        }
        if manifest_root_from_path_bytes(sha, model.num_layers, &mp.entry, mp.path_bytes)
            != Some(model.w_mat_root)
        {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
        let (h_root, ca_len) = if let Some(hmp) = args.h_manifest {
            if model.h_mat_root == [0; 32]
                || sr.ksk_root == [0; 32]
                || hmp.entry.matrix_idx != sr.matrix_idx
                || hmp.entry.dim_k != mp.entry.dim_k
                || hmp.entry.dim_n != mp.entry.dim_n
                || hmp.entry.matrix_ptq1_root == [0; 32]
                || manifest_root_from_path_bytes(sha, model.num_layers, &hmp.entry, hmp.path_bytes)
                    != Some(model.h_mat_root)
            {
                return Err(err(DreggError::ChannelDisputeInvalid));
            }
            (hmp.entry.matrix_ptq1_root, model.case_a_len)
        } else {
            ([0u8; 32], 0u32)
        };
        (
            mp.entry.matrix_ptq1_root,
            h_root,
            mp.entry.dim_k,
            mp.entry.dim_n,
            ca_len,
        )
    };
    let leaf = args
        .receipt
        .leaf(sha)
        .ok_or(err(DreggError::ChannelDisputeInvalid))?;
    match args.source {
        ReceiptSourceRef::Attested { seq } => {
            if sr.seq != seq {
                return Err(err(DreggError::ChannelDisputeInvalid));
            }
            let message = attest_message(accounts[2].address().as_array(), seq, &leaf);
            require_signed(program, &accounts[9], &[(&channel.worker, &message)])?;
        }
        ReceiptSourceRef::Settled {
            count,
            index,
            path_bytes,
        } => {
            if channel.settled_mmr_root == [0; 32]
                || mmr_root_from_path_bytes(sha, count, index, &leaf, path_bytes)
                    != Some(channel.settled_mmr_root)
            {
                return Err(err(DreggError::ChannelDisputeInvalid));
            }
        }
    }

    {
        let (case, court) = (&accounts[4], &accounts[5]);
        if cfg.col_dispute_program_id != *court.address().as_array()
            || !court.executable()
            || !case.owned_by(&pinocchio_system::ID)
            || !case.is_writable()
            || case.data_len() != 0
        {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
    }
    let receipt_digest = sr.digest(sha);
    let case_key = accounts[4].address().clone();
    let bump = verify_pda(
        accounts[6].address(),
        &[SEED_CASE, case_key.as_ref()],
        program,
    )?;
    let bump_s = [bump];
    let record_seeds = [
        Seed::from(SEED_CASE),
        Seed::from(case_key.as_ref()),
        Seed::from(&bump_s),
    ];
    create_pda_account(
        &accounts[0],
        &accounts[6],
        DisputeRecord::LEN,
        program,
        &record_seeds,
    )?;

    let deadline_slot = Clock::get()?.slot.saturating_add(COLUMN_REVIEW_SLOTS);
    let record = DisputeRecord {
        channel: *accounts[2].address().as_array(),
        case: *case_key.as_array(),
        opener: *accounts[0].address().as_array(),
        worker: channel.worker,
        statement: receipt_digest,
        deadline_slot,
        bump,
    };
    {
        // Pack `DRGCCS01` BEFORE invoking `OPEN_FROM_PROGRAM` so the court's PDA gate verifies it!
        record
            .pack(&mut writable_data(&mut accounts[6])?)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    Dispute58OpenCpi {
        scale_mode: model.scale_mode,
        scale_shift_s: model.scale_shift_s,
        receipt_digest: &receipt_digest,
        worker: &channel.worker,
        w_mat_root: &w_mat_root,
        h_mat_root: &h_mat_root,
        receipt: sr,
        dim_k,
        dim_n,
        case_a_len: cpi_case_a_len,
        b_star_opening: None,
    }
    .invoke(
        &accounts[5],
        [&accounts[0], &accounts[4], &accounts[6], &accounts[8]],
        Signer::from(&record_seeds),
    )?;

    Transfer {
        from: &accounts[0],
        to: &accounts[6],
        lamports: COLUMN_BOND_LAMPORTS,
    }
    .invoke()?;
    let mut bond = operator_bond_for(&accounts[7], program, &channel.worker)?;
    bond.withdraw_locked_until_slot = bond.withdraw_locked_until_slot.max(deadline_slot);
    bond.active_challenges = bond
        .active_challenges
        .checked_add(1)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    store_bond(&mut accounts[7], &bond)?;
    channel.last_dispute_case = *case_key.as_array();
    store_channel(&mut accounts[2], &channel)
}

fn load_record(account: &AccountView, program: &Address) -> Result<DisputeRecord, ProgramError> {
    require_program_owned(account, program)?;
    DisputeRecord::unpack(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))
}

fn proven(case: &AccountView, court: &[u8; 32]) -> Result<bool, ProgramError> {
    if !case.owned_by(&Address::new_from_array(*court)) {
        return Ok(false);
    }
    let v = case.try_borrow()?;
    Ok(v.len() == DISPUTE58_STATE_LEN
        && v[..8] == DISPUTE58_MAGIC
        && v[d58_off::STATUS] == Dispute58Status::SlashWorker as u8)
}

#[inline(never)]
pub(crate) fn slash(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if !body.is_empty() || accounts.len() != 14 || !accounts[0].is_signer() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[1], program)?;
    if !is_token_2022_program(accounts[9].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let record = load_record(&accounts[3], program)?;
    if record.case != *accounts[10].address().as_array()
        || record.opener != *accounts[12].address().as_array()
        || !proven(&accounts[10], &cfg.col_dispute_program_id)?
    {
        return Err(err(DreggError::TileDisputeFailed));
    }
    {
        let v = accounts[10].try_borrow()?;
        if v[d58_off::SOURCE_RECORD..d58_off::SOURCE_RECORD + 32] != *accounts[3].address().as_array()
            || v[d58_off::WORKER..d58_off::WORKER + 32] != record.worker
            || v[d58_off::RECEIPT_DIGEST..d58_off::RECEIPT_DIGEST + 32] != record.statement
        {
            return Err(err(DreggError::TileDisputeFailed));
        }
    }
    let bump = verify_pda(
        accounts[11].address(),
        &[SEED_SLASHED, &record.channel, &record.statement],
        program,
    )?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[11],
        SLASHED_DISC.len(),
        program,
        &[
            Seed::from(SEED_SLASHED),
            Seed::from(&record.channel[..]),
            Seed::from(&record.statement[..]),
            Seed::from(&bump_s),
        ],
    )?;
    writable_data(&mut accounts[11])?.copy_from_slice(&SLASHED_DISC);
    release_challenge(&mut accounts[4], program, &record.worker)?;
    slash_operator_bond_indexed(
        program,
        accounts,
        12,
        1,
        2,
        4,
        5,
        6,
        7,
        8,
        9,
        &record.worker,
    )?;
    let (head, tail) = accounts.split_at_mut(12);
    close_pda_account(&mut head[3], &mut tail[0])
}

#[inline(never)]
pub(crate) fn release(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !body.is_empty() || accounts.len() != 7 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[0], program)?;
    let record = load_record(&accounts[1], program)?;
    if record.case != *accounts[2].address().as_array()
        || record.worker != *accounts[4].address().as_array()
        || record.opener != *accounts[5].address().as_array()
    {
        return Err(err(DreggError::Unauthorized));
    }
    verify_pda(
        accounts[6].address(),
        &[SEED_SLASHED, &record.channel, &record.statement],
        program,
    )?;
    let already_slashed = accounts[6].owned_by(program);
    if !already_slashed {
        let is_exon = exonerated(&accounts[2], &cfg.col_dispute_program_id)?;
        let now = Clock::get()?.slot;
        if !is_exon
            && (now < record.deadline_slot
                || dispute58_blocks_release(&accounts[2], &cfg.col_dispute_program_id, now)?)
        {
            return Err(err(DreggError::ChallengeWindowActive));
        }
        transfer_pda_lamports_indexed(accounts, 1, 4, COLUMN_BOND_LAMPORTS)?;
    }
    release_challenge(&mut accounts[3], program, &record.worker)?;
    let (head, tail) = accounts.split_at_mut(5);
    close_pda_account(&mut head[1], &mut tail[0])
}

// =================================================================================================
// Bond-Direct Slashing (`OPEN_BOND_DISPUTE`, `SETTLE_BOND_SLASH`, `RELEASE_BOND_DISPUTE`)
// Operates directly on `OperatorBond` PDA with ZERO `Channel` PDA required!
// =================================================================================================

fn load_bond_record(
    account: &AccountView,
    program: &Address,
) -> Result<BondDisputeRecord, ProgramError> {
    require_program_owned(account, program)?;
    let rec =
        BondDisputeRecord::unpack(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))?;
    let bump = verify_pda(
        account.address(),
        &[SEED_BONDCASE, &rec.dispute58_pda],
        program,
    )?;
    if bump != rec.bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(rec)
}

fn exonerated(case: &AccountView, court: &[u8; 32]) -> Result<bool, ProgramError> {
    if !case.owned_by(&Address::new_from_array(*court)) {
        return Ok(false);
    }
    let v = case.try_borrow()?;
    Ok(v.len() == DISPUTE58_STATE_LEN
        && v[..8] == DISPUTE58_MAGIC
        && v[d58_off::STATUS] == Dispute58Status::ExonerateWorker as u8)
}

/// Returns `true` if the `Dispute58` court state MUST block `release` / `release_bond_dispute`
/// even when `now >= record.deadline_slot`:
/// - `SlashWorker`: worker is already convicted and must be slashed, never released.
/// - Any worker turn (`WaitingWorkerY | WaitingWorkerCoarse | WaitingWorkerFine`): a guilty
///   worker must never evade slashing by stalling past `record.deadline_slot` on their own turn.
/// - Any challenger turn while `now <= dispute58.deadline_slot`: challenger is still within
///   their legal interactive court turn (cannot be cut off mid-dispute).
fn dispute58_blocks_release(
    case: &AccountView,
    court: &[u8; 32],
    now_slot: u64,
) -> Result<bool, ProgramError> {
    if !case.owned_by(&Address::new_from_array(*court)) {
        return Ok(false);
    }
    let v = case.try_borrow()?;
    if v.len() != DISPUTE58_STATE_LEN || v[..8] != DISPUTE58_MAGIC {
        return Ok(false);
    }
    let status = v[d58_off::STATUS];
    if status == Dispute58Status::ExonerateWorker as u8 {
        return Ok(false);
    }
    if status == Dispute58Status::SlashWorker as u8
        || status == Dispute58Status::WaitingWorkerY as u8
        || status == Dispute58Status::WaitingWorkerCoarse as u8
        || status == Dispute58Status::WaitingWorkerFine as u8
    {
        return Ok(true);
    }
    let turn_deadline = u64::from_le_bytes(
        v[d58_off::DEADLINE_SLOT..d58_off::DEADLINE_SLOT + 8]
            .try_into()
            .unwrap(),
    );
    Ok(now_slot <= turn_deadline)
}

/// Accounts (`9`, zero `Channel` PDA!):
/// `0: challenger(signer, w) | 1: config(ro) | 2: operator_bond(w) | 3: model_record(ro) |`
/// `4: bondcase_pda(w) | 5: dispute58_pda(w) | 6: system_program(ro) | 7: court_program(ro) | 8: instructions_sysvar(ro)`.
#[inline(never)]
pub(crate) fn open_bond_dispute(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 9 || !accounts[0].is_signer() {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let cfg = load_config(&accounts[1], program)?;
    let mut bond = crate::processor::load_bond(&accounts[2], program)?;
    let model = load_model(&accounts[3], program)?;
    if cfg.col_dispute_program_id != *accounts[7].address().as_array() || !accounts[7].executable()
    {
        return Err(ProgramError::IncorrectProgramId);
    }

    let args = OpenBondDisputeArgsRef::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if accounts[0].address().as_array() == &bond.operator
        || args.client_pubkey == [0u8; 32]
        || args.client_pubkey == bond.operator
    {
        return Err(err(DreggError::Unauthorized));
    }
    if args.m_rows == 0
        || (args.m_rows as usize) > MAX_STREAM_ROWS
        || args.query_root == [0u8; 32]
        || args.y_root == [0u8; 32]
        || args.b_star_root == [0u8; 32]
        || args.y_root == args.b_star_root
        || model.w_mat_root == [0u8; 32]
        || model.dim_r != 128
        || model.num_layers == 0
        || model.num_layers > MAX_MANIFEST_MATRICES
    {
        return Err(err(DreggError::ChannelDisputeInvalid));
    }

    // Verify BOTH worker `StreamReceipt` signature AND client `QAUTH` signature (`query_root`, `ksk_root`, `min_slot`).
    let receipt = args.into_receipt(bond.operator, model.model_id);
    let receipt_digest = receipt.digest(sha);
    let attest_msg = stream_attest_message(&receipt_digest);
    let qauth_msg = args.qauth_message();
    require_signed(
        program,
        &accounts[8],
        &[
            (&bond.operator, &attest_msg),
            (&args.client_pubkey, &qauth_msg),
        ],
    )?;

    let now = Clock::get()?.slot;
    if receipt.issued_slot < args.min_slot
        || receipt.issued_slot > now.saturating_add(MAX_RECEIPT_FUTURE_SKEW_SLOTS)
        || now > receipt.issued_slot.saturating_add(cfg.challenge_window_slots)
    {
        return Err(err(DreggError::ReceiptExpiredOrSkewed));
    }

    let (w_matrix_root, h_matrix_root, dim_k, dim_n, cpi_case_a_len) = if model.num_layers == 1 {
        if args.matrix_idx != 0
            || args.manifest.is_some()
            || args.h_manifest.is_some()
            || !dispute58_width(model.dim_k)
            || model.dim_n == 0
            || model.dim_n % (TILE as u32) != 0
            || (model.dim_n as usize) > COL_DISPUTE_MAX_N
        {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
        if model.h_mat_root != [0u8; 32] && receipt.ksk_root == [0u8; 32] {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
        (
            model.w_mat_root,
            model.h_mat_root,
            model.dim_k,
            model.dim_n,
            model.case_a_len,
        )
    } else {
        let Some(mp) = args.manifest else {
            return Err(err(DreggError::ChannelDisputeInvalid));
        };
        if mp.entry.matrix_idx != args.matrix_idx
            || !dispute58_width(mp.entry.dim_k)
            || mp.entry.dim_n == 0
            || mp.entry.dim_n % (TILE as u32) != 0
            || (mp.entry.dim_n as usize) > COL_DISPUTE_MAX_N
            || mp.entry.matrix_ptq1_root == [0; 32]
            || manifest_root_from_path_bytes(sha, model.num_layers, &mp.entry, mp.path_bytes)
                != Some(model.w_mat_root)
        {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
        let (h_root, ca_len) = if let Some(hmp) = args.h_manifest {
            if model.h_mat_root == [0; 32]
                || receipt.ksk_root == [0; 32]
                || hmp.entry.matrix_idx != args.matrix_idx
                || hmp.entry.dim_k != mp.entry.dim_k
                || hmp.entry.dim_n != mp.entry.dim_n
                || hmp.entry.matrix_ptq1_root == [0; 32]
                || manifest_root_from_path_bytes(sha, model.num_layers, &hmp.entry, hmp.path_bytes)
                    != Some(model.h_mat_root)
            {
                return Err(err(DreggError::ChannelDisputeInvalid));
            }
            (hmp.entry.matrix_ptq1_root, model.case_a_len)
        } else {
            ([0u8; 32], 0u32)
        };
        (
            mp.entry.matrix_ptq1_root,
            h_root,
            mp.entry.dim_k,
            mp.entry.dim_n,
            ca_len,
        )
    };

    let d58_key = *accounts[5].address().as_array();
    let bump = verify_pda(accounts[4].address(), &[SEED_BONDCASE, &d58_key], program)?;
    let bump_s = [bump];
    let record_seeds = [
        Seed::from(SEED_BONDCASE),
        Seed::from(&d58_key[..]),
        Seed::from(&bump_s),
    ];
    create_pda_account(
        &accounts[0],
        &accounts[4],
        BondDisputeRecord::LEN,
        program,
        &record_seeds,
    )?;

    let deadline_slot = now.saturating_add(COURT_WINDOW_SLOTS);
    let rec = BondDisputeRecord {
        worker: bond.operator,
        challenger: *accounts[0].address().as_array(),
        dispute58_pda: d58_key,
        receipt_digest,
        issued_slot: receipt.issued_slot,
        deadline_slot,
        bump,
    };
    {
        // Pack `DRGBDC01` BEFORE invoking `OPEN_FROM_PROGRAM` so the court's PDA gate verifies it!
        rec.pack(&mut writable_data(&mut accounts[4])?)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    Dispute58OpenCpi {
        scale_mode: model.scale_mode,
        scale_shift_s: model.scale_shift_s,
        receipt_digest: &receipt_digest,
        worker: &bond.operator,
        w_mat_root: &w_matrix_root,
        h_mat_root: &h_matrix_root,
        receipt: &receipt,
        dim_k,
        dim_n,
        case_a_len: cpi_case_a_len,
        b_star_opening: args.b_star_opening,
    }
    .invoke(
        &accounts[7],
        [&accounts[0], &accounts[5], &accounts[4], &accounts[6]],
        Signer::from(&record_seeds),
    )?;

    bond.active_disputes = bond
        .active_disputes
        .checked_add(1)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    bond.withdraw_locked_until_slot = bond.withdraw_locked_until_slot.max(deadline_slot);
    if bond.unbonding_amount > 0 && receipt.issued_slot > bond.unbond_requested_slot {
        let extended = receipt
            .issued_slot
            .checked_add(cfg.unbond_slots)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        if extended > bond.unbond_ready_slot {
            bond.unbond_ready_slot = extended;
        }
    }
    store_bond(&mut accounts[2], &bond)
}

/// Accounts (`14`, zero `Channel` PDA!):
/// `0: payer(signer, w) | 1: config(w) | 2: registry(w) | 3: bondcase_pda(w) |`
/// `4: operator_bond(w) | 5: operator_vault(w) | 6: challenger_dregg(w) | 7: treasury_dregg(w) |`
/// `8: dregg_mint(ro) | 9: token_2022_program(ro) | 10: dispute58_pda(ro) | 11: opslash_pda(w) |`
/// `12: system_program(ro) | 13: challenger_wallet(w)`.
#[inline(never)]
pub(crate) fn settle_bond_slash(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !body.is_empty() || accounts.len() != 14 || !accounts[0].is_signer() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[1], program)?;
    if !is_token_2022_program(accounts[9].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let record = load_bond_record(&accounts[3], program)?;
    if record.dispute58_pda != *accounts[10].address().as_array()
        || record.challenger != *accounts[13].address().as_array()
        || !proven(&accounts[10], &cfg.col_dispute_program_id)?
    {
        return Err(err(DreggError::TileDisputeFailed));
    }
    {
        let v = accounts[10].try_borrow()?;
        if v[d58_off::SOURCE_RECORD..d58_off::SOURCE_RECORD + 32]
            != *accounts[3].address().as_array()
            || v[d58_off::WORKER..d58_off::WORKER + 32] != record.worker
            || v[d58_off::RECEIPT_DIGEST..d58_off::RECEIPT_DIGEST + 32] != record.receipt_digest
        {
            return Err(err(DreggError::TileDisputeFailed));
        }
    }

    let opslash_bump = verify_pda(
        accounts[11].address(),
        &[SEED_OPSLASH, &record.worker, &record.receipt_digest],
        program,
    )?;
    if accounts[11].data_len() != 0 || !accounts[11].owned_by(&pinocchio_system::ID) {
        return Err(err(DreggError::ReceiptAlreadySlashed));
    }
    let opslash_bump_s = [opslash_bump];
    create_pda_account(
        &accounts[0],
        &accounts[11],
        16,
        program,
        &[
            Seed::from(SEED_OPSLASH),
            Seed::from(&record.worker[..]),
            Seed::from(&record.receipt_digest[..]),
            Seed::from(&opslash_bump_s),
        ],
    )?;
    {
        let mut marker = writable_data(&mut accounts[11])?;
        marker[..8].copy_from_slice(&OPSLASH_DISC);
        marker[8] = 1;
        marker[9..16].fill(0);
    }

    release_bond_dispute_count(&mut accounts[4], program, &record.worker)?;
    slash_operator_bond_indexed(
        program,
        accounts,
        13,
        1,
        2,
        4,
        5,
        6,
        7,
        8,
        9,
        &record.worker,
    )?;
    let (head, tail) = accounts.split_at_mut(13);
    close_pda_account(&mut head[3], &mut tail[0])
}

/// Accounts (`6`, zero `Channel` PDA!):
/// `0: config(ro) | 1: bondcase_pda(w) | 2: dispute58_pda(ro) | 3: operator_bond(w) |`
/// `4: challenger_wallet(w) | 5: opslash_pda(ro)`.
#[inline(never)]
pub(crate) fn release_bond_dispute(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !body.is_empty() || accounts.len() != 6 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[0], program)?;
    let record = load_bond_record(&accounts[1], program)?;
    if record.dispute58_pda != *accounts[2].address().as_array()
        || record.challenger != *accounts[4].address().as_array()
    {
        return Err(err(DreggError::Unauthorized));
    }
    verify_pda(
        accounts[5].address(),
        &[SEED_OPSLASH, &record.worker, &record.receipt_digest],
        program,
    )?;
    let already_slashed = accounts[5].owned_by(program);
    if !already_slashed {
        let is_exon = exonerated(&accounts[2], &cfg.col_dispute_program_id)?;
        let now = Clock::get()?.slot;
        if !is_exon
            && (now < record.deadline_slot
                || dispute58_blocks_release(&accounts[2], &cfg.col_dispute_program_id, now)?)
        {
            return Err(err(DreggError::ChallengeWindowActive));
        }
    }
    release_bond_dispute_count(&mut accounts[3], program, &record.worker)?;
    let (head, tail) = accounts.split_at_mut(4);
    close_pda_account(&mut head[1], &mut tail[0])
}

// =================================================================================================
// `DRGPOOL2` Unlinkable Channel Opening (`OPEN_ANON_POOL_CHANNEL`, opcode `19`)
// =================================================================================================

struct ValidatedAnonPoolOpen {
    args: OpenAnonPoolChannelArgs,
    vault_liability: u64,
    model_id: u64,
    worker: [u8; 32],
    nullifier_bump: u8,
    channel_bump: u8,
}

#[inline(never)]
fn validate_open_anon_pool_channel(
    program: &Address,
    accounts: &[AccountView],
    body: &[u8],
    slot: u64,
    vault_rent_min: u64,
) -> Result<ValidatedAnonPoolOpen, ProgramError> {
    if accounts.len() != 10 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if accounts[9].address() != &pinocchio_system::ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    let args = OpenAnonPoolChannelArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    require_program_owned(&accounts[2], program)?;
    let claim = args.to_open_claim();
    let nullifier_spent =
        accounts[4].data_len() != 0 || !accounts[4].owned_by(&pinocchio_system::ID);
    let (pool_id, qsag_vault) = {
        let pool_data = accounts[2].try_borrow()?;
        let pool = AnonPoolState::load(&*pool_data).ok_or(err(DreggError::InvalidAccountData))?;
        check_bump(
            &accounts[2],
            program,
            &[SEED_ANON_POOL, pool.pool_id()],
            pool.bump(),
        )?;
        if pool.payment_mint() != &NATIVE_SOL_MINT {
            return Err(err(DreggError::MintMismatch));
        }
        pool.verify_open_claim(&claim, nullifier_spent)
            .map_err(|e| err(DreggError::from(e)))?;
        (*pool.pool_id(), *pool.qsag_vault())
    };
    let vault_liability = read_pool_vault(&accounts[3], program, &pool_id, |vault| {
        require_verified_open(program, &accounts[1], vault, &claim)?;
        Ok(vault.liability_lamports())
    })?;
    let nullifier_bump = verify_pda(
        accounts[4].address(),
        &[SEED_POOL_NULLIFIER, &pool_id, &args.nullifier],
        program,
    )?;

    let cfg = load_config(&accounts[6], program)?;
    let model = load_model(&accounts[7], program)?;
    if model.block_admissible_flag != 1
        || model.dim_r != 128
        || model.num_layers == 0
        || model.num_layers > MAX_MANIFEST_MATRICES
        || (model.num_layers == 1
            && !if model.w_mat_root != [0; 32] {
                dispute58_width(model.dim_k)
            } else {
                court_width(model.dim_k)
            })
    {
        return Err(err(DreggError::ChannelDisputeInvalid));
    }

    require_program_owned(&accounts[8], program)?;
    let worker: [u8; 32] = accounts[8]
        .try_borrow()?
        .get(8..40)
        .ok_or(err(DreggError::InvalidAccountData))?
        .try_into()
        .expect("32");
    let bond = operator_bond_for(&accounts[8], program, &worker)?;
    if bond.unbonding_amount > 0 {
        return Err(err(DreggError::OperatorUnbonding));
    }
    if bond.active == 0 {
        return Err(err(DreggError::OperatorNotActive));
    }
    if bond.bonded_amount < cfg.slash_penalty_floor() {
        return Err(err(DreggError::InsufficientBond));
    }

    if args.pk_chan == [0u8; 32]
        || args.pk_chan == worker
        || !strict_ed25519_point(&args.pk_chan)
        || args.refund_owner == [0u8; 32]
        || (qsag_vault != [0u8; 32] && args.refund_owner == qsag_vault)
    {
        return Err(err(DreggError::InvalidInstruction));
    }
    let open_slot = nonce_open_slot(&args.channel_nonce);
    if open_slot > slot || slot - open_slot > OPEN_WINDOW_SLOTS {
        return Err(err(DreggError::ChannelWindow));
    }
    if channel_nonce(sha, open_slot, &args.refund_owner) != args.channel_nonce {
        return Err(err(DreggError::Unauthorized));
    }

    if accounts[5].address().as_array() != &args.channel_pda {
        return Err(err(DreggError::InvalidPda));
    }
    let channel_bump = verify_pda(
        accounts[5].address(),
        &[SEED_CHANNEL, &args.pk_chan, &worker, &args.channel_nonce],
        program,
    )?;
    if accounts[5].data_len() != 0 || !accounts[5].owned_by(&pinocchio_system::ID) {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let new_liability = vault_liability
        .checked_sub(args.amount)
        .ok_or(err(DreggError::AnonPoolInsufficientVaultFunds))?;
    let remaining_lamports = accounts[3]
        .lamports()
        .checked_sub(args.amount)
        .ok_or(err(DreggError::AnonPoolInsufficientVaultFunds))?;
    let min_vault_lamports = vault_rent_min
        .checked_add(new_liability)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if remaining_lamports < min_vault_lamports {
        return Err(err(DreggError::AnonPoolInsufficientVaultFunds));
    }

    Ok(ValidatedAnonPoolOpen {
        args,
        vault_liability,
        model_id: model.model_id,
        worker,
        nullifier_bump,
        channel_bump,
    })
}

#[inline(never)]
fn finalize_open_anon_pool_channel(
    accounts: &mut [AccountView],
    v: &ValidatedAnonPoolOpen,
    slot: u64,
) -> ProgramResult {
    transfer_pda_lamports_indexed(accounts, 3, 5, v.args.amount)?;

    let nullifier_rec = PoolNullifierRecord {
        pool_id: v.args.pool_id,
        nullifier: v.args.nullifier,
        chan_nym: v.args.chan_nym,
        channel_pda: v.args.channel_pda,
        spent_slot: slot,
        bump: v.nullifier_bump,
    };
    nullifier_rec
        .pack(&mut writable_data(&mut accounts[4])?)
        .ok_or(err(DreggError::InvalidAccountData))?;

    store_channel(
        &mut accounts[5],
        &Channel {
            user: v.args.pk_chan,
            worker: v.worker,
            model_id: v.model_id,
            payment_mint: NATIVE_SOL_MINT,
            deposit_cap: v.args.amount,
            settled_seq: 0,
            settled_cum_fee: 0,
            settled_mmr_root: [0; 32],
            close_deadline_slot: 0,
            last_dispute_case: [0; 32],
            status: ChannelStatus::Open as u8,
            bump: v.channel_bump,
            payment_decimals: 9,
            escrow_bump: 0,
        },
    )?;

    let liability = v
        .vault_liability
        .checked_sub(v.args.amount)
        .ok_or(err(DreggError::AnonPoolInsufficientVaultFunds))?;
    update_pool_vault(&mut accounts[3], |vault| {
        let opens = vault
            .total_opens()
            .checked_add(1)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        vault.set_liability_lamports(liability);
        vault.set_total_opens(opens);
        Ok(())
    })
}

/// Open an unlinkable SOL `DRGCHN01` channel directly from a `DRGPOOL2` anonymous pool vault,
/// creating the `[b"poolnull", pool_id, nullifier]` [`PoolNullifierRecord`] PDA and funding
/// `channel` with `pool.denomination` lamports (zero link between depositor/qsag and `channel`).
///
/// Accounts (`10`):
/// `0: payer(s,w) | 1: instructions_sysvar(ro) | 2: anon_pool(ro) | 3: pool_vault(w) |`
/// `4: pool_nullifier(w) | 5: channel(w) | 6: config(ro) | 7: model(ro) | 8: operator_bond(ro) |`
/// `9: system_program(ro)`.
#[inline(never)]
pub(crate) fn open_anon_pool_channel(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let slot = Clock::get()?.slot;
    let vault_rent_min = Rent::get()?.try_minimum_balance(POOL_VAULT_STATE_LEN)?;
    let validated = validate_open_anon_pool_channel(program, accounts, body, slot, vault_rent_min)?;

    let null_bump_s = [validated.nullifier_bump];
    create_pda_account(
        &accounts[0],
        &accounts[4],
        PoolNullifierRecord::LEN,
        program,
        &[
            Seed::from(SEED_POOL_NULLIFIER),
            Seed::from(&validated.args.pool_id[..]),
            Seed::from(&validated.args.nullifier[..]),
            Seed::from(&null_bump_s),
        ],
    )?;

    let chan_bump_s = [validated.channel_bump];
    create_pda_account(
        &accounts[0],
        &accounts[5],
        Channel::LEN,
        program,
        &[
            Seed::from(SEED_CHANNEL),
            Seed::from(&validated.args.pk_chan[..]),
            Seed::from(&validated.worker[..]),
            Seed::from(&validated.args.channel_nonce[..]),
            Seed::from(&chan_bump_s),
        ],
    )?;

    finalize_open_anon_pool_channel(accounts, &validated, slot)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::anon_pool::{
        blake3_compress_pair, encode_qsag_spend_atomic_1tx, encode_verified_open_attestation_into,
        redelegation_ticket_nonce, spend_ticket_nonce, InitAnonPoolArgs, PoolOpenClaim,
        PoolQuorumPolicy, ANON_POOL_FAST_DEPTH, ANON_POOL_STATE_LEN, QSAG_CAT1_SIG_BYTES,
        QSAG_CAT1_SPEND_IX_BYTES, QSAG_EV80_SIG_BYTES, QSAG_EV80_SPEND_IX_BYTES,
        QSAG_PROFILE_CAT1_1TX, QSAG_PROFILE_EV80_1TX, QSAG_VAULT_BYTES, QSAG_VAULT_MAGIC,
        QSAG_VAULT_PROFILE_OFFSET, SEED_ANON_POOL, SEED_ANON_POOL_VAULT,
    };
    use dreggference_wire::protocol::{
        seeds as proto_seeds, ModelRecord, OperatorBond, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
        INSTRUCTIONS_SYSVAR_ID, MIN_UNBOND_SLOTS,
    };
    use pinocchio::account::{RuntimeAccount, NOT_BORROWED};

    struct HostAccountBuf {
        words: Vec<u64>,
    }

    impl HostAccountBuf {
        fn new(
            address: Address,
            owner: Address,
            lamports: u64,
            data: &[u8],
            is_signer: bool,
            is_writable: bool,
            executable: bool,
        ) -> Self {
            let hdr_size = core::mem::size_of::<RuntimeAccount>();
            let total_bytes = hdr_size + data.len();
            let num_words = total_bytes.div_ceil(8);
            let mut words = vec![0u64; num_words];
            let ptr = words.as_mut_ptr() as *mut RuntimeAccount;
            unsafe {
                (*ptr).borrow_state = NOT_BORROWED;
                (*ptr).is_signer = u8::from(is_signer);
                (*ptr).is_writable = u8::from(is_writable);
                (*ptr).executable = u8::from(executable);
                (*ptr).address = address;
                (*ptr).owner = owner;
                (*ptr).lamports = lamports;
                (*ptr).data_len = data.len() as u64;
                let data_dst = (ptr as *mut u8).add(hdr_size);
                core::ptr::copy_nonoverlapping(data.as_ptr(), data_dst, data.len());
            }
            Self { words }
        }

        fn view(&mut self) -> AccountView {
            unsafe { AccountView::new_unchecked(self.words.as_mut_ptr() as *mut RuntimeAccount) }
        }

        fn data(&self) -> &[u8] {
            let hdr_size = core::mem::size_of::<RuntimeAccount>();
            let ptr = self.words.as_ptr() as *const RuntimeAccount;
            let len = unsafe { (*ptr).data_len as usize };
            unsafe { core::slice::from_raw_parts((ptr as *const u8).add(hdr_size), len) }
        }

        fn lamports(&self) -> u64 {
            let ptr = self.words.as_ptr() as *const RuntimeAccount;
            unsafe { (*ptr).lamports }
        }

        fn set_lamports(&mut self, lamports: u64) {
            let ptr = self.words.as_mut_ptr() as *mut RuntimeAccount;
            unsafe {
                (*ptr).lamports = lamports;
            }
        }
    }

    /// Serialize a genuine Solana `Sysvar1nstructions` buffer matching Agave / `pinocchio::sysvars::instructions`.
    fn build_instructions_sysvar(
        ixs: &[(Address, &[(Address, bool, bool)], &[u8])],
        current_index: u16,
    ) -> Vec<u8> {
        let count = ixs.len();
        let mut buf = Vec::new();
        buf.extend_from_slice(&(count as u16).to_le_bytes());
        let offsets_pos = buf.len();
        buf.resize(offsets_pos + count * 2, 0);
        for (i, (prog_id, metas, data)) in ixs.iter().enumerate() {
            let off = buf.len() as u16;
            buf[offsets_pos + i * 2..offsets_pos + (i + 1) * 2].copy_from_slice(&off.to_le_bytes());
            buf.extend_from_slice(&(metas.len() as u16).to_le_bytes());
            for (key, is_signer, is_writable) in *metas {
                let mut flags = 0u8;
                if *is_signer {
                    flags |= 1;
                }
                if *is_writable {
                    flags |= 2;
                }
                buf.push(flags);
                buf.extend_from_slice(key.as_ref());
            }
            buf.extend_from_slice(prog_id.as_ref());
            buf.extend_from_slice(&(data.len() as u16).to_le_bytes());
            buf.extend_from_slice(data);
        }
        buf.extend_from_slice(&current_index.to_le_bytes());
        buf
    }

    #[test]
    fn anon_pool_onchain_lifecycle_qsag_1tx_and_all_fail_closed_rejections() {
        let program_id = Address::new_from_array([0xA1; 32]);
        let court_id = Address::new_from_array([0xC2; 32]);
        let qsag_program_id = Address::new_from_array([0xB3; 32]);
        let dregg_mint = Address::new_from_array([0xD4; 32]);
        let authority = Address::new_from_array([0x11; 32]);
        // Attester keys and signature nonce points need only be strict points here: the
        // runtime's precompile verifies the signatures before the program runs. A 3-of-6 roster
        // in vendors `[1, 1, 1, 2, 2, 3]` with at most two signers per vendor: any one vendor
        // dark still leaves `2 + 1 = 3` usable signers.
        let policy = PoolQuorumPolicy {
            threshold_k: 3,
            num_attesters: 6,
            max_per_vendor: 2,
        };
        let keys: Vec<[u8; 32]> = (0..6u8).map(|i| [0x22 + 2 * i; 32]).collect();
        let vendors = [1u8, 1, 1, 2, 2, 3];
        let mut roster = vec![0u8; 6 * 33];
        for (i, e) in roster.chunks_exact_mut(33).enumerate() {
            e[..32].copy_from_slice(&keys[i]);
            e[32] = vendors[i];
        }
        assert!(keys.iter().all(strict_ed25519_point));
        let relayer = Address::new_from_array([0x33; 32]);
        let worker = Address::new_from_array([0x44; 32]);
        let qsag_vault_addr = Address::new_from_array([0x55; 32]);
        let pool_id = [0x77u8; 32];
        let denomination = 100_000_000u64;
        let vault_rent_min = 2_000_000u64;
        let depth = ANON_POOL_FAST_DEPTH as u8;
        let open_slot = 500u64;
        let current_slot = 510u64;

        let (cfg_pda, cfg_bump) =
            Address::find_program_address(&[proto_seeds::CONFIG], &program_id);
        let (model_pda, model_bump) =
            Address::find_program_address(&[proto_seeds::MODEL, &1u64.to_le_bytes()], &program_id);
        let (bond_pda, bond_bump) =
            Address::find_program_address(&[proto_seeds::OPERATOR, worker.as_ref()], &program_id);
        let (bond_vault_pda, bond_vault_bump) = Address::find_program_address(
            &[proto_seeds::OPERATOR_VAULT, worker.as_ref()],
            &program_id,
        );
        let (pool_pda, pool_bump) =
            Address::find_program_address(&[SEED_ANON_POOL, &pool_id], &program_id);
        let (pool_vault_pda, pool_vault_bump) =
            Address::find_program_address(&[SEED_ANON_POOL_VAULT, &pool_id], &program_id);

        // 1. Pack Config, Model, and active OperatorBond PDAs.
        let mut cfg_bytes = vec![0u8; ProtocolConfig::LEN];
        ProtocolConfig {
            authority: *authority.as_array(),
            dregg_mint: *dregg_mint.as_array(),
            builder_treasury: [0xEE; 32],
            col_dispute_program_id: *court_id.as_array(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: MIN_UNBOND_SLOTS,
            challenge_window_slots: 100,
            max_bond_cap: 100_000_000_000,
            min_operator_bond: 1_000_000_000,
            active_operator_count: 1,
            dregg_decimals: 6,
            bump: cfg_bump,
        }
        .pack(&mut cfg_bytes)
        .unwrap();

        let mut model_bytes = vec![0u8; ModelRecord::LEN];
        ModelRecord {
            model_id: 1,
            registrar: *authority.as_array(),
            ptq1_merkle_root: [0xAB; 32],
            dim_m: 1,
            dim_k: 5120,
            dim_n: 128,
            dim_r: 128,
            num_layers: 1,
            block_admissible_flag: 1,
            creator_royalty_pubkey: [0xEE; 32],
            royalty_bps: 0,
            bump: model_bump,
            w_mat_root: [0xCD; 32],
            h_mat_root: [0xEF; 32],
            case_a_len: 16_384,
            scale_mode: 0,
            scale_shift_s: 0,
        }
        .pack(&mut model_bytes)
        .unwrap();

        let mut bond_bytes = vec![0u8; OperatorBond::LEN];
        OperatorBond {
            operator: *worker.as_array(),
            vault: *bond_vault_pda.as_array(),
            bonded_amount: 5_000_000_000,
            unbonding_amount: 0,
            unbond_requested_slot: 0,
            unbond_ready_slot: 0,
            withdraw_locked_until_slot: 0,
            epochs_clean: 1,
            reputation_weight: 5_000_000_000,
            slashed_count: 0,
            active_challenges: 0,
            active_disputes: 0,
            total_slashed: 0,
            auto_compound: 1,
            active: 1,
            bump: bond_bump,
            vault_bump: bond_vault_bump,
            last_clean_epoch: 1,
        }
        .pack(&mut bond_bytes)
        .unwrap();

        // 2. Initialize AnonPoolState + PoolVaultState in-place (matching INIT_ANON_POOL).
        let init_args = InitAnonPoolArgs {
            pool_id,
            payment_mint: NATIVE_SOL_MINT,
            denomination,
            qsag_vault: *qsag_vault_addr.as_array(),
            depth,
            policy,
            attesters: &roster[..4 * 33],
        };
        let mut pool_buf = HostAccountBuf::new(
            pool_pda,
            program_id,
            70_000_000,
            &vec![0u8; ANON_POOL_STATE_LEN],
            false,
            true,
            false,
        );
        let mut pool_vault_buf = HostAccountBuf::new(
            pool_vault_pda,
            program_id,
            vault_rent_min,
            &vec![0u8; POOL_VAULT_STATE_LEN],
            false,
            true,
            false,
        );
        crate::processor::init_anon_pool_accounts_in_place(
            &mut pool_buf.view(),
            &mut pool_vault_buf.view(),
            &init_args,
            pool_bump,
            pool_vault_bump,
        )
        .unwrap();
        let empty_root = AnonPoolState::load(pool_buf.data()).unwrap().current_root();

        // INIT carried 4 of the 6 entries: the pool takes no deposit until the roster completes.
        assert_eq!(
            crate::processor::live_pool_vault_liability(
                &pool_vault_buf.view(),
                &program_id,
                &pool_id
            ),
            Err(err(DreggError::AnonPoolRosterIncomplete))
        );
        let mut cfg_init_buf =
            HostAccountBuf::new(cfg_pda, program_id, 1, &cfg_bytes, false, false, false);
        let mut authority_buf =
            HostAccountBuf::new(authority, pinocchio_system::ID, 1, &[], true, true, false);
        let mut intruder_buf =
            HostAccountBuf::new(relayer, pinocchio_system::ID, 1, &[], true, true, false);
        let append_body = |entries: &[u8]| [&pool_id[..], entries].concat();
        let mut append = |signer: &mut HostAccountBuf, entries: &[u8]| {
            let mut views = [signer.view(), cfg_init_buf.view(), pool_vault_buf.view()];
            crate::processor::handle_append_pool_attesters(
                &program_id,
                &mut views,
                &append_body(entries),
            )
        };
        // Only the config authority appends; a repeated key or an overflow is refused.
        assert_eq!(
            append(&mut intruder_buf, &roster[4 * 33..]),
            Err(err(DreggError::Unauthorized))
        );
        assert_eq!(
            append(&mut authority_buf, &roster[33..3 * 33]),
            Err(err(DreggError::AnonPoolInvalidAttesters))
        );
        assert_eq!(
            append(
                &mut authority_buf,
                &[&roster[4 * 33..], &roster[4 * 33..5 * 33]].concat()
            ),
            Err(err(DreggError::AnonPoolInvalidAttesters))
        );
        append(&mut authority_buf, &roster[4 * 33..]).unwrap();
        assert_eq!(
            append(&mut authority_buf, &roster[..33]),
            Err(err(DreggError::AnonPoolInvalidAttesters))
        );
        drop(append);
        assert_eq!(
            PoolVaultState::load_strict(pool_vault_buf.data(), strict_ed25519_point)
                .map(|v| (v.roster_len(), v.policy())),
            Some((6, policy))
        );

        // 3. Deposit leaf 0 via verified `qsag` `SPEND_ATOMIC_1TX` (`Ev80-1TX`, 877 B) co-execution!
        let mut qsag_vault_data = vec![0u8; QSAG_VAULT_BYTES];
        qsag_vault_data[..8].copy_from_slice(&QSAG_VAULT_MAGIC);
        qsag_vault_data[QSAG_VAULT_PROFILE_OFFSET] = QSAG_PROFILE_EV80_1TX;
        let mut qsag_vault_buf = HostAccountBuf::new(
            qsag_vault_addr,
            qsag_program_id,
            500_000_000,
            &qsag_vault_data,
            false,
            false,
            false,
        );
        let mut qsag_prog_buf =
            HostAccountBuf::new(qsag_program_id, Address::new_from_array([0xFF; 32]), 1, &[], false, false, true);

        let mut ev80_sig = [0x4Au8; QSAG_EV80_SIG_BYTES];
        ev80_sig[..4].copy_from_slice(&7u32.to_le_bytes());
        let mut spend_ix_data = [0u8; QSAG_EV80_SPEND_IX_BYTES];
        let n = encode_qsag_spend_atomic_1tx(
            QSAG_PROFILE_EV80_1TX,
            denomination,
            &ev80_sig,
            &mut spend_ix_data,
        )
        .unwrap();
        assert_eq!(n, 877);

        let sysvar_bytes = build_instructions_sysvar(
            &[
                (
                    qsag_program_id,
                    &[(qsag_vault_addr, false, true), (pool_vault_pda, false, true)],
                    &spend_ix_data,
                ),
                (program_id, &[], &[18]),
            ],
            1,
        );
        let mut sysvar_buf = HostAccountBuf::new(
            Address::new_from_array(INSTRUCTIONS_SYSVAR_ID),
            Address::new_from_array([0xFE; 32]),
            1,
            &sysvar_bytes,
            false,
            false,
            false,
        );

        let hdr = crate::processor::load_anon_pool_header(&pool_buf.view(), &program_id).unwrap();
        let vault = crate::processor::live_pool_vault_liability(
            &pool_vault_buf.view(),
            &program_id,
            &pool_id,
        )
        .unwrap();
        crate::processor::verify_qsag_spend_atomic_1tx_ix(
            &hdr,
            &pool_vault_pda,
            &qsag_vault_buf.view(),
            &qsag_prog_buf.view(),
            &sysvar_buf.view(),
            &program_id,
        )
        .unwrap();

        // Trying to commit deposit BEFORE pool_vault actually receives lamports MUST FAIL CLOSED!
        let leaf_0 = [0x91u8; 32];
        assert_eq!(
            crate::processor::commit_deposit_anon_pool_leaf(
                &mut pool_buf.view(),
                &mut pool_vault_buf.view(),
                &hdr,
                vault,
                leaf_0,
                vault_rent_min,
            ),
            Err(err(DreggError::AnonPoolInsufficientVaultFunds))
        );

        // Credit pool_vault with exact denomination (as qsag SPEND_ATOMIC_1TX does) -> deposit succeeds!
        pool_vault_buf.set_lamports(vault_rent_min + denomination);
        crate::processor::commit_deposit_anon_pool_leaf(
            &mut pool_buf.view(),
            &mut pool_vault_buf.view(),
            &hdr,
            vault,
            leaf_0,
            vault_rent_min,
        )
        .unwrap();
        let root_after_0 = AnonPoolState::load(pool_buf.data()).unwrap().current_root();
        assert_ne!(root_after_0, empty_root);

        // Non-adjacent `SPEND_ATOMIC_1TX` (ix 2 trying to reuse ix 0) MUST FAIL CLOSED!
        let non_adj_sysvar = build_instructions_sysvar(
            &[
                (
                    qsag_program_id,
                    &[(qsag_vault_addr, false, true), (pool_vault_pda, false, true)],
                    &spend_ix_data,
                ),
                (program_id, &[], &[18]),
                (program_id, &[], &[18]),
            ],
            2,
        );
        let mut non_adj_buf = HostAccountBuf::new(
            Address::new_from_array(INSTRUCTIONS_SYSVAR_ID),
            Address::new_from_array([0xFE; 32]),
            1,
            &non_adj_sysvar,
            false,
            false,
            false,
        );
        assert_eq!(
            crate::processor::verify_qsag_spend_atomic_1tx_ix(
                &hdr,
                &pool_vault_pda,
                &qsag_vault_buf.view(),
                &qsag_prog_buf.view(),
                &non_adj_buf.view(),
                &program_id,
            ),
            Err(err(DreggError::AnonPoolInvalidFunding))
        );

        // Cat1-1TX (705 B) with wrong amount MUST FAIL with AnonPoolDenominationMismatch!
        let mut cat1_vault_data = vec![0u8; QSAG_VAULT_BYTES];
        cat1_vault_data[..8].copy_from_slice(&QSAG_VAULT_MAGIC);
        cat1_vault_data[QSAG_VAULT_PROFILE_OFFSET] = QSAG_PROFILE_CAT1_1TX;
        let mut cat1_vault_buf = HostAccountBuf::new(
            qsag_vault_addr,
            qsag_program_id,
            500_000_000,
            &cat1_vault_data,
            false,
            false,
            false,
        );
        let mut cat1_sig = [0x5Bu8; QSAG_CAT1_SIG_BYTES];
        cat1_sig[..4].copy_from_slice(&8u32.to_le_bytes());
        let mut bad_amt_ix = [0u8; QSAG_CAT1_SPEND_IX_BYTES];
        encode_qsag_spend_atomic_1tx(
            QSAG_PROFILE_CAT1_1TX,
            denomination - 1,
            &cat1_sig,
            &mut bad_amt_ix,
        )
        .unwrap();
        let bad_amt_sysvar = build_instructions_sysvar(
            &[
                (
                    qsag_program_id,
                    &[(qsag_vault_addr, false, true), (pool_vault_pda, false, true)],
                    &bad_amt_ix,
                ),
                (program_id, &[], &[18]),
            ],
            1,
        );
        let mut bad_amt_buf = HostAccountBuf::new(
            Address::new_from_array(INSTRUCTIONS_SYSVAR_ID),
            Address::new_from_array([0xFE; 32]),
            1,
            &bad_amt_sysvar,
            false,
            false,
            false,
        );
        assert_eq!(
            crate::processor::verify_qsag_spend_atomic_1tx_ix(
                &hdr,
                &pool_vault_pda,
                &cat1_vault_buf.view(),
                &qsag_prog_buf.view(),
                &bad_amt_buf.view(),
                &program_id,
            ),
            Err(err(DreggError::AnonPoolDenominationMismatch))
        );

        // 4. OPEN_ANON_POOL_CHANNEL: verify honest open, double-spend rejection, D-1 rejection,
        //    unknown root rejection, and redelegation nonce rejection!
        let pk_chan = [0x21u8; 32];
        let refund_owner = [0x23u8; 32];
        let ch_nonce = channel_nonce(sha, open_slot, &refund_owner);
        let (channel_pda, _) = Address::find_program_address(
            &[SEED_CHANNEL, &pk_chan, worker.as_ref(), &ch_nonce],
            &program_id,
        );
        let nullifier = [0x66u8; 32];
        let chan_nym = [0x88u8; 32];
        let (nullifier_pda, _) = Address::find_program_address(
            &[SEED_POOL_NULLIFIER, &pool_id, &nullifier],
            &program_id,
        );

        let claim = PoolOpenClaim {
            pool_id,
            depth,
            pool_root: root_after_0,
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier,
            chan_nym,
            channel_pda: *channel_pda.as_array(),
            amount: denomination,
        };
        let open_args = OpenAnonPoolChannelArgs::from_claim_and_channel(
            &claim,
            ch_nonce,
            pk_chan,
            refund_owner,
        );

        let mut payer_buf =
            HostAccountBuf::new(relayer, pinocchio_system::ID, 1_000_000_000, &[], true, true, false);
        // `Sysvar1nstructions` for `[Ed25519SigVerify attestation, this open]` with slots `signers`.
        let ed25519_id = Address::new_from_array(dreggference_wire::protocol::ED25519_PROGRAM_ID);
        let sysvar_id = Address::new_from_array(INSTRUCTIONS_SYSVAR_ID);
        let attested = |args: &OpenAnonPoolChannelArgs, signers: &[usize], precompile: Address| {
            let sig = |slot: usize| {
                let mut s = [0u8; 64];
                s[..32].copy_from_slice(&keys[(slot + 1) % 6]);
                s[32] = slot as u8 + 1;
                (keys[slot], s)
            };
            let sigs: Vec<_> = signers.iter().map(|&i| sig(i)).collect();
            let mut pre = [0u8; 552];
            let n = encode_verified_open_attestation_into(&sigs, 1, &mut pre).unwrap();
            let pre = &pre[..n];
            let open = args.encode_bytes();
            let sysvar = build_instructions_sysvar(
                &[(precompile, &[], &pre[..]), (program_id, &[], &open[..])],
                1,
            );
            HostAccountBuf::new(sysvar_id, sysvar_id, 1, &sysvar, false, false, false)
        };
        let mut verifier_buf = attested(&open_args, &[0, 3, 5], ed25519_id);
        let mut null_fresh_buf = HostAccountBuf::new(
            nullifier_pda,
            pinocchio_system::ID,
            0,
            &[],
            false,
            true,
            false,
        );
        let mut chan_fresh_buf = HostAccountBuf::new(
            channel_pda,
            pinocchio_system::ID,
            0,
            &[],
            false,
            true,
            false,
        );
        let mut cfg_buf =
            HostAccountBuf::new(cfg_pda, program_id, 10_000_000, &cfg_bytes, false, false, false);
        let mut model_buf =
            HostAccountBuf::new(model_pda, program_id, 10_000_000, &model_bytes, false, false, false);
        let mut bond_buf =
            HostAccountBuf::new(bond_pda, program_id, 10_000_000, &bond_bytes, false, false, false);
        let mut sys_buf =
            HostAccountBuf::new(pinocchio_system::ID, Address::new_from_array([0xFE; 32]), 1, &[], false, false, true);

        let mut open_views = [
            payer_buf.view(),
            verifier_buf.view(),
            pool_buf.view(),
            pool_vault_buf.view(),
            null_fresh_buf.view(),
            chan_fresh_buf.view(),
            cfg_buf.view(),
            model_buf.view(),
            bond_buf.view(),
            sys_buf.view(),
        ];

        // (a) D - 1 depth mismatch -> AnonPoolDepthMismatch!
        let mut bad_depth_args = open_args;
        bad_depth_args.depth = depth - 1;
        assert_eq!(
            validate_open_anon_pool_channel(
                &program_id,
                &open_views,
                &bad_depth_args.encode_bytes()[1..],
                current_slot,
                vault_rent_min,
            )
            .err(),
            Some(err(DreggError::AnonPoolDepthMismatch))
        );

        // (b) Unknown root -> AnonPoolUnknownRoot!
        let mut bad_root_args = open_args;
        bad_root_args.pool_root = [0xDE; 32];
        assert_eq!(
            validate_open_anon_pool_channel(
                &program_id,
                &open_views,
                &bad_root_args.encode_bytes()[1..],
                current_slot,
                vault_rent_min,
            )
            .err(),
            Some(err(DreggError::AnonPoolUnknownRoot))
        );

        // (c) Re-delegation ticket_nonce -> AnonPoolInvalidSpendNonce!
        let mut redel_args = open_args;
        redel_args.ticket_nonce = redelegation_ticket_nonce(&pool_id, &claim.channel_pda, 1);
        assert_eq!(
            validate_open_anon_pool_channel(
                &program_id,
                &open_views,
                &redel_args.encode_bytes()[1..],
                current_slot,
                vault_rent_min,
            )
            .err(),
            Some(err(DreggError::AnonPoolInvalidSpendNonce))
        );

        // (d0) Unattested opens fail closed: no precompile before the open, one attester signing
        //      twice, three signers of one vendor, fewer than `k` signers, or an attestation over
        //      a different claim.
        for (mut sysvar_buf, why) in [
            (
                attested(&open_args, &[0, 3, 5], program_id),
                "previous instruction is not the precompile",
            ),
            (
                attested(&open_args, &[1, 3, 1], ed25519_id),
                "one attester twice",
            ),
            (
                attested(&open_args, &[0, 1, 2], ed25519_id),
                "three of vendor 1",
            ),
            (attested(&open_args, &[0, 3], ed25519_id), "two of three"),
            (
                attested(
                    &OpenAnonPoolChannelArgs {
                        chan_nym: [0x89; 32],
                        ..open_args
                    },
                    &[0, 1, 5],
                    ed25519_id,
                ),
                "other claim",
            ),
        ] {
            open_views[1] = sysvar_buf.view();
            assert_eq!(
                validate_open_anon_pool_channel(
                    &program_id,
                    &open_views,
                    &open_args.encode_bytes()[1..],
                    current_slot,
                    vault_rent_min,
                )
                .err(),
                Some(err(DreggError::AnonPoolUnattestedOpen)),
                "{why}"
            );
        }
        open_views[1] = verifier_buf.view();

        // (d) Honest open validates and finalizes cleanly!
        let validated = validate_open_anon_pool_channel(
            &program_id,
            &open_views,
            &open_args.encode_bytes()[1..],
            current_slot,
            vault_rent_min,
        )
        .unwrap();

        // Simulate System CreateAccount allocating the two PDAs owned by program_id.
        let mut null_alloc_buf = HostAccountBuf::new(
            nullifier_pda,
            program_id,
            2_000_000,
            &vec![0u8; PoolNullifierRecord::LEN],
            false,
            true,
            false,
        );
        let mut chan_alloc_buf = HostAccountBuf::new(
            channel_pda,
            program_id,
            3_000_000,
            &vec![0u8; Channel::LEN],
            false,
            true,
            false,
        );
        open_views[4] = null_alloc_buf.view();
        open_views[5] = chan_alloc_buf.view();
        finalize_open_anon_pool_channel(&mut open_views, &validated, current_slot).unwrap();

        // Verify Channel funded with exact denomination, bound to pk_chan, zero depositor/qsag link!
        assert_eq!(chan_alloc_buf.lamports(), 3_000_000 + denomination);
        assert_eq!(pool_vault_buf.lamports(), vault_rent_min);
        let opened_ch = Channel::unpack(chan_alloc_buf.data()).unwrap();
        assert_eq!(opened_ch.user, pk_chan);
        assert_eq!(opened_ch.worker, *worker.as_array());
        assert_eq!(opened_ch.deposit_cap, denomination);
        assert_eq!(opened_ch.payment_mint, NATIVE_SOL_MINT);

        let spent_rec = PoolNullifierRecord::unpack(null_alloc_buf.data()).unwrap();
        assert_eq!(spent_rec.pool_id, pool_id);
        assert_eq!(spent_rec.nullifier, nullifier);
        assert_eq!(spent_rec.chan_nym, chan_nym);
        assert_eq!(spent_rec.channel_pda, *channel_pda.as_array());
        assert_eq!(spent_rec.spent_slot, current_slot);

        let post_vault =
            PoolVaultState::load_strict(pool_vault_buf.data(), strict_ed25519_point).unwrap();
        assert_eq!(post_vault.liability_lamports(), 0);
        assert_eq!(post_vault.total_deposits(), 1);
        assert_eq!(post_vault.total_opens(), 1);

        // (e) Double-spend replay with the ALREADY-INITIALIZED PoolNullifierRecord PDA MUST FAIL CLOSED
        //     with `DreggError::NullifierAlreadySpent`!
        let ch_nonce_2 = channel_nonce(sha, open_slot + 1, &refund_owner);
        let (channel_pda_2, _) = Address::find_program_address(
            &[SEED_CHANNEL, &pk_chan, worker.as_ref(), &ch_nonce_2],
            &program_id,
        );
        let mut chan2_fresh_buf = HostAccountBuf::new(
            channel_pda_2,
            pinocchio_system::ID,
            0,
            &[],
            false,
            true,
            false,
        );
        let mut replay_args = open_args;
        replay_args.channel_pda = *channel_pda_2.as_array();
        replay_args.channel_nonce = ch_nonce_2;
        open_views[4] = null_alloc_buf.view();
        open_views[5] = chan2_fresh_buf.view();
        assert_eq!(
            validate_open_anon_pool_channel(
                &program_id,
                &open_views,
                &replay_args.encode_bytes()[1..],
                current_slot,
                vault_rent_min,
            )
            .err(),
            Some(err(DreggError::NullifierAlreadySpent))
        );

        // Also check blake3_pair_onchain matches blake3_compress_pair.
        assert_eq!(
            crate::processor::blake3_pair_onchain(&leaf_0, &[0u8; 32]),
            blake3_compress_pair(&leaf_0, &[0u8; 32])
        );
    }

    #[test]
    fn cpi_payload_carries_distinct_query_ksk_y_and_b_star_roots() {
        let receipt = StreamReceipt {
            channel: [0xC1; 32],
            worker: [0x11; 32],
            model_id: 7,
            matrix_idx: 2,
            m_rows: 4,
            seq: 11,
            issued_slot: 500,
            query_root: [0x21; 32],
            ksk_root: [0x31; 32],
            y_root: [0x41; 32],
            b_star_root: [0x51; 32],
            fee: 1_000,
        };
        let digest = [0x99; 32];
        let w_root = [0xAA; 32];
        let h_root = [0xBB; 32];
        let mut buf = [0u8; 400];
        let path = [0xCC; 64];
        let len = Dispute58OpenCpi {
            scale_mode: 0,
            scale_shift_s: 0,
            receipt_digest: &digest,
            worker: &receipt.worker,
            w_mat_root: &w_root,
            h_mat_root: &h_root,
            receipt: &receipt,
            dim_k: 5120,
            dim_n: 128,
            case_a_len: 16_384,
            b_star_opening: Some((3, 17, 42_000, &path)),
        }
        .pack(&mut buf)
        .unwrap();
        assert_eq!(len, 292 + 64);
        assert_eq!(buf[0], d58_op::OPEN_FROM_PROGRAM);
        assert_eq!(buf[1], 1);
        assert_eq!(&buf[4..36], &digest);
        assert_eq!(&buf[36..68], &receipt.worker);
        assert_eq!(&buf[68..100], &w_root);
        assert_eq!(&buf[100..132], &h_root);
        assert_eq!(&buf[132..164], &receipt.query_root);
        assert_eq!(&buf[164..196], &receipt.ksk_root);
        assert_eq!(&buf[196..228], &receipt.y_root);
        assert_eq!(&buf[228..260], &receipt.b_star_root);
        assert_ne!(&buf[196..228], &buf[228..260]);
        assert_ne!(&buf[164..196], &[0u8; 32]);
        assert_eq!(u32::from_le_bytes(buf[276..280].try_into().unwrap()), 3);
        assert_eq!(u32::from_le_bytes(buf[280..284].try_into().unwrap()), 17);
        assert_eq!(u64::from_le_bytes(buf[284..292].try_into().unwrap()), 42_000);
        assert_eq!(&buf[292..356], &[0xCC; 64]);
        // The deepest `b_star` path the court accepts (`d_b = 28`) fills the buffer exactly.
        let deep = [0xDD; 28 * 32];
        let mut max_buf = [0u8; Dispute58OpenCpi::MAX_LEN];
        let deep_cpi = Dispute58OpenCpi {
            scale_mode: 0,
            scale_shift_s: 0,
            receipt_digest: &digest,
            worker: &receipt.worker,
            w_mat_root: &w_root,
            h_mat_root: &h_root,
            receipt: &receipt,
            dim_k: 5120,
            dim_n: 128,
            case_a_len: 0,
            b_star_opening: Some((0, 0, 1, &deep)),
        };
        assert_eq!(deep_cpi.pack(&mut max_buf), Some(Dispute58OpenCpi::MAX_LEN));
    }
}

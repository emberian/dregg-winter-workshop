// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc `DRGCHN01` inference payment channels (instructions `7..=13`, `0 B` heap).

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
    sysvars::{clock::Clock, instructions::Instructions, Sysvar},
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
    load_config, load_model, operator_bond_for, release_bond_dispute_count, release_challenge,
    require_program_owned, slash_operator_bond_indexed, store_bond, update_registry_weight,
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
fn require_signed(sysvar: &AccountView, expected: &[(&[u8; 32], &[u8])]) -> ProgramResult {
    let instructions = Instructions::try_from(sysvar)?;
    let previous = instructions
        .load_current_index()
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

/// Pack `d58_op::OPEN_FROM_PROGRAM` CPI payload with distinct real `(query_root, ksk_root, y_root, b_star_root)`.
#[allow(clippy::too_many_arguments)]
fn pack_dispute58_open_cpi(
    cpi_buf: &mut [u8],
    scale_mode: u8,
    scale_shift_s: i8,
    receipt_digest: &[u8; 32],
    worker: &[u8; 32],
    w_mat_root: &[u8; 32],
    h_mat_root: &[u8; 32],
    receipt: &StreamReceipt,
    dim_k: u32,
    dim_n: u32,
    case_a_len: u32,
    b_star_opening: Option<(u32, u32, u64, &[u8])>,
) -> Option<usize> {
    if cpi_buf.len() < 276 {
        return None;
    }
    cpi_buf[0] = d58_op::OPEN_FROM_PROGRAM;
    cpi_buf[2] = scale_mode;
    cpi_buf[3] = scale_shift_s as u8;
    cpi_buf[4..36].copy_from_slice(receipt_digest);
    cpi_buf[36..68].copy_from_slice(worker);
    cpi_buf[68..100].copy_from_slice(w_mat_root);
    cpi_buf[100..132].copy_from_slice(h_mat_root);
    cpi_buf[132..164].copy_from_slice(&receipt.query_root);
    cpi_buf[164..196].copy_from_slice(&receipt.ksk_root);
    cpi_buf[196..228].copy_from_slice(&receipt.y_root);
    cpi_buf[228..260].copy_from_slice(&receipt.b_star_root);
    cpi_buf[260..264].copy_from_slice(&receipt.m_rows.to_le_bytes());
    cpi_buf[264..268].copy_from_slice(&dim_k.to_le_bytes());
    cpi_buf[268..272].copy_from_slice(&dim_n.to_le_bytes());
    cpi_buf[272..276].copy_from_slice(&case_a_len.to_le_bytes());
    if let Some((row_t, col_j, b_star_val, path_bytes)) = b_star_opening {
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
            require_signed(&accounts[9], &[(&channel.worker, &message)])?;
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

    let mut cpi_data = [0u8; 276];
    let cpi_len = pack_dispute58_open_cpi(
        &mut cpi_data,
        model.scale_mode,
        model.scale_shift_s,
        &receipt_digest,
        &channel.worker,
        &w_mat_root,
        &h_mat_root,
        sr,
        dim_k,
        dim_n,
        cpi_case_a_len,
        None,
    )
    .ok_or(err(DreggError::InvalidInstruction))?;
    {
        let metas = [
            InstructionAccount::writable_signer(accounts[0].address()),
            InstructionAccount::writable(accounts[4].address()),
            InstructionAccount::readonly_signer(accounts[6].address()),
            InstructionAccount::readonly(accounts[8].address()),
        ];
        pinocchio::cpi::invoke_signed(
            &InstructionView {
                program_id: accounts[5].address(),
                accounts: &metas,
                data: &cpi_data[..cpi_len],
            },
            &[&accounts[0], &accounts[4], &accounts[6], &accounts[8]],
            &[Signer::from(&record_seeds)],
        )?;
    }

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
        if !is_exon
            && (Clock::get()?.slot < record.deadline_slot
                || proven(&accounts[2], &cfg.col_dispute_program_id)?)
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

    let mut cpi_buf = [0u8; 1188];
    let cpi_len = pack_dispute58_open_cpi(
        &mut cpi_buf,
        model.scale_mode,
        model.scale_shift_s,
        &receipt_digest,
        &bond.operator,
        &w_matrix_root,
        &h_matrix_root,
        &receipt,
        dim_k,
        dim_n,
        cpi_case_a_len,
        args.b_star_opening,
    )
    .ok_or(err(DreggError::InvalidInstruction))?;

    {
        let metas = [
            InstructionAccount::writable_signer(accounts[0].address()),
            InstructionAccount::writable(accounts[5].address()),
            InstructionAccount::readonly_signer(accounts[4].address()),
            InstructionAccount::readonly(accounts[6].address()),
        ];
        pinocchio::cpi::invoke_signed(
            &InstructionView {
                program_id: accounts[7].address(),
                accounts: &metas,
                data: &cpi_buf[..cpi_len],
            },
            &[&accounts[0], &accounts[5], &accounts[4], &accounts[6]],
            &[Signer::from(&record_seeds)],
        )?;
    }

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
        if !is_exon
            && (Clock::get()?.slot < record.deadline_slot
                || proven(&accounts[2], &cfg.col_dispute_program_id)?)
        {
            return Err(err(DreggError::ChallengeWindowActive));
        }
    }
    release_bond_dispute_count(&mut accounts[3], program, &record.worker)?;
    let (head, tail) = accounts.split_at_mut(4);
    close_pda_account(&mut head[1], &mut tail[0])
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let len = pack_dispute58_open_cpi(
            &mut buf,
            0,
            0,
            &digest,
            &receipt.worker,
            &w_root,
            &h_root,
            &receipt,
            5120,
            128,
            16_384,
            Some((3, 17, 42_000, &[0xCC; 64])),
        )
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
    }
}

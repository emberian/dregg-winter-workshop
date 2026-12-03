// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGCHN01` inference payment channels (instructions `31..=37`).
//!
//! A channel escrows a deposit for one bonded worker. The two parties co-sign
//! cumulative states off chain; any such state with a higher sequence number
//! pays the worker the increase at once. The channel's `user` key only signs
//! states. Funding and refunds belong to the `owner` committed in the channel
//! nonce, so the user key may live in a signer that cannot sign transactions.
//!
//! Disputes are separate accounts, one per `PTJ1` case, so neither side can
//! block the other by occupying the channel.

use dreggference_wire::channel::{
    attest_message, case_len, channel_nonce, court_width, ed25519_ix_covers, mmr_root_from_path,
    nonce_open_slot, statement_digest, Channel, ChannelState, ChannelStatus, DisputeArgs,
    DisputeRecord, DisputedReceipt, ReceiptSource, CASE_LEN_K5120, CASE_LEN_WIDE,
    OPEN_WINDOW_SLOTS, SEED_CASE, SEED_CHANNEL, SEED_CHANNEL_ESCROW, SEED_SLASHED, SLASHED_DISC,
};
use dreggference_wire::protocol::{
    compute_reputation_weight, compute_zero_custodian_split, DreggError, ProtocolConfig,
    COLUMN_BOND_LAMPORTS, COLUMN_REVIEW_SLOTS, ED25519_PROGRAM_ID, NATIVE_SOL_MINT,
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
    token_initialize_account3, token_transfer_checked, transfer_pda_lamports_indexed, verify_pda,
    writable_data, SPL_TOKEN_ACCOUNT_LEN,
};
use crate::processor::{
    committee_bond, load_config, load_model, release_challenge, require_program_owned,
    slash_operator_bond_indexed, store_bond, update_registry_weight, verify_token_account,
};

fn sha(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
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

/// Check `nonce` against the channel's address, which makes it usable as a
/// signer seed and as the owner commitment.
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

/// The instruction before this one must be an Ed25519 verification of exactly
/// `expected`.
fn require_signed(sysvar: &AccountView, expected: &[(&[u8; 32], &[u8])]) -> ProgramResult {
    let instructions = Instructions::try_from(sysvar)?;
    let previous = instructions
        .load_current_index()
        .checked_sub(1)
        .ok_or(err(DreggError::Unauthorized))?;
    let precompile = instructions.load_instruction_at(usize::from(previous))?;
    if precompile.get_program_id().as_array() != &ED25519_PROGRAM_ID
        || !ed25519_ix_covers(precompile.get_instruction_data(), expected)
    {
        return Err(err(DreggError::Unauthorized));
    }
    Ok(())
}

/// Account count of the settlement block starting at `model`.
const fn settle_len(spl: bool) -> usize {
    if spl {
        10
    } else {
        7
    }
}

/// Verify a co-signed state and pay the worker the increase in cumulative fee.
///
/// Settlement block at `at`: model, instructions sysvar, worker bond,
/// registry, worker payee, treasury payee, royalty payee, and for token
/// channels escrow, mint, token program.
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
    let split = compute_zero_custodian_split(delta, is_dregg, cfg.treasury_bps, model.royalty_bps)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let (worker_pay, treasury_pay, royalty_pay) = (at + 4, at + 5, at + 6);

    if channel.payment_mint == NATIVE_SOL_MINT {
        let payees = [
            (worker_pay, channel.worker, split.gpu_payout),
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
    let mut bond = committee_bond(&accounts[at + 2], program, &channel.worker)?;
    let compound = is_dregg && bond.can_compound();
    let token_program = *accounts[token].address();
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
        (worker_pay, None, split.gpu_payout),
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
            .checked_add(split.gpu_payout)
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

/// Refund everything that remains to the owner and delete the channel.
///
/// `owner` is the owner's wallet; token channels also name escrow, mint,
/// token program and the owner's token account.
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
    // A channel for a model the court cannot judge could never be disputed.
    if !court_width(model.dim_k) || model.dim_r != 128 {
        return Err(err(DreggError::ChannelDisputeInvalid));
    }
    require_program_owned(&accounts[4], program)?;
    let worker: [u8; 32] = accounts[4]
        .try_borrow()?
        .get(8..40)
        .ok_or(err(DreggError::InvalidAccountData))?
        .try_into()
        .expect("32");
    let bond = committee_bond(&accounts[4], program, &worker)?;
    if bond.active == 0 || bond.bonded_amount < cfg.min_operator_bond {
        return Err(err(DreggError::OperatorNotActive));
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
        let channel_key = *accounts[1].address();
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

/// Accounts: channel, config, settlement block; to close also the owner
/// wallet, the worker as signer, and for token channels the owner's token
/// account. Body: nonce, state, close flag.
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
    // Closing at the state already settled needs no new signatures.
    let settled = close
        && state.seq == channel.settled_seq
        && state.cum_fee == channel.settled_cum_fee
        && state.settled_mmr_root == channel.settled_mmr_root;
    if !settled {
        apply_state(program, accounts, &cfg, &mut channel, &nonce, &state, 2)?;
    }
    store_channel(&mut accounts[0], &channel)?;
    if close {
        // Ending the channel early forfeits any newer state the worker holds,
        // so only the worker may do it.
        let worker = &accounts[closing_at + 1];
        if !worker.is_signer() || worker.address().as_array() != &channel.worker {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let tokens = spl.then_some([9, 10, 11, closing_at + 2]);
        close_channel(program, accounts, &channel, &nonce, closing_at, tokens)?;
    }
    Ok(())
}

/// Accounts: channel, config, actor (signer), owner; with a state also the
/// settlement block. Body: nonce, flag, optional state.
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

/// Permissionless after the deadline. Accounts: channel, owner; for token
/// channels escrow, mint, token program, owner token account. Body: nonce.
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

/// Open a `PTJ1` case on one projection the worker committed to.
///
/// Accounts: opener, config, channel, model, case (signer, court-owned),
/// court, dispute record, worker bond, system; for an attested receipt also
/// the instructions sysvar.
#[inline(never)]
pub(crate) fn dispute(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let args = DisputeArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let attested = matches!(args.source, ReceiptSource::Attested { .. });
    if accounts.len() != 9 + usize::from(attested) || !accounts[0].is_signer() {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let cfg = load_config(&accounts[1], program)?;
    let mut channel = load_channel(&accounts[2], program)?;
    let model = load_model(&accounts[3], program)?;
    let projection = *args.receipt.projection();
    if args.receipt.channel_model_id() != channel.model_id
        || projection.model_id != model.model_id
        || projection.n != model.dim_n
        || !court_width(model.dim_k)
        || model.dim_r != 128
        || (matches!(args.receipt, DisputedReceipt::Flat { .. })
            && model.model_id != channel.model_id)
    {
        return Err(err(DreggError::ChannelDisputeInvalid));
    }
    let leaf = args
        .receipt
        .leaf(sha)
        .ok_or(err(DreggError::ChannelDisputeInvalid))?;
    match &args.source {
        ReceiptSource::Attested { seq } => {
            let message = attest_message(accounts[2].address().as_array(), *seq, &leaf);
            require_signed(&accounts[9], &[(&channel.worker, &message)])?;
        }
        ReceiptSource::Settled { count, index, path } => {
            if channel.settled_mmr_root == [0; 32]
                || mmr_root_from_path(sha, *count, *index, &leaf, path)
                    != Some(channel.settled_mmr_root)
            {
                return Err(err(DreggError::ChannelDisputeInvalid));
            }
        }
    }

    let case_size = case_len(model.dim_k);
    {
        let (case, court) = (&accounts[4], &accounts[5]);
        if cfg.col_dispute_program_id != *court.address().as_array()
            || !court.executable()
            || !case.owned_by(court.address())
            || !case.is_signer()
            || !case.is_writable()
            || case.data_len() != case_size
        {
            return Err(err(DreggError::ChannelDisputeInvalid));
        }
    }
    let statement = statement_digest(
        sha,
        &model.ptq1_merkle_root,
        projection.n,
        projection.m,
        &projection.prompt_root,
        &projection.response_root,
        model.dim_k,
    );
    let case_key = *accounts[4].address();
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

    let mut data = [0u8; 141];
    data[0] = 6;
    data[1..33].copy_from_slice(&model.ptq1_merkle_root);
    data[33..37].copy_from_slice(&projection.n.to_le_bytes());
    data[37..41].copy_from_slice(&projection.m.to_le_bytes());
    data[41..73].copy_from_slice(&projection.prompt_root);
    data[73..105].copy_from_slice(&channel.worker);
    data[105..137].copy_from_slice(&projection.response_root);
    data[137..141].copy_from_slice(&model.dim_k.to_le_bytes());
    let data_len = if case_size == CASE_LEN_K5120 {
        137
    } else {
        141
    };
    {
        let metas = [
            InstructionAccount::writable_signer(accounts[4].address()),
            InstructionAccount::readonly_signer(accounts[6].address()),
        ];
        pinocchio::cpi::invoke_signed(
            &InstructionView {
                program_id: accounts[5].address(),
                accounts: &metas,
                data: &data[..data_len],
            },
            &[&accounts[4], &accounts[6]],
            &[Signer::from(&record_seeds)],
        )?;
    }

    Transfer {
        from: &accounts[0],
        to: &accounts[6],
        lamports: COLUMN_BOND_LAMPORTS,
    }
    .invoke()?;
    let deadline_slot = Clock::get()?.slot.saturating_add(COLUMN_REVIEW_SLOTS);
    let record = DisputeRecord {
        channel: *accounts[2].address().as_array(),
        case: *case_key.as_array(),
        opener: *accounts[0].address().as_array(),
        worker: channel.worker,
        statement,
        deadline_slot,
        bump,
    };
    record
        .pack(&mut writable_data(&mut accounts[6])?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    let mut bond = committee_bond(&accounts[7], program, &channel.worker)?;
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

/// Whether `case` is a court-owned `PTJ1` account that has found the claimed
/// cell false.
fn proven(case: &AccountView, court: &[u8; 32]) -> Result<bool, ProgramError> {
    if !case.owned_by(&Address::new_from_array(*court)) {
        return Ok(false);
    }
    let v = case.try_borrow()?;
    Ok(matches!(v.len(), CASE_LEN_K5120 | CASE_LEN_WIDE)
        && &v[..4] == b"PTJ1"
        && v[140..142] == [2, 3])
}

/// Claim a proven case: slash the worker once for this statement.
///
/// Accounts: payer, config, registry, record, worker bond, worker vault,
/// opener `$DREGG`, treasury `$DREGG`, `$DREGG` mint, Token-2022, case,
/// slashed marker, opener wallet, system.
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
        let k = if v.len() == CASE_LEN_K5120 {
            5120
        } else {
            u32::from_le_bytes(v[198..202].try_into().expect("4"))
        };
        let word = |at: usize| u32::from_le_bytes(v[at..at + 4].try_into().expect("4"));
        let statement = statement_digest(
            sha,
            &v[4..36],
            word(36),
            word(40),
            &v[44..76],
            &v[108..140],
            k,
        );
        if v[166..198] != *accounts[3].address().as_array()
            || v[76..108] != record.worker
            || statement != record.statement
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
    // Creation fails if this statement was already slashed.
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

/// Release a case that did not lead to a slash: after its deadline, unproven;
/// or at once if another case already slashed the same statement.
///
/// Accounts: config, record, case, worker bond, worker wallet, opener wallet,
/// slashed marker.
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
        if Clock::get()?.slot < record.deadline_slot
            || proven(&accounts[2], &cfg.col_dispute_program_id)?
        {
            return Err(err(DreggError::ChallengeWindowActive));
        }
        // An unproven case compensates the worker for the locked bond.
        transfer_pda_lamports_indexed(accounts, 1, 4, COLUMN_BOND_LAMPORTS)?;
    }
    release_challenge(&mut accounts[3], program, &record.worker)?;
    let (head, tail) = accounts.split_at_mut(5);
    close_pda_account(&mut head[1], &mut tail[0])
}

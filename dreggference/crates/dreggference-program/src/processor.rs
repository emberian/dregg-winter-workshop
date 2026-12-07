// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc instruction processor for `dreggference-program` (`30` opcodes: `0..=29`, `0 B` heap).

use dreggference_wire::anon_pool::{
    decode_qsag_spend_atomic_1tx, AnonPoolHeader, AnonPoolParams, AnonPoolState,
    AppendPoolAttestersArgs, DepositAnonPoolLeafArgs, InitAnonPoolArgs, PoolVaultState,
    RotatePoolAttesterArgs,
    ANON_POOL_DEPTH, ANON_POOL_STATE_LEN, DEPOSIT_MODE_DIRECT_SIGNER, DEPOSIT_MODE_QSAG_ATOMIC_1TX,
    POOL_VAULT_STATE_LEN, QSAG_PROFILE_CAT1_1TX, QSAG_PROFILE_EV80_1TX, QSAG_VAULT_BYTES,
    QSAG_VAULT_MAGIC, QSAG_VAULT_PROFILE_OFFSET, SEED_ANON_POOL, SEED_ANON_POOL_VAULT,
};
use dreggference_wire::channel::{
    dispute58_width, expected_manifest_depth, ix as chan, manifest_root_from_path_bytes,
    ManifestEntry,
};
use dreggference_wire::col_dispute::{
    ptq1_block_leaf_hash, COL_DISPUTE_MAX_N, PTQ1_BLOCK_BYTES, TILE,
};
use dreggference_wire::protocol::{
    compute_ed448_fraud_slash_split, compute_reputation_weight, compute_slash_split, ix,
    ptq1_check_defect_noalloc, registry, seeds, BondOperatorArgs, DisputeWinningTileArgs,
    DreggError, InitConfigArgs, ModelRecord, OperatorBond, ProtocolConfig, RegisterModelArgs,
    RegisterStreamModelArgs, BPS_DENOM, LOADER_ID, MAX_CLEAN_EPOCHS, MAX_MANIFEST_MATRICES,
    MAX_ROYALTY_BPS, NATIVE_SOL_MINT, TOKEN_2022_PROGRAM_ID,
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

use crate::channel;
use crate::ed448_slash;
use crate::pq_tab;
use dreggference_wire::ed448_slash::ix as ed448_ix;
use dreggference_wire::tab_escrow::{accounts as tab_accounts, ix as tab_ix};
use crate::cpi::{
    create_pda_account, err, is_token_2022_program, token_initialize_account3,
    token_transfer_checked, validate_transfer_mint, verify_pda, writable_data,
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
        ix::INIT_CONFIG | ix::REGISTER_MODEL => Some(3),
        ix::BOND_OPERATOR => Some(8),
        chan::OPEN_CHANNEL => Some(5),
        chan::DISPUTE_CHANNEL_PROJECTION => Some(8),
        chan::SLASH_FROM_CHANNEL_DISPUTE => Some(13),
        chan::OPEN_BOND_DISPUTE => Some(6),
        chan::SETTLE_BOND_SLASH => Some(12),
        ix::INIT_ANON_POOL => Some(4),
        ix::OPEN_ANON_POOL_CHANNEL => Some(9),
        ed448_ix::REGISTER_OPERATOR_NODE_ID => Some(4),
        ed448_ix::OPEN_ED448_FRAUD_SLASH => Some(5),
        tab_ix::OPEN_PQ_TAB => Some(tab_accounts::OPEN_SYSTEM),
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
        ix::DISPUTE_WINNING_TILE => handle_dispute_winning_tile(program_id, accounts, body),
        chan::OPEN_CHANNEL => channel::open(program_id, accounts, body),
        chan::CHECKPOINT_OR_CLOSE_CHANNEL => {
            channel::checkpoint_or_close(program_id, accounts, body)
        }
        chan::FORCE_CLOSE_INIT => channel::force_close_init(program_id, accounts, body),
        chan::FORCE_CLOSE_FINALIZE => channel::force_close_finalize(program_id, accounts, body),
        chan::DISPUTE_CHANNEL_PROJECTION => channel::dispute(program_id, accounts, body),
        chan::SLASH_FROM_CHANNEL_DISPUTE => channel::slash(program_id, accounts, body),
        chan::RELEASE_CHANNEL_DISPUTE => channel::release(program_id, accounts, body),
        chan::OPEN_BOND_DISPUTE => channel::open_bond_dispute(program_id, accounts, body),
        chan::SETTLE_BOND_SLASH => channel::settle_bond_slash(program_id, accounts, body),
        chan::RELEASE_BOND_DISPUTE => channel::release_bond_dispute(program_id, accounts, body),
        ix::INIT_ANON_POOL => handle_init_anon_pool(program_id, accounts, body),
        ix::DEPOSIT_ANON_POOL_LEAF => handle_deposit_anon_pool_leaf(program_id, accounts, body),
        ix::OPEN_ANON_POOL_CHANNEL => channel::open_anon_pool_channel(program_id, accounts, body),
        ix::APPEND_POOL_ATTESTERS => handle_append_pool_attesters(program_id, accounts, body),
        ix::ROTATE_POOL_ATTESTER => handle_rotate_pool_attester(program_id, accounts, body),
        ed448_ix::REGISTER_OPERATOR_NODE_ID => {
            ed448_slash::register_node_id(program_id, accounts, body)
        }
        ed448_ix::OPEN_ED448_FRAUD_SLASH => ed448_slash::open_fraud(program_id, accounts, body),
        ed448_ix::STEP_ED448_FRAUD_SLASH => ed448_slash::step(program_id, accounts, body),
        ed448_ix::FINALIZE_ED448_FRAUD_SLASH => ed448_slash::finalize(program_id, accounts, body),
        tab_ix::OPEN_PQ_TAB => pq_tab::open(program_id, accounts, body),
        tab_ix::CLAIM_PQ_TAB_TICKS => pq_tab::claim(program_id, accounts, body),
        tab_ix::INITIATE_TAB_EXPIRY => pq_tab::initiate_expiry(program_id, accounts, body),
        tab_ix::FINALIZE_TAB_EXPIRY => pq_tab::finalize_expiry(program_id, accounts, body),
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

fn check_registry(account: &AccountView, program_id: &Address) -> Result<(u32, u8), ProgramError> {
    require_program_owned(account, program_id)?;
    let (count, bump) =
        registry::header(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))?;
    check_bump(account, program_id, &[seeds::REGISTRY], bump)?;
    Ok((count, bump))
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

pub(crate) fn update_registry_weight(
    account: &mut AccountView,
    program: &Address,
    bond: &OperatorBond,
) -> ProgramResult {
    if bond.active != 0 {
        check_registry(account, program)?;
        let mut dst = writable_data(account)?;
        registry::insert(&mut dst, &bond.operator, bond.reputation_weight).map_err(err)?;
    }
    Ok(())
}

pub(crate) fn release_challenge(
    account: &mut AccountView,
    program: &Address,
    member: &[u8; 32],
) -> ProgramResult {
    let mut bond = operator_bond_for(account, program, member)?;
    bond.active_challenges = bond
        .active_challenges
        .checked_sub(1)
        .ok_or(ProgramError::InvalidAccountData)?;
    store_bond(account, &bond)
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

/// Accounts: authority(signer), config, registry, system, program_data, col_dispute_prog, dregg_mint.
#[inline(never)]
fn handle_init_config(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 7 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let loader = Address::new_from_array(LOADER_ID);
    let (expected, _) = Address::find_program_address(&[program_id.as_ref()], &loader);
    let authorized = {
        let bytes = accounts[4].try_borrow()?;
        accounts[4].address() == &expected
            && accounts[4].owned_by(&loader)
            && bytes.get(..4) == Some(&3u32.to_le_bytes())
            && bytes.get(12) == Some(&1)
            && bytes.get(13..45) == Some(accounts[0].address().as_ref())
    };
    if !authorized {
        return Err(err(DreggError::Unauthorized));
    }
    let args = InitConfigArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let court = &accounts[5];
    if !court.executable()
        || court.address().as_array() != &args.col_dispute_program_id
        || args.col_dispute_program_id == [0; 32]
        || court.address() == program_id
    {
        return Err(ProgramError::IncorrectProgramId);
    }
    let dregg_mint_acc = &accounts[6];
    if dregg_mint_acc.address().as_array() != &args.dregg_mint
        || !dregg_mint_acc.owned_by(&Address::new_from_array(TOKEN_2022_PROGRAM_ID))
    {
        return Err(err(DreggError::MintMismatch));
    }
    validate_transfer_mint(&dregg_mint_acc.try_borrow()?, args.dregg_decimals)?;
    let min_unbond = ProtocolConfig::min_required_unbond_slots(args.challenge_window_slots)
        .ok_or(err(DreggError::InvalidBpsConfig))?;
    if args.dregg_mint == NATIVE_SOL_MINT
        || u64::from(args.treasury_bps) > BPS_DENOM
        || args.slash_bps == 0
        || u64::from(args.slash_bps) > BPS_DENOM
        || args.max_bond_cap == 0
        || args.min_operator_bond == 0
        || args.min_operator_bond > args.max_bond_cap
        || args.challenge_window_slots == 0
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
        registry::LEN,
        program_id,
        &[Seed::from(seeds::REGISTRY), Seed::from(&reg_bump_s)],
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
        active_operator_count: 0,
        dregg_decimals: args.dregg_decimals,
        bump: cfg_bump,
    };
    cfg.pack(&mut writable_data(&mut accounts[1])?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    registry::init(&mut writable_data(&mut accounts[2])?, reg_bump)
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
    if args.royalty_bps > MAX_ROYALTY_BPS || args.dim_r != TILE as u32 {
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

/// Permissionless zero-alloc admissibility dispute against a registered `ModelRecord`:
/// proves that a `128 x 128` `PTQ1_0` weight block committed under `model.ptq1_merkle_root`
/// fails the Kronecker / off-diagonal rank admissibility predicate, setting
/// `model.block_admissible_flag = 0` so no new channels can open on the defective model.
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

#[inline(never)]
fn handle_bond_operator(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 9 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = BondOperatorArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if args.amount == 0 {
        return Err(err(DreggError::InsufficientBond));
    }
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    check_registry(&accounts[2], program_id)?;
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
        if bond.active == 0 {
            bond.last_clean_epoch = Clock::get()?.epoch;
        }
        bond.active = 1;
        let count = registry::insert(
            &mut writable_data(&mut accounts[2])?,
            &bond.operator,
            bond.reputation_weight,
        )
        .map_err(err)?;
        cfg.active_operator_count = count;
    }

    store_bond(&mut accounts[3], &bond)?;
    cfg.pack(&mut writable_data(&mut accounts[1])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

#[inline(never)]
fn handle_request_unbond(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 4 || body.len() != 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let amount = u64::from_le_bytes(body.try_into().unwrap());
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    check_registry(&accounts[2], program_id)?;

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
    bond.unbond_requested_slot = clock.slot;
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
        let count =
            registry::remove(&mut writable_data(&mut accounts[2])?, &bond.operator).map_err(err)?;
        cfg.active_operator_count = count;
    }

    cfg.pack(&mut writable_data(&mut accounts[1])?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    store_bond(&mut accounts[3], &bond)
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

#[inline(never)]
fn handle_advance_operator_epoch(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 4 || body.len() != 8 {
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
    update_registry_weight(&mut accounts[3], program_id, &bond)?;
    store_bond(&mut accounts[2], &bond)
}

/// Shared `50/50` bond slashing routine operating directly on indexed accounts slice (channels).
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
    slash_operator_bond_indexed_inner(
        program_id,
        accounts,
        challenger_idx,
        config_idx,
        registry_idx,
        offender_bond_idx,
        offender_vault_idx,
        challenger_dregg_idx,
        treasury_dregg_idx,
        dregg_mint_idx,
        token_2022_idx,
        expected_offender,
        false,
    )
}

/// `10%` finder / `90%` treasury bond slashing routine for `Ed448` fraud court convictions
/// (`ed448_slash`), ensuring even a front-running offender suffers a `90%` net stake loss.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(crate) fn slash_operator_bond_ed448_indexed(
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
    slash_operator_bond_indexed_inner(
        program_id,
        accounts,
        challenger_idx,
        config_idx,
        registry_idx,
        offender_bond_idx,
        offender_vault_idx,
        challenger_dregg_idx,
        treasury_dregg_idx,
        dregg_mint_idx,
        token_2022_idx,
        expected_offender,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn slash_operator_bond_indexed_inner(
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
    use_ed448_split: bool,
) -> ProgramResult {
    check_registry(&accounts[registry_idx], program_id)?;
    if !is_token_2022_program(accounts[token_2022_idx].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let mut cfg = load_config(&accounts[config_idx], program_id)?;
    if accounts[dregg_mint_idx].address().as_ref() != &cfg.dregg_mint {
        return Err(err(DreggError::MintMismatch));
    }
    let challenger_pk = *accounts[challenger_idx].address().as_array();
    if use_ed448_split && &challenger_pk == expected_offender {
        return Err(err(DreggError::OffenderCannotSelfChallenge));
    }
    let tok_prog_addr = accounts[token_2022_idx].address().clone();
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
    let (slash_total, challenger_bounty, treasury_cut) = if use_ed448_split {
        compute_ed448_fraud_slash_split(total_at_risk, cfg.slash_bps)
    } else {
        compute_slash_split(total_at_risk, cfg.slash_bps)
    }
    .ok_or(err(DreggError::ArithmeticOverflow))?;
    if slash_total > 0 {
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
    if bond.active != 0 && bond.bonded_amount >= cfg.min_operator_bond {
        update_registry_weight(&mut accounts[registry_idx], program_id, &bond)?;
    }
    if bond.bonded_amount < cfg.min_operator_bond {
        bond.active = 0;
        let count = registry::remove(&mut writable_data(&mut accounts[registry_idx])?, &bond.operator)
            .map_err(err)?;
        cfg.active_operator_count = count;
        cfg.pack(&mut writable_data(&mut accounts[config_idx])?)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    store_bond(&mut accounts[offender_bond_idx], &bond)
}

// =================================================================================================
// `DRGPOOL2` Anonymous `sol_blake3` Merkle Pool (`INIT_ANON_POOL`, `DEPOSIT_ANON_POOL_LEAF`)
// =================================================================================================

/// Two-input 64-byte BLAKE3 compression (`BLAKE3(left || right)`).
///
/// Uses the zero-alloc `#![no_std]` [`dreggference_wire::anon_pool::blake3_compress_pair`]
/// compression directly rather than `sol_blake3` because `blake3_syscall_enabled`
/// (`HTW2pSyErTj4BV6KBM9NZ9VBUJVxt7sacNWcf76wtzb3`) is not activated on Solana mainnet-beta and
/// causes `EbpfError::UnsupportedInstruction` on live clusters.
#[inline(always)]
pub(crate) fn blake3_pair_onchain(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    dreggference_wire::anon_pool::blake3_compress_pair(left, right)
}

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

/// Run `f` over the zero-copy `DRGPVLT3` vault in `account` after checking its owner, layout,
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

/// The vault's `liability_lamports`, refusing a vault whose roster is not yet complete (no
/// deposit may enter a pool that cannot open).
pub(crate) fn live_pool_vault_liability(
    account: &AccountView,
    program_id: &Address,
    expected_pool_id: &[u8; 32],
) -> Result<u64, ProgramError> {
    read_pool_vault(account, program_id, expected_pool_id, |v| {
        if !v.is_roster_complete() {
            return Err(err(DreggError::AnonPoolRosterIncomplete));
        }
        Ok(v.liability_lamports())
    })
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
    args: &InitAnonPoolArgs<'_>,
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
                depth: args.depth,
                bump: pool_bump,
            },
        )
        .map_err(|e| err(DreggError::from(e)))?;
    }
    let mut vault_data = writable_data(vault_acc)?;
    PoolVaultState::init(&mut *vault_data, &args.pool_id, vault_bump, &args.policy)
        .and_then(|mut v| v.append_attesters(args.attesters, crate::cpi::strict_ed25519_point))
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
    args.policy
        .validate()
        .map_err(|e| err(DreggError::from(e)))?;
    if args.pool_id == [0u8; 32]
        || args.denomination == 0
        || args.depth == 0
        || usize::from(args.depth) > ANON_POOL_DEPTH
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

/// Append roster entries to a pool vault whose roster `INIT_ANON_POOL` left incomplete.
///
/// Accounts (`3`): `0: authority(s) | 1: config(ro) | 2: pool_vault(w)`.
#[inline(never)]
pub(crate) fn handle_append_pool_attesters(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = AppendPoolAttestersArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let cfg = load_config(&accounts[1], program_id)?;
    if accounts[0].address().as_array() != &cfg.authority {
        return Err(err(DreggError::Unauthorized));
    }
    read_pool_vault(&accounts[2], program_id, &args.pool_id, |_| Ok(()))?;
    update_pool_vault(&mut accounts[2], |v| {
        v.append_attesters(args.attesters, crate::cpi::strict_ed25519_point)
            .map(|_| ())
            .map_err(|e| err(DreggError::from(e)))
    })
}

/// Replace one pinned attester key/vendor in a complete pool vault roster, preserving strict
/// Ed25519 point validity, uniqueness, and multi-vendor outage liveness.
///
/// Accounts (`3`): `0: authority(s) | 1: config(ro) | 2: pool_vault(w)`.
#[inline(never)]
pub(crate) fn handle_rotate_pool_attester(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = RotatePoolAttesterArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let cfg = load_config(&accounts[1], program_id)?;
    if accounts[0].address().as_array() != &cfg.authority {
        return Err(err(DreggError::Unauthorized));
    }
    read_pool_vault(&accounts[2], program_id, &args.pool_id, |_| Ok(()))?;
    update_pool_vault(&mut accounts[2], |v| {
        v.rotate_attester(
            &args.old_attester,
            args.new_attester,
            crate::cpi::strict_ed25519_point,
        )
        .map_err(|e| err(DreggError::from(e)))
    })
}

/// Verify atomic co-execution with an immediately preceding `qsag` `PQVAULT2` `SPEND_ATOMIC_1TX`
/// instruction (`Ev80-1TX` or `Cat1-1TX`) transferring exactly `pool_hdr.denomination` lamports
/// from `pool_hdr.qsag_vault` to `pool_vault_addr`.
pub(crate) fn verify_qsag_spend_atomic_1tx_ix(
    pool_hdr: &AnonPoolHeader,
    pool_vault_addr: &Address,
    qsag_vault: &AccountView,
    qsag_program: &AccountView,
    instructions_sysvar: &AccountView,
    program_id: &Address,
) -> ProgramResult {
    if pool_hdr.qsag_vault == [0u8; 32] {
        return Err(err(DreggError::Unauthorized));
    }
    if qsag_vault.address().as_array() != &pool_hdr.qsag_vault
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
    if prev.get_program_id() != qsag_program.address() || prev.num_account_metas() != 2 {
        return Err(err(DreggError::AnonPoolInvalidFunding));
    }
    let acc0 = prev.get_instruction_account_at(0)?;
    let acc1 = prev.get_instruction_account_at(1)?;
    if !acc0.is_writable()
        || &acc0.key != qsag_vault.address()
        || !acc1.is_writable()
        || &acc1.key != pool_vault_addr
    {
        return Err(err(DreggError::AnonPoolInvalidFunding));
    }
    let decoded = decode_qsag_spend_atomic_1tx(prev.get_instruction_data(), profile)
        .ok_or(err(DreggError::AnonPoolInvalidFunding))?;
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
        pool.insert_leaf_with(id_leaf, blake3_pair_onchain)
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
/// - Mode `1` (`QsagAtomic1Tx`, `5` accounts, immediately preceded by `qsag::SPEND_ATOMIC_1TX`):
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

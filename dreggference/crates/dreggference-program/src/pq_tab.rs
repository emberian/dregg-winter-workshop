// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc `DRGTAB01` post-quantum `Tab` escrow instructions (`26..=29`, `0 B` heap).
//!
//! The state machine lives in [`dreggference_wire::tab_escrow`]; this module supplies account
//! checks, lamport movement, and the `sol_keccak256` `PayWord` step.

use dreggference_wire::channel::Hashv;
use dreggference_wire::protocol::DreggError;
use dreggference_wire::tab_escrow::{
    accounts as acc, ClaimPqTabArgs, OpenPqTabArgs, TabEscrow, SEED_PQ_TAB,
};
use dreggference_wire::tab_voucher::{Digest32, PAYWORD_INPUT_BYTES};
use pinocchio::{
    cpi::Seed,
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;
use solana_sha256_hasher::hashv;

use crate::cpi::{
    close_pda_account, create_pda_account, err, transfer_pda_lamports_indexed, verify_pda,
    writable_data,
};
use crate::ed448_slash::load_node_id;
use crate::processor::{load_config, operator_bond_for, require_program_owned};

fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
}

const SHA256: Hashv = sha256;

/// One `PayWord` step over the contiguous `104 B` input via the native `sol_keccak256` syscall
/// (`85 + 52 CU`).
#[cfg(target_os = "solana")]
#[inline(always)]
fn payword_keccak(input: &[u8; PAYWORD_INPUT_BYTES]) -> Digest32 {
    #[repr(C)]
    struct SolSlice {
        ptr: *const u8,
        len: u64,
    }
    let slice = SolSlice {
        ptr: input.as_ptr(),
        len: PAYWORD_INPUT_BYTES as u64,
    };
    let mut out = [0u8; 32];
    // SAFETY: `slice` is one valid `(ptr, len)` pair over `input`; `out` is 32 writable bytes.
    unsafe {
        pinocchio::syscalls::sol_keccak256(
            (&slice as *const SolSlice).cast::<u8>(),
            1,
            out.as_mut_ptr(),
        );
    }
    out
}

/// Host build: the bit-identical software single-block Keccak-256.
#[cfg(not(target_os = "solana"))]
#[inline(always)]
fn payword_keccak(input: &[u8; PAYWORD_INPUT_BYTES]) -> Digest32 {
    dreggference_wire::tab_voucher::keccak256_single_block(input).expect("104 B fits one block")
}

fn load_tab(account: &AccountView, program: &Address) -> Result<TabEscrow, ProgramError> {
    require_program_owned(account, program)?;
    let tab = TabEscrow::unpack(&account.try_borrow()?).ok_or(err(DreggError::PqTabInvalid))?;
    if verify_pda(account.address(), &[SEED_PQ_TAB, &tab.payer, &tab.nonce], program)? != tab.bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(tab)
}

fn store_tab(account: &mut AccountView, tab: &TabEscrow) -> ProgramResult {
    tab.pack(&mut writable_data(account)?)
        .ok_or(err(DreggError::PqTabInvalid))
}

/// `OPEN_PQ_TAB`: `[payer (signer, w), tab (w), config, worker_bond, worker_node_id, system]`.
#[inline(never)]
pub(crate) fn open(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::OPEN_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = OpenPqTabArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let deposit = args
        .validate(Clock::get()?.slot)
        .map_err(|e| err(e.into()))?;

    let node = load_node_id(&accounts[4], program)?;
    if node.verified != 1 {
        return Err(err(DreggError::NodeIdentityUnverified));
    }
    if node.operator_id != args.worker_ed448_id {
        return Err(err(DreggError::NodeIdentityInvalid));
    }
    let worker = node.operator;
    let cfg = load_config(&accounts[2], program)?;
    let bond = operator_bond_for(&accounts[3], program, &worker)?;
    if bond.unbonding_amount > 0 {
        return Err(err(DreggError::OperatorUnbonding));
    }
    if bond.active == 0 {
        return Err(err(DreggError::OperatorNotActive));
    }
    if bond.bonded_amount < cfg.slash_penalty_floor() {
        return Err(err(DreggError::InsufficientBond));
    }
    let payer = *accounts[0].address().as_array();
    if payer == worker {
        return Err(err(DreggError::PqTabInvalid));
    }

    let bump = verify_pda(accounts[1].address(), &[SEED_PQ_TAB, &payer, &args.nonce], program)?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[1],
        TabEscrow::LEN,
        program,
        &[
            Seed::from(SEED_PQ_TAB),
            Seed::from(&payer[..]),
            Seed::from(&args.nonce[..]),
            Seed::from(&bump_s),
        ],
    )?;
    Transfer {
        from: &accounts[0],
        to: &accounts[1],
        lamports: deposit,
    }
    .invoke()?;

    let tab_id = *accounts[1].address().as_array();
    let tab = TabEscrow::opened(SHA256, &tab_id, payer, worker, &args, bump);
    store_tab(&mut accounts[1], &tab)
}

/// `CLAIM_PQ_TAB_TICKS`: `[tab (w), worker (w)]`. Permissionless; pays the committed worker.
#[inline(never)]
pub(crate) fn claim(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::CLAIM_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = ClaimPqTabArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let mut tab = load_tab(&accounts[0], program)?;
    if accounts[1].address().as_array() != &tab.worker {
        return Err(err(DreggError::Unauthorized));
    }
    let tab_id = *accounts[0].address().as_array();
    let payout = tab
        .claim(&tab_id, &args, payword_keccak)
        .map_err(|e| err(e.into()))?;
    store_tab(&mut accounts[0], &tab)?;
    transfer_pda_lamports_indexed(accounts, 0, 1, payout)
}

/// `INITIATE_TAB_EXPIRY`: `[tab (w)]`. Permissionless; only after `expiry_slot + claim_grace_slots`.
#[inline(never)]
pub(crate) fn initiate_expiry(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::INITIATE_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut tab = load_tab(&accounts[0], program)?;
    tab.initiate_expiry(Clock::get()?.slot)
        .map_err(|e| err(e.into()))?;
    store_tab(&mut accounts[0], &tab)
}

/// `FINALIZE_TAB_EXPIRY`: `[tab (w), payer (w)]`. Permissionless; refunds the unclaimed deposit and
/// the account rent to the committed payer, then closes the escrow.
#[inline(never)]
pub(crate) fn finalize_expiry(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::FINALIZE_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let tab = load_tab(&accounts[0], program)?;
    if accounts[1].address().as_array() != &tab.payer {
        return Err(err(DreggError::Unauthorized));
    }
    let refund = tab
        .finalize_expiry(Clock::get()?.slot)
        .map_err(|e| err(e.into()))?;
    if accounts[0].lamports() < refund {
        return Err(err(DreggError::ArithmeticOverflow));
    }
    let (head, tail) = accounts.split_at_mut(1);
    close_pda_account(&mut head[0], &mut tail[0])
}

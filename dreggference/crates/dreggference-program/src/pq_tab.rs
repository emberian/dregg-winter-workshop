// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc `DRGTAB01` post-quantum `Tab` escrow instructions (`19`, `26..=29`, `0 B` heap): the
//! protocol's only payment path, in SOL lamports, Token-2022 `$DREGG`, or any SPL mint.
//!
//! The state machine lives in [`dreggference_wire::tab_escrow`]; this module supplies account
//! checks, the `sol_keccak256` `PayWord` step, fund movement, and the claim split (model creator
//! royalty, protocol treasury fee, worker payout with `$DREGG` bond auto-compounding).

use dreggference_wire::anon_pool::{
    check_verified_open_attestation, AnonPoolState, OpenAnonPoolTabArgs, OpenAttestation,
    PoolNullifierRecord, PoolOpenClaim, PoolVaultState, POOL_VAULT_STATE_LEN, SEED_ANON_POOL,
    SEED_POOL_NULLIFIER,
};
use dreggference_wire::protocol::{
    compute_payment_split, compute_reputation_weight, DreggError, ModelRecord, PaymentSplit,
    ProtocolConfig, NATIVE_SOL_MINT,
};
use dreggference_wire::receipt::{dispute58_width, Hashv, MAX_MANIFEST_MATRICES};
use dreggference_wire::tab_escrow::{
    accounts as acc, pool_payword_id, ClaimPqTabArgs, OpenPqTabArgs, TabEscrow, SEED_PQ_TAB,
    SEED_PQ_TAB_VAULT,
};
use dreggference_wire::tab_voucher::{Digest32, PAYWORD_INPUT_BYTES};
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
    close_pda_account, create_pda_account, err, is_valid_token_program, strict_ed25519_point,
    token_initialize_account3, token_transfer_checked, transfer_pda_lamports_indexed, verify_pda,
    writable_data, SPL_TOKEN_ACCOUNT_LEN,
};
use crate::ed448_slash::load_node_id;
use crate::processor::{
    check_bump, load_config, load_model, operator_bond_for, read_pool_vault,
    require_program_owned, store_bond, update_pool_vault, update_registry_weight,
    verify_token_account,
};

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

/// `Some(true)` for the SPL / Token-2022 account layout, `Some(false)` for the SOL layout.
fn layout(len: usize, sol_len: usize, spl_len: usize) -> Option<bool> {
    if len == sol_len {
        Some(false)
    } else if len == spl_len {
        Some(true)
    } else {
        None
    }
}

/// Admit the worker a new escrow pays: the operator named by a verified `OperatorNodeIdentity`
/// must be bonded, active, and not unbonding. Returns its `OperatorBond` owner key and its
/// `OperatorId`.
#[inline(never)]
fn admit_worker(
    program: &Address,
    config: &AccountView,
    worker_bond: &AccountView,
    worker_node_id: &AccountView,
) -> Result<([u8; 32], [u8; 32]), ProgramError> {
    let node = load_node_id(worker_node_id, program)?;
    if node.verified != 1 {
        return Err(err(DreggError::NodeIdentityUnverified));
    }
    let worker = node.operator;
    let cfg = load_config(config, program)?;
    let bond = operator_bond_for(worker_bond, program, &worker)?;
    if bond.unbonding_amount > 0 {
        return Err(err(DreggError::OperatorUnbonding));
    }
    if bond.active == 0 {
        return Err(err(DreggError::OperatorNotActive));
    }
    if bond.bonded_amount < cfg.slash_penalty_floor() {
        return Err(err(DreggError::InsufficientBond));
    }
    Ok((worker, node.operator_id))
}

/// Admit the model a new escrow pays for: registered as `model_id` and judgeable by the
/// `Dispute58` court.
fn admit_model(program: &Address, model: &AccountView, model_id: u64) -> ProgramResult {
    let model = load_model(model, program)?;
    if model.model_id != model_id
        || model.block_admissible_flag != 1
        || model.dim_r != 128
        || model.num_layers == 0
        || model.num_layers > MAX_MANIFEST_MATRICES
        || (model.num_layers == 1 && !dispute58_width(model.dim_k))
    {
        return Err(err(DreggError::PqTabInvalid));
    }
    Ok(())
}

/// `OPEN_PQ_TAB`. SOL:
/// `[payer (signer, w), tab (w), config, model, worker_bond, worker_node_id, system]`; SPL /
/// Token-2022 appends `[mint, payer_token (w), vault (w), token_program]`.
#[inline(never)]
pub(crate) fn open(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let spl = layout(accounts.len(), acc::OPEN_SOL_LEN, acc::OPEN_SPL_LEN)
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    let args = OpenPqTabArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[acc::OPEN_PAYER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let payment_mint = if spl {
        if !is_valid_token_program(accounts[acc::OPEN_TOKEN_PROGRAM].address()) {
            return Err(ProgramError::IncorrectProgramId);
        }
        let mint = *accounts[acc::OPEN_MINT].address().as_array();
        if mint == NATIVE_SOL_MINT {
            return Err(err(DreggError::MintMismatch));
        }
        mint
    } else {
        NATIVE_SOL_MINT
    };
    let deposit = args
        .validate(Clock::get()?.slot, &payment_mint)
        .map_err(|e| err(e.into()))?;
    let (worker, worker_ed448_id) = admit_worker(
        program,
        &accounts[acc::OPEN_CONFIG],
        &accounts[acc::OPEN_WORKER_BOND],
        &accounts[acc::OPEN_WORKER_NODE_ID],
    )?;
    if worker_ed448_id != args.worker_ed448_id {
        return Err(err(DreggError::NodeIdentityInvalid));
    }
    admit_model(program, &accounts[acc::OPEN_MODEL], args.model_id)?;
    let payer = *accounts[acc::OPEN_PAYER].address().as_array();
    if payer == worker {
        return Err(err(DreggError::PqTabInvalid));
    }

    let bump = verify_pda(
        accounts[acc::OPEN_TAB].address(),
        &[SEED_PQ_TAB, &payer, &args.nonce],
        program,
    )?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[acc::OPEN_PAYER],
        &accounts[acc::OPEN_TAB],
        TabEscrow::LEN,
        program,
        &[
            Seed::from(SEED_PQ_TAB),
            Seed::from(&payer[..]),
            Seed::from(&args.nonce[..]),
            Seed::from(&bump_s),
        ],
    )?;

    let vault_bump = if spl {
        fund_token_vault(program, accounts, deposit, args.payment_decimals)?
    } else {
        Transfer {
            from: &accounts[acc::OPEN_PAYER],
            to: &accounts[acc::OPEN_TAB],
            lamports: deposit,
        }
        .invoke()?;
        0
    };

    let tab_id = *accounts[acc::OPEN_TAB].address().as_array();
    let tab = TabEscrow::opened(SHA256, &tab_id, payer, worker, &args, payment_mint, bump, vault_bump);
    store_tab(&mut accounts[acc::OPEN_TAB], &tab)
}

/// Create the escrow-owned token vault `[SEED_PQ_TAB_VAULT, tab]` and move `deposit` into it from
/// the payer's token account. Returns the vault bump.
#[inline(never)]
fn fund_token_vault(
    program: &Address,
    accounts: &[AccountView],
    deposit: u64,
    decimals: u8,
) -> Result<u8, ProgramError> {
    let tab_key = accounts[acc::OPEN_TAB].address().clone();
    let vault_bump = verify_pda(
        accounts[acc::OPEN_VAULT].address(),
        &[SEED_PQ_TAB_VAULT, tab_key.as_ref()],
        program,
    )?;
    let vault_bump_s = [vault_bump];
    create_pda_account(
        &accounts[acc::OPEN_PAYER],
        &accounts[acc::OPEN_VAULT],
        SPL_TOKEN_ACCOUNT_LEN,
        accounts[acc::OPEN_TOKEN_PROGRAM].address(),
        &[
            Seed::from(SEED_PQ_TAB_VAULT),
            Seed::from(tab_key.as_ref()),
            Seed::from(&vault_bump_s),
        ],
    )?;
    token_initialize_account3(
        &accounts[acc::OPEN_TOKEN_PROGRAM],
        &accounts[acc::OPEN_VAULT],
        &accounts[acc::OPEN_MINT],
        &tab_key,
    )?;
    token_transfer_checked(
        &accounts[acc::OPEN_TOKEN_PROGRAM],
        &accounts[acc::OPEN_PAYER_TOKEN],
        &accounts[acc::OPEN_MINT],
        &accounts[acc::OPEN_VAULT],
        &accounts[acc::OPEN_PAYER],
        deposit,
        decimals,
        &[],
    )?;
    Ok(vault_bump)
}

/// The escrow's token vault, token program, and mint are the ones committed at open.
fn check_vault(
    program: &Address,
    tab: &TabEscrow,
    tab_account: &AccountView,
    vault: &AccountView,
    mint: &AccountView,
    token_program: &AccountView,
) -> ProgramResult {
    if !is_valid_token_program(token_program.address())
        || mint.address().as_array() != &tab.payment_mint
    {
        return Err(err(DreggError::MintMismatch));
    }
    let bump = verify_pda(
        vault.address(),
        &[SEED_PQ_TAB_VAULT, tab_account.address().as_ref()],
        program,
    )?;
    if bump != tab.vault_bump {
        return Err(err(DreggError::InvalidPda));
    }
    verify_token_account(
        vault,
        token_program.address(),
        &tab.payment_mint,
        tab_account.address().as_array(),
    )
}

/// `CLAIM_PQ_TAB_TICKS`. Permissionless; the payees are fixed by the escrow, the config, and the
/// model. SOL: `[tab (w), config, model, worker (w), treasury (w), royalty (w)]`; SPL / Token-2022:
/// the three payees are token accounts, followed by
/// `[worker_bond (w), registry (w), vault (w), mint, token_program]`.
#[inline(never)]
pub(crate) fn claim(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let spl = layout(accounts.len(), acc::CLAIM_SOL_LEN, acc::CLAIM_SPL_LEN)
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    let args = ClaimPqTabArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let mut tab = load_tab(&accounts[acc::CLAIM_TAB], program)?;
    if tab.is_native_sol() == spl {
        return Err(err(DreggError::MintMismatch));
    }
    let payout = tab
        .claim(&args, payword_keccak)
        .map_err(|e| err(e.into()))?;
    store_tab(&mut accounts[acc::CLAIM_TAB], &tab)?;

    let cfg = load_config(&accounts[acc::CLAIM_CONFIG], program)?;
    let model = load_model(&accounts[acc::CLAIM_MODEL], program)?;
    if model.model_id != tab.model_id {
        return Err(err(DreggError::InvalidAccountData));
    }
    let is_dregg = tab.payment_mint == cfg.dregg_mint;
    let split = compute_payment_split(payout, is_dregg, cfg.treasury_bps, model.royalty_bps)
        .ok_or(err(DreggError::ArithmeticOverflow))?;

    if spl {
        return pay_tokens(program, accounts, &cfg, &model, &tab, &split, is_dregg);
    }
    for (index, key, amount) in [
        (acc::CLAIM_WORKER_PAY, tab.worker, split.worker_payout),
        (acc::CLAIM_TREASURY_PAY, cfg.builder_treasury, split.treasury_payout),
        (
            acc::CLAIM_ROYALTY_PAY,
            model.creator_royalty_pubkey,
            split.creator_royalty,
        ),
    ] {
        if amount == 0 {
            continue;
        }
        if accounts[index].address().as_array() != &key {
            return Err(err(DreggError::Unauthorized));
        }
        transfer_pda_lamports_indexed(accounts, acc::CLAIM_TAB, index, amount)?;
    }
    Ok(())
}

/// Pay one claim's split out of the token vault, signed by the escrow PDA. A `$DREGG` worker
/// payout to an operator with auto-compounding enabled goes into its bond vault and raises its
/// bonded amount and registry weight.
#[inline(never)]
fn pay_tokens(
    program: &Address,
    accounts: &mut [AccountView],
    cfg: &ProtocolConfig,
    model: &ModelRecord,
    tab: &TabEscrow,
    split: &PaymentSplit,
    is_dregg: bool,
) -> ProgramResult {
    check_vault(
        program,
        tab,
        &accounts[acc::CLAIM_TAB],
        &accounts[acc::CLAIM_VAULT],
        &accounts[acc::CLAIM_MINT],
        &accounts[acc::CLAIM_TOKEN_PROGRAM],
    )?;
    let token_program = accounts[acc::CLAIM_TOKEN_PROGRAM].address().clone();
    let mut bond = operator_bond_for(&accounts[acc::CLAIM_WORKER_BOND], program, &tab.worker)?;
    let compound = is_dregg && bond.can_compound();
    if split.worker_payout > 0 {
        if compound {
            if accounts[acc::CLAIM_WORKER_PAY].address().as_array() != &bond.vault {
                return Err(err(DreggError::Unauthorized));
            }
        } else {
            verify_token_account(
                &accounts[acc::CLAIM_WORKER_PAY],
                &token_program,
                &tab.payment_mint,
                &tab.worker,
            )?;
        }
    }
    let bump = [tab.bump];
    let seeds = [
        Seed::from(SEED_PQ_TAB),
        Seed::from(&tab.payer[..]),
        Seed::from(&tab.nonce[..]),
        Seed::from(&bump),
    ];
    let signer = [Signer::from(&seeds)];
    for (index, owner, amount) in [
        (acc::CLAIM_WORKER_PAY, None, split.worker_payout),
        (
            acc::CLAIM_TREASURY_PAY,
            Some(cfg.builder_treasury),
            split.treasury_payout,
        ),
        (
            acc::CLAIM_ROYALTY_PAY,
            Some(model.creator_royalty_pubkey),
            split.creator_royalty,
        ),
    ] {
        if amount == 0 {
            continue;
        }
        if let Some(owner) = owner {
            verify_token_account(&accounts[index], &token_program, &tab.payment_mint, &owner)?;
        }
        token_transfer_checked(
            &accounts[acc::CLAIM_TOKEN_PROGRAM],
            &accounts[acc::CLAIM_VAULT],
            &accounts[acc::CLAIM_MINT],
            &accounts[index],
            &accounts[acc::CLAIM_TAB],
            amount,
            tab.payment_decimals,
            &signer,
        )?;
    }
    if compound && split.worker_payout > 0 {
        bond.bonded_amount = bond
            .bonded_amount
            .checked_add(split.worker_payout)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        bond.reputation_weight =
            compute_reputation_weight(bond.bonded_amount, cfg.max_bond_cap, bond.epochs_clean);
        update_registry_weight(&mut accounts[acc::CLAIM_REGISTRY], program, &bond)?;
        store_bond(&mut accounts[acc::CLAIM_WORKER_BOND], &bond)?;
    }
    Ok(())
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

/// `FINALIZE_TAB_EXPIRY`. Permissionless; refunds the unclaimed deposit and every account's rent
/// to the committed payer, then closes the escrow. SOL: `[tab (w), payer (w)]`; SPL / Token-2022
/// appends `[vault (w), mint, payer_token (w), token_program]`.
#[inline(never)]
pub(crate) fn finalize_expiry(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let spl = layout(accounts.len(), acc::FINALIZE_SOL_LEN, acc::FINALIZE_SPL_LEN);
    let (Some(spl), true) = (spl, body.is_empty()) else {
        return Err(err(DreggError::InvalidInstruction));
    };
    let tab = load_tab(&accounts[acc::FINALIZE_TAB], program)?;
    if accounts[acc::FINALIZE_PAYER].address().as_array() != &tab.payer {
        return Err(err(DreggError::Unauthorized));
    }
    if tab.is_native_sol() == spl {
        return Err(err(DreggError::MintMismatch));
    }
    let refund = tab
        .finalize_expiry(Clock::get()?.slot)
        .map_err(|e| err(e.into()))?;
    if spl {
        refund_token_vault(program, accounts, &tab, refund)?;
    } else if accounts[acc::FINALIZE_TAB].lamports() < refund {
        return Err(err(DreggError::ArithmeticOverflow));
    }
    let (head, tail) = accounts.split_at_mut(acc::FINALIZE_PAYER);
    close_pda_account(&mut head[acc::FINALIZE_TAB], &mut tail[0])
}

/// Return the vault's whole balance (at least `refund`) to the payer's token account and close
/// the vault, sending its rent to the payer.
#[inline(never)]
fn refund_token_vault(
    program: &Address,
    accounts: &[AccountView],
    tab: &TabEscrow,
    refund: u64,
) -> ProgramResult {
    let token_program = &accounts[acc::FINALIZE_TOKEN_PROGRAM];
    check_vault(
        program,
        tab,
        &accounts[acc::FINALIZE_TAB],
        &accounts[acc::FINALIZE_VAULT],
        &accounts[acc::FINALIZE_MINT],
        token_program,
    )?;
    verify_token_account(
        &accounts[acc::FINALIZE_PAYER_TOKEN],
        token_program.address(),
        &tab.payment_mint,
        &tab.payer,
    )?;
    let balance = u64::from_le_bytes(
        accounts[acc::FINALIZE_VAULT]
            .try_borrow()?
            .get(64..72)
            .ok_or(ProgramError::InvalidAccountData)?
            .try_into()
            .expect("8"),
    );
    if balance < refund {
        return Err(err(DreggError::ArithmeticOverflow));
    }
    let bump = [tab.bump];
    let seeds = [
        Seed::from(SEED_PQ_TAB),
        Seed::from(&tab.payer[..]),
        Seed::from(&tab.nonce[..]),
        Seed::from(&bump),
    ];
    let signer = [Signer::from(&seeds)];
    token_transfer_checked(
        token_program,
        &accounts[acc::FINALIZE_VAULT],
        &accounts[acc::FINALIZE_MINT],
        &accounts[acc::FINALIZE_PAYER_TOKEN],
        &accounts[acc::FINALIZE_TAB],
        balance,
        tab.payment_decimals,
        &signer,
    )?;
    let metas = [
        InstructionAccount::writable(accounts[acc::FINALIZE_VAULT].address()),
        InstructionAccount::writable(accounts[acc::FINALIZE_PAYER].address()),
        InstructionAccount::readonly_signer(accounts[acc::FINALIZE_TAB].address()),
    ];
    pinocchio::cpi::invoke_signed(
        &InstructionView {
            program_id: token_program.address(),
            accounts: &metas,
            data: &[9], // CloseAccount
        },
        &[
            &accounts[acc::FINALIZE_VAULT],
            &accounts[acc::FINALIZE_PAYER],
            &accounts[acc::FINALIZE_TAB],
        ],
        &signer,
    )
}

// =================================================================================================
// `DRGPOOL2` unlinkable escrow opening (`OPEN_ANON_POOL_TAB`, opcode `19`)
// =================================================================================================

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

/// Pool-open account indices (`acc::POOL_OPEN_LEN`).
mod pool {
    pub const FEE_PAYER: usize = 0;
    pub const INSTRUCTIONS: usize = 1;
    pub const POOL: usize = 2;
    pub const VAULT: usize = 3;
    pub const NULLIFIER: usize = 4;
    pub const TAB: usize = 5;
    pub const CONFIG: usize = 6;
    pub const MODEL: usize = 7;
    pub const WORKER_BOND: usize = 8;
    pub const WORKER_NODE_ID: usize = 9;
    pub const SYSTEM: usize = 10;
}

struct ValidatedAnonPoolOpen {
    claim: PoolOpenClaim,
    /// The expanded escrow terms the claimed address commits to.
    tab: OpenPqTabArgs,
    refund_owner: [u8; 32],
    vault_liability: u64,
    worker: [u8; 32],
    nullifier_bump: u8,
    tab_bump: u8,
}

#[inline(never)]
fn validate_open_anon_pool_tab(
    program: &Address,
    accounts: &[AccountView],
    body: &[u8],
    slot: u64,
    vault_rent_min: u64,
) -> Result<ValidatedAnonPoolOpen, ProgramError> {
    if accounts.len() != acc::POOL_OPEN_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if accounts[pool::SYSTEM].address() != &pinocchio_system::ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    let args = OpenAnonPoolTabArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[pool::FEE_PAYER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    require_program_owned(&accounts[pool::POOL], program)?;
    let claim = args.claim;
    let nullifier_account = &accounts[pool::NULLIFIER];
    let nullifier_spent =
        nullifier_account.data_len() != 0 || !nullifier_account.owned_by(&pinocchio_system::ID);
    let (pool_id, qsag_vault) = {
        let pool_data = accounts[pool::POOL].try_borrow()?;
        let state = AnonPoolState::load(&*pool_data).ok_or(err(DreggError::InvalidAccountData))?;
        check_bump(
            &accounts[pool::POOL],
            program,
            &[SEED_ANON_POOL, state.pool_id()],
            state.bump(),
        )?;
        if state.payment_mint() != &NATIVE_SOL_MINT {
            return Err(err(DreggError::MintMismatch));
        }
        state
            .verify_open_claim(&claim, nullifier_spent)
            .map_err(|e| err(DreggError::from(e)))?;
        (*state.pool_id(), *state.qsag_vault())
    };
    let vault_liability = read_pool_vault(&accounts[pool::VAULT], program, &pool_id, |vault| {
        require_verified_open(program, &accounts[pool::INSTRUCTIONS], vault, &claim)?;
        Ok(vault.liability_lamports())
    })?;
    let nullifier_bump = verify_pda(
        nullifier_account.address(),
        &[SEED_POOL_NULLIFIER, &pool_id, &claim.nullifier],
        program,
    )?;

    // The escrow is funded with exactly the pool denomination the claim spends, to the worker
    // whose identity account is supplied, on the terms the claimed address commits to. Nobody
    // signs for the payer, so that commitment is what authorizes them: the claimed address must
    // be the escrow PDA of `(refund_owner, nonce)` and the nonce covers every expanded term.
    let (worker, worker_ed448_id) = admit_worker(
        program,
        &accounts[pool::CONFIG],
        &accounts[pool::WORKER_BOND],
        &accounts[pool::WORKER_NODE_ID],
    )?;
    let tab = args
        .terms
        .expand(SHA256, claim.amount, &claim.nullifier, &worker_ed448_id, &args.refund_owner)
        .ok_or(err(DreggError::AnonPoolDenominationMismatch))?;
    let deposit = tab
        .validate(slot, &NATIVE_SOL_MINT)
        .map_err(|e| err(e.into()))?;
    if deposit != claim.amount {
        return Err(err(DreggError::AnonPoolDenominationMismatch));
    }
    admit_model(program, &accounts[pool::MODEL], tab.model_id)?;
    if args.refund_owner == [0u8; 32]
        || args.refund_owner == worker
        || (qsag_vault != [0u8; 32] && args.refund_owner == qsag_vault)
    {
        return Err(err(DreggError::InvalidInstruction));
    }
    let tab_account = &accounts[pool::TAB];
    if tab_account.address().as_array() != &claim.channel_pda {
        return Err(err(DreggError::InvalidPda));
    }
    let tab_bump = verify_pda(
        tab_account.address(),
        &[SEED_PQ_TAB, &args.refund_owner, &tab.nonce],
        program,
    )?;
    if tab_account.data_len() != 0 || !tab_account.owned_by(&pinocchio_system::ID) {
        return Err(err(DreggError::AlreadyInitialized));
    }

    let new_liability = vault_liability
        .checked_sub(claim.amount)
        .ok_or(err(DreggError::AnonPoolInsufficientVaultFunds))?;
    let remaining_lamports = accounts[pool::VAULT]
        .lamports()
        .checked_sub(claim.amount)
        .ok_or(err(DreggError::AnonPoolInsufficientVaultFunds))?;
    let min_vault_lamports = vault_rent_min
        .checked_add(new_liability)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if remaining_lamports < min_vault_lamports {
        return Err(err(DreggError::AnonPoolInsufficientVaultFunds));
    }

    Ok(ValidatedAnonPoolOpen {
        claim,
        tab,
        refund_owner: args.refund_owner,
        vault_liability,
        worker,
        nullifier_bump,
        tab_bump,
    })
}

#[inline(never)]
fn finalize_open_anon_pool_tab(
    accounts: &mut [AccountView],
    v: &ValidatedAnonPoolOpen,
    slot: u64,
) -> ProgramResult {
    let claim = &v.claim;
    transfer_pda_lamports_indexed(accounts, pool::VAULT, pool::TAB, claim.amount)?;

    let nullifier_rec = PoolNullifierRecord {
        pool_id: claim.pool_id,
        nullifier: claim.nullifier,
        chan_nym: claim.chan_nym,
        channel_pda: claim.channel_pda,
        spent_slot: slot,
        bump: v.nullifier_bump,
    };
    nullifier_rec
        .pack(&mut writable_data(&mut accounts[pool::NULLIFIER])?)
        .ok_or(err(DreggError::InvalidAccountData))?;

    // The address commits to `pay_root`, so the chain is bound to the pool and nullifier.
    let tab = TabEscrow::opened(
        SHA256,
        &pool_payword_id(SHA256, &claim.pool_id, &claim.nullifier),
        v.refund_owner,
        v.worker,
        &v.tab,
        NATIVE_SOL_MINT,
        v.tab_bump,
        0,
    );
    store_tab(&mut accounts[pool::TAB], &tab)?;

    let liability = v
        .vault_liability
        .checked_sub(claim.amount)
        .ok_or(err(DreggError::AnonPoolInsufficientVaultFunds))?;
    update_pool_vault(&mut accounts[pool::VAULT], |vault| {
        let opens = vault
            .total_opens()
            .checked_add(1)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        vault.set_liability_lamports(liability);
        vault.set_total_opens(opens);
        Ok(())
    })
}

/// Open an unlinkable SOL `DRGTAB01` escrow directly from a `DRGPOOL2` anonymous pool vault,
/// creating the `[b"poolnull", pool_id, nullifier]` [`PoolNullifierRecord`] PDA and funding the
/// escrow with `pool.denomination` lamports (zero link between depositor / `qsag` vault and the
/// escrow). The escrow's committed payer is `refund_owner`.
///
/// Accounts (`11`):
/// `0: fee_payer(s,w) | 1: instructions_sysvar(ro) | 2: anon_pool(ro) | 3: pool_vault(w) |`
/// `4: pool_nullifier(w) | 5: tab(w) | 6: config(ro) | 7: model(ro) | 8: worker_bond(ro) |`
/// `9: worker_node_id(ro) | 10: system_program(ro)`.
#[inline(never)]
pub(crate) fn open_anon_pool_tab(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let slot = Clock::get()?.slot;
    let vault_rent_min = Rent::get()?.try_minimum_balance(POOL_VAULT_STATE_LEN)?;
    let validated = validate_open_anon_pool_tab(program, accounts, body, slot, vault_rent_min)?;
    let claim = &validated.claim;

    let null_bump_s = [validated.nullifier_bump];
    create_pda_account(
        &accounts[pool::FEE_PAYER],
        &accounts[pool::NULLIFIER],
        PoolNullifierRecord::LEN,
        program,
        &[
            Seed::from(SEED_POOL_NULLIFIER),
            Seed::from(&claim.pool_id[..]),
            Seed::from(&claim.nullifier[..]),
            Seed::from(&null_bump_s),
        ],
    )?;

    let tab_bump_s = [validated.tab_bump];
    create_pda_account(
        &accounts[pool::FEE_PAYER],
        &accounts[pool::TAB],
        TabEscrow::LEN,
        program,
        &[
            Seed::from(SEED_PQ_TAB),
            Seed::from(&validated.refund_owner[..]),
            Seed::from(&validated.tab.nonce[..]),
            Seed::from(&tab_bump_s),
        ],
    )?;

    finalize_open_anon_pool_tab(accounts, &validated, slot)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::ed448_slash::OperatorNodeIdentity;
    use dreggference_wire::tab_escrow::PoolTabTerms;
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

        // 4. OPEN_ANON_POOL_TAB: verify honest open, double-spend rejection, D-1 rejection,
        //    unknown root rejection, redelegation nonce rejection, and term substitution!
        let refund_owner = [0x23u8; 32];
        let worker_ed448_id = [0x5Au8; 32];
        let (node_id_pda, node_id_bump) = Address::find_program_address(
            &[dreggference_wire::ed448_slash::SEED_NODE_ID, worker.as_ref()],
            &program_id,
        );
        let mut node_id_bytes = vec![0u8; OperatorNodeIdentity::LEN];
        OperatorNodeIdentity {
            operator: *worker.as_array(),
            operator_id: worker_ed448_id,
            ed448_pk: [0x61; 57],
            x448_pk: [0x62; 56],
            pq_root: [0x63; 32],
            verified: 1,
            bump: node_id_bump,
            mldsa44_pk_hash: [0x64; 32],
        }
        .pack(&mut node_id_bytes)
        .unwrap();
        let nullifier = [0x66u8; 32];
        let chan_nym = [0x88u8; 32];
        let terms = PoolTabTerms {
            pay_root: [0xB8; 32],
            payer_pq_root: [0xC9; 32],
            max_ticks: 100_000,
            expiry_slot: current_slot + 10_000,
            claim_grace_slots: dreggference_wire::tab_escrow::MIN_CLAIM_GRACE_SLOTS,
            model_id: 1,
        };
        let full = terms
            .expand(SHA256, denomination, &nullifier, &worker_ed448_id, &refund_owner)
            .unwrap();
        let (tab_pda, _) = Address::find_program_address(
            &[SEED_PQ_TAB, &refund_owner, &full.nonce],
            &program_id,
        );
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
            channel_pda: *tab_pda.as_array(),
            amount: denomination,
        };
        let open_args = OpenAnonPoolTabArgs { claim, terms, refund_owner };

        let mut payer_buf =
            HostAccountBuf::new(relayer, pinocchio_system::ID, 1_000_000_000, &[], true, true, false);
        // `Sysvar1nstructions` for `[Ed25519SigVerify attestation, this open]` with slots `signers`.
        let ed25519_id = Address::new_from_array(dreggference_wire::protocol::ED25519_PROGRAM_ID);
        let sysvar_id = Address::new_from_array(INSTRUCTIONS_SYSVAR_ID);
        let attested = |args: &OpenAnonPoolTabArgs, signers: &[usize], precompile: Address| {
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
        let mut tab_fresh_buf = HostAccountBuf::new(
            tab_pda,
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
        let mut node_id_buf =
            HostAccountBuf::new(node_id_pda, program_id, 10_000_000, &node_id_bytes, false, false, false);
        let mut sys_buf =
            HostAccountBuf::new(pinocchio_system::ID, Address::new_from_array([0xFE; 32]), 1, &[], false, false, true);

        let mut open_views = [
            payer_buf.view(),
            verifier_buf.view(),
            pool_buf.view(),
            pool_vault_buf.view(),
            null_fresh_buf.view(),
            tab_fresh_buf.view(),
            cfg_buf.view(),
            model_buf.view(),
            bond_buf.view(),
            node_id_buf.view(),
            sys_buf.view(),
        ];

        // (a) D - 1 depth mismatch -> AnonPoolDepthMismatch!
        let mut bad_depth_args = open_args;
        bad_depth_args.claim.depth = depth - 1;
        assert_eq!(
            validate_open_anon_pool_tab(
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
        bad_root_args.claim.pool_root = [0xDE; 32];
        assert_eq!(
            validate_open_anon_pool_tab(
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
        redel_args.claim.ticket_nonce = redelegation_ticket_nonce(&pool_id, &claim.channel_pda, 1);
        assert_eq!(
            validate_open_anon_pool_tab(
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
                    &OpenAnonPoolTabArgs {
                        claim: PoolOpenClaim { chan_nym: [0x89; 32], ..claim },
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
                validate_open_anon_pool_tab(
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

        // (d1) A relayer cannot substitute its own PayWord root, price, worker identity, or refund
        //      recipient under an honestly attested claim: the escrow address commits to them.
        for (swapped, want) in [
            (
                OpenAnonPoolTabArgs { terms: PoolTabTerms { pay_root: [0xB9; 32], ..terms }, ..open_args },
                DreggError::InvalidPda,
            ),
            (
                OpenAnonPoolTabArgs { terms: PoolTabTerms { max_ticks: 50_000, ..terms }, ..open_args },
                DreggError::InvalidPda,
            ),
            (
                OpenAnonPoolTabArgs { terms: PoolTabTerms { payer_pq_root: [0xCA; 32], ..terms }, ..open_args },
                DreggError::InvalidPda,
            ),
            (
                OpenAnonPoolTabArgs {
                    terms: PoolTabTerms { expiry_slot: terms.expiry_slot + 1, ..terms },
                    ..open_args
                },
                DreggError::InvalidPda,
            ),
            (
                OpenAnonPoolTabArgs { refund_owner: [0x24; 32], ..open_args },
                DreggError::InvalidPda,
            ),
            (
                OpenAnonPoolTabArgs { terms: PoolTabTerms { max_ticks: 99_999, ..terms }, ..open_args },
                DreggError::AnonPoolDenominationMismatch,
            ),
            (
                OpenAnonPoolTabArgs { terms: PoolTabTerms { model_id: 2, ..terms }, ..open_args },
                DreggError::PqTabInvalid,
            ),
        ] {
            assert_eq!(
                validate_open_anon_pool_tab(
                    &program_id,
                    &open_views,
                    &swapped.encode_bytes()[1..],
                    current_slot,
                    vault_rent_min,
                )
                .err(),
                Some(err(want))
            );
        }

        // (d2) Nor can it route the escrow to another bonded worker: that operator's identity
        //      expands to a different committed address.
        let other_worker = Address::new_from_array([0x45; 32]);
        let (other_node_pda, other_node_bump) = Address::find_program_address(
            &[dreggference_wire::ed448_slash::SEED_NODE_ID, other_worker.as_ref()],
            &program_id,
        );
        let (other_bond_pda, other_bond_bump) = Address::find_program_address(
            &[proto_seeds::OPERATOR, other_worker.as_ref()],
            &program_id,
        );
        let mut other_node_bytes = node_id_bytes.clone();
        let mut other_node = OperatorNodeIdentity::unpack(&node_id_bytes).unwrap();
        other_node.operator = *other_worker.as_array();
        other_node.operator_id = [0x5B; 32];
        other_node.bump = other_node_bump;
        other_node.pack(&mut other_node_bytes).unwrap();
        let mut other_bond_bytes = bond_bytes.clone();
        let mut other_bond = OperatorBond::unpack(&bond_bytes).unwrap();
        other_bond.operator = *other_worker.as_array();
        other_bond.bump = other_bond_bump;
        other_bond.pack(&mut other_bond_bytes).unwrap();
        let mut other_node_buf =
            HostAccountBuf::new(other_node_pda, program_id, 10_000_000, &other_node_bytes, false, false, false);
        let mut other_bond_buf =
            HostAccountBuf::new(other_bond_pda, program_id, 10_000_000, &other_bond_bytes, false, false, false);
        open_views[8] = other_bond_buf.view();
        open_views[9] = other_node_buf.view();
        assert_eq!(
            validate_open_anon_pool_tab(
                &program_id,
                &open_views,
                &open_args.encode_bytes()[1..],
                current_slot,
                vault_rent_min,
            )
            .err(),
            Some(err(DreggError::InvalidPda))
        );
        open_views[8] = bond_buf.view();
        open_views[9] = node_id_buf.view();

        // (d) Honest open validates and finalizes cleanly!
        let validated = validate_open_anon_pool_tab(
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
        let mut tab_alloc_buf = HostAccountBuf::new(
            tab_pda,
            program_id,
            3_000_000,
            &vec![0u8; TabEscrow::LEN],
            false,
            true,
            false,
        );
        open_views[4] = null_alloc_buf.view();
        open_views[5] = tab_alloc_buf.view();
        finalize_open_anon_pool_tab(&mut open_views, &validated, current_slot).unwrap();

        // The escrow holds exactly the denomination, pays the bonded worker, refunds
        // `refund_owner`, and carries zero depositor / qsag link.
        assert_eq!(tab_alloc_buf.lamports(), 3_000_000 + denomination);
        assert_eq!(pool_vault_buf.lamports(), vault_rent_min);
        let opened = TabEscrow::unpack(tab_alloc_buf.data()).unwrap();
        assert_eq!(opened.payer, refund_owner);
        assert_eq!(opened.worker, *worker.as_array());
        assert_eq!(opened.pay_root, terms.pay_root);
        assert_eq!(opened.allowance_id, nullifier);
        assert_eq!(opened.unit_price, denomination / 100_000);
        assert_eq!(opened.remaining_deposit(), Ok(denomination));
        assert_eq!(opened.payment_mint, NATIVE_SOL_MINT);
        assert_eq!(opened.model_id, 1);
        assert_eq!(opened.payword_id, pool_payword_id(SHA256, &pool_id, &nullifier));
        assert_ne!(opened.payword_id, *tab_pda.as_array());
        assert_eq!(
            opened.chain_id,
            dreggference_wire::tab_escrow::tab_chain_id(
                SHA256,
                &pool_payword_id(SHA256, &pool_id, &nullifier),
                &nullifier,
                &terms.payer_pq_root,
                worker.as_array(),
                &worker_ed448_id,
            )
        );

        let spent_rec = PoolNullifierRecord::unpack(null_alloc_buf.data()).unwrap();
        assert_eq!(spent_rec.pool_id, pool_id);
        assert_eq!(spent_rec.nullifier, nullifier);
        assert_eq!(spent_rec.chan_nym, chan_nym);
        assert_eq!(spent_rec.channel_pda, *tab_pda.as_array());
        assert_eq!(spent_rec.spent_slot, current_slot);

        let post_vault =
            PoolVaultState::load_strict(pool_vault_buf.data(), strict_ed25519_point).unwrap();
        assert_eq!(post_vault.liability_lamports(), 0);
        assert_eq!(post_vault.total_deposits(), 1);
        assert_eq!(post_vault.total_opens(), 1);

        // (e) Double-spend replay with the ALREADY-INITIALIZED PoolNullifierRecord PDA MUST FAIL CLOSED
        //     with `DreggError::NullifierAlreadySpent`!
        let terms_2 = PoolTabTerms { pay_root: [0xBA; 32], ..terms };
        let full_2 = terms_2
            .expand(SHA256, denomination, &nullifier, &worker_ed448_id, &refund_owner)
            .unwrap();
        let (tab_pda_2, _) = Address::find_program_address(
            &[SEED_PQ_TAB, &refund_owner, &full_2.nonce],
            &program_id,
        );
        let mut tab2_fresh_buf = HostAccountBuf::new(
            tab_pda_2,
            pinocchio_system::ID,
            0,
            &[],
            false,
            true,
            false,
        );
        let mut replay_args = open_args;
        replay_args.claim.channel_pda = *tab_pda_2.as_array();
        replay_args.terms = terms_2;
        open_views[4] = null_alloc_buf.view();
        open_views[5] = tab2_fresh_buf.view();
        assert_eq!(
            validate_open_anon_pool_tab(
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
}

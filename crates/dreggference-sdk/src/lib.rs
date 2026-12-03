// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Client SDK for `dreggference-program`: PDA derivation, deterministic instruction builders,
//! proof chunking helpers, and compute budget wrappers.

pub mod channel;
pub mod shielded_fba;

use dreggference_wire::erasure::{ErasureReceipt, ErasureScope};
use dreggference_wire::protocol::{
    build_ed25519_batch3_ix_data, fba_freeze_digest, ix, seeds, BondOperatorArgs,
    FreezeBondedFbaArgs, InitConfigArgs, PostResponseArgs, ProofKind, RegisterModelArgs,
    SubmitPromptArgs, DREGG_MINT, ED25519_PROGRAM_ID, INSTRUCTIONS_SYSVAR_ID, MAX_PROOF_CHUNK,
    SLOT_HASHES_ID, TOKEN_2022_PROGRAM_ID, TOKEN_PROGRAM_ID,
};
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

pub fn dregg_mint_address() -> Address {
    Address::new_from_array(DREGG_MINT)
}

pub fn token_2022_program_address() -> Address {
    Address::new_from_array(TOKEN_2022_PROGRAM_ID)
}

pub fn token_program_address() -> Address {
    Address::new_from_array(TOKEN_PROGRAM_ID)
}

pub fn ed25519_program_address() -> Address {
    Address::new_from_array(ED25519_PROGRAM_ID)
}

pub fn instructions_sysvar_address() -> Address {
    Address::new_from_array(INSTRUCTIONS_SYSVAR_ID)
}

pub fn config_pda(program_id: &Address) -> (Address, u8) {
    Address::find_program_address(&[seeds::CONFIG], program_id)
}

pub fn registry_pda(program_id: &Address) -> (Address, u8) {
    Address::find_program_address(&[seeds::REGISTRY], program_id)
}

pub fn model_pda(program_id: &Address, model_id: u64) -> (Address, u8) {
    Address::find_program_address(&[seeds::MODEL, &model_id.to_le_bytes()], program_id)
}

pub fn operator_bond_pda(program_id: &Address, operator: &Address) -> (Address, u8) {
    Address::find_program_address(&[seeds::OPERATOR, operator.as_ref()], program_id)
}

pub fn operator_vault_pda(program_id: &Address, operator: &Address) -> (Address, u8) {
    Address::find_program_address(&[seeds::OPERATOR_VAULT, operator.as_ref()], program_id)
}

pub fn job_pda(program_id: &Address, job_id: u64) -> (Address, u8) {
    Address::find_program_address(&[seeds::JOB, &job_id.to_le_bytes()], program_id)
}

pub fn job_escrow_pda(program_id: &Address, job_id: u64) -> (Address, u8) {
    Address::find_program_address(&[seeds::JOB_ESCROW, &job_id.to_le_bytes()], program_id)
}

pub fn proof_buffer_pda(program_id: &Address, job_id: u64, uploader: &Address) -> (Address, u8) {
    Address::find_program_address(
        &[seeds::PROOF_BUF, &job_id.to_le_bytes(), uploader.as_ref()],
        program_id,
    )
}

pub fn fba_batch_pda(program_id: &Address, fba_batch: &Address) -> (Address, u8) {
    Address::find_program_address(&[seeds::FBA_BATCH, fba_batch.as_ref()], program_id)
}

/// Standard compute budget instructions for heavy SBF verification transactions
/// (256 KiB heap + up to 1.4M CU cap).
pub fn compute_budget_ixs(cu_limit: u32, heap_bytes: u32) -> [Instruction; 2] {
    [
        ComputeBudgetInstruction::request_heap_frame(heap_bytes),
        ComputeBudgetInstruction::set_compute_unit_limit(cu_limit),
    ]
}

pub fn program_data_address(program_id: &Address) -> Address {
    Address::find_program_address(
        &[program_id.as_ref()],
        &Address::new_from_array(dreggference_wire::protocol::LOADER_ID),
    )
    .0
}

pub fn ix_init_config(
    program_id: &Address,
    authority: &Address,
    args: &InitConfigArgs,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*authority, true),
            AccountMeta::new(cfg, false),
            AccountMeta::new(reg, false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new_readonly(program_data_address(program_id), false),
            AccountMeta::new_readonly(Address::new_from_array(args.col_dispute_program_id), false),
            AccountMeta::new_readonly(
                Address::new_from_array(args.batch_sumcheck_program_id),
                false,
            ),
            AccountMeta::new_readonly(Address::new_from_array(args.darkfba_program_id), false),
            AccountMeta::new_readonly(Address::new_from_array(args.dregg_mint), false),
        ],
        data: args.encode(),
    }
}

pub fn ix_register_model(
    program_id: &Address,
    registrar: &Address,
    args: &RegisterModelArgs,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (model, _) = model_pda(program_id, args.model_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*registrar, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(model, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode(),
    }
}

pub fn ix_bond_operator(
    program_id: &Address,
    operator: &Address,
    operator_dregg_ata: &Address,
    dregg_mint: &Address,
    amount: u64,
    auto_compound: bool,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (bond, _) = operator_bond_pda(program_id, operator);
    let (vault, _) = operator_vault_pda(program_id, operator);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*operator, true),
            AccountMeta::new(cfg, false),
            AccountMeta::new(reg, false),
            AccountMeta::new(bond, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(*operator_dregg_ata, false),
            AccountMeta::new_readonly(*dregg_mint, false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: BondOperatorArgs {
            amount,
            auto_compound: u8::from(auto_compound),
        }
        .encode(),
    }
}

pub fn ix_request_unbond(program_id: &Address, operator: &Address, amount: u64) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (bond, _) = operator_bond_pda(program_id, operator);
    let mut data = Vec::with_capacity(9);
    data.push(ix::REQUEST_UNBOND);
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*operator, true),
            AccountMeta::new(cfg, false),
            AccountMeta::new(reg, false),
            AccountMeta::new(bond, false),
        ],
        data,
    }
}

pub fn ix_withdraw_unbond(
    program_id: &Address,
    operator: &Address,
    operator_dregg_ata: &Address,
    dregg_mint: &Address,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (bond, _) = operator_bond_pda(program_id, operator);
    let (vault, _) = operator_vault_pda(program_id, operator);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*operator, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(bond, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(*operator_dregg_ata, false),
            AccountMeta::new_readonly(*dregg_mint, false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
        ],
        data: vec![ix::WITHDRAW_UNBOND],
    }
}

pub fn ix_advance_operator_epoch(
    program_id: &Address,
    authority: &Address,
    operator: &Address,
    delta_epochs: u64,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (bond, _) = operator_bond_pda(program_id, operator);
    let mut data = Vec::with_capacity(9);
    data.push(ix::ADVANCE_OPERATOR_EPOCH);
    data.extend_from_slice(&delta_epochs.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(bond, false),
            AccountMeta::new(registry_pda(program_id).0, false),
        ],
        data,
    }
}

pub fn ix_submit_prompt_sol(
    program_id: &Address,
    user: &Address,
    job_id: u64,
    args: &SubmitPromptArgs,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (model, _) = model_pda(program_id, args.model_id);
    let (job, _) = job_pda(program_id, job_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*user, true),
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(reg, false),
            AccountMeta::new_readonly(model, false),
            AccountMeta::new(job, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode(),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_submit_prompt_token(
    program_id: &Address,
    user: &Address,
    job_id: u64,
    user_token_account: &Address,
    payment_mint: &Address,
    token_program: &Address,
    args: &SubmitPromptArgs,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (model, _) = model_pda(program_id, args.model_id);
    let (job, _) = job_pda(program_id, job_id);
    let (escrow, _) = job_escrow_pda(program_id, job_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*user, true),
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(reg, false),
            AccountMeta::new_readonly(model, false),
            AccountMeta::new(job, false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(escrow, false),
            AccountMeta::new(*user_token_account, false),
            AccountMeta::new_readonly(*payment_mint, false),
            AccountMeta::new_readonly(*token_program, false),
        ],
        data: args.encode(),
    }
}

pub fn ix_assign_committee(program_id: &Address, job_id: u64) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(job_pda(program_id, job_id).0, false),
            AccountMeta::new_readonly(
                Address::new_from_array(dreggference_wire::protocol::SLOT_HASHES_ID),
                false,
            ),
        ],
        data: vec![ix::ASSIGN_COMMITTEE],
    }
}

pub fn ix_attach_prompt(
    program_id: &Address,
    user: &Address,
    job_id: u64,
    encrypted: &[u8],
) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*user, true),
            AccountMeta::new(job_pda(program_id, job_id).0, false),
        ],
        data: [&[ix::ATTACH_PROMPT], encrypted].concat(),
    }
}

fn committee_bonds(program: &Address, committee: &[[u8; 32]; 3]) -> [AccountMeta; 3] {
    committee.map(|pk| {
        AccountMeta::new(
            operator_bond_pda(program, &Address::new_from_array(pk)).0,
            false,
        )
    })
}

pub fn ix_post_response(
    program_id: &Address,
    member: &Address,
    args: &PostResponseArgs,
    committee: &[[u8; 32]; 3],
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new_readonly(*member, true),
        AccountMeta::new_readonly(config_pda(program_id).0, false),
        AccountMeta::new(job_pda(program_id, args.job_id).0, false),
    ];
    accounts.extend(committee_bonds(program_id, committee));
    accounts.push(AccountMeta::new_readonly(
        instructions_sysvar_address(),
        false,
    ));
    Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode(),
    }
}

/// Post a direct response for a `JobMode::ZeroCustodian` job with a single active `$DREGG`-bonded
/// GPU operator signer (no 3-custodian committee, no Ed25519 precompile, 4 accounts).
pub fn ix_post_response_zero_custodian(
    program_id: &Address,
    gpu_worker: &Address,
    args: &PostResponseArgs,
) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*gpu_worker, true),
            AccountMeta::new_readonly(config_pda(program_id).0, false),
            AccountMeta::new(job_pda(program_id, args.job_id).0, false),
            AccountMeta::new(operator_bond_pda(program_id, gpu_worker).0, false),
        ],
        data: args.encode(),
    }
}

pub fn ix_settle_job_zero_custodian_sol(
    program_id: &Address,
    model_id: u64,
    job_id: u64,
    gpu_worker: &Address,
    builder_treasury: &Address,
    creator_royalty: &Address,
) -> Instruction {
    let mut data = Vec::with_capacity(9);
    data.push(ix::SETTLE_JOB);
    data.extend_from_slice(&job_id.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(config_pda(program_id).0, false),
            AccountMeta::new_readonly(model_pda(program_id, model_id).0, false),
            AccountMeta::new(job_pda(program_id, job_id).0, false),
            AccountMeta::new(*gpu_worker, false),
            AccountMeta::new(*builder_treasury, false),
            AccountMeta::new(*creator_royalty, false),
            AccountMeta::new(operator_bond_pda(program_id, gpu_worker).0, false),
            AccountMeta::new(registry_pda(program_id).0, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_settle_job_zero_custodian_token(
    program_id: &Address,
    model_id: u64,
    job_id: u64,
    gpu_payout_ta_or_vault: &Address,
    treasury_payout_ta: &Address,
    creator_payout_ta: &Address,
    gpu_worker: &Address,
    payment_mint: &Address,
    token_program: &Address,
) -> Instruction {
    let mut data = Vec::with_capacity(9);
    data.push(ix::SETTLE_JOB);
    data.extend_from_slice(&job_id.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(config_pda(program_id).0, false),
            AccountMeta::new_readonly(model_pda(program_id, model_id).0, false),
            AccountMeta::new(job_pda(program_id, job_id).0, false),
            AccountMeta::new(*gpu_payout_ta_or_vault, false),
            AccountMeta::new(*treasury_payout_ta, false),
            AccountMeta::new(*creator_payout_ta, false),
            AccountMeta::new(operator_bond_pda(program_id, gpu_worker).0, false),
            AccountMeta::new(job_escrow_pda(program_id, job_id).0, false),
            AccountMeta::new_readonly(*payment_mint, false),
            AccountMeta::new_readonly(*token_program, false),
            AccountMeta::new(registry_pda(program_id).0, false),
        ],
        data,
    }
}

pub fn ix_migrate_account(program: &Address, payer: &Address, target: &Address) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(*target, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: vec![ix::MIGRATE_ACCOUNT],
    }
}

pub fn ix_response_attestation(
    program: &Address,
    job: &dreggference_wire::protocol::PromptJob,
    args: &PostResponseArgs,
    heads: &[[u8; 32]; 3],
    signatures: &[[u8; 64]; 3],
) -> Instruction {
    let digest = dreggference_wire::protocol::response_digest(program.as_array(), job, args, heads);
    Instruction {
        program_id: ed25519_program_address(),
        accounts: Vec::new(),
        data: build_ed25519_batch3_ix_data(&job.committee, &digest, signatures),
    }
}

pub fn ix_cancel_expired_job(
    program: &Address,
    user: &Address,
    job: u64,
    token: Option<(&Address, &Address, &Address)>,
) -> Instruction {
    let mut instruction = ix_refund_slashed_job(program, user, job, token);
    instruction.data[0] = ix::CANCEL_EXPIRED_JOB;
    instruction
}

/// Recover the prompt user's escrow after a terminal slash. For token jobs pass
/// the user's destination token account, payment mint and token program, in that order.
pub fn ix_refund_slashed_job(
    program_id: &Address,
    user: &Address,
    job_id: u64,
    token: Option<(&Address, &Address, &Address)>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(*user, true),
        AccountMeta::new(job_pda(program_id, job_id).0, false),
    ];
    if let Some((destination, mint, program)) = token {
        accounts.extend([
            AccountMeta::new(job_escrow_pda(program_id, job_id).0, false),
            AccountMeta::new(*destination, false),
            AccountMeta::new_readonly(*mint, false),
            AccountMeta::new_readonly(*program, false),
        ]);
    }
    let mut data = vec![ix::REFUND_SLASHED_JOB];
    data.extend_from_slice(&job_id.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts,
        data,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_settle_job_sol(
    program_id: &Address,
    model_id: u64,
    job_id: u64,
    gpu_worker: &Address,
    committee: &[Address; 3],
    builder_treasury: &Address,
    creator_royalty: &Address,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (model, _) = model_pda(program_id, model_id);
    let (job, _) = job_pda(program_id, job_id);
    let b0 = operator_bond_pda(program_id, &committee[0]).0;
    let b1 = operator_bond_pda(program_id, &committee[1]).0;
    let b2 = operator_bond_pda(program_id, &committee[2]).0;
    let mut data = Vec::with_capacity(9);
    data.push(ix::SETTLE_JOB);
    data.extend_from_slice(&job_id.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new_readonly(model, false),
            AccountMeta::new(job, false),
            AccountMeta::new(*gpu_worker, false),
            AccountMeta::new(committee[0], false),
            AccountMeta::new(committee[1], false),
            AccountMeta::new(committee[2], false),
            AccountMeta::new(*builder_treasury, false),
            AccountMeta::new(*creator_royalty, false),
            AccountMeta::new(b0, false),
            AccountMeta::new(b1, false),
            AccountMeta::new(b2, false),
            AccountMeta::new(registry_pda(program_id).0, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_settle_job_token(
    program_id: &Address,
    model_id: u64,
    job_id: u64,
    gpu_payout_ta: &Address,
    custodian_payout_tas: &[Address; 3],
    treasury_payout_ta: &Address,
    creator_payout_ta: &Address,
    committee: &[Address; 3],
    payment_mint: &Address,
    token_program: &Address,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (model, _) = model_pda(program_id, model_id);
    let (job, _) = job_pda(program_id, job_id);
    let (escrow, _) = job_escrow_pda(program_id, job_id);
    let b0 = operator_bond_pda(program_id, &committee[0]).0;
    let b1 = operator_bond_pda(program_id, &committee[1]).0;
    let b2 = operator_bond_pda(program_id, &committee[2]).0;
    let mut data = Vec::with_capacity(9);
    data.push(ix::SETTLE_JOB);
    data.extend_from_slice(&job_id.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new_readonly(model, false),
            AccountMeta::new(job, false),
            AccountMeta::new(*gpu_payout_ta, false),
            AccountMeta::new(custodian_payout_tas[0], false),
            AccountMeta::new(custodian_payout_tas[1], false),
            AccountMeta::new(custodian_payout_tas[2], false),
            AccountMeta::new(*treasury_payout_ta, false),
            AccountMeta::new(*creator_payout_ta, false),
            AccountMeta::new(b0, false),
            AccountMeta::new(b1, false),
            AccountMeta::new(b2, false),
            AccountMeta::new(escrow, false),
            AccountMeta::new_readonly(*payment_mint, false),
            AccountMeta::new_readonly(*token_program, false),
            AccountMeta::new(registry_pda(program_id).0, false),
        ],
        data,
    }
}

pub fn ix_init_proof_buffer(
    program_id: &Address,
    uploader: &Address,
    job_id: u64,
    kind: ProofKind,
    total_len: u32,
) -> Instruction {
    let (job, _) = job_pda(program_id, job_id);
    let (buf, _) = proof_buffer_pda(program_id, job_id, uploader);
    let mut data = Vec::with_capacity(14);
    data.push(ix::INIT_PROOF_BUFFER);
    data.extend_from_slice(&job_id.to_le_bytes());
    data.push(kind as u8);
    data.extend_from_slice(&total_len.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*uploader, true),
            AccountMeta::new_readonly(job, false),
            AccountMeta::new(buf, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}

pub fn ix_append_proof_chunk(
    program_id: &Address,
    uploader: &Address,
    job_id: u64,
    offset: u32,
    chunk: &[u8],
) -> Instruction {
    assert!(chunk.len() <= MAX_PROOF_CHUNK);
    let (buf, _) = proof_buffer_pda(program_id, job_id, uploader);
    let mut data = Vec::with_capacity(13 + chunk.len());
    data.push(ix::APPEND_PROOF_CHUNK);
    data.extend_from_slice(&job_id.to_le_bytes());
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(chunk);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*uploader, true),
            AccountMeta::new(buf, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}

/// Build the full sequence of `InitProofBuffer` + `AppendProofChunk` instructions (`<= 960 B` each).
pub fn build_proof_upload_ixs(
    program_id: &Address,
    uploader: &Address,
    job_id: u64,
    kind: ProofKind,
    payload: &[u8],
) -> Vec<Instruction> {
    let mut ixs = Vec::with_capacity(1 + payload.len().div_ceil(MAX_PROOF_CHUNK));
    ixs.push(ix_init_proof_buffer(
        program_id,
        uploader,
        job_id,
        kind,
        payload.len() as u32,
    ));
    let mut off = 0usize;
    for chunk in payload.chunks(MAX_PROOF_CHUNK) {
        ixs.push(ix_append_proof_chunk(
            program_id, uploader, job_id, off as u32, chunk,
        ));
        off += chunk.len();
    }
    ixs
}

pub fn ix_verify_zclb_diagnostic(
    program_id: &Address,
    job_id: u64,
    zclb_state: &Address,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (job, _) = job_pda(program_id, job_id);
    let mut data = Vec::with_capacity(9);
    data.push(ix::VERIFY_ZCLB_DIAGNOSTIC);
    data.extend_from_slice(&job_id.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(job, false),
            AccountMeta::new_readonly(*zclb_state, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_settle_from_batch_sumcheck_sol(
    program_id: &Address,
    model_id: u64,
    job_id: u64,
    gpu_worker: &Address,
    committee: &[Address; 3],
    builder_treasury: &Address,
    creator_royalty: &Address,
    bpsc_state: &Address,
    zclb_state: &Address,
) -> Instruction {
    let mut ixn = ix_settle_job_sol(
        program_id,
        model_id,
        job_id,
        gpu_worker,
        committee,
        builder_treasury,
        creator_royalty,
    );
    ixn.data[0] = ix::SETTLE_FROM_BATCH_SUMCHECK;
    ixn.accounts.push(AccountMeta::new_readonly(*bpsc_state, false));
    ixn.accounts.push(AccountMeta::new_readonly(*zclb_state, false));
    ixn
}

#[allow(clippy::too_many_arguments)]
pub fn ix_settle_from_batch_sumcheck_token(
    program_id: &Address,
    model_id: u64,
    job_id: u64,
    gpu_payout_ta: &Address,
    custodian_payout_tas: &[Address; 3],
    treasury_payout_ta: &Address,
    creator_payout_ta: &Address,
    committee: &[Address; 3],
    payment_mint: &Address,
    token_program: &Address,
    bpsc_state: &Address,
    zclb_state: &Address,
) -> Instruction {
    let mut ixn = ix_settle_job_token(
        program_id,
        model_id,
        job_id,
        gpu_payout_ta,
        custodian_payout_tas,
        treasury_payout_ta,
        creator_payout_ta,
        committee,
        payment_mint,
        token_program,
    );
    ixn.data[0] = ix::SETTLE_FROM_BATCH_SUMCHECK;
    ixn.accounts.push(AccountMeta::new_readonly(*bpsc_state, false));
    ixn.accounts.push(AccountMeta::new_readonly(*zclb_state, false));
    ixn
}

pub fn ix_close_proof_buffer(
    program_id: &Address,
    uploader: &Address,
    job_id: u64,
) -> Instruction {
    let (buf, _) = proof_buffer_pda(program_id, job_id, uploader);
    let mut data = Vec::with_capacity(9);
    data.push(ix::CLOSE_PROOF_BUFFER);
    data.extend_from_slice(&job_id.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*uploader, true),
            AccountMeta::new(buf, false),
        ],
        data,
    }
}

pub fn ix_challenge_erasure(
    program_id: &Address,
    user: &Address,
    job_id: u64,
    committee: &[[u8; 32]; 3],
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new_readonly(*user, true),
        AccountMeta::new_readonly(config_pda(program_id).0, false),
        AccountMeta::new(job_pda(program_id, job_id).0, false),
    ];
    accounts.extend(committee_bonds(program_id, committee));
    Instruction {
        program_id: *program_id,
        accounts,
        data: [&[ix::CHALLENGE_ERASURE][..], &job_id.to_le_bytes()].concat(),
    }
}

pub fn build_post_liveness(
    program: &Address,
    member: &Address,
    job_id: u64,
    receipt: &ErasureReceipt,
    member_index: usize,
) -> Vec<Instruction> {
    let mut data = vec![ix::POST_LIVENESS];
    data.extend(receipt.to_core_bytes());
    for head in &receipt.prev_commits {
        data.extend_from_slice(head);
    }
    data.extend_from_slice(&receipt.signatures[member_index]);
    vec![
        solana_compute_budget_interface::ComputeBudgetInstruction::set_compute_unit_limit(450_000),
        Instruction {
            program_id: *program,
            accounts: vec![
                AccountMeta::new_readonly(*member, true),
                AccountMeta::new_readonly(config_pda(program).0, false),
                AccountMeta::new(job_pda(program, job_id).0, false),
            ].into_iter().chain(committee_bonds(program, &receipt.custodian_pks)).collect(),
            data,
        },
    ]
}

/// Build the `InitProofBuffer` + `AppendProofChunk` instructions staging a `1,072 B`
/// custodian-attested [`dreggference_wire::erasure::ErasureReceipt`] into `ProofBuffer`
/// (`<= 960 B` chunks so every transaction stays well below Solana's `1,232 B` MTU).
pub fn build_erasure_receipt_upload_ixs(
    program_id: &Address,
    submitter: &Address,
    job_id: u64,
    attested_receipt_bytes: &[u8],
) -> Vec<Instruction> {
    build_proof_upload_ixs(
        program_id,
        submitter,
        job_id,
        ProofKind::ErasureReceipt,
        attested_receipt_bytes,
    )
}

/// Build the Solana native `Ed25519SigVerify` precompile instruction (`364 B`, `0` accounts)
/// verifying all 3 custodian Ed25519 signatures over `receipt.attestation_digest()`.
pub fn ix_ed25519_erasure_attestation(
    program: &Address,
    job_id: u64,
    receipt: &ErasureReceipt,
) -> Instruction {
    let scope = ErasureScope {
        program: *program.as_array(),
        job_id,
    };
    let msg = receipt.attestation_digest(&scope);
    Instruction {
        program_id: ed25519_program_address(),
        accounts: Vec::new(),
        data: build_ed25519_batch3_ix_data(&receipt.custodian_pks, &msg, &receipt.signatures),
    }
}

pub fn ix_submit_erasure_receipt(
    program_id: &Address,
    submitter: &Address,
    job_id: u64,
    committee: &[[u8; 32]; 3],
) -> Instruction {
    let (job, _) = job_pda(program_id, job_id);
    let (buf, _) = proof_buffer_pda(program_id, job_id, submitter);
    let mut data = Vec::with_capacity(9);
    data.push(ix::SUBMIT_ERASURE_RECEIPT);
    data.extend_from_slice(&job_id.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*submitter, true),
            AccountMeta::new(job, false),
            AccountMeta::new_readonly(buf, false),
        ]
        .into_iter()
        .chain(committee_bonds(program_id, committee))
        .chain([AccountMeta::new_readonly(config_pda(program_id).0, false)])
        .collect(),
        data,
    }
}

/// Build the `[Ed25519SigVerify, SubmitErasureReceipt(with Instructions sysvar)]` instruction pair
/// for clusters with the native `Ed25519SigVerify` precompile enabled (`~25k` CU).
pub fn build_submit_erasure_receipt_precompile_ixs(
    program_id: &Address,
    submitter: &Address,
    job_id: u64,
    receipt: &ErasureReceipt,
) -> [Instruction; 2] {
    let mut submit_ix =
        ix_submit_erasure_receipt(program_id, submitter, job_id, &receipt.custodian_pks);
    submit_ix.accounts.insert(
        3,
        AccountMeta::new_readonly(instructions_sysvar_address(), false),
    );
    [
        ix_ed25519_erasure_attestation(program_id, job_id, receipt),
        submit_ix,
    ]
}

#[allow(clippy::too_many_arguments)]
pub fn ix_slash_erasure_timeout(
    program_id: &Address,
    challenger: &Address,
    job_id: u64,
    committee: &[[u8; 32]; 3],
    challenger_dregg_ata: &Address,
    treasury_dregg_ata: &Address,
    dregg_mint: &Address,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (job, _) = job_pda(program_id, job_id);

    let mut data = Vec::with_capacity(9);
    data.push(ix::SLASH_ERASURE_TIMEOUT);
    data.extend_from_slice(&job_id.to_le_bytes());
    let mut accounts = vec![
        AccountMeta::new_readonly(*challenger, false),
        AccountMeta::new(cfg, false),
        AccountMeta::new(reg, false),
        AccountMeta::new(job, false),
    ];
    for pk in committee {
        let member = Address::new_from_array(*pk);
        accounts.push(AccountMeta::new(
            operator_bond_pda(program_id, &member).0,
            false,
        ));
        accounts.push(AccountMeta::new(
            operator_vault_pda(program_id, &member).0,
            false,
        ));
    }
    accounts.extend([
        AccountMeta::new(*challenger_dregg_ata, false),
        AccountMeta::new(*treasury_dregg_ata, false),
        AccountMeta::new_readonly(*dregg_mint, false),
        AccountMeta::new_readonly(token_2022_program_address(), false),
    ]);
    Instruction {
        program_id: *program_id,
        accounts,
        data,
    }
}

pub fn ix_slash_from_col_dispute(
    program: &Address,
    job: &dreggference_wire::protocol::PromptJob,
    verdict: &Address,
    challenger: &Address,
    bounty: &Address,
    treasury: &Address,
    mint: &Address,
) -> Instruction {
    if job.is_zero_custodian() {
        let worker = Address::new_from_array(job.gpu_worker);
        return Instruction {
            program_id: *program,
            data: vec![ix::SLASH_FROM_COL_DISPUTE],
            accounts: vec![
                AccountMeta::new_readonly(*challenger, true),
                AccountMeta::new(config_pda(program).0, false),
                AccountMeta::new(registry_pda(program).0, false),
                AccountMeta::new(job_pda(program, job.job_id).0, false),
                AccountMeta::new(operator_bond_pda(program, &worker).0, false),
                AccountMeta::new(operator_vault_pda(program, &worker).0, false),
                AccountMeta::new(*bounty, false),
                AccountMeta::new(*treasury, false),
                AccountMeta::new_readonly(*mint, false),
                AccountMeta::new_readonly(token_2022_program_address(), false),
                AccountMeta::new_readonly(model_pda(program, job.model_id).0, false),
                AccountMeta::new_readonly(*verdict, false),
                AccountMeta::new(Address::new_from_array(job.column_opener), false),
            ],
        };
    }
    let members = job.committee.map(Address::new_from_array);
    let responder = members[0];
    Instruction {
        program_id: *program,
        data: vec![ix::SLASH_FROM_COL_DISPUTE],
        accounts: vec![
            AccountMeta::new_readonly(*challenger, true),
            AccountMeta::new(config_pda(program).0, false),
            AccountMeta::new(registry_pda(program).0, false),
            AccountMeta::new(job_pda(program, job.job_id).0, false),
            AccountMeta::new(operator_bond_pda(program, &responder).0, false),
            AccountMeta::new(operator_vault_pda(program, &responder).0, false),
            AccountMeta::new(*bounty, false),
            AccountMeta::new(*treasury, false),
            AccountMeta::new_readonly(*mint, false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
            AccountMeta::new_readonly(model_pda(program, job.model_id).0, false),
            AccountMeta::new_readonly(*verdict, false),
            AccountMeta::new(operator_bond_pda(program, &members[1]).0, false),
            AccountMeta::new(operator_vault_pda(program, &members[1]).0, false),
            AccountMeta::new(operator_bond_pda(program, &members[2]).0, false),
            AccountMeta::new(operator_vault_pda(program, &members[2]).0, false),
            AccountMeta::new(Address::new_from_array(job.column_opener), false),
        ],
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_dispute_winning_tile(
    program_id: &Address,
    submitter: &Address,
    model_id: u64,
    job_id: u64,
    offender: &Address,
    slash_accounts: Option<(&Address, &Address, &Address)>,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (model, _) = model_pda(program_id, model_id);
    let (job, _) = job_pda(program_id, job_id);
    let (buf, _) = proof_buffer_pda(program_id, job_id, submitter);
    let mut accounts = vec![
        AccountMeta::new_readonly(*submitter, true),
        AccountMeta::new(cfg, false),
        AccountMeta::new(reg, false),
        AccountMeta::new(model, false),
        AccountMeta::new(job, false),
        AccountMeta::new_readonly(buf, false),
    ];
    if let Some((challenger_dregg_ata, treasury_dregg_ata, dregg_mint)) = slash_accounts {
        let (bond, _) = operator_bond_pda(program_id, offender);
        let (vault, _) = operator_vault_pda(program_id, offender);
        accounts.push(AccountMeta::new(bond, false));
        accounts.push(AccountMeta::new(vault, false));
        accounts.push(AccountMeta::new(*challenger_dregg_ata, false));
        accounts.push(AccountMeta::new(*treasury_dregg_ata, false));
        accounts.push(AccountMeta::new_readonly(*dregg_mint, false));
        accounts.push(AccountMeta::new_readonly(
            token_2022_program_address(),
            false,
        ));
    }
    let mut data = Vec::with_capacity(41);
    data.push(ix::DISPUTE_WINNING_TILE);
    data.extend_from_slice(&job_id.to_le_bytes());
    data.extend_from_slice(offender.as_ref());
    Instruction {
        program_id: *program_id,
        accounts,
        data,
    }
}

/// Start a fraud case directly from the committee-attested roots. The challenger
/// creates and signs the case account. Neither the worker nor responder is required.
pub fn ix_open_column_case(
    program: &Address,
    court: &Address,
    job: &dreggference_wire::protocol::PromptJob,
    case: &Address,
    opener: &Address,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new(job_pda(program, job.job_id).0, false),
        AccountMeta::new_readonly(model_pda(program, job.model_id).0, false),
        AccountMeta::new(*case, true),
        AccountMeta::new_readonly(*court, false),
        AccountMeta::new(*opener, true),
        AccountMeta::new_readonly(Address::default(), false),
    ];
    if job.is_zero_custodian() {
        let worker = Address::new_from_array(job.gpu_worker);
        accounts.push(AccountMeta::new(
            operator_bond_pda(program, &worker).0,
            false,
        ));
    } else {
        accounts.extend(committee_bonds(program, &job.committee));
    }
    Instruction {
        program_id: *program,
        data: vec![ix::OPEN_COLUMN_CASE],
        accounts,
    }
}
pub fn ix_release_column_case(
    program: &Address,
    job: &dreggference_wire::protocol::PromptJob,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new(job_pda(program, job.job_id).0, false),
        AccountMeta::new_readonly(Address::new_from_array(job.column_case), false),
        AccountMeta::new(Address::new_from_array(job.user), false),
    ];
    if job.is_zero_custodian() {
        let worker = Address::new_from_array(job.gpu_worker);
        accounts.push(AccountMeta::new(
            operator_bond_pda(program, &worker).0,
            false,
        ));
    } else {
        accounts.extend(committee_bonds(program, &job.committee));
    }
    Instruction {
        program_id: *program,
        data: vec![ix::RELEASE_COLUMN_CASE],
        accounts,
    }
}
pub fn ix_close_job(
    program: &Address,
    user: &Address,
    job_id: u64,
    token: Option<(&Address, &Address, &Address)>,
) -> Instruction {
    let mut ixn = ix_refund_slashed_job(program, user, job_id, token);
    ixn.data = vec![ix::CLOSE_JOB];
    ixn
}

/// Build the Solana native `Ed25519SigVerify` precompile instruction (`364 B`) proving
/// 3-of-3 committee consent over `(program_id, fba_batch, num_orders, book_root, clearing_fee, deadline_slot)`.
pub fn ix_ed25519_fba_freeze_consent(
    program_id: &Address,
    fba_batch: &Address,
    committee: &[[u8; 32]; 3],
    args: &FreezeBondedFbaArgs,
    signatures: &[[u8; 64]; 3],
) -> Instruction {
    let msg = fba_freeze_digest(
        program_id.as_array(),
        fba_batch.as_array(),
        args.num_orders,
        &args.book_root,
        args.clearing_fee,
        args.deadline_slot,
    );
    Instruction {
        program_id: ed25519_program_address(),
        accounts: Vec::new(),
        data: build_ed25519_batch3_ix_data(committee, &msg, signatures),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_freeze_bonded_fba_batch(
    program_id: &Address,
    creator: &Address,
    fba_batch: &Address,
    darkfba_program: &Address,
    committee: &[[u8; 32]; 3],
    args: &FreezeBondedFbaArgs,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (rec, _) = fba_batch_pda(program_id, fba_batch);
    let mut accounts = vec![
        AccountMeta::new(*creator, true),
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new_readonly(reg, false),
        AccountMeta::new(*fba_batch, true),
        AccountMeta::new(rec, false),
        AccountMeta::new_readonly(*darkfba_program, false),
    ];
    accounts.extend(committee_bonds(program_id, committee));
    accounts.push(AccountMeta::new_readonly(
        Address::new_from_array(SLOT_HASHES_ID),
        false,
    ));
    accounts.push(AccountMeta::new_readonly(system_program::ID, false));
    accounts.push(AccountMeta::new_readonly(
        instructions_sysvar_address(),
        false,
    ));
    Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode(),
    }
}

pub fn ix_settle_bonded_fba_batch(
    program_id: &Address,
    fba_batch: &Address,
    committee: &[[u8; 32]; 3],
    builder_treasury: &Address,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (rec, _) = fba_batch_pda(program_id, fba_batch);
    let mut accounts = vec![
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new(rec, false),
        AccountMeta::new_readonly(*fba_batch, false),
    ];
    accounts.extend(committee_bonds(program_id, committee));
    for pk in committee {
        accounts.push(AccountMeta::new(Address::new_from_array(*pk), false));
    }
    accounts.push(AccountMeta::new(*builder_treasury, false));
    Instruction {
        program_id: *program_id,
        accounts,
        data: vec![ix::SETTLE_BONDED_FBA_BATCH],
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_slash_bonded_fba_timeout(
    program_id: &Address,
    challenger: &Address,
    fba_batch: &Address,
    creator: &Address,
    committee: &[[u8; 32]; 3],
    challenger_dregg_ata: &Address,
    treasury_dregg_ata: &Address,
    dregg_mint: &Address,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (rec, _) = fba_batch_pda(program_id, fba_batch);
    let mut accounts = vec![
        AccountMeta::new_readonly(*challenger, true),
        AccountMeta::new(cfg, false),
        AccountMeta::new(reg, false),
        AccountMeta::new(rec, false),
        AccountMeta::new_readonly(*fba_batch, false),
        AccountMeta::new(*creator, false),
    ];
    for pk in committee {
        let m = Address::new_from_array(*pk);
        accounts.push(AccountMeta::new(operator_bond_pda(program_id, &m).0, false));
        accounts.push(AccountMeta::new(
            operator_vault_pda(program_id, &m).0,
            false,
        ));
    }
    accounts.extend([
        AccountMeta::new(*challenger_dregg_ata, false),
        AccountMeta::new(*treasury_dregg_ata, false),
        AccountMeta::new_readonly(*dregg_mint, false),
        AccountMeta::new_readonly(token_2022_program_address(), false),
    ]);
    Instruction {
        program_id: *program_id,
        accounts,
        data: vec![ix::SLASH_BONDED_FBA_TIMEOUT],
    }
}

/// Build `dreggference-darkfba` opcode 5: single-packet Farkas settlement gated on an active
/// `$DREGG`-bonded operator verified directly against `dreggference-program`'s OperatorRegistry.
pub fn ix_darkfba_settle_single_pkt_bonded(
    darkfba_program: &Address,
    dreggference_program: &Address,
    fba_batch: &Address,
    operator: &Address,
    single_pkt_payload_without_opcode: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(1 + single_pkt_payload_without_opcode.len());
    data.push(5);
    data.extend_from_slice(single_pkt_payload_without_opcode);
    Instruction {
        program_id: *darkfba_program,
        accounts: vec![
            AccountMeta::new(*fba_batch, false),
            AccountMeta::new_readonly(*operator, true),
            AccountMeta::new_readonly(operator_bond_pda(dreggference_program, operator).0, false),
            AccountMeta::new_readonly(registry_pda(dreggference_program).0, false),
            AccountMeta::new_readonly(*dreggference_program, false),
        ],
        data,
    }
}

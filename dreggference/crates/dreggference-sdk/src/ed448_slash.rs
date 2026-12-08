// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction builders for on-chain `Ed448` operator identity and chunked `Ed448` fraud
//! slashing (`REGISTER_OPERATOR_NODE_ID`, `OPEN` / `STEP` / `FINALIZE_ED448_FRAUD_SLASH`).
//!
//! `OPEN_ED448_FRAUD_SLASH` consumes the challenger's `ACCEPTED` `ML-DSA-44` job of every
//! statement of the proof, so stage and run those first ([`crate::pq_receipt`]:
//! `ix_open_mldsa_fraud_stmt_job` over [`crate::pq_receipt::fraud_stmt_job_digest`]).

use dreggference_wire::dregg_id::ed448::{Ed448SigningKey, SIGNATURE_LEN};
use dreggference_wire::dregg_id::slash::FraudStatement;
use dreggference_wire::ed448_slash::{
    computational_fraud_digest, equivocation_fraud_digest, host_sha256, ix, pop_job_digest,
    pop_message, OpenEd448CompFaultArgs, OpenEd448FraudArgs, RegisterNodeIdArgs, POP_CONTEXT,
    SEED_ED448_JOB, SEED_NODE_ID, SEED_SLASH_BURN_SINK,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::bond_dispute::opslash_pda;
use crate::pq_receipt::{fraud_stmt_job_digest, mldsa_job_pda};
use crate::{config_pda, operator_bond_pda, operator_vault_pda};
use crate::token_2022_program_address;

/// `[SEED_NODE_ID, operator]`.
pub fn node_id_pda(program: &Address, operator: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_NODE_ID, operator.as_ref()], program)
}

/// `[SEED_ED448_JOB, digest, owner]`: per-owner resumable verification job PDA.
pub fn ed448_job_pda(program: &Address, digest: &[u8; 32], owner: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_ED448_JOB, digest, owner.as_ref()], program)
}

/// `[SEED_SLASH_BURN_SINK]`: unspendable burn sink PDA receiving forfeited challenger bonds.
pub fn slash_burn_sink_pda(program: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_SLASH_BURN_SINK], program)
}

/// PoP job PDA of `operator`'s pending registration (`pop_job_digest` binds `operator`).
pub fn pop_job_pda(program: &Address, operator: &Address) -> Address {
    let digest = pop_job_digest(host_sha256, operator.as_array());
    ed448_job_pda(program, &digest, operator).0
}

/// Replay / job digest of an equivocation proof (the equivocated slot).
pub fn fraud_digest(args: &OpenEd448FraudArgs) -> Option<[u8; 32]> {
    let stmt_a = FraudStatement::from_bytes(&args.stmt_a).ok()?;
    Some(equivocation_fraud_digest(host_sha256, &stmt_a))
}

/// Replay / job digest of a single-signature computational fault proof (`purpose::COMPUTATIONAL_FAULT`).
pub fn comp_fault_digest(args: &OpenEd448CompFaultArgs) -> Option<[u8; 32]> {
    let stmt = FraudStatement::from_bytes(&args.stmt).ok()?;
    Some(computational_fraud_digest(host_sha256, &stmt))
}

/// Build the registration body, signing the proof of possession with `ed448_sk`.
/// `mldsa44_pk_hash` is `SHA-256` of the operator's `ML-DSA-44` receipt key.
pub fn register_node_id_args(
    operator: &Address,
    ed448_sk: &Ed448SigningKey,
    x448_pk: [u8; 56],
    pq_root: [u8; 32],
    mldsa44_pk_hash: [u8; 32],
) -> RegisterNodeIdArgs {
    let msg = pop_message(operator.as_array(), &pq_root, &x448_pk, &mldsa44_pk_hash);
    let sig = ed448_sk
        .sign_ctx(POP_CONTEXT, &msg)
        .expect("POP_CONTEXT is short");
    RegisterNodeIdArgs {
        ed448_pk: ed448_sk.verifying_key().0,
        x448_pk,
        pq_root,
        mldsa44_pk_hash,
        pop_sig: sig.0,
    }
}

pub fn ix_register_operator_node_id(
    program: &Address,
    operator: &Address,
    args: &RegisterNodeIdArgs,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*operator, true),
            AccountMeta::new_readonly(operator_bond_pda(program, operator).0, false),
            AccountMeta::new(node_id_pda(program, operator).0, false),
            AccountMeta::new(pop_job_pda(program, operator), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

pub fn ix_open_ed448_fraud_slash(
    program: &Address,
    challenger: &Address,
    offender: &Address,
    args: &OpenEd448FraudArgs,
) -> Instruction {
    let digest = fraud_digest(args).unwrap_or([0u8; 32]);
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new(operator_bond_pda(program, offender).0, false),
            AccountMeta::new_readonly(node_id_pda(program, offender).0, false),
            AccountMeta::new(ed448_job_pda(program, &digest, challenger).0, false),
            AccountMeta::new_readonly(opslash_pda(program, offender, &digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest(&args.stmt_a), challenger), false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest(&args.stmt_b), challenger), false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

/// Build `OPEN_ED448_FRAUD_SLASH` (`23`) for a single-signature computational fault (`DRGCFLT1`).
pub fn ix_open_ed448_comp_fault_slash(
    program: &Address,
    challenger: &Address,
    offender: &Address,
    args: &OpenEd448CompFaultArgs,
) -> Option<Instruction> {
    let digest = comp_fault_digest(args).unwrap_or([0u8; 32]);
    let data = args.encode_bytes()?;
    Some(Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new(operator_bond_pda(program, offender).0, false),
            AccountMeta::new_readonly(node_id_pda(program, offender).0, false),
            AccountMeta::new(ed448_job_pda(program, &digest, challenger).0, false),
            AccountMeta::new_readonly(opslash_pda(program, offender, &digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest(&args.stmt), challenger), false),
        ],
        data,
    })
}

/// `budget_units = None` uses the program default.
pub fn ix_step_ed448(
    program: &Address,
    cranker: &Address,
    job: &Address,
    budget_units: Option<u16>,
) -> Instruction {
    let mut data = vec![ix::STEP_ED448_FRAUD_SLASH];
    if let Some(b) = budget_units {
        data.extend_from_slice(&b.to_le_bytes());
    }
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*cranker, true),
            AccountMeta::new(*job, false),
        ],
        data,
    }
}

pub fn ix_finalize_node_id(program: &Address, caller: &Address, operator: &Address) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*caller, true),
            AccountMeta::new(pop_job_pda(program, operator), false),
            AccountMeta::new(node_id_pda(program, operator).0, false),
            AccountMeta::new(*operator, false),
        ],
        data: vec![ix::FINALIZE_ED448_FRAUD_SLASH],
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_finalize_ed448_fraud_slash(
    program: &Address,
    caller: &Address,
    challenger: &Address,
    offender: &Address,
    digest: &[u8; 32],
    challenger_dregg: &Address,
    treasury_dregg: &Address,
    dregg_mint: &Address,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*caller, true),
            AccountMeta::new(ed448_job_pda(program, digest, challenger).0, false),
            AccountMeta::new(*challenger, false),
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(operator_bond_pda(program, offender).0, false),
            AccountMeta::new(operator_vault_pda(program, offender).0, false),
            AccountMeta::new(*challenger_dregg, false),
            AccountMeta::new(*treasury_dregg, false),
            AccountMeta::new_readonly(*dregg_mint, false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
            AccountMeta::new(opslash_pda(program, offender, digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(slash_burn_sink_pda(program).0, false),
        ],
        data: vec![ix::FINALIZE_ED448_FRAUD_SLASH],
    }
}

/// Signed statement bytes for [`OpenEd448FraudArgs`].
pub fn signed_statement(
    stmt: &FraudStatement,
    sk: &Ed448SigningKey,
) -> ([u8; FraudStatement::WIRE_LEN], [u8; SIGNATURE_LEN]) {
    (stmt.to_bytes(), stmt.sign(sk).0)
}

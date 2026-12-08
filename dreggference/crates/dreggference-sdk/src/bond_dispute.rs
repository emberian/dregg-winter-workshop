// SPDX-License-Identifier: Apache-2.0 OR MIT
//! PDA derivation and instruction builders for bond-direct `Dispute58` slashing
//! (`OPEN_BOND_DISPUTE`, `SETTLE_BOND_SLASH`, `RELEASE_BOND_DISPUTE`).

use dreggference_wire::receipt::{
    ed25519_ix_data, ix, qauth_message, sha256, stream_attest_message, OpenBondDisputeArgs,
    StreamReceipt, SEED_BONDCASE, SEED_OPSLASH,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::pq_receipt::mldsa_job_pda;
use crate::{
    config_pda, dispute58_program_pda, ed25519_program_address, instructions_sysvar_address,
    model_pda, operator_bond_pda, operator_vault_pda, registry_pda, token_2022_program_address,
};

/// An `Ed25519SigVerify` precompile instruction over `(pubkey, signature, message)` entries.
pub fn ix_ed25519(entries: &[(&[u8; 32], &[u8; 64], &[u8])]) -> Instruction {
    Instruction {
        program_id: ed25519_program_address(),
        accounts: vec![],
        data: ed25519_ix_data(entries),
    }
}

pub fn bond_dispute_record_pda(program: &Address, dispute58_case: &Address) -> Address {
    Address::find_program_address(&[SEED_BONDCASE, dispute58_case.as_ref()], program).0
}

pub fn opslash_pda(program: &Address, worker: &Address, receipt_digest: &[u8; 32]) -> Address {
    Address::find_program_address(&[SEED_OPSLASH, worker.as_ref(), receipt_digest], program).0
}

/// `Ed25519SigVerify` precompile instruction covering BOTH the worker's `StreamReceipt` signature
/// and the client's `QAUTH` signature (`query_root`, `ksk_root`, `min_slot`). Must immediately
/// precede `OPEN_BOND_DISPUTE`.
pub fn ix_stream_receipt_sig(
    receipt: &StreamReceipt,
    worker_sig: &[u8; 64],
    client_pubkey: &[u8; 32],
    min_slot: u64,
    client_qauth_sig: &[u8; 64],
) -> Instruction {
    let attest_msg = stream_attest_message(&receipt.digest(sha256));
    let qauth_msg = qauth_message(
        &receipt.tab,
        receipt.seq,
        &receipt.query_root,
        &receipt.ksk_root,
        min_slot,
        receipt.fee,
    );
    ix_ed25519(&[
        (&receipt.worker, worker_sig, &attest_msg),
        (client_pubkey, client_qauth_sig, &qauth_msg),
    ])
}

/// `OPEN_BOND_DISPUTE`; `challenger`'s `ML-DSA-44` job for this receipt
/// ([`crate::pq_receipt`]) must be `ACCEPTED`.
pub fn ix_open_bond_dispute(
    program: &Address,
    court: &Address,
    challenger: &Address,
    args: &OpenBondDisputeArgs,
) -> Instruction {
    let worker = Address::new_from_array(args.receipt.worker);
    let receipt_digest = args.receipt.digest(sha256);
    let (d58_pda, _) = dispute58_program_pda(court, program, &worker, &receipt_digest, challenger);
    let bondcase = bond_dispute_record_pda(program, &d58_pda);
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(operator_bond_pda(program, &worker).0, false),
            AccountMeta::new_readonly(model_pda(program, args.receipt.model_id).0, false),
            AccountMeta::new(bondcase, false),
            AccountMeta::new(d58_pda, false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new_readonly(*court, false),
            AccountMeta::new_readonly(instructions_sysvar_address(), false),
            AccountMeta::new(mldsa_job_pda(program, &receipt_digest, challenger), false),
        ],
        data: args.encode(),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_settle_bond_slash(
    program: &Address,
    payer: &Address,
    challenger: &Address,
    worker: &Address,
    dispute58_case: &Address,
    receipt_digest: &[u8; 32],
    challenger_dregg: &Address,
    treasury_dregg: &Address,
    dregg_mint: &Address,
) -> Instruction {
    Instruction {
        program_id: *program,
        data: vec![ix::SETTLE_BOND_SLASH],
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(config_pda(program).0, false),
            AccountMeta::new(registry_pda(program).0, false),
            AccountMeta::new(bond_dispute_record_pda(program, dispute58_case), false),
            AccountMeta::new(operator_bond_pda(program, worker).0, false),
            AccountMeta::new(operator_vault_pda(program, worker).0, false),
            AccountMeta::new(*challenger_dregg, false),
            AccountMeta::new(*treasury_dregg, false),
            AccountMeta::new_readonly(*dregg_mint, false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
            AccountMeta::new_readonly(*dispute58_case, false),
            AccountMeta::new(opslash_pda(program, worker, receipt_digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(*challenger, false),
        ],
    }
}

pub fn ix_release_bond_dispute(
    program: &Address,
    challenger: &Address,
    worker: &Address,
    dispute58_case: &Address,
    receipt_digest: &[u8; 32],
) -> Instruction {
    Instruction {
        program_id: *program,
        data: vec![ix::RELEASE_BOND_DISPUTE],
        accounts: vec![
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(bond_dispute_record_pda(program, dispute58_case), false),
            AccountMeta::new_readonly(*dispute58_case, false),
            AccountMeta::new(operator_bond_pda(program, worker).0, false),
            AccountMeta::new(*challenger, false),
            AccountMeta::new_readonly(opslash_pda(program, worker, receipt_digest), false),
        ],
    }
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! PDA derivation and instruction builders for bond-direct `Dispute58` slashing
//! (`OPEN_BOND_DISPUTE`, `SETTLE_BOND_SLASH`, `RELEASE_BOND_DISPUTE`).

use dreggference_wire::receipt::{
    ed25519_ix_data, ix, qauth_message, qauth_message_in, sha256, stream_attest_message,
    stream_attest_message_in, DeploymentDomain, OpenBondDisputeArgs, StreamReceipt, TabPayerProof,
    SEED_BONDCASE, SEED_OPSLASH,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::pq_receipt::mldsa_job_pda;
use crate::ed448_slash::node_id_pda;
use crate::{
    config_pda, dispute58_program_pda, ed25519_program_address, instructions_sysvar_address,
    model_pda, operator_bond_pda, operator_vault_pda, token_2022_program_address,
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

/// Deployment-bound (`v2`) `Ed25519SigVerify` precompile covering both worker `SATTS/v2` and
/// client `QAUTH/v2` signatures.
pub fn ix_stream_receipt_sig_in(
    deployment: &DeploymentDomain,
    receipt: &StreamReceipt,
    worker_sig: &[u8; 64],
    client_pubkey: &[u8; 32],
    min_slot: u64,
    client_qauth_sig: &[u8; 64],
) -> Instruction {
    let attest_msg = stream_attest_message_in(deployment, &receipt.digest_in(sha256, deployment));
    let qauth_msg = qauth_message_in(
        deployment,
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

/// Precompile carrying only the client's `QAUTH` for a `DRGCHN/SRCPT/v2` dispute. The worker's
/// `ML-DSA-44` signature is proved by the accepted job; no worker `Ed25519` entry exists.
pub fn ix_worker_receipt_client_sig(
    args: &OpenBondDisputeArgs,
    client_qauth_sig: &[u8; 64],
) -> Instruction {
    assert!(args.worker_binding.is_some(), "v2 worker receipt binding required");
    let qauth_msg = args.qauth_message();
    ix_ed25519(&[(&args.client_pubkey, client_qauth_sig, &qauth_msg)])
}

/// Deployment-bound (`DRGCHN/SRCPT/v4` + `DRGCHN/QAUTH/v2`) client `QAUTH` precompile.
pub fn ix_worker_receipt_client_sig_in(
    deployment: &DeploymentDomain,
    args: &OpenBondDisputeArgs,
    client_qauth_sig: &[u8; 64],
) -> Instruction {
    assert!(args.worker_binding.is_some(), "v4 worker receipt binding required");
    let qauth_msg = args.qauth_message_in(deployment);
    ix_ed25519(&[(&args.client_pubkey, client_qauth_sig, &qauth_msg)])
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
    let receipt_digest = args.receipt_digest(sha256);
    ix_open_bond_dispute_with_data(
        program,
        court,
        challenger,
        &worker,
        args.receipt.model_id,
        &receipt_digest,
        args.worker_binding.is_some(),
        args.encode(),
    )
}

/// Deployment-bound `OPEN_BOND_DISPUTE` (`cluster_genesis != [0u8; 32]`).
pub fn ix_open_bond_dispute_in(
    program: &Address,
    cluster_genesis: &[u8; 32],
    court: &Address,
    challenger: &Address,
    args: &OpenBondDisputeArgs,
) -> Option<Instruction> {
    let data = args.encode_in(cluster_genesis)?;
    let domain = DeploymentDomain::new(*program.as_array(), *cluster_genesis);
    let worker = Address::new_from_array(args.receipt.worker);
    let receipt_digest = args.receipt_digest_in(sha256, &domain);
    Some(ix_open_bond_dispute_with_data(
        program,
        court,
        challenger,
        &worker,
        args.receipt.model_id,
        &receipt_digest,
        args.worker_binding.is_some(),
        data,
    ))
}

#[allow(clippy::too_many_arguments)]
fn ix_open_bond_dispute_with_data(
    program: &Address,
    court: &Address,
    challenger: &Address,
    worker: &Address,
    model_id: u64,
    receipt_digest: &[u8; 32],
    has_worker_binding: bool,
    data: Vec<u8>,
) -> Instruction {
    let (d58_pda, _) = dispute58_program_pda(court, program, worker, receipt_digest, challenger);
    let bondcase = bond_dispute_record_pda(program, &d58_pda);
    let mut accounts = vec![
        AccountMeta::new(*challenger, true),
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new(operator_bond_pda(program, worker).0, false),
        AccountMeta::new_readonly(model_pda(program, model_id).0, false),
        AccountMeta::new(bondcase, false),
        AccountMeta::new(d58_pda, false),
        AccountMeta::new_readonly(system_program::ID, false),
        AccountMeta::new_readonly(*court, false),
        AccountMeta::new_readonly(instructions_sysvar_address(), false),
        AccountMeta::new(mldsa_job_pda(program, receipt_digest, challenger), false),
    ];
    if has_worker_binding {
        accounts.push(AccountMeta::new_readonly(node_id_pda(program, worker).0, false));
    }
    Instruction {
        program_id: *program,
        accounts,
        data,
    }
}

/// `SETTLE_BOND_SLASH` of a convicted case `challenger` opened. `finder` opens the disputed
/// receipt's `tab` to its payer, who owns `finder_dregg` and is paid the finder share; with
/// `None` the treasury takes the whole slash and `finder_dregg` is not read.
#[allow(clippy::too_many_arguments)]
pub fn ix_settle_bond_slash(
    program: &Address,
    payer: &Address,
    challenger: &Address,
    worker: &Address,
    dispute58_case: &Address,
    receipt_digest: &[u8; 32],
    finder: Option<&TabPayerProof>,
    finder_dregg: &Address,
    treasury_dregg: &Address,
    dregg_mint: &Address,
) -> Instruction {
    let mut data = vec![ix::SETTLE_BOND_SLASH];
    if let Some(finder) = finder {
        data.extend_from_slice(&finder.encode());
    }
    Instruction {
        program_id: *program,
        data,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(bond_dispute_record_pda(program, dispute58_case), false),
            AccountMeta::new(operator_bond_pda(program, worker).0, false),
            AccountMeta::new(operator_vault_pda(program, worker).0, false),
            AccountMeta::new(*finder_dregg, false),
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

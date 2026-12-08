// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction builders for `ML-DSA-44` stream-receipt verification jobs
//! (`OPEN` / `WRITE` / `STEP` / `CLOSE_MLDSA_RECEIPT_JOB`), the gate of `OPEN_BOND_DISPUTE`.

use dreggference_wire::pq_receipt::{ix, PqAttestation, MAX_WRITE_CHUNK, SEED_MLDSA_JOB};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::ed448_slash::node_id_pda;

/// `[SEED_MLDSA_JOB, receipt_digest, owner]`.
pub fn mldsa_job_pda(program: &Address, receipt_digest: &[u8; 32], owner: &Address) -> Address {
    Address::find_program_address(&[SEED_MLDSA_JOB, receipt_digest, owner.as_ref()], program).0
}

pub fn ix_open_mldsa_receipt_job(
    program: &Address,
    owner: &Address,
    operator: &Address,
    receipt_digest: &[u8; 32],
) -> Instruction {
    let mut data = vec![ix::OPEN_MLDSA_RECEIPT_JOB];
    data.extend_from_slice(receipt_digest);
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*owner, true),
            AccountMeta::new_readonly(node_id_pda(program, operator).0, false),
            AccountMeta::new(mldsa_job_pda(program, receipt_digest, owner), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}

/// The `WRITE_MLDSA_RECEIPT_JOB` instructions staging `att` (`pk || signature`), one per transaction.
pub fn ixs_write_mldsa_receipt_job(
    program: &Address,
    owner: &Address,
    receipt_digest: &[u8; 32],
    att: &PqAttestation,
) -> Vec<Instruction> {
    let mut payload = vec![0u8; PqAttestation::LEN];
    att.write(&mut payload);
    let job = mldsa_job_pda(program, receipt_digest, owner);
    payload
        .chunks(MAX_WRITE_CHUNK)
        .enumerate()
        .map(|(i, chunk)| {
            let mut data = vec![ix::WRITE_MLDSA_RECEIPT_JOB];
            data.extend_from_slice(&((i * MAX_WRITE_CHUNK) as u16).to_le_bytes());
            data.extend_from_slice(chunk);
            Instruction {
                program_id: *program,
                accounts: vec![AccountMeta::new_readonly(*owner, true), AccountMeta::new(job, false)],
                data,
            }
        })
        .collect()
}

/// One `STEP_MLDSA_RECEIPT_JOB` running up to `rows` rows (`1..=4`). Permissionless.
pub fn ix_step_mldsa_receipt_job(
    program: &Address,
    owner: &Address,
    operator: &Address,
    receipt_digest: &[u8; 32],
    rows: u8,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(mldsa_job_pda(program, receipt_digest, owner), false),
            AccountMeta::new_readonly(node_id_pda(program, operator).0, false),
        ],
        data: vec![ix::STEP_MLDSA_RECEIPT_JOB, rows],
    }
}

pub fn ix_close_mldsa_receipt_job(program: &Address, owner: &Address, receipt_digest: &[u8; 32]) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*owner, true),
            AccountMeta::new(mldsa_job_pda(program, receipt_digest, owner), false),
        ],
        data: vec![ix::CLOSE_MLDSA_RECEIPT_JOB],
    }
}

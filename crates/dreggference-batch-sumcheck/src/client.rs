// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Host-side Solana instruction builders and deterministic `CreateAccountWithSeed` helpers
//! for `dreggference-batch-sumcheck`.

use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::instruction as system_ix;

use crate::processor::{
    IX_APPEND_CHUNK, IX_CHAIN_SUMCHECK_TO_OLAB, IX_CLOSE_ACCOUNT, IX_INIT_BUFFER,
    IX_INIT_OLAB_STANDALONE, IX_STEP_OLAB, IX_VERIFY_IO_MATRICES, IX_VERIFY_SUMCHECK,
    PBUF_HEADER_LEN,
};
use crate::sumcheck::BatchSumcheckStatement;

/// Maximum raw chunk payload per `IX_APPEND_CHUNK` transaction (fits cleanly inside Solana's `1,232 B` tx MTU!).
pub const MAX_CHUNK_BYTES: usize = 960;

/// Compute deterministic `CreateAccountWithSeed` address (supports up to `10 MiB` in ONE tx!).
pub fn derived_session_address(base: &Address, seed: &str, program_id: &Address) -> Address {
    Address::create_with_seed(base, seed, program_id).expect("valid seed <= 32 bytes")
}

/// Allocate a deterministic derived account of up to `10 MiB` in a single top-level tx!
pub fn ix_create_account_with_seed(
    payer: &Address,
    base: &Address,
    seed: &str,
    lamports: u64,
    space: u64,
    program_id: &Address,
) -> (Address, Instruction) {
    let addr = derived_session_address(base, seed, program_id);
    let ix = system_ix::create_account_with_seed(payer, &addr, base, seed, lamports, space, program_id);
    (addr, ix)
}

/// Set compute unit limit (note: zero heap request needed — program uses `0 B` heap!).
pub fn ix_set_compute_unit_limit(units: u32) -> Instruction {
    ComputeBudgetInstruction::set_compute_unit_limit(units)
}

pub fn ix_init_buffer(
    program_id: &Address,
    buffer: &Address,
    authority: &Address,
    total_len: u32,
) -> Instruction {
    let mut data = Vec::with_capacity(5);
    data.push(IX_INIT_BUFFER);
    data.extend_from_slice(&total_len.to_le_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*buffer, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data,
    }
}

pub fn ix_append_chunk(
    program_id: &Address,
    buffer: &Address,
    authority: &Address,
    offset: u32,
    chunk: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(5 + chunk.len());
    data.push(IX_APPEND_CHUNK);
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(chunk);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*buffer, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data,
    }
}

/// Build `InitBuffer` + chunked `AppendChunk` instructions (`<= 960 B` per tx) for any payload.
pub fn build_upload_ixs(
    program_id: &Address,
    buffer: &Address,
    authority: &Address,
    payload: &[u8],
) -> Vec<Instruction> {
    let mut ixs = Vec::with_capacity(1 + payload.len().div_ceil(MAX_CHUNK_BYTES));
    ixs.push(ix_init_buffer(
        program_id,
        buffer,
        authority,
        payload.len() as u32,
    ));
    let mut offset = 0usize;
    while offset < payload.len() {
        let end = (offset + MAX_CHUNK_BYTES).min(payload.len());
        ixs.push(ix_append_chunk(
            program_id,
            buffer,
            authority,
            offset as u32,
            &payload[offset..end],
        ));
        offset = end;
    }
    ixs
}

pub fn buffer_account_size(payload_len: usize) -> usize {
    PBUF_HEADER_LEN + payload_len
}

pub fn ix_init_olab_standalone(
    program_id: &Address,
    state: &Address,
    proof_buf: &Address,
    authority: &Address,
) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*state, false),
            AccountMeta::new_readonly(*proof_buf, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data: vec![IX_INIT_OLAB_STANDALONE],
    }
}

pub fn ix_step_olab(
    program_id: &Address,
    state: &Address,
    proof_buf: &Address,
    work_budget: u8,
) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*state, false),
            AccountMeta::new_readonly(*proof_buf, false),
        ],
        data: vec![IX_STEP_OLAB, work_budget],
    }
}

pub fn ix_verify_sumcheck_staged(
    program_id: &Address,
    sc_state: &Address,
    proof_buf: &Address,
    authority: &Address,
    stmt: &BatchSumcheckStatement,
) -> Instruction {
    let mut data = Vec::with_capacity(1 + BatchSumcheckStatement::WIRE_LEN);
    data.push(IX_VERIFY_SUMCHECK);
    data.extend_from_slice(&stmt.to_bytes());
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*sc_state, false),
            AccountMeta::new_readonly(*proof_buf, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data,
    }
}

pub fn ix_verify_sumcheck_inline(
    program_id: &Address,
    sc_state: &Address,
    authority: &Address,
    stmt: &BatchSumcheckStatement,
    proof_bytes: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(1 + BatchSumcheckStatement::WIRE_LEN + proof_bytes.len());
    data.push(IX_VERIFY_SUMCHECK);
    data.extend_from_slice(&stmt.to_bytes());
    data.extend_from_slice(proof_bytes);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*sc_state, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data,
    }
}

pub fn ix_verify_io_matrices(
    program_id: &Address,
    sc_state: &Address,
    io_buf: &Address,
) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*sc_state, false),
            AccountMeta::new_readonly(*io_buf, false),
        ],
        data: vec![IX_VERIFY_IO_MATRICES],
    }
}

pub fn ix_chain_sumcheck_to_olab(
    program_id: &Address,
    olab_state: &Address,
    sc_state: &Address,
    proof_buf: &Address,
    authority: &Address,
) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*olab_state, false),
            AccountMeta::new_readonly(*sc_state, false),
            AccountMeta::new_readonly(*proof_buf, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data: vec![IX_CHAIN_SUMCHECK_TO_OLAB],
    }
}

pub fn ix_close_account(
    program_id: &Address,
    target: &Address,
    authority: &Address,
    recipient: &Address,
) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*target, false),
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new(*recipient, false),
        ],
        data: vec![IX_CLOSE_ACCOUNT],
    }
}

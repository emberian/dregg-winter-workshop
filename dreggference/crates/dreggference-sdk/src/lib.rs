// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Client SDK for `dreggference-program` and `dreggference-col-dispute`: PDA derivation,
//! deterministic instruction builders, native loader buffer helpers, and `DRGCHN01` channels.

pub mod channel;

use dreggference_wire::col_dispute::dispute58::{
    op as d58_op, CaseKind, ScaleMode, FINE_STEPS, MAX_COARSE_CHUNKS, PACKED58_SUB16_BYTES,
    SEED_DISPUTE58,
};
use dreggference_wire::col_dispute::PTQ1_BLOCK_BYTES;
use dreggference_wire::protocol::{
    ix, seeds, BondOperatorArgs, DisputeWinningTileArgs, InitConfigArgs, RegisterModelArgs,
    RegisterStreamModelArgs, DREGG_MINT, ED25519_PROGRAM_ID, INSTRUCTIONS_SYSVAR_ID, LOADER_ID,
    TOKEN_2022_PROGRAM_ID, TOKEN_PROGRAM_ID,
};
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

/// Header length of a native `BPFLoaderUpgradeab1e` buffer account before payload bytes.
pub const LOADER_BUFFER_HEADER: usize = 37;
/// Safe chunk size per `BPFLoaderUpgradeab1e::Write` transaction (`<= 1,232 B` MTU).
pub const LOADER_WRITE_CHUNK: usize = 900;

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

pub fn loader_program_address() -> Address {
    Address::new_from_array(LOADER_ID)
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

pub fn program_data_address(program_id: &Address) -> Address {
    Address::find_program_address(&[program_id.as_ref()], &loader_program_address()).0
}

pub fn ix_compute_unit_limit(cu_limit: u32) -> Instruction {
    ComputeBudgetInstruction::set_compute_unit_limit(cu_limit)
}

pub fn ix_compute_unit_price(micro_lamports: u64) -> Instruction {
    ComputeBudgetInstruction::set_compute_unit_price(micro_lamports)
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
            AccountMeta::new_readonly(Address::new_from_array(args.dregg_mint), false),
        ],
        data: args.encode_bytes().to_vec(),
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
        data: args.encode_bytes().to_vec(),
    }
}

pub fn ix_register_stream_model(
    program_id: &Address,
    registrar: &Address,
    args: &RegisterStreamModelArgs,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (model, _) = model_pda(program_id, args.base.model_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*registrar, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(model, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

pub fn ix_dispute_winning_tile(
    program_id: &Address,
    model_id: u64,
    witness: &Address,
    args: &DisputeWinningTileArgs,
) -> Instruction {
    let (model, _) = model_pda(program_id, model_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(model, false),
            AccountMeta::new_readonly(*witness, false),
        ],
        data: args.encode_bytes().to_vec(),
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
        .encode_bytes()
        .to_vec(),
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

// -----------------------------------------------------------------------------------------------
// Native `BPFLoaderUpgradeab1e` Witness Buffer Helpers
// -----------------------------------------------------------------------------------------------

pub fn ix_loader_init_buffer(buffer: &Address, authority: &Address) -> Instruction {
    Instruction {
        program_id: loader_program_address(),
        accounts: vec![
            AccountMeta::new(*buffer, false),
            AccountMeta::new_readonly(*authority, false),
        ],
        data: 0u32.to_le_bytes().to_vec(),
    }
}

pub fn ix_loader_write_buffer(
    buffer: &Address,
    authority: &Address,
    offset: u32,
    bytes: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(16 + bytes.len());
    data.extend_from_slice(&1u32.to_le_bytes());
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    data.extend_from_slice(bytes);
    Instruction {
        program_id: loader_program_address(),
        accounts: vec![
            AccountMeta::new(*buffer, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data,
    }
}

pub fn ix_loader_close_buffer(
    buffer: &Address,
    recipient: &Address,
    authority: &Address,
) -> Instruction {
    Instruction {
        program_id: loader_program_address(),
        accounts: vec![
            AccountMeta::new(*buffer, false),
            AccountMeta::new(*recipient, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data: 5u32.to_le_bytes().to_vec(),
    }
}

// -----------------------------------------------------------------------------------------------
// `dreggference-col-dispute` (`Dispute58` Zero-Heap 2-Round `(Coarse, Fine)` Court) Builders
// -----------------------------------------------------------------------------------------------

/// Canonical `Dispute58` PDA seeded strictly by `(b"dispute58", worker, receipt_digest)` (`1` dispute per receipt).
pub fn dispute58_pda(
    court: &Address,
    worker: &Address,
    receipt_digest: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(&[SEED_DISPUTE58, worker.as_ref(), receipt_digest], court)
}

#[derive(Clone, Debug)]
pub struct D58OpenDisputeArgs {
    pub scale_mode: ScaleMode,
    pub scale_shift_s: i8,
    pub receipt_digest: [u8; 32],
    pub worker: Address,
    pub w_matrix_root: [u8; 32],
    pub h_matrix_root: [u8; 32],
    pub query_root: [u8; 32],
    pub ksk_root: [u8; 32],
    pub y_root: [u8; 32],
    pub b_star_root: [u8; 32],
    pub m_rows: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub case_a_len: u32,
    pub row_t: u32,
    pub col_j: u32,
    pub b_star_val: u64,
    pub b_star_path: Vec<u8>,
}

pub fn ix_d58_open_dispute(
    court: &Address,
    challenger: &Address,
    args: &D58OpenDisputeArgs,
) -> Instruction {
    let (pda, _) = dispute58_pda(court, &args.worker, &args.receipt_digest);
    let mut data = Vec::with_capacity(1 + 291 + args.b_star_path.len());
    data.push(d58_op::OPEN_DISPUTE);
    data.push(1); // has_b_star = 1
    data.push(args.scale_mode as u8);
    data.push(args.scale_shift_s as u8);
    data.extend_from_slice(&args.receipt_digest);
    data.extend_from_slice(args.worker.as_ref());
    data.extend_from_slice(&args.w_matrix_root);
    data.extend_from_slice(&args.h_matrix_root);
    data.extend_from_slice(&args.query_root);
    data.extend_from_slice(&args.ksk_root);
    data.extend_from_slice(&args.y_root);
    data.extend_from_slice(&args.b_star_root);
    data.extend_from_slice(&args.m_rows.to_le_bytes());
    data.extend_from_slice(&args.dim_k.to_le_bytes());
    data.extend_from_slice(&args.dim_n.to_le_bytes());
    data.extend_from_slice(&args.case_a_len.to_le_bytes());
    data.extend_from_slice(&args.row_t.to_le_bytes());
    data.extend_from_slice(&args.col_j.to_le_bytes());
    data.extend_from_slice(&args.b_star_val.to_le_bytes());
    data.extend_from_slice(&args.b_star_path);
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new(pda, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}

pub fn ix_d58_open_bstar(
    court: &Address,
    pda: &Address,
    challenger: &Address,
    row_t: u32,
    col_j: u32,
    b_star_val: u64,
    b_star_path: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(1 + 16 + b_star_path.len());
    data.push(d58_op::OPEN_BSTAR);
    data.extend_from_slice(&row_t.to_le_bytes());
    data.extend_from_slice(&col_j.to_le_bytes());
    data.extend_from_slice(&b_star_val.to_le_bytes());
    data.extend_from_slice(b_star_path);
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*challenger, true),
        ],
        data,
    }
}

pub fn ix_d58_worker_open_y(
    court: &Address,
    pda: &Address,
    worker: &Address,
    y_val: u64,
    y_path: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(1 + 8 + y_path.len());
    data.push(d58_op::WORKER_OPEN_Y);
    data.extend_from_slice(&y_val.to_le_bytes());
    data.extend_from_slice(y_path);
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*worker, true),
        ],
        data,
    }
}

pub fn ix_d58_select_case_b(
    court: &Address,
    pda: &Address,
    challenger: &Address,
    w_col_root: &[u8; 32],
    w_col_path: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(1 + 33 + w_col_path.len());
    data.push(d58_op::SELECT_CASE);
    data.push(CaseKind::CaseBMatmul as u8);
    data.extend_from_slice(w_col_root);
    data.extend_from_slice(w_col_path);
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*challenger, true),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_d58_select_case_a(
    court: &Address,
    pda: &Address,
    challenger: &Address,
    h_col_root: &[u8; 32],
    ksk_row_root: &[u8; 32],
    h_col_path: &[u8],
    ksk_row_path: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(1 + 65 + h_col_path.len() + ksk_row_path.len());
    data.push(d58_op::SELECT_CASE);
    data.push(CaseKind::CaseAPacking as u8);
    data.extend_from_slice(h_col_root);
    data.extend_from_slice(ksk_row_root);
    data.extend_from_slice(h_col_path);
    data.extend_from_slice(ksk_row_path);
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*challenger, true),
        ],
        data,
    }
}

pub fn ix_d58_worker_post_coarse(
    court: &Address,
    pda: &Address,
    worker: &Address,
    coarse_sums: &[u64],
) -> Instruction {
    assert!(
        !coarse_sums.is_empty() && coarse_sums.len() <= MAX_COARSE_CHUNKS,
        "coarse_sums length must be in 1..={MAX_COARSE_CHUNKS}"
    );
    let mut data = Vec::with_capacity(1 + coarse_sums.len() * 8);
    data.push(d58_op::WORKER_POST_COARSE);
    for &v in coarse_sums {
        data.extend_from_slice(&v.to_le_bytes());
    }
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*worker, true),
        ],
        data,
    }
}

pub fn ix_d58_challenger_pick_chunk(
    court: &Address,
    pda: &Address,
    challenger: &Address,
    c_star: u32,
) -> Instruction {
    let mut data = Vec::with_capacity(5);
    data.push(d58_op::CHALLENGER_PICK_CHUNK);
    data.extend_from_slice(&c_star.to_le_bytes());
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*challenger, true),
        ],
        data,
    }
}

pub fn ix_d58_worker_post_fine(
    court: &Address,
    pda: &Address,
    worker: &Address,
    fine_sums: &[u64],
) -> Instruction {
    assert!(
        !fine_sums.is_empty() && fine_sums.len() <= FINE_STEPS,
        "fine_sums length must be in 1..={FINE_STEPS}"
    );
    let mut data = Vec::with_capacity(1 + fine_sums.len() * 8);
    data.push(d58_op::WORKER_POST_FINE);
    for &v in fine_sums {
        data.extend_from_slice(&v.to_le_bytes());
    }
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*worker, true),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_d58_resolve_case_b_step(
    court: &Address,
    pda: &Address,
    challenger: &Address,
    s_local: u8,
    b_packed: &[u8; PACKED58_SUB16_BYTES],
    w_block: &[u8; PTQ1_BLOCK_BYTES],
    w_path: &[u8],
    q_path: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(
        1 + 1 + PACKED58_SUB16_BYTES + PTQ1_BLOCK_BYTES + w_path.len() + q_path.len(),
    );
    data.push(d58_op::RESOLVE_CASE_B_STEP);
    data.push(s_local);
    data.extend_from_slice(b_packed);
    data.extend_from_slice(w_block);
    data.extend_from_slice(w_path);
    data.extend_from_slice(q_path);
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*challenger, true),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_d58_resolve_case_a_step(
    court: &Address,
    pda: &Address,
    challenger: &Address,
    s_local: u8,
    h_packed: &[u8; PACKED58_SUB16_BYTES],
    k_packed: &[u8; PACKED58_SUB16_BYTES],
    h_path: &[u8],
    k_path: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(
        1 + 1 + 2 * PACKED58_SUB16_BYTES + h_path.len() + k_path.len(),
    );
    data.push(d58_op::RESOLVE_CASE_A_STEP);
    data.push(s_local);
    data.extend_from_slice(h_packed);
    data.extend_from_slice(k_packed);
    data.extend_from_slice(h_path);
    data.extend_from_slice(k_path);
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*challenger, true),
        ],
        data,
    }
}

pub fn ix_d58_claim_timeout(court: &Address, pda: &Address, caller: &Address) -> Instruction {
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*pda, false),
            AccountMeta::new_readonly(*caller, true),
        ],
        data: vec![d58_op::CLAIM_TIMEOUT],
    }
}

pub fn ix_d58_close_dispute(
    court: &Address,
    pda: &Address,
    challenger: &Address,
    worker: &Address,
    source_record: Option<&Address>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(*pda, false),
        AccountMeta::new(*challenger, false),
        AccountMeta::new(*worker, false),
    ];
    if let Some(src) = source_record {
        accounts.push(AccountMeta::new_readonly(*src, false));
    }
    Instruction {
        program_id: *court,
        accounts,
        data: vec![d58_op::CLOSE_DISPUTE],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sdk_dispute58_builders_match_2round_coarse_fine_wire_layout() {
        let court = Address::new_from_array([0xAA; 32]);
        let worker = Address::new_from_array([0x11; 32]);
        let challenger = Address::new_from_array([0x22; 32]);
        let digest = [0x33; 32];
        let (pda, _) = dispute58_pda(&court, &worker, &digest);

        let ix_coarse = ix_d58_worker_post_coarse(&court, &pda, &worker, &[10, 20, 30]);
        assert_eq!(ix_coarse.data[0], d58_op::WORKER_POST_COARSE);
        assert_eq!(ix_coarse.data.len(), 1 + 24);

        let ix_pick = ix_d58_challenger_pick_chunk(&court, &pda, &challenger, 2);
        assert_eq!(ix_pick.data[0], d58_op::CHALLENGER_PICK_CHUNK);
        assert_eq!(u32::from_le_bytes(ix_pick.data[1..5].try_into().unwrap()), 2);

        let ix_fine = ix_d58_worker_post_fine(&court, &pda, &worker, &[11, 12]);
        assert_eq!(ix_fine.data[0], d58_op::WORKER_POST_FINE);
        assert_eq!(ix_fine.data.len(), 1 + 16);

        let ix_sel_a = ix_d58_select_case_a(
            &court,
            &pda,
            &challenger,
            &[0x44; 32],
            &[0x55; 32],
            &[0x66; 64],
            &[0x77; 32],
        );
        assert_eq!(ix_sel_a.data[0], d58_op::SELECT_CASE);
        assert_eq!(ix_sel_a.data[1], CaseKind::CaseAPacking as u8);
        assert_eq!(ix_sel_a.data.len(), 1 + 65 + 96);

        let ix_res_a = ix_d58_resolve_case_a_step(
            &court,
            &pda,
            &challenger,
            7,
            &[0x88; PACKED58_SUB16_BYTES],
            &[0x99; PACKED58_SUB16_BYTES],
            &[0x12; 11 * 32],
            &[0x34; 11 * 32],
        );
        assert_eq!(ix_res_a.data[0], d58_op::RESOLVE_CASE_A_STEP);
        assert_eq!(ix_res_a.data[1], 7);
        assert_eq!(ix_res_a.data.len(), 938);
    }
}

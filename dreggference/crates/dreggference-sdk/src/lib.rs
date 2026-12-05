// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Client SDK for `dreggference-program` and `dreggference-col-dispute`: PDA derivation,
//! deterministic instruction builders, native loader buffer helpers, and `DRGCHN01` channels.

pub mod channel;

use dreggference_wire::protocol::{
    ix, seeds, BondOperatorArgs, DisputeWinningTileArgs, InitConfigArgs, RegisterModelArgs,
    DREGG_MINT, ED25519_PROGRAM_ID, INSTRUCTIONS_SYSVAR_ID, LOADER_ID, TOKEN_2022_PROGRAM_ID,
    TOKEN_PROGRAM_ID,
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
// `dreggference-col-dispute` (`PTJ1` / `PTC1`) Instruction Builders
// -----------------------------------------------------------------------------------------------

pub fn ix_col_init_cache(
    court: &Address,
    cache: &Address,
    model_root: &[u8; 32],
    n: u32,
    col_j: u32,
) -> Instruction {
    let mut data = Vec::with_capacity(41);
    data.push(2);
    data.extend_from_slice(model_root);
    data.extend_from_slice(&n.to_le_bytes());
    data.extend_from_slice(&col_j.to_le_bytes());
    Instruction {
        program_id: *court,
        accounts: vec![AccountMeta::new(*cache, true)],
        data,
    }
}

pub fn ix_col_import_tile(
    court: &Address,
    cache: &Address,
    witness: &Address,
    offset: u32,
) -> Instruction {
    let mut data = Vec::with_capacity(5);
    data.push(3);
    data.extend_from_slice(&offset.to_le_bytes());
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*cache, false),
            AccountMeta::new_readonly(*witness, false),
        ],
        data,
    }
}

pub fn ix_col_resolve_cell(
    court: &Address,
    case: &Address,
    cache: &Address,
    witness: &Address,
    offset: u32,
    row_t: u32,
) -> Instruction {
    let mut data = Vec::with_capacity(9);
    data.push(4);
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(&row_t.to_le_bytes());
    Instruction {
        program_id: *court,
        accounts: vec![
            AccountMeta::new(*case, false),
            AccountMeta::new_readonly(*cache, false),
            AccountMeta::new_readonly(*witness, false),
        ],
        data,
    }
}

pub fn ix_col_close(
    court: &Address,
    state: &Address,
    recipient: &Address,
    source_record: Option<&Address>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(*state, true),
        AccountMeta::new(*recipient, false),
    ];
    if let Some(source) = source_record {
        accounts.push(AccountMeta::new_readonly(*source, false));
    }
    Instruction {
        program_id: *court,
        accounts,
        data: vec![5],
    }
}

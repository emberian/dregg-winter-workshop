// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Client SDK instruction builders and PDA helpers for Post-Committee Shielded Dark FBA
//! (`dreggference-darkfba` opcodes `7, 8, 9` and `dreggference-program` `DRGFBA02` opcodes `38..=42`).

use dreggference_wire::protocol::SLOT_HASHES_ID;
use dreggference_wire::shielded_fba::{
    ix as sfba, FreezeShieldedFbaArgs, SEED_SHIELDED_FBA, SHIELDED_FBA_VK_SIZE,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::{config_pda, operator_bond_pda as operator_pda, operator_vault_pda, registry_pda};

/// Derive the `DRGFBA02` `ShieldedFbaBatchRecord` PDA for `fba_batch`.
pub fn shielded_fba_batch_pda(program_id: &Address, fba_batch: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_SHIELDED_FBA, fba_batch.as_ref()], program_id)
}

/// Build the 2-transaction chunked `dreggference-darkfba` opcode 9 (`INIT_SHIELDED_VK`) upload
/// sequence for a `1,832 B` `FBVK` BLS12-381 `LegoGroth16` verification key account.
pub fn ixs_darkfba_init_shielded_vk(
    darkfba_program: &Address,
    vk_account: &Address,
    vk_bytes: &[u8],
) -> Vec<Instruction> {
    assert_eq!(vk_bytes.len(), SHIELDED_FBA_VK_SIZE);
    let body = &vk_bytes[4..];
    const CHUNK: usize = 950;
    let total_chunks = body.len().div_ceil(CHUNK);
    let mut out = Vec::with_capacity(total_chunks);
    for (idx, chunk) in body.chunks(CHUNK).enumerate() {
        let offset = (4 + idx * CHUNK) as u16;
        let finalize = u8::from(idx + 1 == total_chunks);
        let mut data = Vec::with_capacity(1 + 2 + 1 + chunk.len());
        data.push(9u8);
        data.extend_from_slice(&offset.to_le_bytes());
        data.push(finalize);
        data.extend_from_slice(chunk);
        out.push(Instruction {
            program_id: *darkfba_program,
            accounts: vec![AccountMeta::new(*vk_account, true)],
            data,
        });
    }
    out
}

/// Build unbonded `dreggference-darkfba` opcode 8 (`FREEZE_SHIELDED_BATCH`, `133 B`).
pub fn ix_darkfba_freeze_shielded(
    darkfba_program: &Address,
    fba_batch: &Address,
    vk_account: &Address,
    num_orders: u16,
    c_book: &[u8; 48],
    admission_root: &[u8; 32],
) -> Instruction {
    let mut data = Vec::with_capacity(83);
    data.push(8u8);
    data.extend_from_slice(&num_orders.to_le_bytes());
    data.extend_from_slice(c_book);
    data.extend_from_slice(admission_root);
    Instruction {
        program_id: *darkfba_program,
        accounts: vec![
            AccountMeta::new(*fba_batch, true),
            AccountMeta::new_readonly(*vk_account, false),
        ],
        data,
    }
}

/// Build unbonded `dreggference-darkfba` opcode 7 (`SETTLE_SHIELDED_LEGOGROTH16`, `207 B` data).
pub fn ix_darkfba_settle_shielded(
    darkfba_program: &Address,
    fba_batch: &Address,
    vk_account: &Address,
    settle_ix_data: &[u8],
) -> Instruction {
    Instruction {
        program_id: *darkfba_program,
        accounts: vec![
            AccountMeta::new(*fba_batch, false),
            AccountMeta::new_readonly(*vk_account, false),
        ],
        data: settle_ix_data.to_vec(),
    }
}

/// Build `$DREGG`-bonded `dreggference-darkfba` opcode 7 (`SETTLE_SHIELDED_LEGOGROTH16`, `198 B`
/// `FBA2`, gated on an active bonded custodian in `OperatorRegistry`).
pub fn ix_darkfba_settle_shielded_bonded(
    darkfba_program: &Address,
    bond_program: &Address,
    fba_batch: &Address,
    vk_account: &Address,
    operator: &Address,
    settle_ix_data: &[u8],
) -> Instruction {
    let (op_bond, _) = operator_pda(bond_program, operator);
    let (reg, _) = registry_pda(bond_program);
    Instruction {
        program_id: *darkfba_program,
        accounts: vec![
            AccountMeta::new(*fba_batch, false),
            AccountMeta::new_readonly(*vk_account, false),
            AccountMeta::new_readonly(*operator, true),
            AccountMeta::new_readonly(op_bond, false),
            AccountMeta::new_readonly(reg, false),
            AccountMeta::new_readonly(*bond_program, false),
        ],
        data: settle_ix_data.to_vec(),
    }
}

/// Build `dreggference-program` opcode 38 (`FREEZE_SHIELDED_FBA_BATCH`, `DRGFBA02` + CPI `FBA2`).
#[allow(clippy::too_many_arguments)]
pub fn ix_freeze_shielded_fba_batch(
    program_id: &Address,
    creator: &Address,
    fba_batch: &Address,
    vk_account: &Address,
    darkfba_program: &Address,
    args: &FreezeShieldedFbaArgs,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (rec, _) = shielded_fba_batch_pda(program_id, fba_batch);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*creator, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new_readonly(reg, false),
            AccountMeta::new(*fba_batch, true),
            AccountMeta::new(rec, false),
            AccountMeta::new_readonly(*vk_account, false),
            AccountMeta::new_readonly(*darkfba_program, false),
            AccountMeta::new_readonly(Address::new_from_array(SLOT_HASHES_ID), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode(),
    }
}

/// Build `dreggference-program` opcode 39 (`CONSENT_SHIELDED_FBA_BATCH`) for `1..=N_c` custodians.
pub fn ix_consent_shielded_fba_batch(
    program_id: &Address,
    fba_batch: &Address,
    custodians: &[Address],
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (rec, _) = shielded_fba_batch_pda(program_id, fba_batch);
    let mut accounts = Vec::with_capacity(2 + 2 * custodians.len());
    accounts.push(AccountMeta::new_readonly(cfg, false));
    accounts.push(AccountMeta::new(rec, false));
    for cust in custodians {
        let (bond, _) = operator_pda(program_id, cust);
        accounts.push(AccountMeta::new_readonly(*cust, true));
        accounts.push(AccountMeta::new(bond, false));
    }
    Instruction {
        program_id: *program_id,
        accounts,
        data: vec![sfba::CONSENT_SHIELDED_FBA_BATCH],
    }
}

/// Build `dreggference-program` opcode 40 (`SETTLE_SHIELDED_FBA_BATCH`) releasing all `N_c` bonds
/// and distributing clearing fees (`85% / N_c` + `15%` treasury) in 1 single transaction!
pub fn ix_settle_shielded_fba_batch(
    program_id: &Address,
    fba_batch: &Address,
    treasury: &Address,
    committee: &[Address],
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (rec, _) = shielded_fba_batch_pda(program_id, fba_batch);
    let mut accounts = Vec::with_capacity(4 + 2 * committee.len());
    accounts.push(AccountMeta::new_readonly(cfg, false));
    accounts.push(AccountMeta::new(rec, false));
    accounts.push(AccountMeta::new_readonly(*fba_batch, false));
    accounts.push(AccountMeta::new(*treasury, false));
    for cust in committee {
        let (bond, _) = operator_pda(program_id, cust);
        accounts.push(AccountMeta::new(bond, false));
    }
    for cust in committee {
        accounts.push(AccountMeta::new(*cust, false));
    }
    Instruction {
        program_id: *program_id,
        accounts,
        data: vec![sfba::SETTLE_SHIELDED_FBA_BATCH],
    }
}

/// Build `dreggference-program` opcode 41 (`POST_SHIELDED_ABORT_COMMIT`) for Ferreira identifiable abort.
pub fn ix_post_shielded_abort_commit(
    program_id: &Address,
    custodian: &Address,
    fba_batch: &Address,
    commit_hash: &[u8; 32],
) -> Instruction {
    let (rec, _) = shielded_fba_batch_pda(program_id, fba_batch);
    let mut data = Vec::with_capacity(33);
    data.push(sfba::POST_SHIELDED_ABORT_COMMIT);
    data.extend_from_slice(commit_hash);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*custodian, true),
            AccountMeta::new(rec, false),
        ],
        data,
    }
}

/// Build `dreggference-program` opcode 42 (`SLASH_SHIELDED_FBA_ABORT`) resolving one committee slot.
#[allow(clippy::too_many_arguments)]
pub fn ix_slash_shielded_fba_abort(
    program_id: &Address,
    caller: &Address,
    fba_batch: &Address,
    creator: &Address,
    target_custodian: &Address,
    party_idx: u8,
    treasury_token: &Address,
    caller_token: &Address,
    dregg_mint: &Address,
    token_program: &Address,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (reg, _) = registry_pda(program_id);
    let (rec, _) = shielded_fba_batch_pda(program_id, fba_batch);
    let (bond, _) = operator_pda(program_id, target_custodian);
    let (vault, _) = operator_vault_pda(program_id, target_custodian);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*caller, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(reg, false),
            AccountMeta::new(rec, false),
            AccountMeta::new_readonly(*fba_batch, false),
            AccountMeta::new(*creator, false),
            AccountMeta::new(bond, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(*treasury_token, false),
            AccountMeta::new(*caller_token, false),
            AccountMeta::new_readonly(*dregg_mint, false),
            AccountMeta::new_readonly(*token_program, false),
        ],
        data: vec![sfba::SLASH_SHIELDED_FBA_ABORT, party_idx],
    }
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Client SDK for `dreggference-program` and `dreggference-col-dispute`: PDA derivation,
//! deterministic instruction builders, native loader buffer helpers, `DRGTAB01` post-quantum
//! `Tab` escrows in SOL / Token-2022 `$DREGG` / SPL ([`pq_tab`]) and their anonymous-pool opening
//! ([`pool_tab`]), bond-direct `Dispute58` slashing ([`bond_dispute`]), and chunked on-chain
//! `Ed448` operator identity / fraud slashing ([`ed448_slash`]).

pub mod bond_dispute;
pub mod ed448_slash;
pub mod pool_tab;
pub mod pq_receipt;
pub mod pq_tab;
pub use pool_tab::ix_open_anon_pool_tab;

use dreggference_wire::anon_pool::{
    encode_qsag_spend_atomic_1tx, AppendPoolAttestersArgs, DepositAnonPoolLeafArgs,
    InitAnonPoolArgs, RotatePoolAttesterArgs, APPEND_POOL_ATTESTERS_MAX_ATTESTERS,
    DEPOSIT_MODE_DIRECT_SIGNER, DEPOSIT_MODE_QSAG_ATOMIC_1TX, INIT_ANON_POOL_MAX_ATTESTERS,
    POOL_ATTESTER_ENTRY_BYTES, QSAG_EV80_SPEND_IX_BYTES, SEED_ANON_POOL, SEED_ANON_POOL_VAULT,
    SEED_POOL_NULLIFIER,
};
use dreggference_wire::col_dispute::dispute58::host::sha256v;
use dreggference_wire::col_dispute::dispute58::{
    encode_open_ed25519_compact_ix, encode_open_ed25519_inline_ix, op as d58_op,
    open_statement_body, open_statement_message, standalone_open_seed_digest, CaseKind, ScaleMode,
    FINE_STEPS, MAX_COARSE_CHUNKS, OPEN_STMT_BODY_LEN, OPEN_STMT_MSG_LEN, PACKED58_SUB16_BYTES,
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

/// Canonical `DRGPOOL2` anonymous Merkle pool PDA: `[b"anonpool", pool_id]`.
pub fn anon_pool_pda(program_id: &Address, pool_id: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_ANON_POOL, pool_id], program_id)
}

/// Canonical `DRGPVLT2` anonymous pool SOL vault PDA: `[b"anonpool_vault", pool_id]`.
pub fn anon_pool_vault_pda(program_id: &Address, pool_id: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_ANON_POOL_VAULT, pool_id], program_id)
}

/// Canonical `DRGPNUL1` pool-scoped spent nullifier guard PDA: `[b"poolnull", pool_id, nullifier]`.
pub fn pool_nullifier_pda(
    program_id: &Address,
    pool_id: &[u8; 32],
    nullifier: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(&[SEED_POOL_NULLIFIER, pool_id, nullifier], program_id)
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
// `DRGPOOL2` Anonymous Merkle Pool & `qsag` `SPEND_ATOMIC_1TX` Instruction Builders
// -----------------------------------------------------------------------------------------------

/// `INIT_ANON_POOL` (opcode `17`) creating `[b"anonpool", pool_id]` (`DRGPOOL2`) and
/// `[b"anonpool_vault", pool_id]` (`DRGPVLT3`, the `(k, M, max_per_vendor)` attester roster) with
/// `depth in 1..=20` and fixed `denomination`, followed by as many `APPEND_POOL_ATTESTERS` as the
/// roster needs. `args.attesters` is the whole packed roster; INIT carries the first
/// [`INIT_ANON_POOL_MAX_ATTESTERS`] entries and each append up to
/// [`APPEND_POOL_ATTESTERS_MAX_ATTESTERS`], so every instruction fits its own `1,232 B`
/// transaction. Send them in order; the pool takes deposits once the last one lands.
pub fn ixs_init_anon_pool(
    program_id: &Address,
    authority: &Address,
    args: &InitAnonPoolArgs<'_>,
) -> Vec<Instruction> {
    let (cfg, _) = config_pda(program_id);
    let (pool, _) = anon_pool_pda(program_id, &args.pool_id);
    let (vault, _) = anon_pool_vault_pda(program_id, &args.pool_id);
    let first = args
        .attesters
        .len()
        .min(INIT_ANON_POOL_MAX_ATTESTERS * POOL_ATTESTER_ENTRY_BYTES);
    let init = InitAnonPoolArgs {
        attesters: &args.attesters[..first],
        ..*args
    };
    let mut out = vec![Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*authority, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(pool, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: init.encode_vec(),
    }];
    out.extend(
        args.attesters[first..]
            .chunks(APPEND_POOL_ATTESTERS_MAX_ATTESTERS * POOL_ATTESTER_ENTRY_BYTES)
            .map(|chunk| ix_append_pool_attesters(program_id, authority, &args.pool_id, chunk)),
    );
    out
}

/// `APPEND_POOL_ATTESTERS` (opcode `20`): append packed `pubkey || vendor` entries to the
/// incomplete roster of `[b"anonpool_vault", pool_id]` (config authority only).
pub fn ix_append_pool_attesters(
    program_id: &Address,
    authority: &Address,
    pool_id: &[u8; 32],
    entries: &[u8],
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (vault, _) = anon_pool_vault_pda(program_id, pool_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(vault, false),
        ],
        data: AppendPoolAttestersArgs {
            pool_id: *pool_id,
            attesters: entries,
        }
        .encode_vec(),
    }
}

/// `ROTATE_POOL_ATTESTER` (opcode `21`): replace one pinned attester in a complete
/// `[b"anonpool_vault", pool_id]` roster (config authority only), preserving strict Ed25519
/// validity, uniqueness, and multi-vendor liveness.
pub fn ix_rotate_pool_attester(
    program_id: &Address,
    authority: &Address,
    args: &RotatePoolAttesterArgs,
) -> Instruction {
    let (cfg, _) = config_pda(program_id);
    let (vault, _) = anon_pool_vault_pda(program_id, &args.pool_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(vault, false),
        ],
        data: args.encode(),
    }
}

/// `DEPOSIT_ANON_POOL_LEAF` (opcode `18`, direct signer SOL transfer): transfers `denomination`
/// lamports from `depositor` into `[b"anonpool_vault", pool_id]` and inserts `id_leaf`.
pub fn ix_deposit_anon_pool_leaf(
    program_id: &Address,
    depositor: &Address,
    pool_id: &[u8; 32],
    id_leaf: [u8; 32],
) -> Instruction {
    let (pool, _) = anon_pool_pda(program_id, pool_id);
    let (vault, _) = anon_pool_vault_pda(program_id, pool_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*depositor, true),
            AccountMeta::new(pool, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: DepositAnonPoolLeafArgs {
            funding_mode: DEPOSIT_MODE_DIRECT_SIGNER,
            id_leaf,
        }
        .encode_bytes()
        .to_vec(),
    }
}

/// `DEPOSIT_ANON_POOL_LEAF` (opcode `18`, atomic `qsag` `SPEND_ATOMIC_1TX` co-execution): must
/// immediately follow [`ix_qsag_spend_atomic_1tx`] funding `[b"anonpool_vault", pool_id]` in the
/// same Solana transaction.
pub fn ix_deposit_anon_pool_leaf_qsag_1tx(
    program_id: &Address,
    pool_id: &[u8; 32],
    qsag_program_id: &Address,
    qsag_vault: &Address,
    id_leaf: [u8; 32],
) -> Instruction {
    let (pool, _) = anon_pool_pda(program_id, pool_id);
    let (vault, _) = anon_pool_vault_pda(program_id, pool_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(pool, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(*qsag_vault, false),
            AccountMeta::new_readonly(*qsag_program_id, false),
            AccountMeta::new_readonly(instructions_sysvar_address(), false),
        ],
        data: DepositAnonPoolLeafArgs {
            funding_mode: DEPOSIT_MODE_QSAG_ATOMIC_1TX,
            id_leaf,
        }
        .encode_bytes()
        .to_vec(),
    }
}

/// Build the `qsag` `PQVAULT2` `SPEND_ATOMIC_1TX` instruction (`Ev80-1TX` 877 B or `Cat1-1TX` 705 B)
/// transferring `amount` lamports from `qsag_vault` to `recipient` (e.g. [`anon_pool_vault_pda`]).
pub fn ix_qsag_spend_atomic_1tx(
    qsag_program_id: &Address,
    qsag_vault: &Address,
    recipient: &Address,
    profile: u8,
    amount: u64,
    jorts_sig: &[u8],
) -> Option<Instruction> {
    let mut buf = [0u8; QSAG_EV80_SPEND_IX_BYTES];
    let n = encode_qsag_spend_atomic_1tx(profile, amount, jorts_sig, &mut buf)?;
    Some(Instruction {
        program_id: *qsag_program_id,
        accounts: vec![
            AccountMeta::new(*qsag_vault, false),
            AccountMeta::new(*recipient, false),
        ],
        data: buf[..n].to_vec(),
    })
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

/// Standalone `Dispute58` PDA seeded by `(b"dispute58", worker, sha256(open_statement_body))`
/// (`OP_OPEN_DISPUTE`). Callers with [`D58OpenDisputeArgs`] should prefer [`d58_standalone_pda`].
pub fn dispute58_pda(
    court: &Address,
    worker: &Address,
    statement_seed: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(&[SEED_DISPUTE58, worker.as_ref(), statement_seed], court)
}

/// Derive the canonical standalone `Dispute58` PDA for `args`:
/// `(b"dispute58", args.worker, SHA-256(open_statement_body(args)))`.
pub fn d58_standalone_pda(court: &Address, args: &D58OpenDisputeArgs) -> (Address, u8) {
    let body = d58_open_statement_body(args);
    let seed = standalone_open_seed_digest(sha256v, &body);
    dispute58_pda(court, &args.worker, &seed)
}

/// Program-namespaced, challenger-isolated `Dispute58` CPI PDA for `OP_OPEN_FROM_PROGRAM`
/// (`OPEN_BOND_DISPUTE` and `DISPUTE_CHANNEL_PROJECTION`):
/// `(b"dispute58", source_program, worker, receipt_digest, challenger)`.
pub fn dispute58_program_pda(
    court: &Address,
    source_program: &Address,
    worker: &Address,
    receipt_digest: &[u8; 32],
    challenger: &Address,
) -> (Address, u8) {
    Address::find_program_address(
        &[
            SEED_DISPUTE58,
            source_program.as_ref(),
            worker.as_ref(),
            receipt_digest,
            challenger.as_ref(),
        ],
        court,
    )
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

/// Canonical `274 B` standalone `OP_OPEN_DISPUTE` statement body signed by the worker.
pub fn d58_open_statement_body(args: &D58OpenDisputeArgs) -> [u8; OPEN_STMT_BODY_LEN] {
    open_statement_body(
        args.scale_mode,
        args.scale_shift_s,
        &args.receipt_digest,
        args.worker.as_array(),
        &args.w_matrix_root,
        &args.h_matrix_root,
        &args.query_root,
        &args.ksk_root,
        &args.y_root,
        &args.b_star_root,
        args.m_rows,
        args.dim_k,
        args.dim_n,
        args.case_a_len,
    )
}

/// Canonical `41 B` standalone `OP_OPEN_DISPUTE` message
/// (`b"DRGD58OP1" || SHA-256(b"DRGD58OP1" || court_program_id || open_body)`) signed by
/// `args.worker`'s Solana Ed25519 key to authenticate court deployment, roots, `scale_mode`, and dims.
pub fn d58_open_statement_message(
    court: &Address,
    args: &D58OpenDisputeArgs,
) -> [u8; OPEN_STMT_MSG_LEN] {
    let body = d58_open_statement_body(args);
    open_statement_message(sha256v, court.as_array(), &body)
}

/// Compact (`121 B`) `Ed25519SigVerify` precompile instruction that must immediately precede
/// [`ix_d58_open_dispute`] (placed at `open_ix_index`, typically `1`). References `args.worker`
/// inside the companion `OP_OPEN_DISPUTE` instruction at byte offset `36`.
pub fn ix_d58_open_statement_sig(
    court: &Address,
    args: &D58OpenDisputeArgs,
    worker_sig: &[u8; 64],
    open_ix_index: u16,
) -> Instruction {
    let msg = d58_open_statement_message(court, args);
    Instruction {
        program_id: ed25519_program_address(),
        accounts: Vec::new(),
        data: encode_open_ed25519_compact_ix(worker_sig, &msg, open_ix_index).to_vec(),
    }
}

/// Self-contained (`153 B`) `Ed25519SigVerify` precompile instruction covering
/// [`d58_open_statement_message`], with `args.worker` inline.
pub fn ix_d58_open_statement_sig_inline(
    court: &Address,
    args: &D58OpenDisputeArgs,
    worker_sig: &[u8; 64],
) -> Instruction {
    let msg = d58_open_statement_message(court, args);
    Instruction {
        program_id: ed25519_program_address(),
        accounts: Vec::new(),
        data: encode_open_ed25519_inline_ix(args.worker.as_array(), worker_sig, &msg).to_vec(),
    }
}

pub fn ix_d58_open_dispute(
    court: &Address,
    challenger: &Address,
    args: &D58OpenDisputeArgs,
) -> Instruction {
    let (pda, _) = d58_standalone_pda(court, args);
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
            AccountMeta::new_readonly(instructions_sysvar_address(), false),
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
    let mut data =
        Vec::with_capacity(1 + 1 + 2 * PACKED58_SUB16_BYTES + h_path.len() + k_path.len());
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

        let open_args = D58OpenDisputeArgs {
            scale_mode: ScaleMode::ColMaxNorm7Int,
            scale_shift_s: 0,
            receipt_digest: digest,
            worker,
            w_matrix_root: [0x12; 32],
            h_matrix_root: [0x34; 32],
            query_root: [0x56; 32],
            ksk_root: [0x78; 32],
            y_root: [0x9A; 32],
            b_star_root: [0xBC; 32],
            m_rows: 4,
            dim_k: 256,
            dim_n: 128,
            case_a_len: 1024,
            row_t: 1,
            col_j: 2,
            b_star_val: 42,
            b_star_path: vec![0xDE; 9 * 32],
        };
        let open_ix = ix_d58_open_dispute(&court, &challenger, &open_args);
        let (pda, _) = d58_standalone_pda(&court, &open_args);
        assert_eq!(open_ix.accounts.len(), 4);
        assert_eq!(open_ix.accounts[1].pubkey, pda);
        assert_eq!(open_ix.accounts[3].pubkey, instructions_sysvar_address());
        assert_eq!(&open_ix.data[36..68], worker.as_ref());
        let mut fake_sig = [0x44; 64];
        fake_sig[63] = 0x01;
        let compact_ed = ix_d58_open_statement_sig(&court, &open_args, &fake_sig, 1);
        assert_eq!(compact_ed.program_id, ed25519_program_address());
        assert_eq!(compact_ed.data.len(), dreggference_wire::col_dispute::dispute58::ED25519_OPEN_COMPACT_IX_LEN);
        let inline_ed = ix_d58_open_statement_sig_inline(&court, &open_args, &fake_sig);
        assert_eq!(inline_ed.data.len(), dreggference_wire::col_dispute::dispute58::ED25519_OPEN_INLINE_IX_LEN);

        let ix_coarse = ix_d58_worker_post_coarse(&court, &pda, &worker, &[10, 20, 30]);
        assert_eq!(ix_coarse.data[0], d58_op::WORKER_POST_COARSE);
        assert_eq!(ix_coarse.data.len(), 1 + 24);

        let ix_pick = ix_d58_challenger_pick_chunk(&court, &pda, &challenger, 2);
        assert_eq!(ix_pick.data[0], d58_op::CHALLENGER_PICK_CHUNK);
        assert_eq!(
            u32::from_le_bytes(ix_pick.data[1..5].try_into().unwrap()),
            2
        );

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

    #[test]
    fn sdk_anon_pool_pdas_and_instruction_builders_match_onchain_wire_layout() {
        use dreggference_wire::anon_pool::{
            decode_qsag_spend_atomic_1tx, spend_ticket_nonce, verified_open_attestation_len,
            AnonPoolError, OpenAnonPoolTabArgs, PoolOpenClaim, PoolQuorumPolicy,
            ANON_POOL_DEPTH, POOL_ATTEST_K_MAX, QSAG_CAT1_SIG_BYTES, QSAG_EV80_SIG_BYTES,
            QSAG_PROFILE_CAT1_1TX, QSAG_PROFILE_EV80_1TX,
        };
        use dreggference_wire::protocol::NATIVE_SOL_MINT;

        let program_id = Address::new_from_array([0xA1; 32]);
        let qsag_program = Address::new_from_array([0xB2; 32]);
        let authority = Address::new_from_array([0x11; 32]);
        let depositor = Address::new_from_array([0x33; 32]);
        let relayer = Address::new_from_array([0x44; 32]);
        let worker = Address::new_from_array([0x55; 32]);
        let qsag_vault = Address::new_from_array([0x66; 32]);
        let pool_id = [0x77u8; 32];
        let denom = 100_000_000u64;

        // 1. PDA parity checks.
        let (pool, _) = anon_pool_pda(&program_id, &pool_id);
        let (vault, _) = anon_pool_vault_pda(&program_id, &pool_id);
        let nullifier = [0x88u8; 32];
        let (null_pda, _) = pool_nullifier_pda(&program_id, &pool_id, &nullifier);
        assert_eq!(
            pool,
            Address::find_program_address(&[SEED_ANON_POOL, &pool_id], &program_id).0
        );
        assert_eq!(
            vault,
            Address::find_program_address(&[SEED_ANON_POOL_VAULT, &pool_id], &program_id).0
        );
        assert_eq!(
            null_pda,
            Address::find_program_address(
                &[SEED_POOL_NULLIFIER, &pool_id, &nullifier],
                &program_id
            )
            .0
        );

        // 2. INIT_ANON_POOL + APPEND_POOL_ATTESTERS builders: a 32-entry roster is one INIT
        //    with 24 entries and one append with 8, each in its own <= 1,232 B transaction.
        let roster: Vec<u8> = (0..32u8)
            .flat_map(|i| [[0x80 + i; 32].as_slice(), &[i % 4 + 1]].concat())
            .collect();
        let init_args = InitAnonPoolArgs {
            pool_id,
            payment_mint: NATIVE_SOL_MINT,
            denomination: denom,
            qsag_vault: qsag_vault.to_bytes(),
            depth: ANON_POOL_DEPTH as u8,
            policy: PoolQuorumPolicy {
                threshold_k: 5,
                num_attesters: 32,
                max_per_vendor: 2,
            },
            attesters: &roster,
        };
        let ixs_init = ixs_init_anon_pool(&program_id, &authority, &init_args);
        assert_eq!(ixs_init.len(), 2);
        let ix_init = &ixs_init[0];
        assert_eq!(ix_init.data[0], ix::INIT_ANON_POOL);
        assert_eq!(
            InitAnonPoolArgs::decode(&ix_init.data[1..]),
            Some(InitAnonPoolArgs {
                attesters: &roster[..24 * 33],
                ..init_args
            })
        );
        assert_eq!(tx_bytes_legacy(&[ix_init.clone()], &authority), 1_204);
        assert_eq!(ixs_init[1].data[0], ix::APPEND_POOL_ATTESTERS);
        assert_eq!(
            AppendPoolAttestersArgs::decode(&ixs_init[1].data[1..]),
            Some(AppendPoolAttestersArgs {
                pool_id,
                attesters: &roster[24 * 33..],
            })
        );
        assert_eq!(
            ixs_init[1].accounts[0],
            AccountMeta::new_readonly(authority, true)
        );
        assert_eq!(ixs_init[1].accounts[2], AccountMeta::new(vault, false));
        // The per-transaction entry caps are the largest that fit the packet.
        let max_append =
            ix_append_pool_attesters(&program_id, &authority, &pool_id, &[7u8; 29 * 33]);
        assert_eq!(tx_bytes_legacy(&[max_append], &authority), 1_227);
        let over_append =
            ix_append_pool_attesters(&program_id, &authority, &pool_id, &[7u8; 30 * 33]);
        assert!(tx_bytes_legacy(&[over_append], &authority) > 1_232);
        let over_init = InitAnonPoolArgs {
            attesters: &[7u8; 25 * 33],
            ..init_args
        };
        let over_init_ix = Instruction {
            data: over_init.encode_vec(),
            ..ix_init.clone()
        };
        assert!(tx_bytes_legacy(&[over_init_ix], &authority) > 1_232);
        let ix_init = ix_init.clone();
        assert_eq!(ix_init.accounts.len(), 5);
        assert_eq!(ix_init.accounts[0], AccountMeta::new(authority, true));
        assert_eq!(ix_init.accounts[2], AccountMeta::new(pool, false));
        assert_eq!(ix_init.accounts[3], AccountMeta::new(vault, false));
        assert_eq!(
            ix_init.accounts[4],
            AccountMeta::new_readonly(system_program::ID, false)
        );

        // 3. DEPOSIT_ANON_POOL_LEAF (DirectSigner + QsagAtomic1Tx + SPEND_ATOMIC_1TX).
        let leaf = [0x99u8; 32];
        let ix_dep = ix_deposit_anon_pool_leaf(&program_id, &depositor, &pool_id, leaf);
        assert_eq!(ix_dep.data[0], ix::DEPOSIT_ANON_POOL_LEAF);
        assert_eq!(
            DepositAnonPoolLeafArgs::decode(&ix_dep.data[1..]),
            Some(DepositAnonPoolLeafArgs {
                funding_mode: DEPOSIT_MODE_DIRECT_SIGNER,
                id_leaf: leaf,
            })
        );
        assert_eq!(ix_dep.accounts.len(), 4);
        assert_eq!(ix_dep.accounts[0], AccountMeta::new(depositor, true));
        assert_eq!(ix_dep.accounts[1], AccountMeta::new(pool, false));
        assert_eq!(ix_dep.accounts[2], AccountMeta::new(vault, false));

        let ix_dep_qsag = ix_deposit_anon_pool_leaf_qsag_1tx(
            &program_id,
            &pool_id,
            &qsag_program,
            &qsag_vault,
            leaf,
        );
        assert_eq!(ix_dep_qsag.data[0], ix::DEPOSIT_ANON_POOL_LEAF);
        assert_eq!(
            DepositAnonPoolLeafArgs::decode(&ix_dep_qsag.data[1..]),
            Some(DepositAnonPoolLeafArgs {
                funding_mode: DEPOSIT_MODE_QSAG_ATOMIC_1TX,
                id_leaf: leaf,
            })
        );
        assert_eq!(ix_dep_qsag.accounts.len(), 5);
        assert_eq!(
            ix_dep_qsag.accounts[4],
            AccountMeta::new_readonly(instructions_sysvar_address(), false)
        );

        let mut ev80_sig = [0x2Au8; QSAG_EV80_SIG_BYTES];
        ev80_sig[..4].copy_from_slice(&3u32.to_le_bytes());
        let ix_spend_ev80 = ix_qsag_spend_atomic_1tx(
            &qsag_program,
            &qsag_vault,
            &vault,
            QSAG_PROFILE_EV80_1TX,
            denom,
            &ev80_sig,
        )
        .unwrap();
        assert_eq!(ix_spend_ev80.data.len(), 877);
        assert_eq!(
            decode_qsag_spend_atomic_1tx(&ix_spend_ev80.data, QSAG_PROFILE_EV80_1TX)
                .unwrap()
                .amount,
            denom
        );
        let mut cat1_sig = [0x3Bu8; QSAG_CAT1_SIG_BYTES];
        cat1_sig[..4].copy_from_slice(&4u32.to_le_bytes());
        let ix_spend_cat1 = ix_qsag_spend_atomic_1tx(
            &qsag_program,
            &qsag_vault,
            &vault,
            QSAG_PROFILE_CAT1_1TX,
            denom,
            &cat1_sig,
        )
        .unwrap();
        assert_eq!(ix_spend_cat1.data.len(), 705);

        // 4. OPEN_ANON_POOL_TAB builder.
        let refund_owner = Address::new_from_array([0xC2; 32]);
        let terms = dreggference_wire::tab_escrow::PoolTabTerms {
            pay_root: [0xC4; 32],
            payer_pq_root: [0xC5; 32],
            max_ticks: 1_000,
            expiry_slot: 50_000,
            claim_grace_slots: dreggference_wire::tab_escrow::MIN_CLAIM_GRACE_SLOTS,
            model_id: 7,
        };
        let chan_nym = [0xE1; 32];
        let (full, tab) = pool_tab::pool_tab_address(
            &program_id,
            &terms,
            denom,
            &nullifier,
            &[0xC6; 32],
            &refund_owner,
        )
        .unwrap();
        assert_eq!(tab, pq_tab::pq_tab_pda(&program_id, &refund_owner, &full.nonce).0);
        assert_eq!((full.allowance_id, full.unit_price), (nullifier, denom / 1_000));
        let claim = PoolOpenClaim {
            pool_id,
            depth: ANON_POOL_DEPTH as u8,
            pool_root: [0xD1; 32],
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier,
            chan_nym,
            channel_pda: tab.to_bytes(),
            amount: denom,
        };
        let open_args =
            OpenAnonPoolTabArgs { claim, terms, refund_owner: refund_owner.to_bytes() };
        let ix_open = ix_open_anon_pool_tab(&program_id, &relayer, &worker, &open_args);
        assert_eq!(ix_open.data[0], ix::OPEN_ANON_POOL_TAB);
        assert_eq!(
            OpenAnonPoolTabArgs::decode(&ix_open.data[1..]),
            Some(open_args)
        );
        assert_eq!(ix_open.accounts.len(), dreggference_wire::tab_escrow::accounts::POOL_OPEN_LEN);
        assert_eq!(ix_open.accounts[0], AccountMeta::new(relayer, true));
        assert_eq!(
            ix_open.accounts[1],
            AccountMeta::new_readonly(instructions_sysvar_address(), false)
        );
        assert_eq!(ix_open.accounts[2], AccountMeta::new_readonly(pool, false));
        assert_eq!(ix_open.accounts[3], AccountMeta::new(vault, false));
        assert_eq!(ix_open.accounts[4], AccountMeta::new(null_pda, false));
        assert_eq!(ix_open.accounts[5], AccountMeta::new(tab, false));
        assert_eq!(
            ix_open.accounts[9],
            AccountMeta::new_readonly(ed448_slash::node_id_pda(&program_id, &worker).0, false)
        );
        assert_eq!(
            ix_open.accounts[10],
            AccountMeta::new_readonly(system_program::ID, false)
        );

        // The attestation precompile reads the signed message in place from the open, so it costs
        // `2 + 110 * k` B. As a legacy transaction the pair fits the 1,232 B packet up to `k = 3`;
        // as a v0 transaction with the pool's static accounts in a lookup table, up to
        // `k = POOL_ATTEST_K_MAX = 5`.
        let m = usize::from(dreggference_wire::anon_pool::VERIFIED_OPEN_MESSAGE_OFFSET);
        assert_eq!(
            &ix_open.data[m..m + 226],
            &claim.verified_open_message()[..]
        );
        let lookup = solana_message::AddressLookupTableAccount {
            key: Address::new_from_array([0xA7; 32]),
            addresses: crate::pool_tab::anon_pool_open_lookup_addresses(
                &program_id,
                &pool_id,
                7,
                &worker,
            ),
        };
        let mut legacy = Vec::new();
        let mut v0 = Vec::new();
        for k in 1..=6usize {
            let signers: Vec<_> = (0..k as u8).map(|i| ([0x22 + i; 32], [0x5A; 64])).collect();
            let ix_att = crate::pool_tab::ix_verified_open_attestation(&signers, 1);
            if k > POOL_ATTEST_K_MAX {
                assert_eq!(ix_att, Err(AnonPoolError::MalformedAttestation));
                let mut over = vec![0u8; verified_open_attestation_len(k)];
                over[0] = k as u8;
                let ix_att = Instruction {
                    program_id: ed25519_program_address(),
                    accounts: vec![],
                    data: over,
                };
                legacy.push(tx_bytes_legacy(
                    &[ix_att.clone(), ix_open.clone()],
                    &relayer,
                ));
                v0.push(tx_bytes_v0(&[ix_att, ix_open.clone()], &relayer, &lookup));
                continue;
            }
            let ix_att = ix_att.unwrap();
            assert_eq!(ix_att.program_id, ed25519_program_address());
            assert_eq!(ix_att.data.len(), verified_open_attestation_len(k));
            legacy.push(tx_bytes_legacy(
                &[ix_att.clone(), ix_open.clone()],
                &relayer,
            ));
            v0.push(tx_bytes_v0(&[ix_att, ix_open.clone()], &relayer, &lookup));
        }
        assert_eq!(legacy, [999, 1_110, 1_220, 1_330, 1_440, 1_550]);
        assert_eq!(v0, [787, 898, 1_008, 1_118, 1_228, 1_338]);
        assert!(legacy[2] <= 1_232 && legacy[3] > 1_232);
        assert!(v0[POOL_ATTEST_K_MAX - 1] <= 1_232 && v0[POOL_ATTEST_K_MAX] > 1_232);
    }

    fn compact_len(n: usize) -> usize {
        if n < 0x80 {
            1
        } else if n < 0x4000 {
            2
        } else {
            3
        }
    }

    fn instructions_bytes(
        ixs: &[solana_message::compiled_instruction::CompiledInstruction],
    ) -> usize {
        compact_len(ixs.len())
            + ixs
                .iter()
                .map(|ci| {
                    1 + compact_len(ci.accounts.len())
                        + ci.accounts.len()
                        + compact_len(ci.data.len())
                        + ci.data.len()
                })
                .sum::<usize>()
    }

    #[test]
    fn sdk_dispute58_cpi_pda_rotation_and_v0_alt_helpers_match_wire_layout() {
        let program = Address::new_from_array([0x11; 32]);
        let court = Address::new_from_array([0x22; 32]);
        let worker = Address::new_from_array([0x33; 32]);
        let chal_a = Address::new_from_array([0x44; 32]);
        let chal_b = Address::new_from_array([0x55; 32]);
        let digest = [0x66; 32];
        let (standalone, _) = dispute58_pda(&court, &worker, &digest);
        let (cpi_a, _) = dispute58_program_pda(&court, &program, &worker, &digest, &chal_a);
        let (cpi_b, _) = dispute58_program_pda(&court, &program, &worker, &digest, &chal_b);
        assert_ne!(standalone, cpi_a);
        assert_ne!(cpi_a, cpi_b);

        let pool_id = [0x77; 32];
        let auth = Address::new_from_array([0x88; 32]);
        let rot = RotatePoolAttesterArgs {
            pool_id,
            old_attester: [0x99; 32],
            new_attester: dreggference_wire::anon_pool::PoolAttester {
                key: [0xAA; 32],
                vendor: 2,
            },
        };
        let rot_ix = ix_rotate_pool_attester(&program, &auth, &rot);
        assert_eq!(rot_ix.accounts.len(), 3);
        assert_eq!(rot_ix.data[0], dreggference_wire::protocol::ix::ROTATE_POOL_ATTESTER);
        assert_eq!(
            RotatePoolAttesterArgs::decode(&rot_ix.data[1..]),
            Some(rot)
        );

        let addrs = crate::pool_tab::anon_pool_open_lookup_addresses(&program, &pool_id, 1, &worker);
        let raw = crate::pool_tab::encode_address_lookup_table_account(&addrs);
        let decoded = crate::pool_tab::decode_address_lookup_table_addresses(&raw).unwrap();
        assert_eq!(decoded, addrs);
        assert!(crate::pool_tab::decode_address_lookup_table_addresses(&raw[..20]).is_err());
    }

    /// Wire size of a signed legacy transaction carrying `ixs`.
    fn tx_bytes_legacy(ixs: &[Instruction], payer: &Address) -> usize {
        let message = solana_message::Message::new(ixs, Some(payer));
        let sigs = usize::from(message.header.num_required_signatures);
        let keys = message.account_keys.len();
        compact_len(sigs)
            + 64 * sigs
            + 3
            + compact_len(keys)
            + 32 * keys
            + 32
            + instructions_bytes(&message.instructions)
    }

    /// Wire size of a signed v0 transaction carrying `ixs` with one address lookup table.
    fn tx_bytes_v0(
        ixs: &[Instruction],
        payer: &Address,
        lookup: &solana_message::AddressLookupTableAccount,
    ) -> usize {
        let message = solana_message::v0::Message::try_compile(
            payer,
            ixs,
            std::slice::from_ref(lookup),
            solana_message::Hash::default(),
        )
        .unwrap();
        let sigs = usize::from(message.header.num_required_signatures);
        let keys = message.account_keys.len();
        let lookups = compact_len(message.address_table_lookups.len())
            + message
                .address_table_lookups
                .iter()
                .map(|l| {
                    32 + compact_len(l.writable_indexes.len())
                        + l.writable_indexes.len()
                        + compact_len(l.readonly_indexes.len())
                        + l.readonly_indexes.len()
                })
                .sum::<usize>();
        compact_len(sigs)
            + 64 * sigs
            + 1
            + 3
            + compact_len(keys)
            + 32 * keys
            + 32
            + instructions_bytes(&message.instructions)
            + lookups
    }
}

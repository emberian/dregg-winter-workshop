// SPDX-License-Identifier: Apache-2.0 OR MIT
//! PDA derivation and instruction builders for `DRGCHN01` channels.

use crate::{
    config_pda, dregg_mint_address, ed25519_program_address, instructions_sysvar_address,
    model_pda, operator_bond_pda, operator_vault_pda, registry_pda, token_2022_program_address,
};
use dreggference_wire::channel::{
    channel_nonce, ed25519_ix_data, ix, sha256, ChannelState, DisputeArgs, ReceiptSource,
    SEED_CASE, SEED_CHANNEL, SEED_CHANNEL_ESCROW, SEED_SLASHED,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

/// A channel's identity: everything its address is derived from.
#[derive(Clone, Copy, Debug)]
pub struct ChannelKeys {
    pub program: Address,
    /// Signs states.
    pub user: Address,
    pub worker: Address,
    /// Funds the channel and receives refunds.
    pub owner: Address,
    pub model_id: u64,
    pub nonce: [u8; 32],
}

impl ChannelKeys {
    /// Identity of a channel opened at `open_slot`, which must be within the
    /// last `OPEN_WINDOW_SLOTS` slots when `OPEN_CHANNEL` lands.
    pub fn new(
        program: Address,
        user: Address,
        worker: Address,
        owner: Address,
        model_id: u64,
        open_slot: u64,
    ) -> Self {
        Self {
            program,
            user,
            worker,
            owner,
            model_id,
            nonce: channel_nonce(sha256, open_slot, owner.as_array()),
        }
    }

    /// The channel account, and the `channel_id` inside signed states.
    pub fn address(&self) -> Address {
        Address::find_program_address(
            &[
                SEED_CHANNEL,
                self.user.as_ref(),
                self.worker.as_ref(),
                &self.nonce,
            ],
            &self.program,
        )
        .0
    }

    pub fn escrow(&self) -> Address {
        Address::find_program_address(
            &[SEED_CHANNEL_ESCROW, self.address().as_ref()],
            &self.program,
        )
        .0
    }
}

/// The token a channel pays in, and the token accounts involved.
#[derive(Clone, Copy, Debug)]
pub struct ChannelToken {
    pub mint: Address,
    pub token_program: Address,
}

/// Where a settlement pays: wallets for SOL channels, token accounts otherwise
/// (the worker's bond vault when `$DREGG` auto-compounds).
#[derive(Clone, Copy, Debug)]
pub struct Payees {
    pub worker: Address,
    pub treasury: Address,
    pub royalty: Address,
    pub token: Option<ChannelToken>,
}

fn settlement(keys: &ChannelKeys, payees: &Payees) -> Vec<AccountMeta> {
    let mut accounts = vec![
        AccountMeta::new_readonly(model_pda(&keys.program, keys.model_id).0, false),
        AccountMeta::new_readonly(instructions_sysvar_address(), false),
        AccountMeta::new(operator_bond_pda(&keys.program, &keys.worker).0, false),
        AccountMeta::new(registry_pda(&keys.program).0, false),
        AccountMeta::new(payees.worker, false),
        AccountMeta::new(payees.treasury, false),
        AccountMeta::new(payees.royalty, false),
    ];
    if let Some(token) = payees.token {
        accounts.extend([
            AccountMeta::new(keys.escrow(), false),
            AccountMeta::new_readonly(token.mint, false),
            AccountMeta::new_readonly(token.token_program, false),
        ]);
    }
    accounts
}

/// `OPEN_CHANNEL`, signed by the owner. `token` is `(mint, owner token
/// account, decimals)` for a token channel.
pub fn ix_open_channel(
    keys: &ChannelKeys,
    deposit: u64,
    token: Option<(ChannelToken, Address, u8)>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(keys.owner, true),
        AccountMeta::new(keys.address(), false),
        AccountMeta::new_readonly(config_pda(&keys.program).0, false),
        AccountMeta::new_readonly(model_pda(&keys.program, keys.model_id).0, false),
        AccountMeta::new_readonly(operator_bond_pda(&keys.program, &keys.worker).0, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    let mut decimals = 9;
    if let Some((token, owner_account, token_decimals)) = token {
        decimals = token_decimals;
        accounts.extend([
            AccountMeta::new_readonly(token.mint, false),
            AccountMeta::new(owner_account, false),
            AccountMeta::new(keys.escrow(), false),
            AccountMeta::new_readonly(token.token_program, false),
        ]);
    }
    let mut data = vec![ix::OPEN_CHANNEL];
    data.extend_from_slice(&keys.nonce);
    data.extend_from_slice(keys.user.as_ref());
    data.extend_from_slice(&deposit.to_le_bytes());
    data.push(decimals);
    Instruction {
        program_id: keys.program,
        accounts,
        data,
    }
}

/// The Ed25519 precompile instruction carrying both signatures of a state. It
/// must immediately precede the channel instruction.
pub fn ix_channel_signatures(
    keys: &ChannelKeys,
    state: &ChannelState,
    user_signature: &[u8; 64],
    worker_signature: &[u8; 64],
) -> Instruction {
    let message = state.message(keys.address().as_array());
    ix_ed25519(&[
        (keys.user.as_array(), user_signature, &message),
        (keys.worker.as_array(), worker_signature, &message),
    ])
}

pub fn ix_ed25519(entries: &[(&[u8; 32], &[u8; 64], &[u8])]) -> Instruction {
    Instruction {
        program_id: ed25519_program_address(),
        accounts: vec![],
        data: ed25519_ix_data(entries),
    }
}

/// `CHECKPOINT_OR_CLOSE_CHANNEL`. Closing needs the worker's transaction
/// signature and, for a token channel, the owner's token account.
pub fn ix_checkpoint_channel(
    keys: &ChannelKeys,
    state: &ChannelState,
    payees: &Payees,
    close: bool,
    owner_token_account: Option<Address>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(keys.address(), false),
        AccountMeta::new_readonly(config_pda(&keys.program).0, false),
    ];
    accounts.extend(settlement(keys, payees));
    if close {
        accounts.push(AccountMeta::new(keys.owner, false));
        accounts.push(AccountMeta::new_readonly(keys.worker, true));
        accounts.extend(owner_token_account.map(|a| AccountMeta::new(a, false)));
    }
    let mut data = vec![ix::CHECKPOINT_OR_CLOSE_CHANNEL];
    data.extend_from_slice(&keys.nonce);
    data.extend_from_slice(&state.encode());
    data.push(u8::from(close));
    Instruction {
        program_id: keys.program,
        accounts,
        data,
    }
}

/// `FORCE_CLOSE_INIT` by `actor` (user, worker or owner).
pub fn ix_force_close_init(
    keys: &ChannelKeys,
    actor: &Address,
    state: Option<(&ChannelState, &Payees)>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(keys.address(), false),
        AccountMeta::new_readonly(config_pda(&keys.program).0, false),
        AccountMeta::new_readonly(*actor, true),
        AccountMeta::new_readonly(keys.owner, false),
    ];
    let mut data = vec![ix::FORCE_CLOSE_INIT];
    data.extend_from_slice(&keys.nonce);
    data.push(u8::from(state.is_some()));
    if let Some((state, payees)) = state {
        accounts.extend(settlement(keys, payees));
        data.extend_from_slice(&state.encode());
    }
    Instruction {
        program_id: keys.program,
        accounts,
        data,
    }
}

pub fn ix_force_close_finalize(
    keys: &ChannelKeys,
    token: Option<(ChannelToken, Address)>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(keys.address(), false),
        AccountMeta::new(keys.owner, false),
    ];
    if let Some((token, owner_account)) = token {
        accounts.extend([
            AccountMeta::new(keys.escrow(), false),
            AccountMeta::new_readonly(token.mint, false),
            AccountMeta::new_readonly(token.token_program, false),
            AccountMeta::new(owner_account, false),
        ]);
    }
    let mut data = vec![ix::FORCE_CLOSE_FINALIZE];
    data.extend_from_slice(&keys.nonce);
    Instruction {
        program_id: keys.program,
        accounts,
        data,
    }
}

pub fn dispute_record_pda(program: &Address, case: &Address) -> Address {
    Address::find_program_address(&[SEED_CASE, case.as_ref()], program).0
}

pub fn slashed_pda(program: &Address, channel: &Address, statement: &[u8; 32]) -> Address {
    Address::find_program_address(&[SEED_SLASHED, channel.as_ref(), statement], program).0
}

/// `DISPUTE_CHANNEL_PROJECTION`. `case` is a fresh court-owned account that
/// signs; `model_id` is the disputed projection's model. An attested receipt
/// needs the worker's attestation in the preceding Ed25519 instruction.
#[allow(clippy::too_many_arguments)]
pub fn ix_dispute_channel(
    program: &Address,
    opener: &Address,
    channel: &Address,
    worker: &Address,
    court: &Address,
    case: &Address,
    args: &DisputeArgs,
) -> Instruction {
    let model_id = args.receipt.projection().model_id;
    let mut accounts = vec![
        AccountMeta::new(*opener, true),
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new(*channel, false),
        AccountMeta::new_readonly(model_pda(program, model_id).0, false),
        AccountMeta::new(*case, true),
        AccountMeta::new_readonly(*court, false),
        AccountMeta::new(dispute_record_pda(program, case), false),
        AccountMeta::new(operator_bond_pda(program, worker).0, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if matches!(args.source, ReceiptSource::Attested { .. }) {
        accounts.push(AccountMeta::new_readonly(
            instructions_sysvar_address(),
            false,
        ));
    }
    Instruction {
        program_id: *program,
        accounts,
        data: args.encode(),
    }
}

/// `SLASH_FROM_CHANNEL_DISPUTE` for a proven case.
#[allow(clippy::too_many_arguments)]
pub fn ix_slash_channel_dispute(
    program: &Address,
    payer: &Address,
    channel: &Address,
    worker: &Address,
    case: &Address,
    statement: &[u8; 32],
    opener: &Address,
    opener_dregg: &Address,
    treasury_dregg: &Address,
) -> Instruction {
    Instruction {
        program_id: *program,
        data: vec![ix::SLASH_FROM_CHANNEL_DISPUTE],
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(config_pda(program).0, false),
            AccountMeta::new(registry_pda(program).0, false),
            AccountMeta::new(dispute_record_pda(program, case), false),
            AccountMeta::new(operator_bond_pda(program, worker).0, false),
            AccountMeta::new(operator_vault_pda(program, worker).0, false),
            AccountMeta::new(*opener_dregg, false),
            AccountMeta::new(*treasury_dregg, false),
            AccountMeta::new_readonly(dregg_mint_address(), false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
            AccountMeta::new_readonly(*case, false),
            AccountMeta::new(slashed_pda(program, channel, statement), false),
            AccountMeta::new(*opener, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    }
}

/// `RELEASE_CHANNEL_DISPUTE` for an expired or superseded case.
pub fn ix_release_channel_dispute(
    program: &Address,
    channel: &Address,
    worker: &Address,
    case: &Address,
    statement: &[u8; 32],
    opener: &Address,
) -> Instruction {
    Instruction {
        program_id: *program,
        data: vec![ix::RELEASE_CHANNEL_DISPUTE],
        accounts: vec![
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(dispute_record_pda(program, case), false),
            AccountMeta::new_readonly(*case, false),
            AccountMeta::new(operator_bond_pda(program, worker).0, false),
            AccountMeta::new(*worker, false),
            AccountMeta::new(*opener, false),
            AccountMeta::new_readonly(slashed_pda(program, channel, statement), false),
        ],
    }
}

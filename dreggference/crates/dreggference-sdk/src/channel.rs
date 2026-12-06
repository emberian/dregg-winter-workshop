// SPDX-License-Identifier: Apache-2.0 OR MIT
//! PDA derivation and instruction builders for `DRGCHN01` channels.

use solana_message::Hash;
use solana_message::{v0, AddressLookupTableAccount, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

use crate::{
    anon_pool_pda, anon_pool_vault_pda, config_pda, dispute58_program_pda, dregg_mint_address,
    ed25519_program_address, instructions_sysvar_address, model_pda, operator_bond_pda,
    operator_vault_pda, pool_nullifier_pda, registry_pda, token_2022_program_address,
};
use dreggference_wire::anon_pool::{
    encode_verified_open_attestation, AnonPoolError, OpenAnonPoolChannelArgs,
};
use dreggference_wire::channel::{
    channel_nonce, ed25519_ix_data, ix, qauth_message, sha256, stream_attest_message, ChannelState,
    DisputeArgs, OpenBondDisputeArgs, ReceiptSource, StreamReceipt, SEED_BONDCASE, SEED_CASE,
    SEED_CHANNEL, SEED_CHANNEL_ESCROW, SEED_OPSLASH, SEED_SLASHED,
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

/// `OPEN_ANON_POOL_CHANNEL` (opcode `19`): verifies `AnonPoolState::verify_open_claim`, allocates
/// the `[b"poolnull", pool_id, nullifier]` [`PoolNullifierRecord`] PDA, and opens/funds the
/// `DRGCHN01` inference channel bound to `keys.user` (`pk_chan`) and `args.chan_nym` directly from
/// `[b"anonpool_vault", pool_id]`.
///
/// It must immediately follow [`ix_verified_open_attestation`] carrying the vault's `k`
/// vendor-diverse attesters' signatures over `args.to_open_claim().verified_open_message()`.
/// Past `k = 3` the pair only fits the `1,232 B` packet as a v0 transaction whose lookup table
/// holds [`anon_pool_open_lookup_addresses`].
pub fn ix_open_anon_pool_channel(
    program_id: &Address,
    payer: &Address,
    keys: &ChannelKeys,
    args: &OpenAnonPoolChannelArgs,
) -> Instruction {
    debug_assert_eq!(keys.program, *program_id);
    debug_assert_eq!(keys.address().to_bytes(), args.channel_pda);
    debug_assert_eq!(keys.user.to_bytes(), args.pk_chan);
    debug_assert_eq!(keys.owner.to_bytes(), args.refund_owner);
    debug_assert_eq!(keys.nonce, args.channel_nonce);
    let (pool, _) = anon_pool_pda(program_id, &args.pool_id);
    let (vault, _) = anon_pool_vault_pda(program_id, &args.pool_id);
    let (nullifier, _) = pool_nullifier_pda(program_id, &args.pool_id, &args.nullifier);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(instructions_sysvar_address(), false),
            AccountMeta::new_readonly(pool, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(nullifier, false),
            AccountMeta::new(keys.address(), false),
            AccountMeta::new_readonly(config_pda(program_id).0, false),
            AccountMeta::new_readonly(model_pda(program_id, keys.model_id).0, false),
            AccountMeta::new_readonly(operator_bond_pda(program_id, &keys.worker).0, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

/// The Ed25519 precompile instruction carrying `k` attesters' `(pubkey, signature)` over the
/// `VERIFIED_OPEN` message of the `OPEN_ANON_POOL_CHANNEL` instruction at transaction index
/// `open_ix_index` (`2 + 110 * k` B: the message is read in place from that instruction). It must
/// immediately precede the open. Pass signatures that already passed
/// `OpenQuorumBuilder::offer`: the precompile fails the whole transaction on any bad one.
pub fn ix_verified_open_attestation(
    signers: &[([u8; 32], [u8; 64])],
    open_ix_index: u16,
) -> Result<Instruction, AnonPoolError> {
    Ok(Instruction {
        program_id: ed25519_program_address(),
        accounts: vec![],
        data: encode_verified_open_attestation(signers, open_ix_index)?,
    })
}

/// The open's accounts that are the same for every open of `pool_id` served by `worker` on
/// `model_id`: the addresses a relayer puts in the address lookup table of its v0 open
/// transactions (the payer, the per-open nullifier and channel PDAs and the invoked programs
/// stay static keys).
pub fn anon_pool_open_lookup_addresses(
    program_id: &Address,
    pool_id: &[u8; 32],
    model_id: u64,
    worker: &Address,
) -> Vec<Address> {
    vec![
        instructions_sysvar_address(),
        anon_pool_pda(program_id, pool_id).0,
        anon_pool_vault_pda(program_id, pool_id).0,
        config_pda(program_id).0,
        model_pda(program_id, model_id).0,
        operator_bond_pda(program_id, worker).0,
        system_program::ID,
    ]
}

/// Canonical Solana Address Lookup Table program address (`AddressLookupTab1e1111111111111111111111111`).
pub const ADDRESS_LOOKUP_TABLE_PROGRAM_ID: Address = Address::new_from_array([
    2, 119, 166, 175, 151, 51, 155, 122, 200, 141, 24, 146, 201, 4, 70, 245, 0, 2, 48, 146, 102,
    246, 46, 83, 193, 24, 36, 73, 130, 0, 0, 0,
]);

/// Byte length of the Solana Address Lookup Table on-chain metadata header before the packed
/// `32 * N` address array.
pub const ALT_METADATA_LEN: usize = 56;

/// Maximum serialized Solana transaction packet size (`1,232 B` IPv6 UDP MTU).
pub const SOLANA_PACKET_MTU: usize = 1_232;

/// Decode the packed address list from an on-chain Solana Address Lookup Table account buffer.
pub fn decode_address_lookup_table_addresses(account_data: &[u8]) -> Result<Vec<Address>, String> {
    if account_data.len() < ALT_METADATA_LEN {
        return Err(format!(
            "lookup table account too short ({} B < {ALT_METADATA_LEN} B)",
            account_data.len()
        ));
    }
    let state_tag = u32::from_le_bytes(account_data[0..4].try_into().unwrap());
    if state_tag != 1 {
        return Err(format!(
            "lookup table account is not initialized (tag {state_tag})"
        ));
    }
    let body = &account_data[ALT_METADATA_LEN..];
    if body.len() % 32 != 0 {
        return Err(format!(
            "lookup table address section length {} is not a multiple of 32",
            body.len()
        ));
    }
    Ok(body
        .chunks_exact(32)
        .map(|chunk| Address::new_from_array(chunk.try_into().unwrap()))
        .collect())
}

/// Encode an active on-chain Solana Address Lookup Table account buffer containing `addresses`
/// (immutable authority = None, `deactivation_slot = u64::MAX`, active from slot 0).
pub fn encode_address_lookup_table_account(addresses: &[Address]) -> Vec<u8> {
    let mut data = vec![0u8; ALT_METADATA_LEN + addresses.len() * 32];
    data[0..4].copy_from_slice(&1u32.to_le_bytes()); // LookupTableState::LookupTable
    data[4..12].copy_from_slice(&u64::MAX.to_le_bytes()); // deactivation_slot = active
    data[12..20].copy_from_slice(&0u64.to_le_bytes()); // last_extended_slot
    data[20] = 0; // last_extended_slot_start_index
    data[21] = 0; // has_authority = None
    for (i, addr) in addresses.iter().enumerate() {
        let off = ALT_METADATA_LEN + i * 32;
        data[off..off + 32].copy_from_slice(addr.as_ref());
    }
    data
}

/// Compile and sign a Solana `v0` transaction for `[Ed25519SigVerify(VERIFIED_OPEN), OPEN_ANON_POOL_CHANNEL]`
/// using `lookup_table` (required for `k = 4..=5` to fit inside the `1,232 B` packet MTU).
/// Returns `(VersionedTransaction, bincode_wire_bytes)` after enforcing `wire.len() <= 1,232`.
pub fn build_open_anon_pool_v0_tx(
    payer: &dyn Signer,
    att_ix: Instruction,
    open_ix: Instruction,
    recent_blockhash: Hash,
    lookup_table: Option<AddressLookupTableAccount>,
) -> Result<(VersionedTransaction, Vec<u8>), String> {
    let alts: Vec<AddressLookupTableAccount> = lookup_table.into_iter().collect();
    let msg = v0::Message::try_compile(&payer.pubkey(), &[att_ix, open_ix], &alts, recent_blockhash)
        .map_err(|e| format!("compile v0 open_anon_pool message: {e}"))?;
    let tx = VersionedTransaction::try_new(VersionedMessage::V0(msg), &[payer])
        .map_err(|e| format!("sign v0 open_anon_pool tx: {e}"))?;
    let msg_bytes = tx.message.serialize();
    let mut wire = Vec::with_capacity(3 + tx.signatures.len() * 64 + msg_bytes.len());
    // Canonical Solana `short_u16` length prefix for the signature vector.
    let mut rem = tx.signatures.len();
    loop {
        let mut elem = (rem & 0x7f) as u8;
        rem >>= 7;
        if rem == 0 {
            wire.push(elem);
            break;
        }
        elem |= 0x80;
        wire.push(elem);
    }
    for sig in &tx.signatures {
        wire.extend_from_slice(sig.as_ref());
    }
    wire.extend_from_slice(&msg_bytes);
    if wire.len() > SOLANA_PACKET_MTU {
        return Err(format!(
            "v0 open_anon_pool transaction is {} B, exceeding the {SOLANA_PACKET_MTU} B packet MTU",
            wire.len()
        ));
    }
    Ok((tx, wire))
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
        AccountMeta::new(*case, false),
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

// -----------------------------------------------------------------------------------------------
// Bond-Direct Slashing (`OPEN_BOND_DISPUTE`, `SETTLE_BOND_SLASH`, `RELEASE_BOND_DISPUTE`)
// -----------------------------------------------------------------------------------------------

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
        &receipt.channel,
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

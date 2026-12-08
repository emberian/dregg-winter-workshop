// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction and transaction builders for opening a `DRGTAB01` escrow from a `DRGPOOL2`
//! anonymous pool (`OPEN_ANON_POOL_TAB`): the attested open, its Ed25519 attestation precompile,
//! and the address-lookup-table `v0` transaction that carries both inside one packet.

use dreggference_wire::anon_pool::{
    encode_verified_open_attestation, AnonPoolError, OpenAnonPoolTabArgs,
};
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{pool_payword_id, tab_chain_id, OpenPqTabArgs, PoolTabTerms};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Hash;
use solana_message::{v0, AddressLookupTableAccount, VersionedMessage};
use solana_signer::Signer;
use solana_system_interface::program as system_program;
use solana_transaction::versioned::VersionedTransaction;

use crate::ed448_slash::node_id_pda;
use crate::pq_tab::pq_tab_pda;
use crate::{
    anon_pool_pda, anon_pool_vault_pda, config_pda, ed25519_program_address,
    instructions_sysvar_address, model_pda, operator_bond_pda, pool_nullifier_pda,
};

/// The full terms and address `[SEED_PQ_TAB, refund_owner, nonce]` of the escrow a pool open with
/// compact `terms` creates for a spend of `amount` lamports with spend nullifier `nullifier`, served by
/// the worker whose `OperatorId` is `worker_ed448_id`. The address is the value the pool's open
/// claim (and the delegation proof behind it) must carry as `channel_pda`. `terms.pay_root` is
/// the root of the payer's `PayWord` chain over [`pool_payword_chain`], which does not depend on
/// the address. `None` unless `max_ticks` divides `amount`.
pub fn pool_tab_address(
    program_id: &Address,
    terms: &PoolTabTerms,
    amount: u64,
    nullifier: &[u8; 32],
    worker_ed448_id: &[u8; 32],
    refund_owner: &Address,
) -> Option<(OpenPqTabArgs, Address)> {
    let full = terms.expand(sha256, amount, nullifier, worker_ed448_id, refund_owner.as_array())?;
    let tab = pq_tab_pda(program_id, refund_owner, &full.nonce).0;
    Some((full, tab))
}

/// The `(payword_id, chain_id)` a pool-funded escrow's `PayWord` chain is bound to: what the payer
/// builds its chain over before the escrow address exists, and what the worker verifies ticks
/// against.
pub fn pool_payword_chain(
    pool_id: &[u8; 32],
    nullifier: &[u8; 32],
    payer_pq_root: &[u8; 32],
    worker: &Address,
    worker_ed448_id: &[u8; 32],
) -> ([u8; 32], [u8; 32]) {
    let payword_id = pool_payword_id(sha256, pool_id, nullifier);
    let chain_id = tab_chain_id(
        sha256,
        &payword_id,
        nullifier,
        payer_pq_root,
        worker.as_array(),
        worker_ed448_id,
    );
    (payword_id, chain_id)
}

/// Canonical instruction builder for `OPEN_ANON_POOL_TAB` (opcode `19`).
///
/// Spends one unlinkable `PoolNullifierRecord` to open a fresh SOL `DRGTAB01` escrow for
/// `args.refund_owner`, paying `worker`, funded from the central pool vault
/// `[b"anonpool_vault", pool_id]`.
///
/// It must immediately follow [`ix_verified_open_attestation`] carrying the vault's `k`
/// vendor-diverse attesters' signatures over `args.claim.verified_open_message()`.
/// Past `k = 3` the pair only fits the `1,232 B` packet as a v0 transaction whose lookup table
/// holds [`anon_pool_open_lookup_addresses`].
pub fn ix_open_anon_pool_tab(
    program_id: &Address,
    fee_payer: &Address,
    worker: &Address,
    args: &OpenAnonPoolTabArgs,
) -> Instruction {
    let (pool, _) = anon_pool_pda(program_id, &args.claim.pool_id);
    let (vault, _) = anon_pool_vault_pda(program_id, &args.claim.pool_id);
    let (nullifier, _) = pool_nullifier_pda(program_id, &args.claim.pool_id, &args.claim.nullifier);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*fee_payer, true),
            AccountMeta::new_readonly(instructions_sysvar_address(), false),
            AccountMeta::new_readonly(pool, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(nullifier, false),
            AccountMeta::new(Address::new_from_array(args.claim.channel_pda), false),
            AccountMeta::new_readonly(config_pda(program_id).0, false),
            AccountMeta::new_readonly(model_pda(program_id, args.terms.model_id).0, false),
            AccountMeta::new_readonly(operator_bond_pda(program_id, worker).0, false),
            AccountMeta::new_readonly(node_id_pda(program_id, worker).0, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

/// The Ed25519 precompile instruction carrying `k` attesters' `(pubkey, signature)` over the
/// `VERIFIED_OPEN` message of the `OPEN_ANON_POOL_TAB` instruction at transaction index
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
/// transactions (the payer, the per-open nullifier and escrow PDAs and the invoked programs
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
        node_id_pda(program_id, worker).0,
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

/// Compile and sign a Solana `v0` transaction for `[Ed25519SigVerify(VERIFIED_OPEN), OPEN_ANON_POOL_TAB]`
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

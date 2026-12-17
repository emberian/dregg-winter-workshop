// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builders for the on-chain `DRGPOOL5` ledger arms of [`dreggference_wire::pool5_ledger`]:
//! a PayWord collection kept with a retained exit ticket (`RETAIN_POOL5_PAYWORD`), and the spend
//! that releases one (`SPEND_POOL5_TICKET`), with the bindings and digests a wallet proves and an
//! operator signs. Open the operator's job with
//! [`crate::pq_receipt::ix_open_mldsa_ledger_job_in`] over [`retain_job_digest`] or
//! [`ticket_spend_job_digest`] before either arm, in the same or an earlier transaction.

use dreggference_wire::coreceipt_flash::{SettleOrRefundPool5PayWordArgs, SpendPool5PrivateArgs};
use dreggference_wire::ed448_slash::host_sha256;
use dreggference_wire::pool5_ledger::{
    ix, retain_digest, ticket_spend_binding, ticket_spend_digest, Pool5Ledger, Pool5Ticket,
    SEED_POOL5_LEDGER, SEED_POOL5_TICKET,
};
use dreggference_wire::pool5_payword::pool5_payword_binding;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

use crate::coreceipt_flash::{ix_settle_or_refund_pool5_payword, ix_spend_pool5_private, pool5_nullifier_pda};
use crate::ed448_slash::node_id_pda;
use crate::pq_receipt::mldsa_job_pda;

/// `[SEED_POOL5_LEDGER, pool_id]`.
pub fn pool5_ledger_pda(program_id: &Address, pool_id: &[u8; 32]) -> Address {
    Address::find_program_address(&[SEED_POOL5_LEDGER, pool_id], program_id).0
}

/// `[SEED_POOL5_TICKET, pool_id, channel]`, where `channel` is the collected PayWord channel's
/// nullifier.
pub fn pool5_ticket_pda(program_id: &Address, pool_id: &[u8; 32], channel: &[u8; 32]) -> Address {
    Address::find_program_address(&[SEED_POOL5_TICKET, pool_id, channel], program_id).0
}

/// The binding a retained collection's PayWord proof carries: `102`'s, with the ticket account
/// as recipient and no token account.
pub fn retain_binding(
    program_id: &Address,
    pool_id: &[u8; 32],
    pool_scope: &[u8; 32],
    args: &SettleOrRefundPool5PayWordArgs,
) -> [u8; 32] {
    let ticket = pool5_ticket_pda(program_id, pool_id, &args.nullifier);
    pool5_payword_binding(
        program_id.as_array(),
        pool_id,
        pool_scope,
        args.expiry_slot,
        args.settle_mode,
        ticket.as_array(),
        &[0; 32],
        &args.memo_hash,
    )
}

/// The digest the operator approves for a retained collection whose statement has
/// `stmts_root`.
pub fn retain_job_digest(
    program_id: &Address,
    pool_id: &[u8; 32],
    channel: &[u8; 32],
    effect: &[u8; 32],
    stmts_root: &[u8; 32],
) -> [u8; 32] {
    let ticket = pool5_ticket_pda(program_id, pool_id, channel);
    retain_digest(host_sha256, ticket.as_array(), effect, stmts_root)
}

/// The binding a spend that releases the ticket of `channel` carries.
#[allow(clippy::too_many_arguments)]
pub fn ticket_binding(
    program_id: &Address,
    pool_id: &[u8; 32],
    channel: &[u8; 32],
    recipient: &Address,
    recipient_tok: Option<&Address>,
    decimals: u8,
    memo_hash: &[u8; 32],
) -> [u8; 32] {
    let ticket = pool5_ticket_pda(program_id, pool_id, channel);
    ticket_spend_binding(
        host_sha256,
        program_id.as_array(),
        pool_id,
        recipient.as_array(),
        recipient_tok.map_or(&[0; 32], |t| t.as_array()),
        decimals,
        memo_hash,
        ticket.as_array(),
    )
}

/// The digest the ticket's operator approves for the spend with `stmts_root`; `effect` is the
/// one stored in the ticket.
pub fn ticket_spend_job_digest(
    program_id: &Address,
    pool_id: &[u8; 32],
    channel: &[u8; 32],
    effect: &[u8; 32],
    stmts_root: &[u8; 32],
) -> [u8; 32] {
    let ticket = pool5_ticket_pda(program_id, pool_id, channel);
    ticket_spend_digest(host_sha256, ticket.as_array(), effect, stmts_root)
}

/// `RETAIN_POOL5_PAYWORD` (opcode `118`). `args.settle_mode` is the tick mode; `prefix` is the
/// optional root-refresh suffix of `102`.
#[allow(clippy::too_many_arguments)]
pub fn ix_retain_pool5_payword(
    program_id: &Address,
    fee_payer: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    operator: &Address,
    args: &SettleOrRefundPool5PayWordArgs,
    prefix: &[u8],
    effect: &[u8; 32],
) -> Instruction {
    let ticket = pool5_ticket_pda(program_id, pool_id, &args.nullifier);
    let mut ix = ix_settle_or_refund_pool5_payword(
        program_id, fee_payer, zk_verifier_program, zk_stage, pool_id, &ticket, args, None,
    );
    // 118 names its ledger account at its own position, not last.
    ix.accounts.pop();
    ix.data[0] = ix::RETAIN_POOL5_PAYWORD;
    ix.data.extend_from_slice(prefix);
    ix.data.extend_from_slice(effect);
    ix.accounts.push(AccountMeta::new(pool5_ledger_pda(program_id, pool_id), false));
    ix.accounts.push(AccountMeta::new_readonly(node_id_pda(program_id, operator).0, false));
    ix
}

/// Append the operator's job account, keyed by the digest it approved, to a `118` or `119`
/// instruction built here.
pub fn with_job(mut ix: Instruction, program_id: &Address, owner: &Address, digest: &[u8; 32]) -> Instruction {
    ix.accounts.push(AccountMeta::new(mldsa_job_pda(program_id, digest, owner), false));
    ix
}

/// `SPEND_POOL5_TICKET` (opcode `119`) without its job account (add it with [`with_job`]).
/// `pub_out = 0` is a private onward purchase; otherwise `pub_out` goes to `recipient`.
#[allow(clippy::too_many_arguments)]
pub fn ix_spend_pool5_ticket(
    program_id: &Address,
    fee_payer: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    recipient: &Address,
    args: &SpendPool5PrivateArgs,
    prefix: &[u8],
    spl: Option<(&Address, &Address)>,
    channel: &[u8; 32],
    operator: &Address,
) -> Instruction {
    let mut ix = ix_spend_pool5_private(
        program_id, fee_payer, zk_verifier_program, zk_stage, pool_id, recipient, args, spl,
    );
    // 119 names its ledger account among its own four.
    ix.accounts.pop();
    ix.data[0] = ix::SPEND_POOL5_TICKET;
    ix.data.extend_from_slice(prefix);
    ix.accounts.push(AccountMeta::new(pool5_ledger_pda(program_id, pool_id), false));
    ix.accounts.push(AccountMeta::new(pool5_ticket_pda(program_id, pool_id, channel), false));
    ix.accounts.push(AccountMeta::new_readonly(node_id_pda(program_id, operator).0, false));
    ix
}

/// Decode a ticket account's data.
pub fn read_ticket(data: &[u8]) -> Option<Pool5Ticket> {
    Pool5Ticket::unpack(data)
}

/// The number of tickets outstanding in a pool, from its ledger account's data (none when it
/// does not exist).
pub fn outstanding_tickets(data: Option<&[u8]>) -> Option<u32> {
    match data {
        None => Some(0),
        Some(d) if d.is_empty() => Some(0),
        Some(d) => Pool5Ledger::unpack(d).map(|l| l.tickets),
    }
}

/// The nullifier PDA a retained collection burns.
pub fn retain_nullifier_pda(program_id: &Address, pool_id: &[u8; 32], channel: &[u8; 32]) -> Address {
    pool5_nullifier_pda(program_id, pool_id, channel).0
}

/// The digest a pool pins for the depth-12 spend key as `OP_FREEZE_VK` binds it: the key is
/// larger than one hash syscall, so the Solana digest differs from the host transcript's.
pub fn spend_sbf_key_digest() -> [u8; 32] {
    use dsig_solana_wire::keccak::{sbf_vk_digest, HostKeccak256};
    static PIN: std::sync::OnceLock<[u8; 32]> = std::sync::OnceLock::new();
    *PIN.get_or_init(|| sbf_vk_digest(&HostKeccak256, &dreggference_wire::pool5::pool5_spend_d12_vk().0))
}

/// Prove a depth-12 `2-in / 3-out` spend for the Solana verifier (the transcript binds
/// [`spend_sbf_key_digest`]) and check the proof on the host before returning it. The witness
/// carries its binding: [`ticket_binding`] for a spend that releases a ticket.
pub fn prove_spend_sbf(
    witness: &dreggference_wire::pool5::Pool5SpendWitness,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
) -> Result<(dreggference_wire::pool5::Pool5SpendPublic, dsig_solana_wire::prover::ProvedSlab), &'static str> {
    use dsig_solana_wire::pcs::SolanaSecurityTier::{Everyday80, Standard128};
    if witness.depth != dreggference_wire::pool5::POOL5_QUAD_DEPTH || !matches!(tier, Everyday80 | Standard128) {
        return Err("depth-12 spend at a native Solana tier");
    }
    let (statement, trace) = witness.build_statement_and_trace().map_err(|_| "spend witness")?;
    let words: Vec<(u16, u64)> = statement
        .public_words()
        .into_iter()
        .enumerate()
        .map(|(i, w)| (i as u16, w))
        .collect();
    let seed = crate::dreggfi_router::draw_os_bytes::<32>().map_err(|_| "prover entropy")?;
    let vk = &dreggference_wire::pool5::pool5_spend_d12_vk().0;
    let proof = dsig_solana_wire::prover::prove_solana_slab_batch_for_sbf(vk, &[&trace], &[&words], tier, &seed);
    if proof.vk_digest != spend_sbf_key_digest() || proof.statements_root != statement.statements_root() {
        return Err("spend proof transcript");
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk, &proof, tier).map_err(|_| "spend proof")?;
    Ok((statement, proof))
}

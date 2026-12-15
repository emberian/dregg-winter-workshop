// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction and transaction builders for opening a `DRGTAB01` escrow from a `DRGPOOL4`
//! anonymous pool (`OPEN_ANON_POOL_TAB`), which consumes a verified zero-knowledge pool-spend proof
//! staged in the pool's pinned verifier program, and for staging and verifying that proof there
//! (`ix_zk_*`).
//!
//! For a complete spend, build the claim and take its public words
//! (`PoolOpenClaim::spend_public_words`) and the note's witness
//! (`dreggference_wire::pool_spend::pool_spend_witness`). Generate the proof and send
//! [`zk_stage_packets_v1`] signed by the account that will pay for the open. Use the
//! Everyday80 pool-spend scratch tail [`POOL_SPEND_STAGE_TAIL_BYTES`]. Send [`ix_zk_verify_crank`]
//! until [`zk_stage_verified`], and [`ix_open_anon_pool_tab`], which closes the stage back to
//! that account.

use dreggference_wire::anon_pool::{
    OpenAnonPoolTabArgs, PoolOpenClaim, ZK_MAX_CHUNK, ZK_MAX_CHUNK_LEGACY, ZK_MAX_CHUNK_V1,
    ZK_OP_CLOSE_STAGE, ZK_OP_FREEZE_STAGE, ZK_OP_FREEZE_VK, ZK_OP_INIT_STAGE, ZK_OP_INIT_VK,
    ZK_OP_VERIFY_CRANK, ZK_OP_WRITE_STAGE, ZK_OP_WRITE_VK, ZK_PHASE_FROZEN, ZK_PHASE_VERIFIED,
    ZK_RECEIPT_TIER, ZK_STAGE_PAYLOAD_OFF, ZK_STAGE_PHASE_OFF, ZK_STAGE_SEED, ZK_VK_PHASE_OFF,
    ZK_VK_SEED,
};
use dreggference_wire::pool_spend::POOL_SPEND_STAGE_TAIL_BYTES;
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{pool_payword_id, tab_chain_id, OpenPqTabArgs, PoolTabTerms};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::v1::{self as msg_v1, TransactionConfig as V1TransactionConfig};
use solana_message::{Hash, Message as LegacyMessage, VersionedMessage};
use solana_signer::{signers::Signers, SignerError};
use solana_system_interface::program as system_program;
use solana_transaction::versioned::VersionedTransaction;

use crate::ed448_slash::node_id_pda;
use crate::pq_tab::pq_tab_pda;
use crate::{
    anon_pool_pda, anon_pool_vault_pda, config_pda, model_pda, operator_bond_pda,
    pool_nullifier_pda,
};

/// The full terms and address `[SEED_PQ_TAB, refund_owner, nonce]` of the escrow a pool open with
/// compact `terms` creates for a spend of `amount` lamports with spend nullifier `nullifier`, served by
/// the worker whose `OperatorId` is `worker_ed448_id`. The address is the value the pool's open
/// claim (and the spend proof behind it) must carry as `channel_pda`. `terms.pay_root` is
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

/// The payer's side of one anonymous-pool-funded `DRGTAB01` escrow: its terms, its address and the
/// `PayWord` chain its ticks run over.
///
/// `terms` is what custody issues: `keygate_broker::anon_tab` asks the broker for the chain's
/// `pay_root` and checks the open against the owner's tab policy before returning them. From the
/// terms alone this derives the escrow address the pool's open claim must name, and from a claim
/// naming it, the `OPEN_ANON_POOL_TAB` instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolTabSession {
    pub terms: PoolTabTerms,
    /// The full escrow terms `terms` expand to.
    pub open: OpenPqTabArgs,
    /// The escrow address `[SEED_PQ_TAB, refund_owner, nonce]`: the claim's `channel_pda`.
    pub tab: Address,
    /// `tab_id` of every `DTIK0001` / `DVCH0001` frame of this escrow.
    pub payword_id: [u8; 32],
    pub chain_id: [u8; 32],
    pub worker: Address,
    pub refund_owner: Address,
}

impl PoolTabSession {
    /// The session of a spend of `amount` lamports with spend nullifier `nullifier` from pool
    /// `pool_id` under `terms`, served by `worker` (`OperatorId` `worker_ed448_id`). `None`
    /// unless `terms.max_ticks` divides `amount`.
    #[allow(clippy::too_many_arguments)]
    pub fn derive(
        program_id: &Address,
        pool_id: &[u8; 32],
        nullifier: &[u8; 32],
        terms: PoolTabTerms,
        amount: u64,
        worker: &Address,
        worker_ed448_id: &[u8; 32],
        refund_owner: &Address,
    ) -> Option<Self> {
        let (open, tab) = pool_tab_address(program_id, &terms, amount, nullifier, worker_ed448_id, refund_owner)?;
        let (payword_id, chain_id) =
            pool_payword_chain(pool_id, nullifier, &terms.payer_pq_root, worker, worker_ed448_id);
        Some(Self { terms, open, tab, payword_id, chain_id, worker: *worker, refund_owner: *refund_owner })
    }

    /// The `OPEN_ANON_POOL_TAB` body for `claim`. `None` unless the claim is this session's:
    /// it names this escrow address, this spend nullifier and this deposit.
    pub fn open_args(&self, claim: PoolOpenClaim) -> Option<OpenAnonPoolTabArgs> {
        let deposit = u64::from(self.open.max_ticks).checked_mul(self.open.unit_price)?;
        if claim.channel_pda != self.tab.to_bytes()
            || claim.nullifier != self.open.allowance_id
            || claim.amount != deposit
        {
            return None;
        }
        Some(OpenAnonPoolTabArgs { claim, terms: self.terms, refund_owner: self.refund_owner.to_bytes() })
    }

    /// [`ix_open_anon_pool_tab`] for `claim`, paid by `fee_payer`, consuming its verified proof
    /// stage `zk_stage` in `zk_verifier_program`; `None` as [`Self::open_args`].
    pub fn ix_open(
        &self,
        program_id: &Address,
        fee_payer: &Address,
        zk_verifier_program: &Address,
        zk_stage: &Address,
        claim: PoolOpenClaim,
    ) -> Option<Instruction> {
        let args = self.open_args(claim)?;
        Some(ix_open_anon_pool_tab(
            program_id,
            fee_payer,
            &self.worker,
            zk_verifier_program,
            zk_stage,
            &args,
        ))
    }
}

/// Canonical instruction builder for `OPEN_ANON_POOL_TAB` (opcode `19`).
///
/// Spends one unlinkable `PoolNullifierRecord` to open a fresh SOL `DRGTAB01` escrow for
/// `args.refund_owner`, paying `worker`, funded from the central pool vault
/// `[b"anonpool_vault", pool_id]`.
///
/// `zk_verifier_program` is the verifier the pool vault pins and `zk_stage` a proof stage in it,
/// written by `fee_payer`, whose proof of `args.claim.spend_public_words(program_id)` under the
/// vault's pinned spend verifying key has been cranked to verified. The open closes the stage back
/// to `fee_payer` and fails unless the verifier's receipt is for exactly that key and statement.
pub fn ix_open_anon_pool_tab(
    program_id: &Address,
    fee_payer: &Address,
    worker: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    args: &OpenAnonPoolTabArgs,
) -> Instruction {
    let (pool, _) = anon_pool_pda(program_id, &args.claim.pool_id);
    let (vault, _) = anon_pool_vault_pda(program_id, &args.claim.pool_id);
    let (nullifier, _) = pool_nullifier_pda(program_id, &args.claim.pool_id, &args.claim.nullifier);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*fee_payer, true),
            AccountMeta::new(*zk_stage, false),
            AccountMeta::new_readonly(pool, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(nullifier, false),
            AccountMeta::new(Address::new_from_array(args.claim.channel_pda), false),
            AccountMeta::new_readonly(config_pda(program_id).0, false),
            AccountMeta::new_readonly(model_pda(program_id, args.terms.model_id).0, false),
            AccountMeta::new(operator_bond_pda(program_id, worker).0, false),
            AccountMeta::new_readonly(node_id_pda(program_id, worker).0, false),
            AccountMeta::new_readonly(*zk_verifier_program, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

// -------------------------------------------------------------------------------------------------
// Proof staging in the pool's pinned verifier program
// -------------------------------------------------------------------------------------------------

/// The verifying-key account `[ZK_VK_SEED, writer, salt]` of `verifier`.
pub fn zk_vk_pda(verifier: &Address, writer: &Address, salt: &[u8; 32]) -> Address {
    Address::find_program_address(&[ZK_VK_SEED, writer.as_ref(), salt], verifier).0
}

/// The proof-stage account `[ZK_STAGE_SEED, writer, salt]` of `verifier`.
pub fn zk_stage_pda(verifier: &Address, writer: &Address, salt: &[u8; 32]) -> Address {
    Address::find_program_address(&[ZK_STAGE_SEED, writer.as_ref(), salt], verifier).0
}

/// Full size of a pool-spend proof stage holding a proof of `proof_len` bytes.
pub const fn pool_spend_stage_len(proof_len: usize) -> usize {
    ZK_STAGE_PAYLOAD_OFF + proof_len + POOL_SPEND_STAGE_TAIL_BYTES
}

/// Whether verifying-key account data is frozen (its digest is final and stages may use it).
pub fn zk_vk_frozen(data: &[u8]) -> bool {
    data.get(ZK_VK_PHASE_OFF) == Some(&ZK_PHASE_FROZEN)
}

/// Whether proof-stage account data holds a verified proof.
pub fn zk_stage_verified(data: &[u8]) -> bool {
    data.get(ZK_STAGE_PHASE_OFF) == Some(&ZK_PHASE_VERIFIED)
}

fn zk_ix(verifier: &Address, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
    Instruction { program_id: *verifier, accounts, data }
}

/// Create the verifying-key account for a payload of `total_len` bytes
/// (`dreggference_wire::pool_spend::pool_spend_vk_payload`).
pub fn ix_zk_init_vk(
    verifier: &Address,
    writer: &Address,
    salt: &[u8; 32],
    total_len: u32,
) -> Instruction {
    let mut data = Vec::with_capacity(37);
    data.push(ZK_OP_INIT_VK);
    data.extend_from_slice(salt);
    data.extend_from_slice(&total_len.to_le_bytes());
    zk_ix(
        verifier,
        vec![
            AccountMeta::new(*writer, true),
            AccountMeta::new(zk_vk_pda(verifier, writer, salt), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    )
}

/// Legacy / v0 Solana transaction serialized packet limit (`1,232 B`).
pub const SOLANA_LEGACY_TX_MAX_BYTES: usize = 1_232;
/// Solana SIMD-0385 v1 transaction serialized packet limit (`4,096 B`).
pub const SOLANA_V1_TX_MAX_BYTES: usize = msg_v1::MAX_TRANSACTION_SIZE;

fn zk_write(
    verifier: &Address,
    writer: &Address,
    target: &Address,
    opcode: u8,
    offset: u32,
    chunk: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(5 + chunk.len());
    data.push(opcode);
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(chunk);
    zk_ix(
        verifier,
        vec![AccountMeta::new(*writer, true), AccountMeta::new(*target, false)],
        data,
    )
}

fn zk_chunk_writes_with_chunk(
    verifier: &Address,
    writer: &Address,
    target: &Address,
    opcode: u8,
    bytes: &[u8],
    max_chunk: usize,
) -> Vec<Instruction> {
    let step = max_chunk.clamp(1, ZK_MAX_CHUNK);
    bytes
        .chunks(step)
        .enumerate()
        .map(|(i, chunk)| zk_write(verifier, writer, target, opcode, (i * step) as u32, chunk))
        .collect()
}

/// The in-order writes of a verifying-key `payload`, one per Solana v1 (`4,096 B`) transaction
/// (`ZK_MAX_CHUNK_V1 = 3,800 B` per chunk, `4.13x` fewer txs than legacy `920 B` MTU).
pub fn ixs_zk_write_vk(
    verifier: &Address,
    writer: &Address,
    salt: &[u8; 32],
    payload: &[u8],
) -> Vec<Instruction> {
    ixs_zk_write_vk_with_chunk(verifier, writer, salt, payload, ZK_MAX_CHUNK_V1)
}

/// The in-order writes of a verifying-key `payload` using an explicit `max_chunk` (`1..=3,800`).
pub fn ixs_zk_write_vk_with_chunk(
    verifier: &Address,
    writer: &Address,
    salt: &[u8; 32],
    payload: &[u8],
    max_chunk: usize,
) -> Vec<Instruction> {
    let vk = zk_vk_pda(verifier, writer, salt);
    zk_chunk_writes_with_chunk(verifier, writer, &vk, ZK_OP_WRITE_VK, payload, max_chunk)
}

/// Validate and freeze a fully written verifying key. A large key takes several calls: repeat
/// until [`zk_vk_frozen`]. Give each call the full compute budget.
pub fn ix_zk_freeze_vk(verifier: &Address, writer: &Address, salt: &[u8; 32]) -> Instruction {
    zk_ix(
        verifier,
        vec![
            AccountMeta::new(*writer, true),
            AccountMeta::new(zk_vk_pda(verifier, writer, salt), false),
        ],
        vec![ZK_OP_FREEZE_VK],
    )
}

/// Create the stage of one proof (`proof_len` bytes) of the single statement `statements_root`
/// under the frozen key `vk` at explicit security `tier` (`1` = `Everyday80`, `2` = `Standard128`).
pub fn ix_zk_init_stage_with_tier(
    verifier: &Address,
    writer: &Address,
    vk: &Address,
    salt: &[u8; 32],
    statements_root: &[u8; 32],
    tier: u8,
    proof_len: u32,
) -> Instruction {
    init_batch(verifier, writer, vk, salt, statements_root, tier, proof_len, 1)
}

#[allow(clippy::too_many_arguments)]
fn init_batch(
    verifier: &Address, writer: &Address, vk: &Address, salt: &[u8; 32],
    statements_root: &[u8; 32], tier: u8, proof_len: u32, count: u16,
) -> Instruction {
    let mut data = Vec::with_capacity(72);
    data.push(ZK_OP_INIT_STAGE);
    data.extend_from_slice(salt);
    data.extend_from_slice(statements_root);
    data.extend_from_slice(&count.to_le_bytes());
    data.push(tier);
    data.extend_from_slice(&proof_len.to_le_bytes());
    zk_ix(
        verifier,
        vec![
            AccountMeta::new(*writer, true),
            AccountMeta::new_readonly(*vk, false),
            AccountMeta::new(zk_stage_pda(verifier, writer, salt), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    )
}

/// Create the stage of one proof (`proof_len` bytes) of the single statement `statements_root`
/// (`PoolOpenClaim::spend_statements_root`) under the frozen key `vk`. `writer` funds its rent and
/// gets all of it back when the open (or [`ix_zk_close_stage`]) closes the stage.
pub fn ix_zk_init_stage(
    verifier: &Address,
    writer: &Address,
    vk: &Address,
    salt: &[u8; 32],
    statements_root: &[u8; 32],
    proof_len: u32,
) -> Instruction {
    ix_zk_init_stage_with_tier(
        verifier,
        writer,
        vk,
        salt,
        statements_root,
        ZK_RECEIPT_TIER,
        proof_len,
    )
}

/// Maximum pure-grow `OP_WRITE_STAGE` (`5 B`) instructions packed into one Solana transaction
/// (`16 * 10,240 B = 163.84 KiB` stage growth per transaction in `< 25k CU`!).
pub use dsig_solana_wire::packets::MAX_PURE_GROW_IXS_PER_TX;

/// Grow the stage by one resize step (`10,240` bytes) towards its full size without writing.
/// The first proof write needs the stage to reach `ZK_STAGE_PAYLOAD_OFF + ZK_MAX_CHUNK` bytes, and
/// the freeze needs its full size.
pub fn ix_zk_grow_stage(verifier: &Address, writer: &Address, stage: &Address) -> Instruction {
    ix_zk_grow_stage_tagged(verifier, writer, stage, u32::MAX)
}

/// Tagged pure-grow `OP_WRITE_STAGE` (`5 B` instruction data) so up to
/// [`MAX_PURE_GROW_IXS_PER_TX`] resize steps can be packed into a single transaction.
pub fn ix_zk_grow_stage_tagged(
    verifier: &Address,
    writer: &Address,
    stage: &Address,
    tag: u32,
) -> Instruction {
    zk_write(verifier, writer, stage, ZK_OP_WRITE_STAGE, tag, &[])
}

/// Pack `grow_steps` pure-grow `OP_WRITE_STAGE` instructions into transactions of up to
/// [`MAX_PURE_GROW_IXS_PER_TX`] (`16`) instructions each (`16x` fewer grow transactions!).
pub fn ixs_zk_grow_stage_packed(
    verifier: &Address,
    writer: &Address,
    stage: &Address,
    grow_steps: usize,
) -> Vec<Vec<Instruction>> {
    let mut txs = Vec::with_capacity(grow_steps.div_ceil(MAX_PURE_GROW_IXS_PER_TX));
    let mut idx = 0u32;
    while (idx as usize) < grow_steps {
        let end = ((idx as usize) + MAX_PURE_GROW_IXS_PER_TX).min(grow_steps) as u32;
        let mut batch = Vec::with_capacity((end - idx) as usize);
        for t in idx..end {
            batch.push(ix_zk_grow_stage_tagged(verifier, writer, stage, u32::MAX - t));
        }
        txs.push(batch);
        idx = end;
    }
    txs
}

/// The in-order writes of `proof` into `stage`, one per Solana v1 (`4,096 B`) transaction
/// (`ZK_MAX_CHUNK_V1 = 3,800 B` per chunk, `4.13x` fewer txs than legacy `920 B` MTU).
/// Each write also grows the stage by one `10,240 B` resize step.
pub fn ixs_zk_write_stage(
    verifier: &Address,
    writer: &Address,
    stage: &Address,
    proof: &[u8],
) -> Vec<Instruction> {
    ixs_zk_write_stage_with_chunk(verifier, writer, stage, proof, ZK_MAX_CHUNK_V1)
}

/// The in-order writes of `proof` into `stage` using an explicit `max_chunk` (`1..=3,800`).
pub fn ixs_zk_write_stage_with_chunk(
    verifier: &Address,
    writer: &Address,
    stage: &Address,
    proof: &[u8],
    max_chunk: usize,
) -> Vec<Instruction> {
    zk_chunk_writes_with_chunk(verifier, writer, stage, ZK_OP_WRITE_STAGE, proof, max_chunk)
}

/// Upload a new VK in v1 packets signed and paid by the writer. Includes
/// the first freeze pass. Use the full compute budget. Repeat
/// [`ix_zk_freeze_vk`] until [`zk_vk_frozen`] for multi-pass keys.
pub fn zk_vk_packets_v1(
    verifier: &Address,
    writer: &Address,
    salt: &[u8; 32],
    payload: &[u8],
) -> Option<Vec<Vec<Instruction>>> {
    if !(44..=dsig_solana_wire::wire::MAX_VK_BYTES).contains(&payload.len()) {
        return None;
    }
    let init = ix_zk_init_vk(verifier, writer, salt, payload.len() as u32);
    let vk = zk_vk_pda(verifier, writer, salt);
    let write = |offset, data: &[u8]| zk_write(verifier, writer, &vk, ZK_OP_WRITE_VK, offset, data);
    let finish = vec![ix_zk_freeze_vk(verifier, writer, salt)];
    upload_packets_v1(writer, init, write, finish, payload, 0, 0)
}

/// Plan a fresh single-statement slab stage in ordered v1 packets, including
/// init, all account growth, proof writes and freeze. The writer is the sole
/// signer and fee payer. Sign each packet with [`build_zk_tx_v1`] and inline
/// compute limits. Use the frozen VK's `wprg.scratch_tail_bytes_for_tier(tier)`
/// for `tail_bytes`. Set `first_crank_steps` to zero for freeze alone or
/// the number of profiled steps that fit alongside the final write and freeze.
///
/// Returns `None` for unsupported tiers, invalid sizes, or an impossible layout.
/// A packet plan says nothing about acceptance of the enclosed proof.
#[allow(clippy::too_many_arguments)]
pub fn zk_stage_packets_v1(
    verifier: &Address,
    writer: &Address,
    vk: &Address,
    salt: &[u8; 32],
    statements_root: &[u8; 32],
    tier: u8,
    proof: &[u8],
    tail_bytes: usize,
    first_crank_steps: u8,
) -> Option<Vec<Vec<Instruction>>> {
    batch_packets(verifier, writer, vk, salt, statements_root, tier, proof, tail_bytes, first_crank_steps, 1)
}

/// Plan one slab proof of an ordered batch. The application chooses
/// the expected public words independently, including verdict words.
/// The account address must identify the intended frozen key.
/// This checks the envelope before upload. SBF checks the proof.
#[allow(clippy::too_many_arguments)]
pub fn zk_batch_packets_v1(
    verifier: &Address,
    writer: &Address,
    vk: &Address,
    salt: &[u8; 32],
    expected: &[&[(u16, u64)]],
    tier: u8,
    proof: &[u8],
    tail_bytes: usize,
    first_crank_steps: u8,
) -> Option<Vec<Vec<Instruction>>> {
    use dsig_solana_wire::{prover::encode_batched_statements, slab::parse_batched_pub_io};
    let (log_b, public) = parse_batched_pub_io(proof)?;
    if proof[5] != tier || expected.len() != 1 << log_b || expected.iter().any(|v| v.len() > 64) {
        return None;
    }
    let (words, root) = encode_batched_statements(expected);
    if public != words { return None; }
    batch_packets(verifier, writer, vk, salt, &root, tier, proof,
        tail_bytes, first_crank_steps, expected.len() as u16)
}

#[allow(clippy::too_many_arguments)]
fn batch_packets(
    verifier: &Address, writer: &Address, vk: &Address, salt: &[u8; 32],
    statements_root: &[u8; 32], tier: u8, proof: &[u8], tail_bytes: usize,
    first_crank_steps: u8, count: u16,
) -> Option<Vec<Vec<Instruction>>> {
    use dsig_solana_wire::wire::{max_proof_bytes_for_tier, stage_payload_off_for_tier, MAX_RESIZE_STEP};

    let off = stage_payload_off_for_tier(tier)?;
    if !(64..=max_proof_bytes_for_tier(tier)?).contains(&proof.len()) {
        return None;
    }
    let total = (off + proof.len()).checked_add(tail_bytes)?;
    if total > 10 * 1024 * 1024 {
        return None;
    }
    let stage = zk_stage_pda(verifier, writer, salt);
    let init = init_batch(
        verifier,
        writer,
        vk,
        salt,
        statements_root,
        tier,
        proof.len() as u32,
        count,
    );
    let mut finish = vec![ix_zk_freeze_stage(verifier, writer, vk, &stage)];
    if first_crank_steps > 0 {
        finish.push(ix_zk_verify_crank(verifier, vk, &stage, first_crank_steps, None));
    }

    // Count init and every write as one resize. Front-load enough grows
    // for the first write. Thereafter each write grows faster than its
    // payload, so only the final scratch-tail requirement remains.
    let first = (off + proof.len().min(ZK_MAX_CHUNK_V1))
        .div_ceil(MAX_RESIZE_STEP)
        .saturating_sub(2);
    let steps = total.div_ceil(MAX_RESIZE_STEP) - 1;
    let write = |offset, data: &[u8]| zk_write(verifier, writer, &stage, ZK_OP_WRITE_STAGE, offset, data);
    upload_packets_v1(writer, init, write, finish, proof, first, steps)
}

fn upload_packets_v1(
    writer: &Address,
    init: Instruction,
    make_write: impl Fn(u32, &[u8]) -> Instruction,
    finish: Vec<Instruction>,
    payload: &[u8],
    first: usize,
    steps: usize,
) -> Option<Vec<Vec<Instruction>>> {
    dsig_solana_wire::packets::upload(init, make_write, finish, payload, first, steps, |ixs| {
        let msg = msg_v1::Message::try_compile_with_config(writer, ixs, Hash::default(), zk_v1_config(None))
            .ok()?;
        SOLANA_V1_TX_MAX_BYTES.checked_sub(1 + msg.size() + 64) // prefix + body + signature
    })
}

pub(crate) fn zk_v1_config(compute_unit_limit: Option<u32>) -> V1TransactionConfig {
    // Omitted v1 config fields default to zero. Set both limits explicitly.
    V1TransactionConfig::empty()
        .with_compute_unit_limit(compute_unit_limit.unwrap_or(200_000))
        .with_loaded_accounts_data_size_limit(64 * 1024 * 1024)
}

/// Compile and sign a Solana SIMD-0385 v1 (`4,096 B`) [`VersionedTransaction`] with optional
/// inline compute-unit limit (`V1TransactionConfig`), eliminating separate ComputeBudget overhead.
pub fn build_zk_tx_v1<T: Signers + ?Sized>(
    ixs: &[Instruction],
    payer: &Address,
    signers: &T,
    recent_blockhash: Hash,
    compute_unit_limit: Option<u32>,
) -> Result<VersionedTransaction, SignerError> {
    let cfg = zk_v1_config(compute_unit_limit);
    let msg = msg_v1::Message::try_compile_with_config(payer, ixs, recent_blockhash, cfg)
        .map_err(|_| SignerError::InvalidInput("v1 message compilation failed".to_string()))?;
    VersionedTransaction::try_new(VersionedMessage::V1(msg), signers)
}

/// Compile and sign a [`VersionedTransaction`], choosing legacy (`<= 1,232 B`) when the payload
/// fits inside the legacy MTU (and no inline v1 config is needed) and automatically upgrading to
/// Solana SIMD-0385 v1 (`<= 4,096 B`) for larger payloads (e.g., `3,800 B` `OP_WRITE_STAGE` /
/// `OP_WRITE_VK` chunks).
pub fn build_zk_tx_auto<T: Signers + ?Sized>(
    ixs: &[Instruction],
    payer: &Address,
    signers: &T,
    recent_blockhash: Hash,
    compute_unit_limit: Option<u32>,
) -> Result<VersionedTransaction, SignerError> {
    let raw_data_bytes: usize = ixs.iter().map(|ix| ix.data.len()).sum();
    if raw_data_bytes <= ZK_MAX_CHUNK_LEGACY && compute_unit_limit.is_none() {
        let legacy = LegacyMessage::new_with_blockhash(ixs, Some(payer), &recent_blockhash);
        // Quick conservative serialized bound check (`1 + 64 * sigs + message.serialize().len()`).
        let msg_v = VersionedMessage::Legacy(legacy);
        let est_packet = 1 + (msg_v.header().num_required_signatures as usize) * 64 + msg_v.serialize().len();
        if est_packet <= SOLANA_LEGACY_TX_MAX_BYTES {
            return VersionedTransaction::try_new(msg_v, signers);
        }
    }
    build_zk_tx_v1(ixs, payer, signers, recent_blockhash, compute_unit_limit)
}

/// Freeze a fully written, full-size stage for verification.
pub fn ix_zk_freeze_stage(
    verifier: &Address,
    writer: &Address,
    vk: &Address,
    stage: &Address,
) -> Instruction {
    zk_ix(
        verifier,
        vec![
            AccountMeta::new(*writer, true),
            AccountMeta::new_readonly(*vk, false),
            AccountMeta::new(*stage, false),
        ],
        vec![ZK_OP_FREEZE_STAGE],
    )
}

/// Advance verification by `max_steps` sub-steps; anyone may send it. `row_chunk` overrides the
/// verifier's default number of circuit rows per weight step. Repeat until
/// [`zk_stage_verified`]; give each call the full compute budget.
pub fn ix_zk_verify_crank(
    verifier: &Address,
    vk: &Address,
    stage: &Address,
    max_steps: u8,
    row_chunk: Option<u16>,
) -> Instruction {
    let mut data = vec![ZK_OP_VERIFY_CRANK, max_steps];
    if let Some(rows) = row_chunk {
        data.extend_from_slice(&rows.to_le_bytes());
    }
    zk_ix(
        verifier,
        vec![AccountMeta::new_readonly(*vk, false), AccountMeta::new(*stage, false)],
        data,
    )
}

// These exact Pool5 keys have measured WPRG row costs. Refreshed
// keys automatically fall back to the verifier defaults pending profiling.
// See tests/pool5_{payword102_and_relayer,coreceipt_flash}_litesvm.rs.
fn profiled_pool5_weights(stage: &[u8], tier: u8) -> Option<u16> {
    use dreggference_wire::anon_pool::ZK_RECEIPT_TIER_STANDARD128;
    use dsig_solana_wire::wire::{STAGE_STATEMENTS_ROOT, STAGE_VK_DIGEST};
    const PAYWORD: [u8; 32] = [
        247, 184, 65, 77, 227, 123, 51, 254, 18, 170, 225, 246, 236, 240, 81, 9,
        210, 88, 135, 137, 178, 76, 88, 101, 83, 179, 128, 5, 200, 63, 33, 116,
    ];
    // Segmented D12 PayWord pin. 260 rows peaked at 1,247,961 CU.
    const PAYWORD_D12: [u8; 32] = [
        174, 193, 59, 118, 242, 43, 210, 222, 246, 155, 37, 82, 150, 84, 4, 134,
        183, 203, 168, 72, 109, 110, 34, 66, 221, 2, 237, 78, 122, 4, 163, 198,
    ];
    const SPEND: [u8; 32] = [
        22, 239, 113, 29, 150, 167, 86, 22, 98, 34, 4, 151, 185, 218, 97, 44,
        231, 189, 244, 232, 71, 109, 66, 1, 148, 48, 194, 114, 127, 77, 114, 10,
    ];
    const JOINSPLIT: [u8; 32] = [
        0, 70, 90, 70, 253, 28, 78, 145, 249, 132, 54, 161, 198, 89, 136, 181,
        109, 221, 180, 92, 92, 127, 163, 196, 231, 42, 93, 14, 23, 144, 163, 6,
    ];
    const FILL: [u8; 32] = [
        22, 105, 194, 15, 43, 149, 115, 244, 156, 5, 178, 224, 28, 21, 183, 92,
        151, 237, 199, 232, 142, 202, 49, 220, 149, 255, 61, 100, 66, 75, 109, 13,
    ];
    const CONSOLIDATE: [u8; 32] = [
        6, 1, 158, 42, 213, 179, 129, 158, 192, 11, 129, 170, 144, 27, 116, 242,
        144, 179, 174, 107, 177, 214, 217, 4, 38, 241, 236, 185, 163, 161, 197, 15,
    ];
    // Native segmented VK digest, not the monolithic EVM fixture digest.
    const JOINSPLIT_D12: [u8; 32] = [
        23, 189, 224, 158, 18, 164, 65, 208, 58, 19, 144, 172, 173, 203, 213, 247,
        83, 151, 222, 58, 208, 176, 240, 63, 119, 31, 252, 252, 23, 198, 212, 61,
    ];
    // The depth-ten Spine outbox pool key also fits 260-row cranks.
    // See the fused payout and challenged object in svm_spine_vault.
    const EVERYDAY: &[[u8; 32]] = &[
        PAYWORD, PAYWORD_D12, SPEND, JOINSPLIT, JOINSPLIT_D12, FILL, CONSOLIDATE,
        dreggference_wire::pool_spend::POOL_SPEND_VK_DIGEST,
    ];
    const STANDARD: &[[u8; 32]] = &[SPEND, FILL, CONSOLIDATE];
    let digest = stage.get(STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT)?;
    // Signed v1 LiteSVM packets peaked at 1.252M and 1.212M CU respectively.
    match tier {
        ZK_RECEIPT_TIER if EVERYDAY.iter().any(|key| key == digest) => Some(260),
        // The prefix Spine rail is denser. 190 rows peak at 1.246M CU.
        ZK_RECEIPT_TIER if digest == dreggference_wire::spine_outbox::SPINE_OUTBOX_SLBC_VK_DIGEST => Some(190),
        ZK_RECEIPT_TIER_STANDARD128 if STANDARD.iter().any(|key| key == digest) => Some(90),
        _ => None,
    }
}

/// Select the crank schedule from the stage header. An unprofiled VK keeps
/// the verifier's default row chunk. Callers can use [`ix_zk_verify_crank`]
/// directly to override a schedule after a verifier program upgrade.
pub fn ix_zk_verify_crank_auto(
    verifier: &Address,
    vk: &Address,
    stage: &Address,
    stage_data: &[u8],
) -> Instruction {
    use dsig_solana_wire::slab::{STEP_INNER_FINAL, STEP_OUTER, STEP_OUTER_CONST, STEP_WPRG_WEIGHTS};
    use dsig_solana_wire::wire::{STAGE_CRANK_STEP, STAGE_TIER};
    let tier = stage_data.get(STAGE_TIER).copied().unwrap_or(ZK_RECEIPT_TIER);
    let phase = stage_data.get(ZK_STAGE_PHASE_OFF).copied().unwrap_or(ZK_PHASE_FROZEN);
    let step = if phase == ZK_PHASE_FROZEN {
        STEP_OUTER
    } else {
        stage_data.get(STAGE_CRANK_STEP).copied().unwrap_or(STEP_OUTER)
    };
    let rows = profiled_pool5_weights(stage_data, tier);
    let (max_steps, row_chunk) = match step {
        STEP_WPRG_WEIGHTS => (1, rows),
        STEP_OUTER_CONST if tier == ZK_RECEIPT_TIER && rows.is_some() => (2, None),
        // Merge inner final and ring switch on measured Standard128 keys too.
        STEP_INNER_FINAL if tier == ZK_RECEIPT_TIER || rows.is_some() => (2, None),
        _ => (1, None),
    };
    ix_zk_verify_crank(verifier, vk, stage, max_steps, row_chunk)
}

/// True when the slab's last polynomial check can run immediately before
/// application consumption, or verification has already finished. This is a
/// scheduling hint. Only the verifier CPI establishes receipt validity.
pub fn zk_stage_can_finish(data: &[u8]) -> bool {
    use dsig_solana_wire::wire::STAGE_PAYLOAD_OFF;
    zk_stage_can_finish_with_proof(data, data.get(STAGE_PAYLOAD_OFF..).unwrap_or_default())
}

/// Scheduling with the bounded account header and the immutable proof from
/// the same upload plan. No need to fetch the 31 KiB scratch area in between.
/// The prefix only predicts the last crank. SBF verifies the staged bytes.
pub fn zk_stage_can_finish_with_proof(data: &[u8], proof: &[u8]) -> bool {
    use dsig_solana_wire::slab::{STEP_FINAL_CHECK, STEP_INNER_TREES};
    use dsig_solana_wire::wire::{stage_tail_len, STAGE_TREE_CURSOR, STAGE_TIER};
    use dsig_solana_wire::pcs::BaseFoldParams;
    use dsig_solana_wire::wire::{
        PHASE_VERIFYING, STAGE_CRANK_STEP, STAGE_KIND, STAGE_KIND_SLAB, STAGE_MAGIC,
        STAGE_PHASE, STAGE_STATE_OFF,
    };
    if data.len() < STAGE_STATE_OFF || &data[..8] != STAGE_MAGIC || data[STAGE_KIND] != STAGE_KIND_SLAB {
        return false;
    }
    if zk_stage_verified(data) { return true; }
    if data[STAGE_PHASE] != PHASE_VERIFYING { return false; }
    if data[STAGE_CRANK_STEP] == STEP_FINAL_CHECK { return true; }
    // Tailed Everyday80 stages fuse the final tree and polynomial check.
    // Frozen proof header bytes 6 and 8 carry word vars and log batch.
    if data[STAGE_CRANK_STEP] != STEP_INNER_TREES || data[STAGE_TIER] != ZK_RECEIPT_TIER
        || stage_tail_len(data) == 0 || proof.len() < 9
    { return false; }
    let vars = proof[6] as usize + proof[8] as usize;
    BaseFoldParams::everyday80(vars)
        .is_some_and(|params| data[STAGE_TREE_CURSOR] as usize + 1 == params.num_trees)
}

/// Finish an authenticated read of `stage` from `verifier` and let the
/// application consume it atomically. The writer signs the consumer, which
/// checks the key and statement by CPI. Budget both calls together and
/// check the signed size. If either limit would be exceeded, crank separately
/// and resume with a fresh read. A failed application rolls back the crank.
pub fn zk_finish_stage(
    verifier: &Address,
    stage: &Address,
    data: &[u8],
    consumer: Instruction,
) -> Option<Vec<Instruction>> {
    use dsig_solana_wire::wire::STAGE_PAYLOAD_OFF;
    zk_finish_stage_with_proof(verifier, stage, data, data.get(STAGE_PAYLOAD_OFF..).unwrap_or_default(), consumer)
}

/// Equivalent to [`zk_finish_stage`] with a bounded stage header and the
/// original proof. Only the first nine proof bytes are needed for scheduling.
pub fn zk_finish_stage_with_proof(
    verifier: &Address,
    stage: &Address,
    data: &[u8],
    proof: &[u8],
    consumer: Instruction,
) -> Option<Vec<Instruction>> {
    use dsig_solana_wire::wire::{STAGE_VK_KEY, STAGE_VK_DIGEST, STAGE_WRITER};
    if !zk_stage_can_finish_with_proof(data, proof)
        || !consumer.accounts.iter().any(|a| a.pubkey == *stage && a.is_writable)
        || !(consumer.accounts.iter().any(|a| a.pubkey == *verifier)
            || consumer.program_id == *verifier
                && consumer.data == [dsig_solana_wire::wire::OP_SHRINK_VERIFIED])
        || !consumer.accounts.iter().any(|a| a.is_signer && a.pubkey.as_ref() == &data[STAGE_WRITER..STAGE_VK_KEY])
    {
        return None;
    }
    let mut packet = Vec::with_capacity(2);
    if !zk_stage_verified(data) {
        let vk = Address::new_from_array(data[STAGE_VK_KEY..STAGE_VK_DIGEST].try_into().ok()?);
        packet.push(ix_zk_verify_crank(verifier, &vk, stage, 1, None));
    }
    packet.push(consumer);
    Some(packet)
}

/// Keep the verified receipt and reclaim the proof and scratch rent. Use
/// with [`zk_finish_stage_with_proof`] to shrink in the final crank packet.
/// The retained header can be consumed later or closed by the same writer.
pub fn ix_zk_shrink_verified(verifier: &Address, writer: &Address, stage: &Address) -> Instruction {
    zk_ix(
        verifier,
        vec![AccountMeta::new(*writer, true), AccountMeta::new(*stage, false)],
        vec![dsig_solana_wire::wire::OP_SHRINK_VERIFIED],
    )
}

/// Abandon a stage in any phase, returning all of its rent to `writer`.
pub fn ix_zk_close_stage(verifier: &Address, writer: &Address, stage: &Address) -> Instruction {
    zk_ix(
        verifier,
        vec![AccountMeta::new(*writer, true), AccountMeta::new(*stage, false)],
        vec![ZK_OP_CLOSE_STAGE],
    )
}

/// Experimental JSP2 row stage and permissionless continuation.
pub mod row;

pub mod payword;
pub mod compact;

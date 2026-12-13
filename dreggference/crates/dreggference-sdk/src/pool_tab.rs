// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction and transaction builders for opening a `DRGTAB01` escrow from a `DRGPOOL4`
//! anonymous pool (`OPEN_ANON_POOL_TAB`), which consumes a verified zero-knowledge pool-spend proof
//! staged in the pool's pinned verifier program, and for staging and verifying that proof there
//! (`ix_zk_*`).
//!
//! A spend, end to end: build the claim, take its public words
//! (`PoolOpenClaim::spend_public_words`) and the note's witness
//! (`dreggference_wire::pool_spend::pool_spend_witness`), prove; then, signed by the account that
//! will pay for the open: [`ix_zk_init_stage`], [`ixs_zk_write_stage`], [`ix_zk_grow_stage`] until
//! the stage is [`pool_spend_stage_len`] bytes, [`ix_zk_freeze_stage`], [`ix_zk_verify_crank`]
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
        .map(|(i, chunk)| {
            let mut data = Vec::with_capacity(5 + chunk.len());
            data.push(opcode);
            data.extend_from_slice(&((i * step) as u32).to_le_bytes());
            data.extend_from_slice(chunk);
            zk_ix(
                verifier,
                vec![AccountMeta::new(*writer, true), AccountMeta::new(*target, false)],
                data,
            )
        })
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

/// The in-order writes of a verifying-key `payload` sized for legacy / v0 `1,232 B` transactions
/// (`ZK_MAX_CHUNK_LEGACY = 920 B` per chunk).
pub fn ixs_zk_write_vk_legacy(
    verifier: &Address,
    writer: &Address,
    salt: &[u8; 32],
    payload: &[u8],
) -> Vec<Instruction> {
    ixs_zk_write_vk_with_chunk(verifier, writer, salt, payload, ZK_MAX_CHUNK_LEGACY)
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
    let mut data = Vec::with_capacity(72);
    data.push(ZK_OP_INIT_STAGE);
    data.extend_from_slice(salt);
    data.extend_from_slice(statements_root);
    data.extend_from_slice(&1u16.to_le_bytes());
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
pub const MAX_PURE_GROW_IXS_PER_TX: usize = 16;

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
    let mut data = Vec::with_capacity(5);
    data.push(ZK_OP_WRITE_STAGE);
    data.extend_from_slice(&tag.to_le_bytes());
    zk_ix(
        verifier,
        vec![AccountMeta::new(*writer, true), AccountMeta::new(*stage, false)],
        data,
    )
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

/// The in-order writes of `proof` into `stage` sized for legacy / v0 `1,232 B` transactions
/// (`ZK_MAX_CHUNK_LEGACY = 920 B` per chunk).
pub fn ixs_zk_write_stage_legacy(
    verifier: &Address,
    writer: &Address,
    stage: &Address,
    proof: &[u8],
) -> Vec<Instruction> {
    ixs_zk_write_stage_with_chunk(verifier, writer, stage, proof, ZK_MAX_CHUNK_LEGACY)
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

/// Compile and sign a Solana SIMD-0385 v1 (`4,096 B`) [`VersionedTransaction`] with optional
/// inline compute-unit limit (`V1TransactionConfig`), eliminating separate ComputeBudget overhead.
pub fn build_zk_tx_v1<T: Signers + ?Sized>(
    ixs: &[Instruction],
    payer: &Address,
    signers: &T,
    recent_blockhash: Hash,
    compute_unit_limit: Option<u32>,
) -> Result<VersionedTransaction, SignerError> {
    // In SIMD-0385 `v1::TransactionConfig`, omitted fields default to 0, so always set both
    // compute unit limit (default 200k) and loaded accounts data size limit (64 MiB default).
    let cfg = V1TransactionConfig::empty()
        .with_compute_unit_limit(compute_unit_limit.unwrap_or(200_000))
        .with_loaded_accounts_data_size_limit(64 * 1024 * 1024);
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
/// [`zk_stage_verified`]; give each call the full compute budget. One sub-step of a pool-spend
/// proof stays under `1.25M` compute units.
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

/// Choose a compute-budget-packed `(max_steps, row_chunk)` `OP_VERIFY_CRANK` instruction from the
/// live `StageBuffer` account bytes (`stage[136]` = tier, `stage[138]` = crank step) so every
/// crank transaction uses the `1,400,000 CU` ceiling cleanly without overflowing!
pub fn ix_zk_verify_crank_auto(
    verifier: &Address,
    vk: &Address,
    stage: &Address,
    stage_data: &[u8],
) -> Instruction {
    let tier = stage_data.get(136).copied().unwrap_or(ZK_RECEIPT_TIER);
    let phase = stage_data.get(ZK_STAGE_PHASE_OFF).copied().unwrap_or(ZK_PHASE_FROZEN);
    let step = if phase == ZK_PHASE_FROZEN {
        0u8 // STEP_OUTER
    } else {
        stage_data.get(138).copied().unwrap_or(0)
    };
    let (max_steps, row_chunk): (u8, Option<u16>) = if tier == ZK_RECEIPT_TIER {
        // Everyday80 (`Ext3`, 32 B Keccak): pack proven-safe pairs under 1.3M CU even on large
        // `word_vars >= 14` circuits (`Pool5PayWord`, `ProductionD12` `Pool5Spend`/`JoinSplit`),
        // keeping `Tree0Leaves` (step 9) and `Tree0Merkle` (step 10) in separate cranks.
        match step {
            5 => (2, None), // InnerFinal (~97k) + RingSwitch (~517k) = ~614k CU
            _ => (1, None),
        }
    } else {
        // Standard128 (`Ext5`, 48 B double-Keccak): each chunk is already tuned near 1.0–1.25M CU.
        (1, None)
    };
    ix_zk_verify_crank(verifier, vk, stage, max_steps, row_chunk)
}

/// Abandon a stage in any phase, returning all of its rent to `writer`.
pub fn ix_zk_close_stage(verifier: &Address, writer: &Address, stage: &Address) -> Instruction {
    zk_ix(
        verifier,
        vec![AccountMeta::new(*writer, true), AccountMeta::new(*stage, false)],
        vec![ZK_OP_CLOSE_STAGE],
    )
}

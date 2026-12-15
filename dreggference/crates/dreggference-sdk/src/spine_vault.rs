// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Addresses, instruction builders and host helpers for the keyless `ZkSpineVault` and its
//! respond-or-slash `SpineTip` bridge ([`dreggference_wire::spine_vault`]).
//!
//! A spine's keeper (anyone) builds each block with [`SpineBlock::build`], posts its tip with
//! [`ix_assert_spine_tip`], and finalizes it after the window with [`ix_finalize_spine_tip`].
//! The block appends its lanes' payouts to the vault's outbox mirror ([`SpineOutbox`] on the
//! pool rail, [`SpineOutboxSlbc`] on the prefix-spine rail); a recipient (or anyone) proves a
//! payout with its `payout_witness` and the pinned outbox circuit, stages the proof in the
//! verifier, and claims it. Fault answers too large for a transaction (faults 1, 2 and 4) are
//! staged in a `DRGSCN01` evidence account with [`ixs_stage_spine_evidence`]; a keyed lane's
//! object answer ([`SpineBlock::object_answer`]) carries the key's path in the vault's
//! [`AdmittedLaneVks`].

use dreggference_wire::pool_spend::{
    pool_spend_witness, QuadStep, SparseQuadPoolTree, POOL_QUAD_DEPTH,
};
use dreggference_wire::scan_slash::ScanEvidenceHeader;
use dreggference_wire::spine_outbox::{
    encode_spine_claim_body, outbox_root32, payout_leaf, spine_outbox_witness, SpineOutboxClaim, SpineOutboxTree,
    SPINE_OUTBOX_PUB_WORD_INDEX,
};
use dreggference_wire::spine_vault::{
    encode_assert_tip, encode_challenge, encode_claim_outbox, encode_respond_object, ix,
    outbox_rail, DepositDomainInflowArgs, ExecuteAnchorcallSolArgs, FaultKind,
    FulfillPowercallArgs, InitSpineVaultArgs, ObjectLaneAnswer, OutboxPayoutClaim,
    PowercallConsumePortArgs, PowercallSendAsyncArgs, SettleSpineTipVerifiedArgs,
    SpineOutboxAppend, SpineTipFields, SpineVaultRules, SEED_POWERCALL_ASYNC, SEED_POWERCALL_PORT,
    SEED_SPINE_CHALLENGE, SEED_SPINE_DOMAIN_CAP, SEED_SPINE_PAYOUT_NF, SEED_SPINE_TIP,
    SEED_ZK_SPINE_VAULT,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

pub use dreggference_wire::spine_vault::{AdmittedLaneVks, OutboxPayout, SpineBlock, SpineNftTree, SpineObject};

use crate::scan_slash::{ix_create_scan_evidence_account, ix_init_scan_evidence, writes_at};

// -------------------------------------------------------------------------------------------------
// Addresses
// -------------------------------------------------------------------------------------------------

/// `[SEED_ZK_SPINE_VAULT, spine_id, agent_bushel_id_le8, agent_instance_id_le8, rules_digest]`.
pub fn zk_spine_vault_pda(program: &Address, rules: &SpineVaultRules) -> (Address, u8) {
    Address::find_program_address(
        &[
            SEED_ZK_SPINE_VAULT,
            &rules.spine_id,
            &rules.agent_bushel_id.to_le_bytes(),
            &rules.agent_instance_id.to_le_bytes(),
            &rules.digest(),
        ],
        program,
    )
}

/// `[SEED_SPINE_TIP, vault, seq_le8]`: the vault's `seq`-th tip (`ZkSpineVault::next_tip_seq`
/// when it is posted).
pub fn spine_tip_pda(program: &Address, vault: &Address, seq: u64) -> (Address, u8) {
    Address::find_program_address(&[SEED_SPINE_TIP, vault.as_ref(), &seq.to_le_bytes()], program)
}

/// `[SEED_SPINE_CHALLENGE, tip, fault.code()]`.
pub fn spine_challenge_pda(program: &Address, tip: &Address, fault: FaultKind) -> (Address, u8) {
    Address::find_program_address(&[SEED_SPINE_CHALLENGE, tip.as_ref(), &fault.code()], program)
}

/// `[SEED_SPINE_PAYOUT_NF, vault, payout_nonce]`.
pub fn spine_payout_nf_pda(program: &Address, vault: &Address, payout_nonce: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_SPINE_PAYOUT_NF, vault.as_ref(), payout_nonce], program)
}

/// `[SEED_SPINE_DOMAIN_CAP, vault, domain_id_le8, asset]`.
pub fn spine_domain_cap_pda(
    program: &Address,
    vault: &Address,
    domain_id: u64,
    asset: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(
        &[SEED_SPINE_DOMAIN_CAP, vault.as_ref(), &domain_id.to_le_bytes(), asset],
        program,
    )
}

// -------------------------------------------------------------------------------------------------
// Instructions
// -------------------------------------------------------------------------------------------------

fn instruction(program: &Address, data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction {
    Instruction { program_id: *program, accounts, data }
}

/// `INIT_ZK_SPINE_VAULT`: anyone creates the vault of `args.rules` and deposits
/// `args.initial_deposit`.
pub fn ix_init_zk_spine_vault(program: &Address, creator: &Address, args: &InitSpineVaultArgs) -> Instruction {
    instruction(
        program,
        args.encode().to_vec(),
        vec![
            AccountMeta::new(*creator, true),
            AccountMeta::new(zk_spine_vault_pda(program, &args.rules).0, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

/// Fund a vault: a plain System `Transfer` from `funder`.
pub fn ix_fund_zk_spine_vault(funder: &Address, vault: &Address, lamports: u64) -> Instruction {
    let mut data = Vec::with_capacity(12);
    data.extend_from_slice(&2u32.to_le_bytes()); // SystemInstruction::Transfer
    data.extend_from_slice(&lamports.to_le_bytes());
    Instruction {
        program_id: system_program::ID,
        accounts: vec![AccountMeta::new(*funder, true), AccountMeta::new(*vault, false)],
        data,
    }
}

/// `ASSERT_SPINE_TIP`: post `fields` as the vault's tip number `seq`.
pub fn ix_assert_spine_tip(
    program: &Address,
    asserter: &Address,
    vault: &Address,
    seq: u64,
    fields: &SpineTipFields,
) -> Instruction {
    instruction(
        program,
        encode_assert_tip(fields).to_vec(),
        vec![
            AccountMeta::new(*asserter, true),
            AccountMeta::new(*vault, false),
            AccountMeta::new(spine_tip_pda(program, vault, seq).0, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

/// `CHALLENGE_SPINE_TIP`: open `fault` against `tip`.
pub fn ix_challenge_spine_tip(
    program: &Address,
    challenger: &Address,
    vault: &Address,
    tip: &Address,
    fault: FaultKind,
) -> Instruction {
    instruction(
        program,
        encode_challenge(fault).to_vec(),
        vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new_readonly(*vault, false),
            AccountMeta::new(*tip, false),
            AccountMeta::new(spine_challenge_pda(program, tip, fault).0, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

/// The parties of an answer, slash or refund.
#[derive(Clone, Copy, Debug)]
pub struct SpineDispute {
    pub vault: Address,
    pub tip: Address,
    pub fault: FaultKind,
    pub asserter: Address,
    pub challenger: Address,
}

impl SpineDispute {
    fn challenge(&self, program: &Address) -> Address {
        spine_challenge_pda(program, &self.tip, self.fault).0
    }

    fn answer_head(&self, program: &Address, responder: &Address, responder_writable: bool) -> Vec<AccountMeta> {
        vec![
            if responder_writable {
                AccountMeta::new(*responder, true)
            } else {
                AccountMeta::new_readonly(*responder, true)
            },
            AccountMeta::new_readonly(self.vault, false),
            AccountMeta::new(self.tip, false),
            AccountMeta::new(self.challenge(program), false),
            AccountMeta::new(self.asserter, false),
            AccountMeta::new(self.challenger, false),
        ]
    }
}

/// `RESPOND_SPINE_HEADER_FOLD` / `RESPOND_SPINE_NFT_GAP` / `RESPOND_SPINE_OUTBOX_APPEND` (by
/// `d.fault`), judged from the evidence staged in `evidence`
/// ([`SpineBlock::header_fold_evidence`] / [`SpineBlock::nft_gap_evidence`] /
/// [`SpineBlock::outbox_append_evidence`]). Invalid indices return `None`.
/// For object-lane faults use [`ix_respond_spine_object_zk`] instead.
pub fn ix_respond_spine_evidence(
    program: &Address,
    responder: &Address,
    d: &SpineDispute,
    evidence: &Address,
) -> Option<Instruction> {
    let op = match FaultKind::from_code(d.fault.code())? {
        FaultKind::ReceiptHeaderFold => ix::RESPOND_SPINE_HEADER_FOLD,
        FaultKind::OutboxAppend { .. } => ix::RESPOND_SPINE_OUTBOX_APPEND,
        FaultKind::NullifierGapInsertion { .. } => ix::RESPOND_SPINE_NFT_GAP,
        FaultKind::ObjectLaneProof { .. } => return None,
    };
    let mut accounts = d.answer_head(program, responder, false);
    accounts.push(AccountMeta::new_readonly(*evidence, false));
    Some(instruction(program, vec![op], accounts))
}

/// `RESPOND_SPINE_OBJECT_ZK`: answer an object-lane fault with the lane's opening and key
/// admission path ([`SpineBlock::object_answer`]) and, for a lane with a key, the verified stage
/// `zk_stage` that `responder` wrote in `verifier` for the lane's statement
/// ([`SpineBlock::lane_statement`]).
pub fn ix_respond_spine_object_zk(
    program: &Address,
    responder: &Address,
    d: &SpineDispute,
    zk_stage: &Address,
    verifier: &Address,
    answer: &ObjectLaneAnswer,
) -> Instruction {
    let mut accounts = d.answer_head(program, responder, true);
    accounts.push(AccountMeta::new(*zk_stage, false));
    accounts.push(AccountMeta::new_readonly(*verifier, false));
    instruction(program, encode_respond_object(answer).to_vec(), accounts)
}

/// `SLASH_UNANSWERED_SPINE_TIP`: anyone, after the challenge's deadline.
pub fn ix_slash_unanswered_spine_tip(program: &Address, d: &SpineDispute) -> Instruction {
    instruction(
        program,
        vec![ix::SLASH_UNANSWERED_SPINE_TIP],
        vec![
            AccountMeta::new(d.vault, false),
            AccountMeta::new(d.tip, false),
            AccountMeta::new(d.challenge(program), false),
            AccountMeta::new(d.asserter, false),
            AccountMeta::new(d.challenger, false),
        ],
    )
}

/// `CLOSE_SPINE_CHALLENGE`: close a challenge of a cancelled tip (bond to the vault, rent to the
/// challenger).
pub fn ix_close_spine_challenge(program: &Address, d: &SpineDispute) -> Instruction {
    instruction(
        program,
        vec![ix::CLOSE_SPINE_CHALLENGE],
        vec![
            AccountMeta::new(d.vault, false),
            AccountMeta::new(d.tip, false),
            AccountMeta::new(d.challenge(program), false),
            AccountMeta::new(d.asserter, false),
            AccountMeta::new(d.challenger, false),
        ],
    )
}

/// `FINALIZE_SPINE_TIP` for a zero-payout tip: anyone, after the window with no open challenge.
pub fn ix_finalize_spine_tip(program: &Address, vault: &Address, tip: &Address, asserter: &Address) -> Instruction {
    instruction(
        program,
        vec![ix::FINALIZE_SPINE_TIP],
        vec![
            AccountMeta::new(*vault, false),
            AccountMeta::new(*tip, false),
            AccountMeta::new(*asserter, false),
        ],
    )
}

/// `FINALIZE_SPINE_TIP` for a paying optimistic tip (`H3`): attaches the originating domain's
/// pessimistic `DomainBalanceSheet` PDA (`source_domain_id`) to enforce per-domain outflow caps.
pub fn ix_finalize_spine_tip_with_domain_cap(
    program: &Address,
    vault: &Address,
    tip: &Address,
    asserter: &Address,
    source_domain_id: u64,
) -> Instruction {
    let cap = spine_domain_cap_pda(program, vault, source_domain_id, &[0u8; 32]).0;
    instruction(
        program,
        vec![ix::FINALIZE_SPINE_TIP],
        vec![
            AccountMeta::new(*vault, false),
            AccountMeta::new(*tip, false),
            AccountMeta::new(*asserter, false),
            AccountMeta::new(cap, false),
        ],
    )
}

/// `CLAIM_ZK_SPINE_OUTBOX`: pay `claim` from its vault, consuming the verified stage `zk_stage`
/// that `fee_payer` wrote in `verifier`.
pub fn ix_claim_zk_spine_outbox(
    program: &Address,
    fee_payer: &Address,
    zk_stage: &Address,
    verifier: &Address,
    claim: &OutboxPayoutClaim,
) -> Instruction {
    let vault = Address::new_from_array(claim.vault);
    instruction(
        program,
        encode_claim_outbox(claim).to_vec(),
        vec![
            AccountMeta::new(*fee_payer, true),
            AccountMeta::new(*zk_stage, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(spine_payout_nf_pda(program, &vault, &claim.payout_nonce).0, false),
            AccountMeta::new(Address::new_from_array(claim.recipient), false),
            AccountMeta::new_readonly(*verifier, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

/// `DEPOSIT_DOMAIN_INFLOW` (`92`): deposit `amount_lamports` into `vault` credited to external
/// domain `domain_id`'s pessimistic [`dreggference_wire::spine_vault::DomainBalanceSheet`].
pub fn ix_deposit_domain_inflow(
    program: &Address,
    depositor: &Address,
    vault: &Address,
    domain_id: u64,
    amount_lamports: u64,
) -> Instruction {
    let args = DepositDomainInflowArgs { domain_id, amount_lamports };
    let cap = spine_domain_cap_pda(program, vault, domain_id, &[0u8; 32]).0;
    instruction(
        program,
        args.encode().to_vec(),
        vec![
            AccountMeta::new(*depositor, true),
            AccountMeta::new(*vault, false),
            AccountMeta::new(cap, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

/// `SETTLE_SPINE_TIP_VERIFIED` (`91`): settle a `SpineTip` upfront by consuming a verified
/// `PQVERF02` (`PikkuFold` / `DagPcd`) receipt in the same transaction (`0` challenge window,
/// `0` asserter bond, pessimistic per-domain balance cap enforced when `payouts_total > 0`).
pub fn ix_settle_spine_tip_verified(
    program: &Address,
    settler: &Address,
    zk_stage: &Address,
    vault: &Address,
    verifier: &Address,
    args: &SettleSpineTipVerifiedArgs,
) -> Instruction {
    let mut metas = vec![
        AccountMeta::new(*settler, true),
        AccountMeta::new(*zk_stage, false),
        AccountMeta::new(*vault, false),
        AccountMeta::new_readonly(*verifier, false),
    ];
    if args.fields.payouts_total > 0 {
        let cap = spine_domain_cap_pda(program, vault, args.source_domain_id, &[0u8; 32]).0;
        metas.push(AccountMeta::new(cap, false));
    }
    instruction(program, args.encode().to_vec(), metas)
}

/// `SETTLE_SPINE_TIP_VERIFIED` (`91`) in paired `PikkuFoldAccum + VerifiedTipCircuit` mode (`C3`):
/// appends the verified whole-tip transition stage account `tip_validity_stage`.
pub fn ix_settle_spine_tip_verified_paired(
    program: &Address,
    settler: &Address,
    pkf_stage: &Address,
    tip_validity_stage: &Address,
    vault: &Address,
    verifier: &Address,
    args: &SettleSpineTipVerifiedArgs,
) -> Instruction {
    let mut metas = vec![
        AccountMeta::new(*settler, true),
        AccountMeta::new(*pkf_stage, false),
        AccountMeta::new(*vault, false),
        AccountMeta::new_readonly(*verifier, false),
    ];
    if args.fields.payouts_total > 0 {
        let cap = spine_domain_cap_pda(program, vault, args.source_domain_id, &[0u8; 32]).0;
        metas.push(AccountMeta::new(cap, false));
    }
    metas.push(AccountMeta::new(*tip_validity_stage, false));
    instruction(program, args.encode().to_vec(), metas)
}

/// PDA `[SEED_POWERCALL_PORT, vault, port_key]` (`DRGPCP01`).
pub fn powercall_port_pda(program: &Address, vault: &Address, port_key: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_POWERCALL_PORT, vault.as_ref(), port_key], program)
}

/// PDA `[SEED_POWERCALL_ASYNC, vault, soon_id_le8]` (`DRGPCA01`).
pub fn powercall_async_pda(program: &Address, vault: &Address, soon_id: u64) -> (Address, u8) {
    Address::find_program_address(
        &[SEED_POWERCALL_ASYNC, vault.as_ref(), &soon_id.to_le_bytes()],
        program,
    )
}

/// `POWERCALL_CONSUME_PORT` (`104`) instruction builder.
pub fn ix_powercall_consume_port(
    program: &Address,
    caller: &Address,
    zk_stage: &Address,
    vault: &Address,
    verifier: &Address,
    args: &PowercallConsumePortArgs,
) -> Option<Instruction> {
    let port_key = args.port_key(vault.as_array()).ok()?;
    let port_nf = powercall_port_pda(program, vault, &port_key).0;
    Some(instruction(
        program,
        args.encode().to_vec(),
        vec![
            AccountMeta::new(*caller, true),
            AccountMeta::new(*zk_stage, false),
            AccountMeta::new_readonly(*vault, false),
            AccountMeta::new(port_nf, false),
            AccountMeta::new_readonly(*verifier, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    ))
}

/// `POWERCALL_SEND_ASYNC` (`105`) instruction builder.
pub fn ix_powercall_send_async(
    program: &Address,
    caller: &Address,
    vault: &Address,
    args: &PowercallSendAsyncArgs,
) -> Instruction {
    let escrow = powercall_async_pda(program, vault, args.soon_id).0;
    instruction(
        program,
        args.encode().to_vec(),
        vec![
            AccountMeta::new(*caller, true),
            AccountMeta::new_readonly(*vault, false),
            AccountMeta::new(escrow, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

/// `FULFILL_POWERCALL` (`106`) instruction builder.
pub fn ix_fulfill_powercall(
    program: &Address,
    fulfiller: &Address,
    zk_stage: &Address,
    vault: &Address,
    callback_recipient: &Address,
    verifier: &Address,
    args: &FulfillPowercallArgs,
) -> Instruction {
    let escrow = powercall_async_pda(program, vault, args.soon_id).0;
    instruction(
        program,
        args.encode().to_vec(),
        vec![
            AccountMeta::new(*fulfiller, true),
            AccountMeta::new(*zk_stage, false),
            AccountMeta::new_readonly(*vault, false),
            AccountMeta::new(escrow, false),
            AccountMeta::new(*callback_recipient, false),
            AccountMeta::new_readonly(*verifier, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

/// `REFUND_EXPIRED_POWERCALL` (`107`) instruction builder.
pub fn ix_refund_expired_powercall(
    program: &Address,
    vault: &Address,
    soon_id: u64,
    caller: &Address,
) -> Instruction {
    let escrow = powercall_async_pda(program, vault, soon_id).0;
    instruction(
        program,
        vec![ix::REFUND_EXPIRED_POWERCALL],
        vec![
            AccountMeta::new_readonly(*vault, false),
            AccountMeta::new(escrow, false),
            AccountMeta::new(*caller, false),
        ],
    )
}

/// `EXECUTE_ANCHORCALL` (`108`) instruction builder.
pub fn ix_execute_anchorcall(
    program: &Address,
    relayer: &Address,
    zk_stage: &Address,
    vault: &Address,
    recipient: &Address,
    verifier: &Address,
    args: &ExecuteAnchorcallSolArgs,
) -> Instruction {
    let nf_marker = spine_payout_nf_pda(program, vault, &args.nullifier).0;
    instruction(
        program,
        args.encode().to_vec(),
        vec![
            AccountMeta::new(*relayer, true),
            AccountMeta::new(*zk_stage, false),
            AccountMeta::new(*vault, false),
            AccountMeta::new(nf_marker, false),
            AccountMeta::new(*recipient, false),
            AccountMeta::new_readonly(*verifier, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

/// Signed v1 packet plan for a fresh evidence account. The owner pays every
/// packet and the evidence keypair co-signs the first. Creation and initialization
/// share the first writes. Use the rent minimum for [`spine_evidence_account_len`].
pub fn ixs_stage_spine_evidence(
    program: &Address,
    owner: &Address,
    evidence: &Address,
    payload: &[u8],
    rent: u64,
) -> Vec<Vec<Instruction>> {
    use crate::pool_tab::{zk_v1_config, SOLANA_V1_TX_MAX_BYTES};
    use dreggference_wire::scan_slash::MAX_WRITE_CHUNK;
    use solana_message::{v1::Message, Hash};

    let mut packet = vec![
        ix_create_scan_evidence_account(program, owner, evidence, rent, spine_evidence_account_len(payload)),
        ix_init_scan_evidence(program, owner, evidence),
    ];
    // Measure just two v1 shapes. A partial fourth write fits beside
    // three complete writes, so cut the payload at the packet boundary
    // before dividing each packet into contract-sized chunks.
    let capacity = |mut ixs: Vec<Instruction>, signatures: usize| {
        ixs.extend(writes_at(program, owner, evidence, 0, &[0; 3 * MAX_WRITE_CHUNK + 1]));
        let msg = Message::try_compile_with_config(owner, &ixs, Hash::default(), zk_v1_config(None))
            .expect("fixed evidence packet");
        (SOLANA_V1_TX_MAX_BYTES + 3 * MAX_WRITE_CHUNK + 1 - (1 + msg.size() + 64 * signatures))
            .min(4 * MAX_WRITE_CHUNK)
    };
    let first = capacity(packet.clone(), 2);
    let rest = capacity(Vec::new(), 1);
    let mut txs = Vec::new();
    let mut offset = 0;
    loop {
        let end = payload.len().min(offset + if offset == 0 { first } else { rest });
        packet.extend(writes_at(program, owner, evidence, offset, &payload[offset..end]));
        txs.push(packet);
        if end == payload.len() {
            break;
        }
        offset = end;
        packet = Vec::new();
    }
    txs
}

/// Byte length of an evidence account holding `payload`.
pub fn spine_evidence_account_len(payload: &[u8]) -> usize {
    ScanEvidenceHeader::LEN + payload.len()
}

// -------------------------------------------------------------------------------------------------
// The outbox
// -------------------------------------------------------------------------------------------------

/// Host mirror of a vault's append-only outbox: a 4-ary `TurboSHAKE256` tree of depth
/// [`POOL_QUAD_DEPTH`] whose leaves are the payouts' notes
/// ([`OutboxPayoutClaim::note`]).
#[derive(Clone, Debug)]
pub struct SpineOutbox {
    vault: [u8; 32],
    tree: SparseQuadPoolTree,
    payouts: Vec<OutboxPayout>,
}

/// Everything a claimant needs to prove and claim one payout.
#[derive(Clone, Debug)]
pub struct OutboxPayoutProofInput {
    pub claim: OutboxPayoutClaim,
    /// The outbox circuit's word trace (the pool-spend circuit's layout).
    pub witness: Vec<u64>,
    /// Its public words, `(index, value)`.
    pub public_words: Vec<(u16, u64)>,
}

impl SpineOutbox {
    pub fn new(vault: &Address) -> Self {
        Self {
            vault: vault.to_bytes(),
            tree: SparseQuadPoolTree::new(POOL_QUAD_DEPTH).expect("depth 10"),
            payouts: Vec::new(),
        }
    }

    fn claim_of(&self, p: &OutboxPayout, outbox_root: [u8; 32]) -> OutboxPayoutClaim {
        OutboxPayoutClaim {
            vault: self.vault,
            outbox_root,
            recipient: p.recipient,
            amount_lamports: p.amount_lamports,
            payout_nonce: p.payout_nonce,
        }
    }

    /// Append `payout`, returning its index.
    pub fn push(&mut self, payout: OutboxPayout) -> Option<u32> {
        let leaf = self.claim_of(&payout, [0u8; 32]).note().leaf;
        let (index, _) = self.tree.insert(leaf)?;
        self.payouts.push(payout);
        Some(index)
    }

    pub fn root(&self) -> [u8; 32] {
        self.tree.root()
    }

    pub fn len(&self) -> u32 {
        self.payouts.len() as u32
    }

    pub fn is_empty(&self) -> bool {
        self.payouts.is_empty()
    }

    pub fn vault(&self) -> [u8; 32] {
        self.vault
    }

    /// The proof input for payout `index` against the outbox as it stood after its first
    /// `outbox_len` payouts (a finalized root the vault still knows), bound to `program`.
    pub fn payout_witness(&self, program: &Address, index: u32, outbox_len: u32) -> Option<OutboxPayoutProofInput> {
        let payout = *self.payouts.get(index as usize)?;
        let (path, root) = self.tree.opening_at(index, outbox_len)?;
        let path: [QuadStep; POOL_QUAD_DEPTH] = path.try_into().ok()?;
        let claim = self.claim_of(&payout, root);
        let program = program.to_bytes();
        let witness = pool_spend_witness(&claim.payout_seed(), &[0u8; 32], &path, &claim.binding(&program));
        let public_words = dreggference_wire::anon_pool::zk_public_words(
            &claim.outbox_root,
            &claim.note().nullifier,
            &claim.binding(&program),
        )
        .iter()
        .enumerate()
        .map(|(i, w)| (i as u16, *w))
        .collect();
        Some(OutboxPayoutProofInput { claim, witness, public_words })
    }
}

/// A block's payouts go to the outbox through [`SpineBlock::build`], which also takes the fault 4
/// witness of each append.
impl SpineOutboxAppend for SpineOutbox {
    fn rail(&self) -> u8 {
        outbox_rail::POOL_QUAD
    }

    fn root32(&self) -> [u8; 32] {
        self.tree.root()
    }

    fn count(&self) -> u64 {
        self.payouts.len() as u64
    }

    fn append_payout(&mut self, vault: &[u8; 32], payout: &OutboxPayout) -> Option<Vec<u8>> {
        if vault != &self.vault {
            return None;
        }
        let w = self.tree.append_payout(vault, payout)?;
        self.payouts.push(*payout);
        Some(w)
    }
}

// -------------------------------------------------------------------------------------------------
// The outbox on the prefix-spine `SLBC` rail
// -------------------------------------------------------------------------------------------------

/// The Lean-emitted `SLBC` bytes of `PanZk.Bushel.PrefixSpine.prefixSpineSlabCircuit 4`: the
/// outbox-inclusion circuit of the prefix-spine rail (`dreggference_wire::spine_outbox`). A
/// vault takes the rail by pinning as `SpineVaultRules::outbox_vk_digest` the digest the proof
/// verifier freezes for these bytes (`dreggference_wire::spine_outbox::SPINE_OUTBOX_SLBC_VK_DIGEST`), and a
/// payout is proved with `dsig_solana_wire::prover::prove_slbc_for_sbf` on
/// [`SpineOutboxProofInput::witness`].
pub const OUTBOX_SPINE_SLBC: &[u8] = include_bytes!("../../../../panzk/crates/panzk-zkvm/descriptors/prefix_spine_d4.slbc");

/// Host mirror of one outbox tree of the prefix-spine rail (at most 16 payouts per root).
#[derive(Clone, Debug)]
pub struct SpineOutboxSlbc {
    vault: [u8; 32],
    tree: SpineOutboxTree,
    payouts: Vec<OutboxPayout>,
}

/// Everything a claimant needs to prove and claim one payout on the prefix-spine rail.
#[derive(Clone, Debug)]
pub struct SpineOutboxProofInput {
    pub claim: SpineOutboxClaim,
    /// The circuit's word trace.
    pub witness: Vec<u64>,
    /// Its public words, `(index, value)`, in the circuit's order.
    pub public_words: Vec<(u16, u64)>,
}

impl SpineOutboxSlbc {
    pub fn new(vault: &Address) -> Self {
        Self { vault: vault.to_bytes(), tree: SpineOutboxTree::new(), payouts: Vec::new() }
    }

    /// Append `payout`, returning its slot; `None` when the tree is full.
    pub fn push(&mut self, payout: OutboxPayout) -> Option<usize> {
        let leaf = payout_leaf(&self.vault, &payout.recipient, payout.amount_lamports, &payout.payout_nonce);
        let slot = self.tree.push(leaf)?;
        self.payouts.push(payout);
        Some(slot)
    }

    /// The `32 B` outbox root a `SpineTip` asserts for this tree.
    pub fn root(&self) -> [u8; 32] {
        outbox_root32(&self.tree.root())
    }

    pub fn len(&self) -> usize {
        self.payouts.len()
    }

    pub fn is_empty(&self) -> bool {
        self.payouts.is_empty()
    }

    /// The proof input for the payout in slot `index` against the tree as it is, bound to
    /// `program`.
    pub fn payout_witness(&self, program: &Address, index: usize) -> Option<SpineOutboxProofInput> {
        let payout = *self.payouts.get(index)?;
        let claim = SpineOutboxClaim {
            vault: self.vault,
            outbox_root: self.tree.root(),
            recipient: payout.recipient,
            amount_lamports: payout.amount_lamports,
            payout_nonce: payout.payout_nonce,
        };
        let program = program.to_bytes();
        let witness = spine_outbox_witness(&claim.leaf(), index, &self.tree.siblings(index)?, &claim.salt(&program));
        let public_words = SPINE_OUTBOX_PUB_WORD_INDEX.into_iter().zip(claim.public_words(&program)).collect();
        Some(SpineOutboxProofInput { claim, witness, public_words })
    }
}

impl SpineOutboxAppend for SpineOutboxSlbc {
    fn rail(&self) -> u8 {
        outbox_rail::PREFIX_SPINE_SLBC
    }

    fn root32(&self) -> [u8; 32] {
        self.root()
    }

    fn count(&self) -> u64 {
        self.payouts.len() as u64
    }

    fn append_payout(&mut self, vault: &[u8; 32], payout: &OutboxPayout) -> Option<Vec<u8>> {
        if vault != &self.vault {
            return None;
        }
        let w = self.tree.append_payout(vault, payout)?;
        self.payouts.push(*payout);
        Some(w)
    }
}

/// `CLAIM_ZK_SPINE_OUTBOX` on the prefix-spine rail: pay `claim` from its vault, consuming the
/// verified stage `zk_stage` that `fee_payer` wrote in `verifier`.
pub fn ix_claim_zk_spine_outbox_slbc(
    program: &Address,
    fee_payer: &Address,
    zk_stage: &Address,
    verifier: &Address,
    claim: &SpineOutboxClaim,
) -> Instruction {
    let vault = Address::new_from_array(claim.vault);
    let mut data = vec![ix::CLAIM_ZK_SPINE_OUTBOX];
    data.extend_from_slice(&encode_spine_claim_body(claim));
    instruction(
        program,
        data,
        vec![
            AccountMeta::new(*fee_payer, true),
            AccountMeta::new(*zk_stage, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(spine_payout_nf_pda(program, &vault, &claim.payout_nonce).0, false),
            AccountMeta::new(Address::new_from_array(claim.recipient), false),
            AccountMeta::new_readonly(*verifier, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::spine_vault::{decode_claim_outbox, InitSpineVaultArgs, MIN_SPINE_WINDOW_SLOTS};

    /// A real `SolanaKeccakSlab` proof of an outbox payout under the Lean prefix-spine circuit:
    /// its public words are the claim's statement, and the frozen key digest is the one a vault
    /// on this rail pins.
    #[test]
    fn the_prefix_spine_rail_proves_a_payout_for_the_sbf_verifier() {
        use dreggference_wire::spine_outbox::decode_spine_claim_body;
        use dsig_solana_sbf::prover::{encode_slbc_vk_payload_for_sbf, prove_slbc_for_sbf};
        let program = Address::new_from_array([7; 32]);
        let vault = Address::new_from_array([9; 32]);
        let mut outbox = SpineOutboxSlbc::new(&vault);
        for i in 0..5u8 {
            outbox.push(OutboxPayout { recipient: [i; 32], amount_lamports: 10 + i as u64, payout_nonce: [0x40 + i; 32] }).unwrap();
        }
        let (vk_payload, vk_digest) = encode_slbc_vk_payload_for_sbf(OUTBOX_SPINE_SLBC).expect("the circuit fits the SBF verifier");
        let input = outbox.payout_witness(&program, 3).unwrap();
        let out = prove_slbc_for_sbf(OUTBOX_SPINE_SLBC, &[&input.witness], &[0x0B; 32]).expect("an honest payout proves");
        assert_eq!(out.vk_payload, vk_payload);
        assert_eq!(out.pub_words, vec![input.public_words.clone()]);
        assert_eq!(vk_digest, dreggference_wire::spine_outbox::SPINE_OUTBOX_SLBC_VK_DIGEST, "the pinned digest is the Lean circuit's");

        // The instruction carries the `50 B` root next to the `32 B` one the tip asserted.
        let c = ix_claim_zk_spine_outbox_slbc(&program, &vault, &vault, &vault, &input.claim);
        assert_eq!(c.data[0], ix::CLAIM_ZK_SPINE_OUTBOX);
        assert_eq!(decode_spine_claim_body(&c.data[1..]), Some((outbox.root(), 13, [0x43; 32], input.claim.outbox_root)));
        assert_eq!(decode_claim_outbox(&c.data[1..]), None);

        // A trace of a payout the tree does not hold proves, but for another root than the
        // tree's: no statement the vault would accept.
        let stranger = payout_leaf(&vault.to_bytes(), &[0x77; 32], 1_000_000, &[0x55; 32]);
        let forged_claim = SpineOutboxClaim { recipient: [0x77; 32], amount_lamports: 1_000_000, payout_nonce: [0x55; 32], ..input.claim };
        let forged = spine_outbox_witness(&stranger, 3, &outbox.tree.siblings(3).unwrap(), &forged_claim.salt(&program.to_bytes()));
        let out = prove_slbc_for_sbf(OUTBOX_SPINE_SLBC, &[&forged], &[1; 32]).expect("a consistent trace proves its own statement");
        let wanted: Vec<(u16, u64)> = SPINE_OUTBOX_PUB_WORD_INDEX.into_iter().zip(forged_claim.public_words(&program.to_bytes())).collect();
        assert_ne!(out.pub_words[0][..14], wanted[..14]);
        assert_eq!(out.pub_words[0][14..], wanted[14..]);
        assert!(outbox.payout_witness(&program, 5).is_none());
    }

    #[test]
    fn builders_name_the_derived_accounts_and_encode_their_bodies() {
        let program = Address::new_from_array([7; 32]);
        let rules = SpineVaultRules {
            spine_id: [1; 32],
            agent_bushel_id: 2,
            agent_instance_id: 3,
            verifier_program: [4; 32],
            outbox_vk_digest: [5; 32],
            challenge_window_slots: MIN_SPINE_WINDOW_SLOTS,
            asserter_bond_lamports: dreggference_wire::spine_vault::MIN_ASSERTER_BOND_LAMPORTS,
            challenger_bond_lamports: dreggference_wire::spine_vault::MIN_CHALLENGER_RESPONSE_BOND,
            genesis_tip_root: [6; 32],
            admitted_lane_vk_root: [10; 32],
            genesis_agent_state_root: [11; 32],
            outbox_rail: outbox_rail::POOL_QUAD,
        };
        let creator = Address::new_from_array([8; 32]);
        let init = ix_init_zk_spine_vault(&program, &creator, &InitSpineVaultArgs { rules, initial_deposit: 9 });
        let vault = zk_spine_vault_pda(&program, &rules).0;
        assert_eq!(init.accounts[1].pubkey, vault);
        assert_eq!(InitSpineVaultArgs::decode(&init.data[1..]).unwrap().rules, rules);
        let other = SpineVaultRules { challenge_window_slots: MIN_SPINE_WINDOW_SLOTS + 1, ..rules };
        assert_ne!(zk_spine_vault_pda(&program, &other).0, vault, "the rules are in the address");

        let claim = OutboxPayoutClaim {
            vault: vault.to_bytes(),
            outbox_root: [3; 32],
            recipient: [4; 32],
            amount_lamports: 5,
            payout_nonce: [6; 32],
        };
        let c = ix_claim_zk_spine_outbox(&program, &creator, &creator, &creator, &claim);
        assert_eq!(c.accounts[3].pubkey, spine_payout_nf_pda(&program, &vault, &[6; 32]).0);
        assert_eq!(decode_claim_outbox(&c.data[1..]), Some(([3; 32], 5, [6; 32])));
    }

    #[test]
    fn outbox_witness_satisfies_the_statement_it_claims() {
        let program = Address::new_from_array([7; 32]);
        let vault = Address::new_from_array([9; 32]);
        let mut outbox = SpineOutbox::new(&vault);
        for i in 0..5u8 {
            outbox
                .push(OutboxPayout { recipient: [i; 32], amount_lamports: 10 + i as u64, payout_nonce: [0x40 + i; 32] })
                .unwrap();
        }
        let at_three = outbox.payout_witness(&program, 1, 3).unwrap();
        let latest = outbox.payout_witness(&program, 1, 5).unwrap();
        assert_ne!(at_three.claim.outbox_root, latest.claim.outbox_root);
        assert_eq!(latest.claim.outbox_root, outbox.root());
        for input in [&at_three, &latest] {
            let words: Vec<u64> = input.public_words.iter().map(|(_, w)| *w).collect();
            assert_eq!(&input.witness[..12], &words[..]);
            assert_eq!(input.claim.amount_lamports, 11);
        }
        assert!(outbox.payout_witness(&program, 5, 5).is_none());
    }
}

/// Open-solver native SOL reservations.
pub mod origin;

#[test]
fn staged_evidence_routes_only_supported_faults() {
    let program = Address::new_unique();
    let responder = Address::new_unique();
    let evidence = Address::new_unique();
    for (fault, op) in [
        (FaultKind::ReceiptHeaderFold, Some(ix::RESPOND_SPINE_HEADER_FOLD)),
        (FaultKind::NullifierGapInsertion { step_idx: 63 }, Some(ix::RESPOND_SPINE_NFT_GAP)),
        (FaultKind::OutboxAppend { step_idx: 63 }, Some(ix::RESPOND_SPINE_OUTBOX_APPEND)),
        (FaultKind::ObjectLaneProof { lane_idx: 0 }, None),
        (FaultKind::NullifierGapInsertion { step_idx: 64 }, None),
        (FaultKind::OutboxAppend { step_idx: 64 }, None),
    ] {
        let d = SpineDispute {
            vault: Address::new_unique(),
            tip: Address::new_unique(),
            fault,
            asserter: Address::new_unique(),
            challenger: Address::new_unique(),
        };
        let built = ix_respond_spine_evidence(&program, &responder, &d, &evidence);
        assert_eq!(built.map(|i| i.data), op.map(|code| vec![code]));
    }
}

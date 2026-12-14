// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc keyless `ZkSpineVault` treasury and its optimistic respond-or-slash `SpineTip`
//! bridge (instructions `80..=90`, `0 B` heap).
//!
//! The rules, layouts and every fault check live in [`dreggference_wire::spine_vault`]; this
//! module supplies account checks, custody and the verifier CPI. No instruction here reads an
//! owner key: lamports leave the vault only as a payout whose outbox proof the pinned verifier
//! accepted, and bonds move only by the window and fault rules.
//!
//! Account discipline: every program account is checked for owner, discriminator and canonical
//! PDA bump before it is read; the bond-holding PDAs (vault, tip, challenge) are distinct by
//! derivation, and every lamport move between two indexed accounts refuses an aliased pair. An
//! asserter may challenge its own tip (asserter and challenger may then be the same account):
//! answering or slashing still works, and the slash returns only the `10%` finder share.

use dreggference_wire::anon_pool::{
    check_zk_receipt_min_tier, ZK_OP_FINALIZE_EPHEMERAL_CLOSE, ZK_RECEIPT_TIER,
    ZK_RECEIPT_TIER_STANDARD128,
};
use dreggference_wire::protocol::{DreggError, NATIVE_SOL_MINT};
use dreggference_wire::scan_slash::ScanEvidenceHeader;
use dreggference_wire::spine_outbox::{decode_spine_claim_body, SpineOutboxClaim};
use dreggference_wire::spine_vault::{
    accounts as acc, decode_claim_outbox, object_lane_obligation, outbox_rail, spine_slash_split,
    tip_status, verify_header_fold, verify_nft_gap_step, verify_outbox_append_step,
    DepositDomainInflowArgs, DomainBalanceSheet, ExecuteAnchorcallSolArgs, FaultKind,
    FulfillPowercallArgs, InitSpineVaultArgs, ObjectLaneAnswer, OutboxPayoutClaim,
    PowercallAsyncEscrow, PowercallConsumePortArgs, PowercallPortRecord, PowercallSendAsyncArgs,
    SettleSpineTipVerifiedArgs, SpineChallenge, SpineError, SpinePayoutRecord, SpineTipAssertion,
    SpineTipFields, ValidityReceiptMode, ZkSpineVault, SEED_POWERCALL_ASYNC, SEED_POWERCALL_PORT,
    SEED_SPINE_CHALLENGE, SEED_SPINE_DOMAIN_CAP, SEED_SPINE_PAYOUT_NF, SEED_SPINE_TIP,
    SEED_ZK_SPINE_VAULT, SPINE_FAULT_CODES,
};
use pinocchio::{
    cpi::Seed,
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::Clock, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;

use crate::cpi::{create_pda_account, err, transfer_pda_lamports_indexed, verify_pda, writable_data};
use crate::processor::{check_bump, require_program_owned};

#[inline]
fn serr(e: SpineError) -> ProgramError {
    err(e.into())
}

fn invalid() -> ProgramError {
    serr(SpineError::InvalidAccount)
}

fn now_slot() -> Result<u64, ProgramError> {
    Ok(Clock::get()?.slot)
}

// -------------------------------------------------------------------------------------------------
// Loading and storing
// -------------------------------------------------------------------------------------------------

fn load_vault(account: &AccountView, program: &Address) -> Result<ZkSpineVault, ProgramError> {
    require_program_owned(account, program)?;
    let vault = ZkSpineVault::unpack(&account.try_borrow()?).ok_or(invalid())?;
    let r = &vault.rules;
    check_bump(
        account,
        program,
        &[
            SEED_ZK_SPINE_VAULT,
            &r.spine_id,
            &r.agent_bushel_id.to_le_bytes(),
            &r.agent_instance_id.to_le_bytes(),
            &r.digest(),
        ],
        vault.bump,
    )?;
    Ok(vault)
}

fn store_vault(account: &mut AccountView, vault: &ZkSpineVault) -> ProgramResult {
    vault.pack(&mut writable_data(account)?).ok_or(invalid())
}

/// The tip in `account`, checked to be a tip of the vault at `vault`.
fn load_tip(account: &AccountView, program: &Address, vault: &Address) -> Result<SpineTipAssertion, ProgramError> {
    require_program_owned(account, program)?;
    let tip = SpineTipAssertion::unpack(&account.try_borrow()?).ok_or(invalid())?;
    if &tip.vault != vault.as_array() {
        return Err(invalid());
    }
    check_bump(account, program, &[SEED_SPINE_TIP, &tip.vault, &tip.seq.to_le_bytes()], tip.bump)?;
    Ok(tip)
}

fn store_tip(account: &mut AccountView, tip: &SpineTipAssertion) -> ProgramResult {
    tip.pack(&mut writable_data(account)?).ok_or(invalid())
}

/// The challenge in `account`, checked to be a challenge of the tip at `tip`.
fn load_challenge(account: &AccountView, program: &Address, tip: &Address) -> Result<SpineChallenge, ProgramError> {
    require_program_owned(account, program)?;
    let c = SpineChallenge::unpack(&account.try_borrow()?).ok_or(invalid())?;
    if &c.tip != tip.as_array() {
        return Err(invalid());
    }
    check_bump(account, program, &[SEED_SPINE_CHALLENGE, &c.tip, &c.fault.code()], c.bump)?;
    Ok(c)
}

/// Every pair of `idx` names a different account.
fn distinct(accounts: &[AccountView], idx: &[usize]) -> ProgramResult {
    for i in 0..idx.len() {
        for j in i + 1..idx.len() {
            if accounts[idx[i]].address() == accounts[idx[j]].address() {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

/// Close the program account at `pda`, sending all its lamports to `to`.
fn close_indexed(accounts: &mut [AccountView], pda: usize, to: usize) -> ProgramResult {
    let all = accounts[pda].lamports();
    transfer_pda_lamports_indexed(accounts, pda, to, all)?;
    accounts[pda].close()
}

/// Lamports of the vault above its rent-exempt minimum.
fn spendable(vault: &AccountView) -> Result<u64, ProgramError> {
    let rent_min = Rent::get()?.try_minimum_balance(ZkSpineVault::LEN)?;
    Ok(vault.lamports().saturating_sub(rent_min))
}

/// Invoke the pinned verifier's zero-rent finalize on `stage` (written by `writer`, who gets its
/// rent back) and accept the returned receipt only for `(vk_digest, statements_root)`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn consume_verified_stage(
    accounts: &[AccountView],
    writer: usize,
    stage: usize,
    verifier: usize,
    verifier_program: &[u8; 32],
    vk_digest: &[u8; 32],
    statements_root: &[u8; 32],
    refused: SpineError,
) -> ProgramResult {
    consume_verified_stage_min_tier(
        accounts,
        writer,
        stage,
        verifier,
        verifier_program,
        vk_digest,
        statements_root,
        ZK_RECEIPT_TIER,
        refused,
    )
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn consume_verified_stage_min_tier(
    accounts: &[AccountView],
    writer: usize,
    stage: usize,
    verifier: usize,
    verifier_program: &[u8; 32],
    vk_digest: &[u8; 32],
    statements_root: &[u8; 32],
    min_tier: u8,
    refused: SpineError,
) -> ProgramResult {
    let verifier_account = &accounts[verifier];
    if verifier_account.address().as_array() != verifier_program {
        return Err(serr(refused));
    }
    if !accounts[writer].is_signer() || !accounts[writer].is_writable() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let metas = [
        InstructionAccount::writable_signer(accounts[writer].address()),
        InstructionAccount::writable(accounts[stage].address()),
    ];
    pinocchio::cpi::invoke(
        &InstructionView {
            program_id: verifier_account.address(),
            accounts: &metas,
            data: &[ZK_OP_FINALIZE_EPHEMERAL_CLOSE],
        },
        &[&accounts[writer], &accounts[stage]],
    )?;
    let returned = pinocchio::cpi::get_return_data().ok_or(serr(refused))?;
    check_zk_receipt_min_tier(
        verifier_program,
        vk_digest,
        statements_root,
        min_tier,
        returned.program_id().as_array(),
        returned.as_slice(),
    )
    .map(|_| ())
    .map_err(|_| serr(refused))
}

// -------------------------------------------------------------------------------------------------
// INIT_ZK_SPINE_VAULT (80)
// -------------------------------------------------------------------------------------------------

/// `INIT_ZK_SPINE_VAULT`: `[creator (signer, w), vault (w), system]`. Anyone creates the vault of
/// a spine under the rules its address commits to, optionally with a first deposit. The creator
/// gets no rights over it.
#[inline(never)]
pub(crate) fn init_vault(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::INIT_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = InitSpineVaultArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let r = args.rules;
    r.validate().map_err(serr)?;
    let (bushel, instance, digest) =
        (r.agent_bushel_id.to_le_bytes(), r.agent_instance_id.to_le_bytes(), r.digest());
    let bump = verify_pda(
        accounts[1].address(),
        &[SEED_ZK_SPINE_VAULT, &r.spine_id, &bushel, &instance, &digest],
        program,
    )?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[1],
        ZkSpineVault::LEN,
        program,
        &[
            Seed::from(SEED_ZK_SPINE_VAULT),
            Seed::from(&r.spine_id[..]),
            Seed::from(&bushel[..]),
            Seed::from(&instance[..]),
            Seed::from(&digest[..]),
            Seed::from(&bump_s),
        ],
    )?;
    store_vault(&mut accounts[1], &ZkSpineVault::genesis(r, bump).ok_or(invalid())?)?;
    if args.initial_deposit > 0 {
        Transfer { from: &accounts[0], to: &accounts[1], lamports: args.initial_deposit }.invoke()?;
    }
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// ASSERT_SPINE_TIP (81)
// -------------------------------------------------------------------------------------------------

/// `ASSERT_SPINE_TIP`, body [`SpineTipFields`]: `[asserter (signer, w), vault (w), tip (w),
/// system]`. Posts the next tip and escrows in it the asserter bond for its value
/// ([`dreggference_wire::spine_vault::SpineVaultRules::tip_bond`]: at least `payouts_total`).
#[inline(never)]
pub(crate) fn assert_tip(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::ASSERT_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let fields = SpineTipFields::from_bytes(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let mut vault = load_vault(&accounts[1], program)?;
    vault.admit_tip(&fields, spendable(&accounts[1])?).map_err(serr)?;
    if !fields.root_matches() {
        return Err(serr(SpineError::InvalidTip));
    }
    let seq = vault.next_tip_seq;
    let seq_le = seq.to_le_bytes();
    let vault_key = *accounts[1].address().as_array();
    let bump = verify_pda(accounts[2].address(), &[SEED_SPINE_TIP, &vault_key, &seq_le], program)?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[2],
        SpineTipAssertion::LEN,
        program,
        &[
            Seed::from(SEED_SPINE_TIP),
            Seed::from(&vault_key[..]),
            Seed::from(&seq_le[..]),
            Seed::from(&bump_s),
        ],
    )?;
    let bond = vault.rules.tip_bond(fields.payouts_total);
    Transfer { from: &accounts[0], to: &accounts[2], lamports: bond }.invoke()?;
    let asserted_slot = now_slot()?;
    let tip = SpineTipAssertion {
        vault: vault_key,
        seq,
        asserter: *accounts[0].address().as_array(),
        height: fields.height,
        fields,
        asserted_slot,
        challenge_deadline_slot: SpineTipAssertion::first_deadline(&vault.rules, asserted_slot)
            .ok_or(err(DreggError::ArithmeticOverflow))?,
        bond_lamports: bond,
        open_challenges: 0,
        answered_faults: [0; SPINE_FAULT_CODES / 8],
        status: tip_status::PENDING,
        bump,
    };
    store_tip(&mut accounts[2], &tip)?;
    vault.pending_tip_seq = seq;
    vault.next_tip_seq = seq.checked_add(1).ok_or(err(DreggError::ArithmeticOverflow))?;
    store_vault(&mut accounts[1], &vault)
}

// -------------------------------------------------------------------------------------------------
// CHALLENGE_SPINE_TIP (82)
// -------------------------------------------------------------------------------------------------

/// `CHALLENGE_SPINE_TIP`, body `fault.code()`: `[challenger (signer, w), vault, tip (w),
/// challenge (w), system]`. Opens one fault against the pending tip until its
/// `challenge_deadline_slot` and escrows the challenger bond; the answer is due one window later.
/// A fault the asserter already answered on this tip is refused (GLM V-2).
#[inline(never)]
pub(crate) fn challenge(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::CHALLENGE_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let code: [u8; 2] = body.try_into().map_err(|_| err(DreggError::InvalidInstruction))?;
    let fault = FaultKind::from_code(code).ok_or(serr(SpineError::InvalidFault))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let vault = load_vault(&accounts[1], program)?;
    let mut tip = load_tip(&accounts[2], program, accounts[1].address())?;
    if tip.seq != vault.pending_tip_seq {
        return Err(serr(SpineError::InvalidTip));
    }
    let now = now_slot()?;
    tip.challengeable(fault, now).map_err(serr)?;
    let tip_key = *accounts[2].address().as_array();
    let bump = verify_pda(accounts[3].address(), &[SEED_SPINE_CHALLENGE, &tip_key, &code], program)?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[3],
        SpineChallenge::LEN,
        program,
        &[
            Seed::from(SEED_SPINE_CHALLENGE),
            Seed::from(&tip_key[..]),
            Seed::from(&code[..]),
            Seed::from(&bump_s),
        ],
    )?;
    let bond = vault.rules.challenger_bond_lamports;
    Transfer { from: &accounts[0], to: &accounts[3], lamports: bond }.invoke()?;
    let c = SpineChallenge {
        tip: tip_key,
        challenger: *accounts[0].address().as_array(),
        fault,
        opened_slot: now,
        respond_deadline_slot: now
            .checked_add(vault.rules.challenge_window_slots)
            .ok_or(err(DreggError::ArithmeticOverflow))?,
        bond_lamports: bond,
        bump,
    };
    c.pack(&mut writable_data(&mut accounts[3])?).ok_or(invalid())?;
    tip.open_challenges = tip.open_challenges.checked_add(1).ok_or(err(DreggError::ArithmeticOverflow))?;
    store_tip(&mut accounts[2], &tip)
}

// -------------------------------------------------------------------------------------------------
// Answers (83..=85)
// -------------------------------------------------------------------------------------------------

struct Answering {
    vault: ZkSpineVault,
    tip: SpineTipAssertion,
    fault: FaultKind,
}

/// The common checks of an answer: `[responder (signer), vault, tip (w), challenge (w),
/// asserter (w), challenger (w), ...]`, the tip pending, the challenge its own and still within
/// its deadline, and the payees the ones the tip and challenge name.
#[inline(never)]
fn begin_answer(program: &Address, accounts: &[AccountView]) -> Result<Answering, ProgramError> {
    if !accounts[acc::RESPONDER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let vault = load_vault(&accounts[acc::VAULT], program)?;
    let tip = load_tip(&accounts[acc::TIP], program, accounts[acc::VAULT].address())?;
    if tip.status != tip_status::PENDING || tip.seq != vault.pending_tip_seq {
        return Err(serr(SpineError::InvalidTip));
    }
    let c = load_challenge(&accounts[acc::CHALLENGE], program, accounts[acc::TIP].address())?;
    if now_slot()? > c.respond_deadline_slot {
        return Err(serr(SpineError::Window));
    }
    if accounts[acc::ASSERTER].address().as_array() != &tip.asserter
        || accounts[acc::CHALLENGER].address().as_array() != &c.challenger
    {
        return Err(err(DreggError::Unauthorized));
    }
    distinct(accounts, &[acc::VAULT, acc::TIP, acc::CHALLENGE, acc::ASSERTER])?;
    distinct(accounts, &[acc::VAULT, acc::TIP, acc::CHALLENGE, acc::CHALLENGER])?;
    Ok(Answering { vault, tip, fault: c.fault })
}

/// The fault is answered: the challenger's bond goes to the asserter, the challenge account's
/// rent back to the challenger, the tip has one open challenge fewer, and its challenge deadline
/// is at least a full window away up to its cap ([`SpineTipAssertion::extend_after_answer`]),
/// and the fault is marked answered so it can never be challenged again. Other open challenges
/// of the tip are untouched.
#[inline(never)]
fn defended(accounts: &mut [AccountView], a: Answering) -> ProgramResult {
    let Answering { vault, mut tip, fault } = a;
    tip.mark_answered(fault);
    let c = SpineChallenge::unpack(&accounts[acc::CHALLENGE].try_borrow()?).ok_or(invalid())?;
    transfer_pda_lamports_indexed(accounts, acc::CHALLENGE, acc::ASSERTER, c.bond_lamports)?;
    close_indexed(accounts, acc::CHALLENGE, acc::CHALLENGER)?;
    tip.open_challenges = tip.open_challenges.checked_sub(1).ok_or(invalid())?;
    tip.extend_after_answer(&vault.rules, now_slot()?).map_err(serr)?;
    store_tip(&mut accounts[acc::TIP], &tip)
}

/// The payload of the `DRGSCN01` evidence account at `idx` (anyone's: it proves itself).
fn evidence_payload<'a>(
    account: &'a AccountView,
    program: &Address,
) -> Result<pinocchio::account::Ref<'a, [u8]>, ProgramError> {
    require_program_owned(account, program)?;
    let data = account.try_borrow()?;
    ScanEvidenceHeader::unpack(&data).ok_or(serr(SpineError::InvalidResponse))?;
    Ok(pinocchio::account::Ref::map(data, |d| &d[ScanEvidenceHeader::LEN..]))
}

/// `RESPOND_SPINE_HEADER_FOLD`: answer [`FaultKind::ReceiptHeaderFold`] with the block's lanes
/// staged in an evidence account ([`verify_header_fold`]).
#[inline(never)]
pub(crate) fn respond_header_fold(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::RESPOND_EVIDENCE_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let a = begin_answer(program, accounts)?;
    if a.fault != FaultKind::ReceiptHeaderFold {
        return Err(serr(SpineError::InvalidFault));
    }
    {
        let payload = evidence_payload(&accounts[acc::EVIDENCE], program)?;
        verify_header_fold(&a.tip.fields, &payload).map_err(serr)?;
    }
    defended(accounts, a)
}

/// `RESPOND_SPINE_NFT_GAP`: answer [`FaultKind::NullifierGapInsertion`] with the step's lane
/// openings and gap witness staged in an evidence account ([`verify_nft_gap_step`]).
#[inline(never)]
pub(crate) fn respond_nft_gap(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::RESPOND_EVIDENCE_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let a = begin_answer(program, accounts)?;
    let FaultKind::NullifierGapInsertion { step_idx } = a.fault else {
        return Err(serr(SpineError::InvalidFault));
    };
    {
        let payload = evidence_payload(&accounts[acc::EVIDENCE], program)?;
        verify_nft_gap_step(&a.tip.fields, &a.vault.finalized_nft_root, step_idx, &payload)
            .map_err(serr)?;
    }
    defended(accounts, a)
}

/// `RESPOND_SPINE_OUTBOX_APPEND`: answer [`FaultKind::OutboxAppend`] with the step's lane
/// openings, and for a paying lane its payout fields and the append witness, staged in an
/// evidence account ([`verify_outbox_append_step`]).
#[inline(never)]
pub(crate) fn respond_outbox_append(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::RESPOND_EVIDENCE_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let a = begin_answer(program, accounts)?;
    let FaultKind::OutboxAppend { step_idx } = a.fault else {
        return Err(serr(SpineError::InvalidFault));
    };
    {
        let payload = evidence_payload(&accounts[acc::EVIDENCE], program)?;
        verify_outbox_append_step(
            accounts[acc::VAULT].address().as_array(),
            &a.vault.rules,
            &a.tip.fields,
            &a.vault.finalized_outbox_state(),
            step_idx,
            &payload,
        )
        .map_err(serr)?;
    }
    defended(accounts, a)
}

/// `RESPOND_SPINE_OBJECT_ZK`, body [`ObjectLaneAnswer`]: answer [`FaultKind::ObjectLaneProof`].
/// The lane opens under the tip; a lane with a key needs that key in the vault's admitted-key
/// tree and a verified stage of the pinned verifier, written by the responder, for exactly that
/// key and the lane's own statement, consumed here. A filler lane answers with its opening alone
/// and the stage is not touched.
#[inline(never)]
pub(crate) fn respond_object_zk(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::RESPOND_OBJECT_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if ObjectLaneAnswer::from_bytes(body).is_none() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let a = begin_answer(program, accounts)?;
    verify_object_answer(accounts, &a, body)?;
    defended(accounts, a)
}

/// The object-lane proof checks of [`respond_object_zk`] in their own `#[inline(never)]` frame,
/// borrowing `&Answering` by reference so `ObjectLaneAnswer` (lane opening + admission path) and
/// the `ZkSpineVault` / `SpineTipAssertion` structs never coexist on one `4 KiB` SBF stack frame.
#[inline(never)]
fn verify_object_answer(accounts: &[AccountView], a: &Answering, body: &[u8]) -> ProgramResult {
    let answer = ObjectLaneAnswer::from_bytes(body).ok_or(err(DreggError::InvalidInstruction))?;
    let FaultKind::ObjectLaneProof { lane_idx } = a.fault else {
        return Err(serr(SpineError::InvalidFault));
    };
    if let Some((vk, statements_root)) = object_lane_obligation(
        accounts[acc::VAULT].address().as_array(),
        &a.vault.rules,
        &a.tip.fields,
        lane_idx,
        &answer,
    )
    .map_err(serr)?
    {
        distinct(accounts, &[acc::VAULT, acc::TIP, acc::CHALLENGE, acc::ZK_STAGE, acc::RESPONDER])?;
        consume_verified_stage(
            accounts,
            acc::RESPONDER,
            acc::ZK_STAGE,
            acc::ZK_VERIFIER,
            &a.vault.rules.verifier_program,
            &vk,
            &statements_root,
            SpineError::InvalidResponse,
        )?;
    }
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// SLASH_UNANSWERED_SPINE_TIP (86), CLOSE_SPINE_CHALLENGE (89)
// -------------------------------------------------------------------------------------------------

/// Release one challenge of the tip at `tip_idx`: its account (rent and bond) goes back to the
/// challenger; when it was the last, the tip's account (rent and what is left of its bond) goes
/// to the asserter.
fn release_challenge(
    accounts: &mut [AccountView],
    mut tip: SpineTipAssertion,
    tip_idx: usize,
    challenge_idx: usize,
    asserter_idx: usize,
    challenger_idx: usize,
) -> ProgramResult {
    close_indexed(accounts, challenge_idx, challenger_idx)?;
    tip.open_challenges = tip.open_challenges.checked_sub(1).ok_or(invalid())?;
    if tip.open_challenges == 0 && tip.status == tip_status::CANCELLED {
        close_indexed(accounts, tip_idx, asserter_idx)
    } else {
        store_tip(&mut accounts[tip_idx], &tip)
    }
}

/// `SLASH_UNANSWERED_SPINE_TIP`: `[vault (w), tip (w), challenge (w), asserter (w),
/// challenger (w)]`, anyone after the challenge's deadline. Cancels the tip, pays `10%` of the
/// asserter bond to the challenger and `90%` into the vault, and refunds the challenger's bond.
#[inline(never)]
pub(crate) fn slash_unanswered(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::SLASH_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut vault = load_vault(&accounts[acc::SLASH_VAULT], program)?;
    let mut tip = load_tip(&accounts[acc::SLASH_TIP], program, accounts[acc::SLASH_VAULT].address())?;
    if tip.status != tip_status::PENDING || tip.seq != vault.pending_tip_seq {
        return Err(serr(SpineError::InvalidTip));
    }
    let c = load_challenge(&accounts[acc::SLASH_CHALLENGE], program, accounts[acc::SLASH_TIP].address())?;
    if now_slot()? <= c.respond_deadline_slot {
        return Err(serr(SpineError::Window));
    }
    if accounts[acc::SLASH_ASSERTER].address().as_array() != &tip.asserter
        || accounts[acc::SLASH_CHALLENGER].address().as_array() != &c.challenger
    {
        return Err(err(DreggError::Unauthorized));
    }
    distinct(accounts, &[acc::SLASH_VAULT, acc::SLASH_TIP, acc::SLASH_CHALLENGE, acc::SLASH_ASSERTER])?;
    distinct(accounts, &[acc::SLASH_VAULT, acc::SLASH_TIP, acc::SLASH_CHALLENGE, acc::SLASH_CHALLENGER])?;

    let (finder, to_vault) = spine_slash_split(tip.bond_lamports);
    transfer_pda_lamports_indexed(accounts, acc::SLASH_TIP, acc::SLASH_CHALLENGER, finder)?;
    transfer_pda_lamports_indexed(accounts, acc::SLASH_TIP, acc::SLASH_VAULT, to_vault)?;
    vault.total_slashed_in =
        vault.total_slashed_in.checked_add(to_vault).ok_or(err(DreggError::ArithmeticOverflow))?;
    vault.pending_tip_seq = 0;
    store_vault(&mut accounts[acc::SLASH_VAULT], &vault)?;
    tip.bond_lamports = 0;
    tip.status = tip_status::CANCELLED;
    release_challenge(
        accounts,
        tip,
        acc::SLASH_TIP,
        acc::SLASH_CHALLENGE,
        acc::SLASH_ASSERTER,
        acc::SLASH_CHALLENGER,
    )
}

/// `CLOSE_SPINE_CHALLENGE`: `[vault (w), tip (w), challenge (w), asserter (w), challenger (w)]`,
/// anyone once the tip is cancelled: closes a challenge the slash did not settle. Its bond is
/// forfeited to the vault and only the account's rent goes back to the challenger, so opening
/// every fault on the last slot and collecting the rest back once one lands is not a free bet
/// (GLM V-2). The slashing challenge itself was settled, bond refunded, by the slash.
#[inline(never)]
pub(crate) fn close_challenge(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::CLOSE_CHALLENGE_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut vault = load_vault(&accounts[0], program)?;
    let tip = load_tip(&accounts[1], program, accounts[0].address())?;
    if tip.status != tip_status::CANCELLED {
        return Err(serr(SpineError::InvalidTip));
    }
    let c = load_challenge(&accounts[2], program, accounts[1].address())?;
    if accounts[3].address().as_array() != &tip.asserter
        || accounts[4].address().as_array() != &c.challenger
    {
        return Err(err(DreggError::Unauthorized));
    }
    distinct(accounts, &[0, 1, 2, 3])?;
    distinct(accounts, &[0, 1, 2, 4])?;
    transfer_pda_lamports_indexed(accounts, 2, 0, c.bond_lamports)?;
    vault.total_slashed_in =
        vault.total_slashed_in.checked_add(c.bond_lamports).ok_or(err(DreggError::ArithmeticOverflow))?;
    store_vault(&mut accounts[0], &vault)?;
    release_challenge(accounts, tip, 1, 2, 3, 4)
}

// -------------------------------------------------------------------------------------------------
// FINALIZE_SPINE_TIP (87)
// -------------------------------------------------------------------------------------------------

/// `FINALIZE_SPINE_TIP`:
/// - Zero-payout tip (`3`): `[vault (w), tip (w), asserter (w)]`
/// - Paying tip (`4`): `[vault (w), tip (w), asserter (w), domain_cap (w)]` (`H3` domain containment)
///
/// Anyone may finalize once the tip's challenge deadline has passed with no open challenge.
/// Paying optimistic tips debit the originating domain's pessimistic [`DomainBalanceSheet`]
/// before promoting the tip so no external domain can ever withdraw above its cumulative inflows.
#[inline(never)]
pub(crate) fn finalize_tip(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if (accounts.len() != acc::FINALIZE_LEN && accounts.len() != acc::FINALIZE_CAP_LEN)
        || !body.is_empty()
    {
        return Err(err(DreggError::InvalidInstruction));
    }
    let vault_key = *accounts[0].address().as_array();
    let mut vault = load_vault(&accounts[0], program)?;
    let tip = load_tip(&accounts[1], program, accounts[0].address())?;
    tip.finalizable(now_slot()?).map_err(serr)?;
    if accounts[2].address().as_array() != &tip.asserter {
        return Err(err(DreggError::Unauthorized));
    }
    distinct(accounts, &[0, 1, 2])?;
    if tip.fields.payouts_total > 0 {
        if accounts.len() != acc::FINALIZE_CAP_LEN || tip.fields.source_domain_id == 0 {
            return Err(serr(SpineError::DomainCapExceeded));
        }
        distinct(accounts, &[0, 1, 2, acc::FINALIZE_DOMAIN_CAP])?;
        let mut cap = load_domain_cap(
            &accounts[acc::FINALIZE_DOMAIN_CAP],
            program,
            &vault_key,
            tip.fields.source_domain_id,
            &NATIVE_SOL_MINT,
        )?;
        cap.debit_outflow(tip.fields.payouts_total).map_err(serr)?;
        cap.pack(&mut writable_data(&mut accounts[acc::FINALIZE_DOMAIN_CAP])?)
            .ok_or(invalid())?;
    } else if accounts.len() != acc::FINALIZE_LEN {
        return Err(err(DreggError::InvalidInstruction));
    }
    vault.finalize(&tip).map_err(serr)?;
    store_vault(&mut accounts[0], &vault)?;
    close_indexed(accounts, 1, 2)
}

// -------------------------------------------------------------------------------------------------
// CLAIM_ZK_SPINE_OUTBOX (88)
// -------------------------------------------------------------------------------------------------

/// `CLAIM_ZK_SPINE_OUTBOX`, body `outbox_root || amount_le8 || payout_nonce`, or that followed
/// by the `50 B` tree root on the prefix-spine rail: `[fee_payer
/// (signer, w), zk_stage (w), vault (w), payout_nf (w), recipient (w), zk_verifier, system]`.
///
/// Anyone pays `amount` from the vault to `recipient` with a verified stage of the pinned
/// verifier, written by the fee payer, proving the payout under the vault's outbox key against
/// one of its finalized outbox roots ([`OutboxPayoutClaim::statements_root`]). The stage is
/// consumed, `[SEED_SPINE_PAYOUT_NF, vault, payout_nonce]` is created so the payout is paid once,
/// and the payout is booked against the finalized liability. No owner signs.
#[inline(never)]
pub(crate) fn claim_outbox(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::CLAIM_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let mut vault = load_vault(&accounts[acc::CLAIM_VAULT], program)?;
    // The vault's rail fixes the body: the prefix-spine rail's also carries the `50 B` tree root
    // the `32 B` outbox root names (`dreggference_wire::spine_outbox`).
    let (outbox_root, amount, payout_nonce, spine_root) = match vault.rules.outbox_rail {
        outbox_rail::PREFIX_SPINE_SLBC => {
            let (root32, amount, nonce, root50) =
                decode_spine_claim_body(body).ok_or(err(DreggError::InvalidInstruction))?;
            (root32, amount, nonce, Some(root50))
        }
        _ => {
            let (root, amount, nonce) = decode_claim_outbox(body).ok_or(err(DreggError::InvalidInstruction))?;
            (root, amount, nonce, None)
        }
    };
    if !accounts[acc::CLAIM_FEE_PAYER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if amount == 0 {
        return Err(err(DreggError::InvalidInstruction));
    }
    if !vault.knows_outbox_root(&outbox_root) {
        return Err(serr(SpineError::UnprovenPayout));
    }
    distinct(
        accounts,
        &[acc::CLAIM_VAULT, acc::CLAIM_PAYOUT_NF, acc::CLAIM_ZK_STAGE, acc::CLAIM_RECIPIENT],
    )?;
    distinct(accounts, &[acc::CLAIM_VAULT, acc::CLAIM_PAYOUT_NF, acc::CLAIM_ZK_STAGE, acc::CLAIM_FEE_PAYER])?;
    let vault_key = *accounts[acc::CLAIM_VAULT].address().as_array();
    let nf_bump = verify_pda(
        accounts[acc::CLAIM_PAYOUT_NF].address(),
        &[SEED_SPINE_PAYOUT_NF, &vault_key, &payout_nonce],
        program,
    )?;
    let claim = OutboxPayoutClaim {
        vault: vault_key,
        outbox_root,
        recipient: *accounts[acc::CLAIM_RECIPIENT].address().as_array(),
        amount_lamports: amount,
        payout_nonce,
    };
    // Each rail's statement names its own circuit's public words.
    let statements_root = match spine_root {
        Some(root50) => SpineOutboxClaim {
            vault: claim.vault,
            outbox_root: root50,
            recipient: claim.recipient,
            amount_lamports: amount,
            payout_nonce,
        }
        .statements_root(program.as_array()),
        None => claim.statements_root(program.as_array()),
    };
    consume_verified_stage(
        accounts,
        acc::CLAIM_FEE_PAYER,
        acc::CLAIM_ZK_STAGE,
        acc::CLAIM_ZK_VERIFIER,
        &vault.rules.verifier_program,
        &vault.rules.outbox_vk_digest,
        &statements_root,
        SpineError::UnprovenPayout,
    )?;

    // A paid payout's marker exists, so this creation fails on replay.
    let nf_bump_s = [nf_bump];
    create_pda_account(
        &accounts[acc::CLAIM_FEE_PAYER],
        &accounts[acc::CLAIM_PAYOUT_NF],
        SpinePayoutRecord::LEN,
        program,
        &[
            Seed::from(SEED_SPINE_PAYOUT_NF),
            Seed::from(&vault_key[..]),
            Seed::from(&payout_nonce[..]),
            Seed::from(&nf_bump_s),
        ],
    )?;
    if amount > spendable(&accounts[acc::CLAIM_VAULT])? {
        return Err(serr(SpineError::LiabilityExceeded));
    }
    vault.book_payout(amount).map_err(serr)?;
    transfer_pda_lamports_indexed(accounts, acc::CLAIM_VAULT, acc::CLAIM_RECIPIENT, amount)?;
    let record = SpinePayoutRecord {
        vault: vault_key,
        payout_nonce,
        recipient: claim.recipient,
        amount_lamports: amount,
        paid_slot: now_slot()?,
        bump: nf_bump,
    };
    record
        .pack(&mut writable_data(&mut accounts[acc::CLAIM_PAYOUT_NF])?)
        .ok_or(invalid())?;
    store_vault(&mut accounts[acc::CLAIM_VAULT], &vault)
}

// -------------------------------------------------------------------------------------------------
// DEPOSIT_DOMAIN_INFLOW (92) — Pessimistic Per-Domain Balance Sheet Accounting
// -------------------------------------------------------------------------------------------------

fn load_domain_cap(
    account: &AccountView,
    program: &Address,
    vault: &[u8; 32],
    domain_id: u64,
    asset: &[u8; 32],
) -> Result<DomainBalanceSheet, ProgramError> {
    require_program_owned(account, program)?;
    let cap = DomainBalanceSheet::unpack(&account.try_borrow()?).ok_or(invalid())?;
    if &cap.vault != vault || cap.domain_id != domain_id || &cap.asset != asset {
        return Err(invalid());
    }
    let dom_le = domain_id.to_le_bytes();
    check_bump(account, program, &[SEED_SPINE_DOMAIN_CAP, vault, &dom_le, asset], cap.bump)?;
    Ok(cap)
}

/// `DEPOSIT_DOMAIN_INFLOW` (`92`), body [`DepositDomainInflowArgs`]:
/// `[depositor (signer, w), vault (w), domain_cap (w), system]`.
///
/// Transfers `amount_lamports` into `vault` and credits the external domain's pessimistic
/// [`DomainBalanceSheet`] PDA (creating it on first inflow for that `(vault, domain_id, NATIVE_SOL)`).
#[inline(never)]
pub(crate) fn deposit_domain_inflow(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::DEPOSIT_DOMAIN_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = DepositDomainInflowArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[acc::DEPOSIT_DOMAIN_DEPOSITOR].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if args.domain_id == 0 || args.amount_lamports == 0 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let _vault = load_vault(&accounts[acc::DEPOSIT_DOMAIN_VAULT], program)?;
    distinct(
        accounts,
        &[acc::DEPOSIT_DOMAIN_DEPOSITOR, acc::DEPOSIT_DOMAIN_VAULT, acc::DEPOSIT_DOMAIN_CAP],
    )?;
    let vault_key = *accounts[acc::DEPOSIT_DOMAIN_VAULT].address().as_array();
    let dom_le = args.domain_id.to_le_bytes();
    let bump = verify_pda(
        accounts[acc::DEPOSIT_DOMAIN_CAP].address(),
        &[SEED_SPINE_DOMAIN_CAP, &vault_key, &dom_le, &NATIVE_SOL_MINT],
        program,
    )?;
    let mut cap = if accounts[acc::DEPOSIT_DOMAIN_CAP].data_len() == 0 {
        let bump_s = [bump];
        create_pda_account(
            &accounts[acc::DEPOSIT_DOMAIN_DEPOSITOR],
            &accounts[acc::DEPOSIT_DOMAIN_CAP],
            DomainBalanceSheet::LEN,
            program,
            &[
                Seed::from(SEED_SPINE_DOMAIN_CAP),
                Seed::from(&vault_key[..]),
                Seed::from(&dom_le[..]),
                Seed::from(&NATIVE_SOL_MINT[..]),
                Seed::from(&bump_s),
            ],
        )?;
        DomainBalanceSheet::new(vault_key, args.domain_id, NATIVE_SOL_MINT, bump)
    } else {
        load_domain_cap(
            &accounts[acc::DEPOSIT_DOMAIN_CAP],
            program,
            &vault_key,
            args.domain_id,
            &NATIVE_SOL_MINT,
        )?
    };
    Transfer {
        from: &accounts[acc::DEPOSIT_DOMAIN_DEPOSITOR],
        to: &accounts[acc::DEPOSIT_DOMAIN_VAULT],
        lamports: args.amount_lamports,
    }
    .invoke()?;
    cap.credit_inflow(args.amount_lamports).map_err(serr)?;
    cap.pack(&mut writable_data(&mut accounts[acc::DEPOSIT_DOMAIN_CAP])?)
        .ok_or(invalid())
}

// -------------------------------------------------------------------------------------------------
// SETTLE_SPINE_TIP_VERIFIED (91) — Upfront PQ Validity Settlement (0 Challenge Window!)
// -------------------------------------------------------------------------------------------------

/// Separate `#[inline(never)]` frame for decoding [`SettleSpineTipVerifiedArgs`] and verifying
/// the upfront `PQVERF02` receipt (`DirectValidity` standalone OR paired `PikkuFoldAccum` +
/// `VerifiedTipCircuit` stage — never raw standalone `PikkuFoldAccum`, `C3` guard!) so every
/// SBF stack frame stays `< 2 KiB`.
#[inline(never)]
fn verify_upfront_tip_receipt(
    accounts: &[AccountView],
    vault_key: &[u8; 32],
    vault: &ZkSpineVault,
    body: &[u8],
) -> Result<(SpineTipFields, u64), ProgramError> {
    let args = SettleSpineTipVerifiedArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !vault
        .rules
        .admits_lane_vk(&args.validity_vk_digest, args.vk_index, &args.vk_path)
    {
        return Err(serr(SpineError::InvalidResponse));
    }
    let paying = args.fields.payouts_total > 0;
    match args.receipt_mode {
        ValidityReceiptMode::DirectValidity => {
            let expected_len = if paying {
                acc::SETTLE_VERIFIED_CAP_LEN
            } else {
                acc::SETTLE_VERIFIED_BASE_LEN
            };
            if accounts.len() != expected_len {
                return Err(ProgramError::NotEnoughAccountKeys);
            }
            let statements_root = args
                .expected_statements_root(vault_key, &vault.rules.spine_id)
                .map_err(serr)?;
            let min_tier = args.min_tier.max(ZK_RECEIPT_TIER);
            consume_verified_stage_min_tier(
                accounts,
                acc::SETTLE_SETTLER,
                acc::SETTLE_ZK_STAGE,
                acc::SETTLE_ZK_VERIFIER,
                &vault.rules.verifier_program,
                &args.validity_vk_digest,
                &statements_root,
                min_tier,
                SpineError::InvalidResponse,
            )?;
        }
        ValidityReceiptMode::PikkuFoldAccum => {
            // C3 hard gate: raw unconstrained `PikkuFoldAccum` CANNOT settle `SpineTipFields`
            // alone! It MUST be paired with a distinct verified whole-tip `VerifiedTipCircuit`
            // stage whose VK is admitted and distinct from the PKA VK.
            let (expected_len, tip_stage_idx) = if paying {
                (acc::SETTLE_VERIFIED_PAIRED_CAP_LEN, acc::SETTLE_PAIRED_TIP_STAGE_PAY)
            } else {
                (acc::SETTLE_VERIFIED_PAIRED_BASE_LEN, acc::SETTLE_PAIRED_TIP_STAGE_NOPAY)
            };
            if accounts.len() != expected_len {
                return Err(serr(SpineError::InvalidResponse));
            }
            distinct(
                accounts,
                &[acc::SETTLE_SETTLER, acc::SETTLE_ZK_STAGE, acc::SETTLE_VAULT, tip_stage_idx],
            )?;
            if !vault.rules.admits_lane_vk(
                &args.tip_validity_vk_digest,
                args.tip_vk_index,
                &args.tip_vk_path,
            ) {
                return Err(serr(SpineError::InvalidResponse));
            }
            let (pkf_stmt, tip_stmt) = args
                .expected_paired_statements_roots(vault_key, &vault.rules.spine_id)
                .map_err(serr)?;
            consume_verified_stage_min_tier(
                accounts,
                acc::SETTLE_SETTLER,
                acc::SETTLE_ZK_STAGE,
                acc::SETTLE_ZK_VERIFIER,
                &vault.rules.verifier_program,
                &args.validity_vk_digest,
                &pkf_stmt,
                ZK_RECEIPT_TIER_STANDARD128,
                SpineError::InvalidResponse,
            )?;
            consume_verified_stage_min_tier(
                accounts,
                acc::SETTLE_SETTLER,
                tip_stage_idx,
                acc::SETTLE_ZK_VERIFIER,
                &vault.rules.verifier_program,
                &args.tip_validity_vk_digest,
                &tip_stmt,
                args.min_tier.max(ZK_RECEIPT_TIER),
                SpineError::InvalidResponse,
            )?;
        }
    }
    Ok((args.fields, args.source_domain_id))
}

/// `SETTLE_SPINE_TIP_VERIFIED` (`91`), body [`SettleSpineTipVerifiedArgs`]:
/// - `DirectValidity` zero-payout (`4`): `[settler (signer, w), zk_stage (w), vault (w), zk_verifier]`
/// - `DirectValidity` paying (`5`): `[settler (signer, w), zk_stage (w), vault (w), zk_verifier, domain_cap (w)]`
/// - Paired `PikkuFoldAccum + VerifiedTipCircuit` (`5` zero-payout / `6` paying): appends `tip_validity_stage (w)`
///
/// Verifies a whole-tip validity receipt upfront via the pinned verifier and promotes the tip
/// **immediately in the same transaction** (`0` challenge window, `0` asserter bond, `0`
/// watcher-censorship risk), enforcing non-zero sentinels and pessimistic per-domain balance caps.
#[inline(never)]
pub(crate) fn settle_tip_verified(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < acc::SETTLE_VERIFIED_BASE_LEN
        || accounts.len() > acc::SETTLE_VERIFIED_PAIRED_CAP_LEN
    {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[acc::SETTLE_SETTLER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    distinct(
        accounts,
        &[acc::SETTLE_SETTLER, acc::SETTLE_ZK_STAGE, acc::SETTLE_VAULT],
    )?;
    let vault_key = *accounts[acc::SETTLE_VAULT].address().as_array();
    let mut vault = load_vault(&accounts[acc::SETTLE_VAULT], program)?;
    let (fields, source_domain_id) =
        verify_upfront_tip_receipt(accounts, &vault_key, &vault, body)?;
    let vault_spendable = spendable(&accounts[acc::SETTLE_VAULT])?;

    // Pessimistic per-domain balance sheet: any outflow MUST be backed by cumulative verified
    // inflows from `source_domain_id` (`payouts_total <= domain_cap.net_deposited`).
    if fields.payouts_total > 0 {
        if accounts.len() < acc::SETTLE_VERIFIED_CAP_LEN || source_domain_id == 0 {
            return Err(serr(SpineError::DomainCapExceeded));
        }
        distinct(
            accounts,
            &[acc::SETTLE_VAULT, acc::SETTLE_ZK_STAGE, acc::SETTLE_DOMAIN_CAP],
        )?;
        let mut cap = load_domain_cap(
            &accounts[acc::SETTLE_DOMAIN_CAP],
            program,
            &vault_key,
            source_domain_id,
            &NATIVE_SOL_MINT,
        )?;
        cap.debit_outflow(fields.payouts_total).map_err(serr)?;
        cap.pack(&mut writable_data(&mut accounts[acc::SETTLE_DOMAIN_CAP])?)
            .ok_or(invalid())?;
    }

    vault.finalize_verified(&fields, vault_spendable).map_err(serr)?;
    store_vault(&mut accounts[acc::SETTLE_VAULT], &vault)
}

// =================================================================================================
// Universal `Anchorcall` & `Powercall` Membrane Handlers (`104..=108`)
// =================================================================================================

#[inline]
fn set_cpi_return_data(bytes: &[u8]) {
    #[cfg(target_os = "solana")]
    // SAFETY: `bytes` is a valid contiguous slice live for the duration of the syscall.
    unsafe {
        pinocchio::syscalls::sol_set_return_data(bytes.as_ptr(), bytes.len() as u64);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = bytes;
}

/// `POWERCALL_CONSUME_PORT` (`104`): synchronous CPI port consumption returning `48 B` `Digest48`.
#[inline(never)]
pub(crate) fn powercall_consume_port(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::PC_CONSUME_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[acc::PC_CONSUME_CALLER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    distinct(
        accounts,
        &[
            acc::PC_CONSUME_CALLER,
            acc::PC_CONSUME_ZK_STAGE,
            acc::PC_CONSUME_VAULT,
            acc::PC_CONSUME_PORT_NF,
        ],
    )?;
    let args = PowercallConsumePortArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let vault_key = *accounts[acc::PC_CONSUME_VAULT].address().as_array();
    let vault = load_vault(&accounts[acc::PC_CONSUME_VAULT], program)?;
    if !vault
        .rules
        .admits_lane_vk(&args.class_or_book_id, args.vk_index, &args.vk_path)
    {
        return Err(serr(SpineError::InvalidResponse));
    }
    let port_key = args.port_key(&vault_key).map_err(serr)?;
    consume_verified_stage_min_tier(
        accounts,
        acc::PC_CONSUME_CALLER,
        acc::PC_CONSUME_ZK_STAGE,
        acc::PC_CONSUME_ZK_VERIFIER,
        &vault.rules.verifier_program,
        &args.class_or_book_id,
        &port_key,
        ZK_RECEIPT_TIER,
        SpineError::InvalidResponse,
    )?;
    let bump = verify_pda(
        accounts[acc::PC_CONSUME_PORT_NF].address(),
        &[SEED_POWERCALL_PORT, &vault_key, &port_key],
        program,
    )?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[acc::PC_CONSUME_CALLER],
        &accounts[acc::PC_CONSUME_PORT_NF],
        PowercallPortRecord::LEN,
        program,
        &[
            Seed::from(SEED_POWERCALL_PORT),
            Seed::from(&vault_key[..]),
            Seed::from(&port_key[..]),
            Seed::from(&bump_s),
        ],
    )?;
    let rec = PowercallPortRecord {
        vault: vault_key,
        port_key,
        port_digest48: args.port_digest48,
        bump,
    };
    rec.pack(&mut writable_data(&mut accounts[acc::PC_CONSUME_PORT_NF])?)
        .ok_or(invalid())?;
    set_cpi_return_data(&args.port_digest48);
    Ok(())
}

/// `POWERCALL_SEND_ASYNC` (`105`): escrow attached SOL, mint outbound `DRGLINK/BUS/v1` request
/// port + `SoonId`, and return `soon_id_le8 || req_port_digest48` (`56 B`) via return data.
#[inline(never)]
pub(crate) fn powercall_send_async(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::PC_SEND_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[acc::PC_SEND_CALLER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    distinct(
        accounts,
        &[acc::PC_SEND_CALLER, acc::PC_SEND_VAULT, acc::PC_SEND_ESCROW],
    )?;
    let args = PowercallSendAsyncArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let vault_key = *accounts[acc::PC_SEND_VAULT].address().as_array();
    let _vault = load_vault(&accounts[acc::PC_SEND_VAULT], program)?;
    if args.expiry_slot <= now_slot()? {
        return Err(serr(SpineError::Window));
    }
    let caller_key = *accounts[acc::PC_SEND_CALLER].address().as_array();
    let req_port_digest48 = args
        .request_port_digest48(&vault_key, &caller_key)
        .map_err(serr)?;
    let soon_le = args.soon_id.to_le_bytes();
    let bump = verify_pda(
        accounts[acc::PC_SEND_ESCROW].address(),
        &[SEED_POWERCALL_ASYNC, &vault_key, &soon_le],
        program,
    )?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[acc::PC_SEND_CALLER],
        &accounts[acc::PC_SEND_ESCROW],
        PowercallAsyncEscrow::LEN,
        program,
        &[
            Seed::from(SEED_POWERCALL_ASYNC),
            Seed::from(&vault_key[..]),
            Seed::from(&soon_le[..]),
            Seed::from(&bump_s),
        ],
    )?;
    if args.attached_lamports > 0 {
        Transfer {
            from: &accounts[acc::PC_SEND_CALLER],
            to: &accounts[acc::PC_SEND_ESCROW],
            lamports: args.attached_lamports,
        }
        .invoke()?;
    }
    let esc = PowercallAsyncEscrow {
        vault: vault_key,
        soon_id: args.soon_id,
        caller: caller_key,
        target_cell_or_class: args.target_cell_or_class,
        callback_recipient: args.callback_recipient,
        attached_lamports: args.attached_lamports,
        min_return_lamports: args.min_return_lamports,
        expiry_slot: args.expiry_slot,
        req_port_digest48,
        bump,
    };
    esc.pack(&mut writable_data(&mut accounts[acc::PC_SEND_ESCROW])?)
        .ok_or(invalid())?;
    let mut ret = [0u8; 56];
    ret[..8].copy_from_slice(&soon_le);
    ret[8..56].copy_from_slice(&req_port_digest48);
    set_cpi_return_data(&ret);
    Ok(())
}

/// `FULFILL_POWERCALL` (`106`): Zoe-offer-safe async callback fulfillment (`return >= min_return`).
#[inline(never)]
pub(crate) fn fulfill_powercall(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::PC_FULFILL_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[acc::PC_FULFILL_FULFILLER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    distinct(
        accounts,
        &[
            acc::PC_FULFILL_FULFILLER,
            acc::PC_FULFILL_ZK_STAGE,
            acc::PC_FULFILL_VAULT,
            acc::PC_FULFILL_ESCROW,
        ],
    )?;
    distinct(accounts, &[acc::PC_FULFILL_ESCROW, acc::PC_FULFILL_CALLBACK])?;
    let args = FulfillPowercallArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let vault_key = *accounts[acc::PC_FULFILL_VAULT].address().as_array();
    let vault = load_vault(&accounts[acc::PC_FULFILL_VAULT], program)?;
    require_program_owned(&accounts[acc::PC_FULFILL_ESCROW], program)?;
    let esc = PowercallAsyncEscrow::unpack(&accounts[acc::PC_FULFILL_ESCROW].try_borrow()?)
        .ok_or(invalid())?;
    let soon_le = esc.soon_id.to_le_bytes();
    check_bump(
        &accounts[acc::PC_FULFILL_ESCROW],
        program,
        &[SEED_POWERCALL_ASYNC, &vault_key, &soon_le],
        esc.bump,
    )?;
    if esc.vault != vault_key || esc.soon_id != args.soon_id {
        return Err(invalid());
    }
    if accounts[acc::PC_FULFILL_CALLBACK].address().as_array() != &esc.callback_recipient {
        return Err(err(DreggError::Unauthorized));
    }
    if now_slot()? >= esc.expiry_slot {
        return Err(serr(SpineError::Window));
    }
    // Zoe offer safety: return_lamports MUST meet or exceed min_return_lamports!
    if args.return_lamports < esc.min_return_lamports {
        return Err(serr(SpineError::InvalidResponse));
    }
    if !vault
        .rules
        .admits_lane_vk(&args.vk_digest, args.vk_index, &args.vk_path)
    {
        return Err(serr(SpineError::InvalidResponse));
    }
    let stmts_root = args
        .statements_root(&vault_key, &esc.req_port_digest48)
        .map_err(serr)?;
    consume_verified_stage_min_tier(
        accounts,
        acc::PC_FULFILL_FULFILLER,
        acc::PC_FULFILL_ZK_STAGE,
        acc::PC_FULFILL_ZK_VERIFIER,
        &vault.rules.verifier_program,
        &args.vk_digest,
        &stmts_root,
        ZK_RECEIPT_TIER,
        SpineError::InvalidResponse,
    )?;
    if args.return_lamports > 0 {
        Transfer {
            from: &accounts[acc::PC_FULFILL_FULFILLER],
            to: &accounts[acc::PC_FULFILL_CALLBACK],
            lamports: args.return_lamports,
        }
        .invoke()?;
    }
    close_indexed(accounts, acc::PC_FULFILL_ESCROW, acc::PC_FULFILL_FULFILLER)
}

/// `REFUND_EXPIRED_POWERCALL` (`107`): permissionless timeout refund strictly back to `caller`.
#[inline(never)]
pub(crate) fn refund_expired_powercall(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::PC_REFUND_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    distinct(
        accounts,
        &[acc::PC_REFUND_VAULT, acc::PC_REFUND_ESCROW, acc::PC_REFUND_CALLER],
    )?;
    let vault_key = *accounts[acc::PC_REFUND_VAULT].address().as_array();
    let _vault = load_vault(&accounts[acc::PC_REFUND_VAULT], program)?;
    require_program_owned(&accounts[acc::PC_REFUND_ESCROW], program)?;
    let esc = PowercallAsyncEscrow::unpack(&accounts[acc::PC_REFUND_ESCROW].try_borrow()?)
        .ok_or(invalid())?;
    let soon_le = esc.soon_id.to_le_bytes();
    check_bump(
        &accounts[acc::PC_REFUND_ESCROW],
        program,
        &[SEED_POWERCALL_ASYNC, &vault_key, &soon_le],
        esc.bump,
    )?;
    if esc.vault != vault_key || accounts[acc::PC_REFUND_CALLER].address().as_array() != &esc.caller {
        return Err(err(DreggError::Unauthorized));
    }
    if now_slot()? < esc.expiry_slot {
        return Err(serr(SpineError::Window));
    }
    close_indexed(accounts, acc::PC_REFUND_ESCROW, acc::PC_REFUND_CALLER)
}

/// `EXECUTE_ANCHORCALL` (`108`): canonical 4-verb Lair -> Solana Anchorcall downcall, verified
/// against the vault's finalized tip ([`ExecuteAnchorcallSolArgs::statements_root`]). It reads
/// the pinned tip and moves none of it.
#[inline(never)]
pub(crate) fn execute_anchorcall(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::ANCHORCALL_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[acc::ANCHORCALL_RELAYER].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    distinct(
        accounts,
        &[
            acc::ANCHORCALL_RELAYER,
            acc::ANCHORCALL_ZK_STAGE,
            acc::ANCHORCALL_VAULT,
            acc::ANCHORCALL_NF_MARKER,
        ],
    )?;
    distinct(accounts, &[acc::ANCHORCALL_VAULT, acc::ANCHORCALL_RECIPIENT])?;
    let args = ExecuteAnchorcallSolArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let vault_key = *accounts[acc::ANCHORCALL_VAULT].address().as_array();
    let recipient_key = *accounts[acc::ANCHORCALL_RECIPIENT].address().as_array();
    let vault = load_vault(&accounts[acc::ANCHORCALL_VAULT], program)?;
    if !vault
        .rules
        .admits_lane_vk(&args.vk_kernel, args.vk_index, &args.vk_path)
    {
        return Err(serr(SpineError::InvalidResponse));
    }
    let stmts_root = args
        .statements_root(&vault_key, &recipient_key, &vault)
        .map_err(serr)?;
    consume_verified_stage_min_tier(
        accounts,
        acc::ANCHORCALL_RELAYER,
        acc::ANCHORCALL_ZK_STAGE,
        acc::ANCHORCALL_ZK_VERIFIER,
        &vault.rules.verifier_program,
        &args.vk_kernel,
        &stmts_root,
        ZK_RECEIPT_TIER,
        SpineError::InvalidResponse,
    )?;
    // Burn single-use nullifier marker PDA (global replay protection).
    let bump = verify_pda(
        accounts[acc::ANCHORCALL_NF_MARKER].address(),
        &[SEED_SPINE_PAYOUT_NF, &vault_key, &args.nullifier],
        program,
    )?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[acc::ANCHORCALL_RELAYER],
        &accounts[acc::ANCHORCALL_NF_MARKER],
        SpinePayoutRecord::LEN,
        program,
        &[
            Seed::from(SEED_SPINE_PAYOUT_NF),
            Seed::from(&vault_key[..]),
            Seed::from(&args.nullifier[..]),
            Seed::from(&bump_s),
        ],
    )?;
    let rec = SpinePayoutRecord {
        vault: vault_key,
        payout_nonce: args.nullifier,
        recipient: recipient_key,
        amount_lamports: args.lamports_out,
        paid_slot: now_slot()?,
        bump,
    };
    rec.pack(&mut writable_data(&mut accounts[acc::ANCHORCALL_NF_MARKER])?)
        .ok_or(invalid())?;
    if args.lamports_out > 0 {
        let free = spendable(&accounts[acc::ANCHORCALL_VAULT])?
            .checked_sub(vault.outbox_liability)
            .ok_or(serr(SpineError::LiabilityExceeded))?;
        if args.lamports_out > free {
            return Err(serr(SpineError::LiabilityExceeded));
        }
        transfer_pda_lamports_indexed(
            accounts,
            acc::ANCHORCALL_VAULT,
            acc::ANCHORCALL_RECIPIENT,
            args.lamports_out,
        )?;
    }
    Ok(())
}

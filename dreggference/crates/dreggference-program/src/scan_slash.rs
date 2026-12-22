// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc non-interactive column-scan slash (instructions `45..=48`, `0 B` heap).
//!
//! A challenger stages a query row, the `PTQ1_0` column it was scanned against, and their
//! openings in an evidence account it owns ([`dreggference_wire::scan_slash`] has the layout and
//! the verifier), then `INSTANT_SCAN_COLUMN_SLASH` judges the disputed cell and slashes the
//! worker's bond in the same transaction. The receipt passes the gate `OPEN_BOND_DISPUTE` applies
//! ([`crate::bond_dispute::admit_receipt`]) and consumes the same `ACCEPTED` `ML-DSA-44` job, and
//! the slash writes the same `[SEED_OPSLASH, worker, receipt_digest]` marker, so a receipt is
//! slashed once whichever path convicts it. No court case is opened and `bond.active_disputes`
//! is never raised. The finder share goes to the payer of the receipt's `tab`, whoever stages the
//! evidence ([`crate::bond_dispute::tab_finder`]).

use dreggference_wire::col_dispute::dispute58::ScaleMode;
use dreggference_wire::pq_receipt::MldsaJobKind;
use dreggference_wire::protocol::DreggError;
use dreggference_wire::receipt::{finder_priority_end, OpenBondDisputeArgsRef, WorkerReceiptBinding};
use dreggference_wire::scan_slash::{
    accounts as acc, decode_write, split_payload, verify_scan_fraud, ScanEvidenceHeader,
    ScanStatement,
};
use pinocchio::{
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
use solana_sha256_hasher::hashv;

use crate::bond_dispute::{admit_receipt, mark_receipt_slashed, require_binding_pin, tab_finder};
use crate::cpi::{close_pda_account, err, writable_data};
use crate::processor::{
    load_bond, load_config, load_model, require_program_owned, slash_operator_bond_indexed,
};

fn sha(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
}

/// The header of an initialized evidence account owned by `owner`.
pub(crate) fn load_evidence(
    account: &AccountView,
    program: &Address,
    owner: &AccountView,
) -> Result<ScanEvidenceHeader, ProgramError> {
    require_program_owned(account, program)?;
    let header = ScanEvidenceHeader::unpack(&account.try_borrow()?)
        .ok_or(err(DreggError::ScanEvidenceInvalid))?;
    if !owner.is_signer() || owner.address().as_array() != &header.owner {
        return Err(err(DreggError::Unauthorized));
    }
    Ok(header)
}

/// `INIT_SCAN_EVIDENCE`: `[owner (signer), evidence (w)]`.
///
/// `evidence` is an account the owner created for this program with the system program, sized
/// for its payload (an account that large cannot be created from inside the program). It must
/// still be blank; initializing it records the owner and the slot the evidence's age counts
/// from.
#[inline(never)]
pub(crate) fn init(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::STAGE_LEN || !body.is_empty() || !accounts[0].is_signer() {
        return Err(err(DreggError::InvalidInstruction));
    }
    require_program_owned(&accounts[1], program)?;
    let header = ScanEvidenceHeader {
        owner: *accounts[0].address().as_array(),
        init_slot: Clock::get()?.slot,
    };
    let mut data = writable_data(&mut accounts[1])?;
    if data.len() <= ScanEvidenceHeader::LEN || data[..8] != [0u8; 8] {
        return Err(err(DreggError::AlreadyInitialized));
    }
    header
        .pack(&mut data)
        .ok_or(err(DreggError::ScanEvidenceInvalid))
}

/// `WRITE_SCAN_EVIDENCE`, body `offset_le4 || bytes`: `[owner (signer), evidence (w)]`.
#[inline(never)]
pub(crate) fn write(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::STAGE_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    load_evidence(&accounts[1], program, &accounts[0])?;
    let mut data = writable_data(&mut accounts[1])?;
    let payload = &mut data[ScanEvidenceHeader::LEN..];
    let (offset, bytes) =
        decode_write(body, payload.len()).ok_or(err(DreggError::InvalidInstruction))?;
    payload[offset..offset + bytes.len()].copy_from_slice(bytes);
    Ok(())
}

/// `CLOSE_SCAN_EVIDENCE`: `[owner (signer, w), evidence (w)]`. Returns the account's rent.
#[inline(never)]
pub(crate) fn close(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::CLOSE_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    load_evidence(&accounts[1], program, &accounts[0])?;
    let (owner, evidence) = accounts.split_at_mut(1);
    close_pda_account(&mut evidence[0], &mut owner[0])
}

/// A receipt the evidence proves false.
struct Convicted {
    receipt_digest: [u8; 32],
    tab: [u8; 32],
    /// Whether the payer of `tab` no longer has the finder share to itself.
    payer_priority_over: bool,
    /// The key set a v2 receipt binds, which its `ML-DSA-44` job must have verified under.
    binding: Option<WorkerReceiptBinding>,
    cluster_genesis: Option<[u8; 32]>,
}

/// Judge the evidence.
#[inline(never)]
fn judge(program: &Address, accounts: &[AccountView], now: u64) -> Result<Convicted, ProgramError> {
    let cfg = load_config(&accounts[acc::SLASH_CONFIG], program)?;
    let bond = load_bond(&accounts[acc::SLASH_BOND], program)?;
    let model = load_model(&accounts[acc::SLASH_MODEL], program)?;
    let header = load_evidence(
        &accounts[acc::SLASH_EVIDENCE],
        program,
        &accounts[acc::SLASH_CHALLENGER],
    )?;
    if !header.aged(now) {
        return Err(err(DreggError::ScanEvidenceInvalid));
    }
    let data = accounts[acc::SLASH_EVIDENCE].try_borrow()?;
    let (dispute, opening) = split_payload(&data[ScanEvidenceHeader::LEN..])
        .ok_or(err(DreggError::ScanEvidenceInvalid))?;
    let args = match OpenBondDisputeArgsRef::decode_in(dispute) {
        Some((args, _)) => args,
        None => OpenBondDisputeArgsRef::decode(dispute).ok_or(err(DreggError::ScanEvidenceInvalid))?,
    };
    if args.b_star_opening.is_some() {
        return Err(err(DreggError::ScanEvidenceInvalid));
    }
    let node_identity = match (args.worker_binding, accounts.len()) {
        (Some(_), acc::SLASH_LEN_WITH_NODE_ID) => Some(&accounts[acc::SLASH_NODE_ID]),
        (None, acc::SLASH_LEN) => None,
        _ => return Err(err(DreggError::ScanEvidenceInvalid)),
    };
    let admitted = admit_receipt(
        program,
        &cfg,
        &bond,
        &model,
        &args,
        &header.owner,
        &accounts[acc::SLASH_INSTRUCTIONS],
        node_identity,
        now,
    )?;
    let (active_rows, _) = dreggference_wire::col_dispute::dispute58::decode_packed_m_rows(
        admitted.receipt.m_rows,
    )
    .map_err(|_| err(DreggError::StreamDisputeInvalid))?;
    let statement = ScanStatement {
        scale_mode: ScaleMode::from_u8(model.scale_mode).ok_or(err(DreggError::StreamDisputeInvalid))?,
        scale_shift_s: model.scale_shift_s,
        w_mat_root: admitted.w_matrix_root,
        query_root: admitted.receipt.query_root,
        y_root: admitted.receipt.y_root,
        m_rows: active_rows,
        dim_k: admitted.dim_k,
        dim_n: admitted.dim_n,
    };
    verify_scan_fraud(sha, &statement, opening).map_err(|e| err(e.into()))?;
    Ok(Convicted {
        receipt_digest: admitted.receipt_digest,
        tab: admitted.receipt.tab,
        payer_priority_over: now
            > finder_priority_end(admitted.receipt.issued_slot, cfg.challenge_window_slots),
        binding: args.worker_binding,
        cluster_genesis: args.cluster_genesis,
    })
}

/// `INSTANT_SCAN_COLUMN_SLASH`, body a [`dreggference_wire::receipt::TabPayerProof`] or empty:
/// `[challenger (signer, w), config, operator_bond (w), operator_vault (w),
///   finder_dregg (w), treasury_dregg (w), dregg_mint, token_2022_program, model,
///   evidence (w), mldsa_job (w), opslash (w), system, instructions_sysvar,
///   operator_node_identity (ro, v2 only)]`.
///
/// A v1 instruction checks worker and client `Ed25519` signatures in the preceding precompile;
/// a v2 instruction checks only the client there and binds the worker through its node identity.
/// On a proven fault the bond is slashed with the `10 / 90` finder / treasury-burn split, the
/// finder being the payer the body opens the receipt's `tab` to (with an empty body the treasury
/// takes all of it), and the evidence and job accounts are closed to the challenger.
#[inline(never)]
pub(crate) fn slash(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::SLASH_LEN && accounts.len() != acc::SLASH_LEN_WITH_NODE_ID {
        return Err(err(DreggError::InvalidInstruction));
    }
    let now = Clock::get()?.slot;
    let Convicted {
        receipt_digest,
        tab,
        payer_priority_over,
        binding,
        cluster_genesis,
    } = judge(program, accounts, now)?;
    let finder = tab_finder(program, &tab, body, payer_priority_over)?;
    let worker = load_bond(&accounts[acc::SLASH_BOND], program)?.operator;

    let (head, tail) = accounts.split_at_mut(acc::SLASH_EVIDENCE);
    mark_receipt_slashed(
        program,
        &head[acc::SLASH_CHALLENGER],
        &mut tail[acc::SLASH_OPSLASH - acc::SLASH_EVIDENCE],
        &worker,
        &receipt_digest,
    )?;
    let pk_hash = crate::pq_receipt::consume_accepted(
        program,
        &mut tail[acc::SLASH_MLDSA_JOB - acc::SLASH_EVIDENCE],
        &mut head[acc::SLASH_CHALLENGER],
        &worker,
        MldsaJobKind::StreamReceipt,
        &receipt_digest,
        cluster_genesis,
    )?;
    require_binding_pin(binding.as_ref(), &pk_hash)?;
    close_pda_account(&mut tail[0], &mut head[acc::SLASH_CHALLENGER])?;

    slash_operator_bond_indexed(
        program,
        accounts,
        finder.as_ref(),
        acc::SLASH_CONFIG,
        acc::SLASH_BOND,
        acc::SLASH_VAULT,
        acc::SLASH_FINDER_DREGG,
        acc::SLASH_TREASURY_DREGG,
        acc::SLASH_MINT,
        acc::SLASH_TOKEN_PROGRAM,
        &worker,
    )
}

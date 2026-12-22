// SPDX-License-Identifier: AGPL-3.0-or-later
//! `SINGLE_HOP_COLUMN_SLASH` (`50`, `0 B` heap): one transaction judges one output of a native
//! `BF16` / `FP8` matrix product the operator signed for, and slashes its bond.
//!
//! [`dreggference_wire::hop_slash`] has the receipt, the evidence layout and the verdict. The
//! challenger stages the evidence in an account it owns (the `INIT` / `WRITE` / `CLOSE` of
//! [`crate::scan_slash`]) and proves the operator's `ML-DSA-44` signature over the receipt in a job of
//! kind `LayerReceipt`; neither touches the operator's accounts. The verdict either slashes
//! or fails the transaction, so evidence against an honest operator changes nothing: there is no case to
//! open and `active_disputes` is never raised.
//!
//! The `ML-DSA-44` signature under the operator's pinned key is the whole authorization: the fault is a
//! property of the operator's own statement, so no client signature is asked for. The finder
//! share goes to the payer of the receipt's `tab`, whoever stages the evidence
//! ([`crate::bond_dispute::tab_finder`]), and the slash writes the same once-only
//! `[SEED_OPSLASH, worker, receipt_digest]` marker as every other path.

use dreggference_wire::hop_slash::{accounts as acc, verify_hop_fault, HopEvidence};
use dreggference_wire::pq_receipt::MldsaJobKind;
use dreggference_wire::protocol::{DreggError, MAX_RECEIPT_FUTURE_SKEW_SLOTS};
use dreggference_wire::receipt::{finder_priority_end, DeploymentDomain};
use dreggference_wire::scan_slash::ScanEvidenceHeader;
use pinocchio::{
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
use solana_sha256_hasher::hashv;

use crate::bond_dispute::{mark_receipt_slashed, tab_finder};
use crate::cpi::{close_pda_account, err};
use crate::processor::{load_bond, load_config, load_model, slash_operator_bond_indexed};
use crate::scan_slash::load_evidence;

fn sha(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
}

/// A receipt the evidence proves false.
struct Convicted {
    worker: [u8; 32],
    receipt_digest: [u8; 32],
    tab: [u8; 32],
    payer_priority_over: bool,
    mldsa44_pk_hash: [u8; 32],
    cluster_genesis: [u8; 32],
}

#[inline(never)]
fn judge(program: &Address, accounts: &[AccountView], now: u64) -> Result<Convicted, ProgramError> {
    let window = load_config(&accounts[acc::CONFIG], program)?.challenge_window_slots;
    let worker = load_bond(&accounts[acc::BOND], program)?.operator;
    let model = load_model(&accounts[acc::MODEL], program)?;
    let header = load_evidence(&accounts[acc::EVIDENCE], program, &accounts[acc::CHALLENGER])?;
    if header.owner == worker {
        return Err(err(DreggError::OffenderCannotSelfChallenge));
    }
    let data = accounts[acc::EVIDENCE].try_borrow()?;
    let evidence = HopEvidence::split(&data[ScanEvidenceHeader::LEN..], model.num_layers)
        .filter(|e| header.aged(now) && e.receipt.worker == worker && e.receipt.model_id == model.model_id)
        .ok_or(err(DreggError::HopEvidenceInvalid))?;
    let receipt = &evidence.receipt;
    if receipt.issued_slot > now.saturating_add(MAX_RECEIPT_FUTURE_SKEW_SLOTS)
        || now > receipt.issued_slot.saturating_add(window)
    {
        return Err(err(DreggError::ReceiptExpiredOrSkewed));
    }
    let statement = evidence
        .statement(sha, model.num_layers, &model.w_mat_root, (model.dim_k, model.dim_n))
        .map_err(|e| err(e.into()))?;
    verify_hop_fault(sha, &statement, evidence.opening).map_err(|e| err(e.into()))?;
    let deployment = DeploymentDomain::new(*program.as_array(), evidence.cluster_genesis);
    Ok(Convicted {
        worker,
        receipt_digest: receipt.digest_in(sha, &deployment),
        tab: receipt.tab,
        payer_priority_over: now > finder_priority_end(receipt.issued_slot, window),
        mldsa44_pk_hash: receipt.mldsa44_pk_hash,
        cluster_genesis: evidence.cluster_genesis,
    })
}

/// Body: a [`dreggference_wire::receipt::TabPayerProof`] or empty. Accounts:
/// [`dreggference_wire::hop_slash::accounts`]. On a proven fault the bond is slashed `10 / 90`
/// between the payer of the receipt's `tab` and the treasury (all of it to the treasury with an
/// empty body), and the evidence and job accounts are closed to the challenger.
#[inline(never)]
pub(crate) fn slash(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::LEN {
        return Err(err(DreggError::InvalidInstruction));
    }
    let now = Clock::get()?.slot;
    let c = judge(program, accounts, now)?;
    let finder = tab_finder(program, &c.tab, body, c.payer_priority_over)?;

    let (head, tail) = accounts.split_at_mut(acc::EVIDENCE);
    mark_receipt_slashed(
        program,
        &head[acc::CHALLENGER],
        &mut tail[acc::OPSLASH - acc::EVIDENCE],
        &c.worker,
        &c.receipt_digest,
    )?;
    let pk_hash = crate::pq_receipt::consume_accepted(
        program,
        &mut tail[acc::MLDSA_JOB - acc::EVIDENCE],
        &mut head[acc::CHALLENGER],
        &c.worker,
        MldsaJobKind::LayerReceipt,
        &c.receipt_digest,
        Some(c.cluster_genesis),
    )?;
    if pk_hash != c.mldsa44_pk_hash {
        return Err(err(DreggError::MldsaKeyNotPinned));
    }
    close_pda_account(&mut tail[0], &mut head[acc::CHALLENGER])?;

    slash_operator_bond_indexed(
        program,
        accounts,
        finder.as_ref(),
        acc::CONFIG,
        acc::BOND,
        acc::VAULT,
        acc::FINDER_DREGG,
        acc::TREASURY_DREGG,
        acc::MINT,
        acc::TOKEN_PROGRAM,
        &c.worker,
    )
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `ML-DSA-44` stream-receipt verification jobs (instructions `30..=33`, `0 B` heap) that gate
//! bond-direct `Dispute58` slashing: `OPEN_BOND_DISPUTE` consumes an `ACCEPTED` job for exactly its
//! `(operator, receipt_digest, challenger)`, so a receipt is only slashable when its `ML-DSA-44`
//! signature verifies under the key the operator pinned in its `OperatorNodeIdentity`.
//! See [`dreggference_wire::pq_receipt`] for the lifecycle and the account layout.

use dreggference_wire::mldsa44::{Mldsa44Cursor, MLDSA44_PK_LEN, MLDSA44_ROWS};
use dreggference_wire::pq_receipt::{
    decode_write, job, job_state, MldsaJobHeader, MAX_STEP_ROWS, SEED_MLDSA_JOB,
    STREAM_RECEIPT_MLDSA44_CTX,
};
use dreggference_wire::protocol::DreggError;
use dreggference_wire::receipt::stream_attest_message;
use pinocchio::{cpi::Seed, error::ProgramError, AccountView, Address, ProgramResult};
use solana_sha256_hasher::hashv;

use crate::cpi::{close_pda_account, create_pda_account, err, verify_pda, writable_data};
use crate::ed448_slash::load_node_id;
use crate::processor::require_program_owned;

fn load_job(acc: &AccountView, program: &Address) -> Result<MldsaJobHeader, ProgramError> {
    require_program_owned(acc, program)?;
    let h = MldsaJobHeader::unpack(&acc.try_borrow()?).ok_or(err(DreggError::MldsaJobInvalid))?;
    if verify_pda(acc.address(), &[SEED_MLDSA_JOB, &h.receipt_digest, &h.owner], program)? != h.bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(h)
}

fn set_state(acc: &mut AccountView, state: u8) -> ProgramResult {
    writable_data(acc)?[job::STATE] = state;
    Ok(())
}

/// `OPEN_MLDSA_RECEIPT_JOB` (`30`), body `receipt_digest (32)`.
///
/// Accounts (`4`): `0: owner(signer, w) | 1: operator_node_id(ro) | 2: job_pda(w) | 3: system_program(ro)`.
pub(crate) fn open(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let digest: [u8; 32] = body.try_into().map_err(|_| err(DreggError::InvalidInstruction))?;
    let owner = *accounts[0].address().as_array();
    let id = load_node_id(&accounts[1], program)?;
    if id.mldsa44_pk_hash == [0u8; 32] {
        return Err(err(DreggError::MldsaKeyNotPinned));
    }
    let bump = verify_pda(accounts[2].address(), &[SEED_MLDSA_JOB, &digest, &owner], program)?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[2],
        job::LEN,
        program,
        &[
            Seed::from(SEED_MLDSA_JOB),
            Seed::from(&digest[..]),
            Seed::from(&owner[..]),
            Seed::from(&bump_s),
        ],
    )?;
    MldsaJobHeader {
        state: job_state::WRITING,
        bump,
        owner,
        operator: id.operator,
        receipt_digest: digest,
    }
    .pack(&mut writable_data(&mut accounts[2])?)
    .ok_or(err(DreggError::MldsaJobInvalid))
}

/// `WRITE_MLDSA_RECEIPT_JOB` (`31`), body `offset_le2 || bytes` into `pk || signature`.
///
/// Accounts (`2`): `0: owner(signer) | 1: job_pda(w)`.
pub(crate) fn write(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != 2 || !accounts[0].is_signer() {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let h = load_job(&accounts[1], program)?;
    if h.owner != *accounts[0].address().as_array() || h.state != job_state::WRITING {
        return Err(err(DreggError::MldsaJobInvalid));
    }
    let (offset, bytes) = decode_write(body).ok_or(err(DreggError::InvalidInstruction))?;
    let at = job::PAYLOAD + offset;
    writable_data(&mut accounts[1])?[at..at + bytes.len()].copy_from_slice(bytes);
    Ok(())
}

/// `STEP_MLDSA_RECEIPT_JOB` (`32`), body `rows (1..=4)`; anyone may crank.
///
/// Accounts (`2`): `0: job_pda(w) | 1: operator_node_id(ro)`.
///
/// The first step checks `SHA-256(pk)` against the operator's pin (a mismatch fails the
/// transaction and leaves the job writable) and decodes the signature; a malformed signature
/// rejects the job. Every step then runs up to `rows` rows of the verification, and the step that
/// finishes the last row sets `ACCEPTED` or `REJECTED`.
pub(crate) fn step(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let rows = match body {
        [r] if (1..=MAX_STEP_ROWS).contains(r) => *r as usize,
        _ => return Err(err(DreggError::InvalidInstruction)),
    };
    let h = load_job(&accounts[0], program)?;
    match h.state {
        job_state::WRITING => {
            let id = load_node_id(&accounts[1], program)?;
            if id.operator != h.operator {
                return Err(err(DreggError::MldsaJobInvalid));
            }
            if !begin_job(&mut accounts[0], &id.mldsa44_pk_hash, &h.receipt_digest)? {
                return set_state(&mut accounts[0], job_state::REJECTED);
            }
        }
        job_state::RUNNING => {}
        _ => return Err(err(DreggError::MldsaJobInvalid)),
    }
    run_rows(&mut accounts[0], rows)
}

/// Pin check and [`Mldsa44Cursor::begin`]; `Ok(false)` when the signature is malformed.
#[inline(never)]
fn begin_job(acc: &mut AccountView, pinned: &[u8; 32], digest: &[u8; 32]) -> Result<bool, ProgramError> {
    let mut data = writable_data(acc)?;
    let (head, payload) = data.split_at_mut(job::PAYLOAD);
    let (pk, sig) = payload.split_at(MLDSA44_PK_LEN);
    if hashv(&[pk]).to_bytes() != *pinned {
        return Err(err(DreggError::MldsaKeyNotPinned));
    }
    let Some(cursor) = Mldsa44Cursor::begin(pk, &stream_attest_message(digest), STREAM_RECEIPT_MLDSA44_CTX, sig) else {
        return Ok(false);
    };
    head[job::CURSOR..].copy_from_slice(&cursor.to_bytes());
    head[job::STATE] = job_state::RUNNING;
    Ok(true)
}

#[inline(never)]
fn run_rows(acc: &mut AccountView, rows: usize) -> ProgramResult {
    let mut data = writable_data(acc)?;
    let (head, payload) = data.split_at_mut(job::PAYLOAD);
    let (pk, sig) = payload.split_at(MLDSA44_PK_LEN);
    let mut cursor = Mldsa44Cursor::from_bytes(&head[job::CURSOR..]).ok_or(err(DreggError::MldsaJobInvalid))?;
    cursor.step_rows(pk, sig, rows);
    if cursor.rows_done() == MLDSA44_ROWS {
        head[job::STATE] = if cursor.finish(sig) {
            job_state::ACCEPTED
        } else {
            job_state::REJECTED
        };
    }
    head[job::CURSOR..].copy_from_slice(&cursor.to_bytes());
    Ok(())
}

/// `CLOSE_MLDSA_RECEIPT_JOB` (`33`): the owner reclaims a job in any state.
///
/// Accounts (`2`): `0: owner(signer, w) | 1: job_pda(w)`.
pub(crate) fn close(program: &Address, accounts: &mut [AccountView], _body: &[u8]) -> ProgramResult {
    if accounts.len() != 2 || !accounts[0].is_signer() {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let h = load_job(&accounts[1], program)?;
    if h.owner != *accounts[0].address().as_array() {
        return Err(err(DreggError::Unauthorized));
    }
    let (owner, rest) = accounts.split_at_mut(1);
    close_pda_account(&mut rest[0], &mut owner[0])
}

/// For `OPEN_BOND_DISPUTE`: require an `ACCEPTED` job of `challenger` for `(operator,
/// receipt_digest)` and close it to `challenger`.
pub(crate) fn consume_accepted(
    program: &Address,
    job_acc: &mut AccountView,
    challenger: &mut AccountView,
    operator: &[u8; 32],
    receipt_digest: &[u8; 32],
) -> ProgramResult {
    let h = load_job(job_acc, program)?;
    if h.state != job_state::ACCEPTED
        || h.owner != *challenger.address().as_array()
        || h.operator != *operator
        || h.receipt_digest != *receipt_digest
    {
        return Err(err(DreggError::MldsaJobInvalid));
    }
    close_pda_account(job_acc, challenger)
}

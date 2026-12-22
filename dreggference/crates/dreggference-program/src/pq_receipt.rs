// SPDX-License-Identifier: AGPL-3.0-or-later
//! `ML-DSA-44` verification jobs (instructions `30..=34`, `0 B` heap) that gate every path
//! slashing an operator's bond. A job is an `ML-DSA-44` signature checked under the key the
//! operator pinned in its `OperatorNodeIdentity`, of one of two kinds:
//! * [`MldsaJobKind::StreamReceipt`]: `OPEN_BOND_DISPUTE` consumes an `ACCEPTED` job for exactly
//!   its `(operator, receipt_digest, challenger)`;
//! * [`MldsaJobKind::FraudStatement`]: `OPEN_ED448_FRAUD_SLASH` consumes one `ACCEPTED` job per
//!   operator-signed `FraudStatement` of its proof.
//!
//! See [`dreggference_wire::pq_receipt`] for the lifecycle and the account layout.

use dreggference_wire::mldsa44::{prepare_key_half, Mldsa44Cursor, MLDSA44_PK_LEN, MLDSA44_ROWS, MLDSA44_SIG_LEN};
use dreggference_wire::pq_receipt::{
    decode_open_job, decode_write, prepared, job, job_state, MldsaJobHeader, MldsaJobKind, PqAttestation, MAX_STEP_ROWS,
    SEED_MLDSA_JOB,
};
use dreggference_wire::ed448_slash::OperatorNodeIdentity;
use dreggference_wire::protocol::DreggError;
use dreggference_wire::receipt::DeploymentDomain;
use pinocchio::{
    cpi::Seed,
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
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

/// `OPEN_MLDSA_RECEIPT_JOB` (`30`), body `receipt_digest (32)` (`v1`) or
/// `receipt_digest (32) || cluster_genesis (32)` (`v2`, nonzero genesis).
///
/// Accounts (`4`): `0: owner(signer, w) | 1: operator_node_id(ro) | 2: job_pda(w) | 3: system_program(ro)`.
pub(crate) fn open(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    open_kind(program, accounts, body, MldsaJobKind::StreamReceipt)
}

/// `OPEN_MLDSA_FRAUD_STMT_JOB` (`34`), body `fraud_stmt_digest (32)` (`v1`) or
/// `fraud_stmt_digest (32) || cluster_genesis (32)` (`v2`, nonzero genesis); same accounts as
/// [`open`]. `WRITE`, `STEP` and `CLOSE` are the receipt job's.
pub(crate) fn open_fraud_stmt(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    open_kind(program, accounts, body, MldsaJobKind::FraudStatement)
}

/// `OPEN_MLDSA_LEDGER_JOB` (`117`): an operator's approval of a retained exit ticket or of the
/// spend that releases one ([`dreggference_wire::pool5_ledger`]); same body and accounts as
/// [`open`].
pub(crate) fn open_ledger(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    open_kind(program, accounts, body, MldsaJobKind::Ledger)
}

/// `OPEN_MLDSA_LAYER_JOB` (`49`): an operator's receipt for one native-float matrix product
/// ([`dreggference_wire::hop_slash`]); same body and accounts as [`open`].
pub(crate) fn open_layer(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    open_kind(program, accounts, body, MldsaJobKind::LayerReceipt)
}

fn open_kind(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
    kind: MldsaJobKind,
) -> ProgramResult {
    // In the atomic forms, append pk || signature or supply the prepared
    // key halves at accounts 4 and 5 and append just the signature.
    let payload_len = match accounts.len() {
        4 if body.len() <= 64 => 0,
        4 => PqAttestation::LEN,
        6 => MLDSA44_SIG_LEN,
        _ => return Err(ProgramError::NotEnoughAccountKeys),
    };
    let at = body.len().checked_sub(payload_len).ok_or(err(DreggError::InvalidInstruction))?;
    let (prefix, att) = body.split_at(at);
    let (digest, cluster_genesis) =
        decode_open_job(prefix).ok_or(err(DreggError::InvalidInstruction))?;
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
        if att.is_empty() { job::LEN } else { job::TERMINAL_LEN },
        program,
        &[
            Seed::from(SEED_MLDSA_JOB),
            Seed::from(&digest[..]),
            Seed::from(&owner[..]),
            Seed::from(&bump_s),
        ],
    )?;
    let mut header = MldsaJobHeader {
        kind,
        state: job_state::WRITING,
        bump,
        owner,
        operator: id.operator,
        receipt_digest: digest,
        cluster_genesis,
    };
    if !att.is_empty() {
        let deployment = header.deployment(*program.as_array());
        let (pin, accepted) = if payload_len == MLDSA44_SIG_LEN {
            let pin = key_pin(program, &accounts[4], 0)?;
            if pin != key_pin(program, &accounts[5], 1)? || !id.accepts_mldsa_pin_at(Clock::get()?.slot, &pin) {
                return Err(err(DreggError::MldsaKeyNotPinned));
            }
            let lo = accounts[4].try_borrow()?;
            let hi = accounts[5].try_borrow()?;
            let halves = [&lo[prepared::DATA..], &hi[prepared::DATA..]];
            let valid = if let Some(domain) = deployment {
                Mldsa44Cursor::verify_prepared(halves, &kind.attest_message_in(&domain, &digest), kind.ctx(), att)
            } else {
                Mldsa44Cursor::verify_prepared(halves, &kind.attest_message(&digest), kind.ctx(), att)
            };
            (pin, valid)
        } else {
            let (pk, sig) = att.split_at(MLDSA44_PK_LEN);
            let pin = hashv(&[pk]).to_bytes();
            if !id.accepts_mldsa_pin_at(Clock::get()?.slot, &pin) {
                return Err(err(DreggError::MldsaKeyNotPinned));
            }
            let valid = begin(kind, deployment.as_ref(), &digest, pk, sig).is_some_and(|mut c| {
                c.step_rows(pk, sig, MLDSA44_ROWS);
                c.finish_in_place(sig)
            });
            (pin, valid)
        };
        header.state = if accepted { job_state::ACCEPTED } else { job_state::REJECTED };
        writable_data(&mut accounts[2])?[job::CURSOR..].copy_from_slice(&pin);
    }
    header.pack(&mut writable_data(&mut accounts[2])?).ok_or(err(DreggError::MldsaJobInvalid))
}

/// Permissionless, immutable preparation. A sponsor can remove its
/// copies; another sponsor can always derive the identical public rows.
pub(crate) fn prepare_key(program: &Address, a: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [payer, half, _system] = a else { return Err(ProgramError::NotEnoughAccountKeys) };
    if body.len() != 1 + MLDSA44_PK_LEN || body[0] > 1 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let pin = hashv(&[&body[1..]]).to_bytes();
    let who = payer.address().as_ref();
    let index = &body[..1];
    let bump = [verify_pda(half.address(), &[prepared::MAGIC, who, &pin, index], program)?];
    create_pda_account(payer, half, prepared::LEN, program, &[
        Seed::from(prepared::MAGIC), Seed::from(who), Seed::from(&pin[..]),
        Seed::from(index), Seed::from(&bump),
    ])?;
    let mut data = writable_data(half)?;
    data[..8].copy_from_slice(prepared::MAGIC);
    data[prepared::OWNER..prepared::PIN].copy_from_slice(who);
    data[prepared::PIN..prepared::HALF].copy_from_slice(&pin);
    data[prepared::HALF] = body[0];
    prepare_key_half(&body[1..], body[0], &mut data[prepared::DATA..])
        .ok_or(ProgramError::InvalidInstructionData)
}

fn key_pin(program: &Address, half: &AccountView, index: u8) -> Result<[u8;32], ProgramError> {
    require_program_owned(half, program)?;
    let data = half.try_borrow()?;
    if data.len() != prepared::LEN || &data[..8] != prepared::MAGIC || data[prepared::HALF] != index {
        return Err(ProgramError::InvalidAccountData);
    }
    let pin = &data[prepared::PIN..prepared::HALF];
    verify_pda(half.address(), &[prepared::MAGIC, &data[prepared::OWNER..prepared::PIN], pin, &[index]], program)?;
    Ok(pin.try_into().unwrap())
}

pub(crate) fn close_key(program: &Address, a: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [payer, half] = a else { return Err(ProgramError::NotEnoughAccountKeys) };
    if body.len() != 1 || body[0] > 1 {return Err(ProgramError::InvalidInstructionData)}
    key_pin(program, half, body[0])?;
    if !payer.is_signer() || payer.address().as_ref() != &half.try_borrow()?[prepared::OWNER..prepared::PIN] {
        return Err(err(DreggError::Unauthorized));
    }
    close_pda_account(half, payer)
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

/// `STEP_MLDSA_RECEIPT_JOB` (`32`), body `rows (1..=4)`.
///
/// Accounts: `0: job_pda(w) | 1: operator_node_id(ro) | 2: owner(signer)`. The owner's
/// signature is required for the first step, which ends the job's `WRITING` state; once the job
/// is `RUNNING` anyone may crank it, with or without account `2`.
///
/// The first step checks `SHA-256(pk)` against the operator's pin, or against the pin its last
/// rotation replaced while that key set's slashing window is open (a mismatch fails the
/// transaction and leaves the job writable), and decodes the signature; a malformed signature
/// rejects the job. Every step then runs up to `rows` rows of the verification, and the step that
/// finishes the last row sets `ACCEPTED` or `REJECTED`.
///
/// Only the owner knows when its upload is complete: `pk || signature` arrives over several
/// `WRITE`s, and a stranger (the accused operator above all) stepping the job between them, once
/// the key is in place but the signature is not, would reject it and end every dispute it gates.
pub(crate) fn step(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != 2 && accounts.len() != 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let rows = match body {
        [r] if (1..=MAX_STEP_ROWS).contains(r) => *r as usize,
        _ => return Err(err(DreggError::InvalidInstruction)),
    };
    let h = load_job(&accounts[0], program)?;
    match h.state {
        job_state::WRITING => {
            let owner = accounts.get(2).ok_or(ProgramError::MissingRequiredSignature)?;
            if !owner.is_signer() {
                return Err(ProgramError::MissingRequiredSignature);
            }
            if owner.address().as_array() != &h.owner {
                return Err(err(DreggError::MldsaJobInvalid));
            }
            let id = load_node_id(&accounts[1], program)?;
            if id.operator != h.operator {
                return Err(err(DreggError::MldsaJobInvalid));
            }
            begin_and_run_rows(
                &mut accounts[0],
                &id,
                Clock::get()?.slot,
                h.kind,
                h.deployment(*program.as_array()).as_ref(),
                &h.receipt_digest,
                rows,
            )
        }
        job_state::RUNNING => run_rows(&mut accounts[0], rows),
        _ => Err(err(DreggError::MldsaJobInvalid)),
    }
}

#[inline(never)]
fn begin(
    kind: MldsaJobKind,
    deployment: Option<&DeploymentDomain>,
    digest: &[u8; 32],
    pk: &[u8],
    sig: &[u8],
) -> Option<Mldsa44Cursor> {
    match deployment {
        Some(domain) => {
            let msg = kind.attest_message_in(domain, digest);
            Mldsa44Cursor::begin(pk, &msg, kind.ctx(), sig)
        }
        None => {
            let msg = kind.attest_message(digest);
            Mldsa44Cursor::begin(pk, &msg, kind.ctx(), sig)
        }
    }
}

/// Pin check, [`Mldsa44Cursor::begin`], and immediate `rows` step without a cursor serialize round-trip.
#[inline(never)]
fn begin_and_run_rows(
    acc: &mut AccountView,
    identity: &OperatorNodeIdentity,
    slot: u64,
    kind: MldsaJobKind,
    deployment: Option<&DeploymentDomain>,
    digest: &[u8; 32],
    rows: usize,
) -> ProgramResult {
    let mut data = writable_data(acc)?;
    let (head, payload) = data.split_at_mut(job::PAYLOAD);
    let (pk, sig) = payload.split_at(MLDSA44_PK_LEN);
    if !identity.accepts_mldsa_pin_at(slot, &hashv(&[pk]).to_bytes()) {
        return Err(err(DreggError::MldsaKeyNotPinned));
    }
    let begun = begin(kind, deployment, digest, pk, sig);
    let Some(mut cursor) = begun else {
        head[job::STATE] = job_state::REJECTED;
        return Ok(());
    };
    cursor.step_rows(pk, sig, rows);
    if cursor.rows_done() == MLDSA44_ROWS {
        head[job::STATE] = if cursor.finish_in_place(sig) {
            job_state::ACCEPTED
        } else {
            job_state::REJECTED
        };
    } else {
        head[job::STATE] = job_state::RUNNING;
        head[job::CURSOR..].copy_from_slice(&cursor.to_bytes());
    }
    Ok(())
}

#[inline(never)]
fn run_rows(acc: &mut AccountView, rows: usize) -> ProgramResult {
    let mut data = writable_data(acc)?;
    let (head, payload) = data.split_at_mut(job::PAYLOAD);
    let (pk, sig) = payload.split_at(MLDSA44_PK_LEN);
    let mut cursor = Mldsa44Cursor::from_bytes(&head[job::CURSOR..]).ok_or(err(DreggError::MldsaJobInvalid))?;
    cursor.step_rows(pk, sig, rows);
    if cursor.rows_done() == MLDSA44_ROWS {
        head[job::STATE] = if cursor.finish_in_place(sig) {
            job_state::ACCEPTED
        } else {
            job_state::REJECTED
        };
    } else {
        head[job::CURSOR..].copy_from_slice(&cursor.to_bytes());
    }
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

/// Read-only `SHA-256(pk)` peek of a program-owned `ML-DSA-44` job account when present, used by
/// `OPEN_ED448_FRAUD_SLASH` to disambiguate pin-only key rotations before consuming the job.
pub(crate) fn peek_job_pk_hash(program: &Address, job_acc: &AccountView) -> Option<[u8; 32]> {
    if !job_acc.owned_by(program) {
        return None;
    }
    let data = job_acc.try_borrow().ok()?;
    if data.len() == job::TERMINAL_LEN {
        MldsaJobHeader::unpack(&data)?;
        return data[job::CURSOR..].try_into().ok();
    }
    if data.len() != job::LEN {
        return None;
    }
    let pk = data.get(job::PAYLOAD..job::PAYLOAD + MLDSA44_PK_LEN)?;
    Some(hashv(&[pk]).to_bytes())
}

/// For `OPEN_BOND_DISPUTE` and `OPEN_ED448_FRAUD_SLASH`: require an `ACCEPTED` job of `kind`
/// owned by `challenger` for `(operator, digest, cluster_genesis)` and close it to `challenger`.
/// Returns `SHA-256` of the key it verified under, so a caller that judges evidence against one of
/// the operator's key sets can require the job used that set's pin.
pub(crate) fn consume_accepted(
    program: &Address,
    job_acc: &mut AccountView,
    challenger: &mut AccountView,
    operator: &[u8; 32],
    kind: MldsaJobKind,
    receipt_digest: &[u8; 32],
    cluster_genesis: Option<[u8; 32]>,
) -> Result<[u8; 32], ProgramError> {
    let h = load_job(job_acc, program)?;
    if h.kind != kind
        || h.state != job_state::ACCEPTED
        || h.owner != *challenger.address().as_array()
        || h.operator != *operator
        || h.receipt_digest != *receipt_digest
        || h.cluster_genesis != cluster_genesis.unwrap_or([0u8; 32])
    {
        return Err(err(DreggError::MldsaJobInvalid));
    }
    let pk_hash = peek_job_pk_hash(program, job_acc).ok_or(err(DreggError::MldsaJobInvalid))?;
    close_pda_account(job_acc, challenger)?;
    Ok(pk_hash)
}

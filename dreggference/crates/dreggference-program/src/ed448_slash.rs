// SPDX-License-Identifier: AGPL-3.0-or-later
//! On-chain `Ed448` operator identity, its rotation, and chunked `Ed448` fraud slashing
//! (opcodes `21..=25`).
//!
//! A fraud proof is conjunctive: `OPEN_ED448_FRAUD_SLASH` consumes one `ACCEPTED`
//! `ML-DSA-44` job ([`crate::pq_receipt`], kind `FraudStatement`) per operator-signed
//! `FraudStatement`, verified under the key the operator pinned in its `OperatorNodeIdentity`,
//! in the same transaction that pins the bond and starts the `Ed448` cursor. A forged `Ed448`
//! signature alone therefore opens no fraud job, and `FINALIZE_ED448_FRAUD_SLASH` slashes only through a job
//! this instruction opened.
//!
//! Every strict `Ed448` verification runs as a [`Ed448VerifyCursor`] stepped in place inside a
//! temporary `Ed448Job` PDA, so no single transaction exceeds the `1.4M CU` mainnet ceiling.
//! See [`dreggference_wire::ed448_slash`] for the account layouts and the lifecycle.

use dreggference_wire::receipt::{DeploymentDomain, OPSLASH_DISC, SEED_OPSLASH};
use dreggference_wire::dregg_id::ed448::{
    Ed448Signature, Ed448VerifyCursor, Ed448VerifyStatus, Ed448VerifyingKey,
    ED448_VERIFY_CURSOR_LEN, SIGNATURE_LEN,
};
use dreggference_wire::dregg_id::node::OperatorId;
use dreggference_wire::dregg_id::slash::{
    begin_statement_cursor, begin_statement_cursor_in, check_equivocation_pair, FraudStatement,
    StatementDeployment,
};
use dreggference_wire::dregg_id::ed448::PUBLIC_KEY_LEN;
use dreggference_wire::dregg_id::x448::X448_LEN;
use dreggference_wire::ed448_slash::{
    computational_fraud_digest, equivocation_fraud_digest, job, job_state, pop_job_digest,
    pop_message, purpose, rotate_job_digest, rotate_message, rotation,
    rotation_accountability_slots, verify_comp_fault_witness, Ed448Job, NodeKeys,
    OpenEd448FraudArgs, OperatorNodeIdentity, RegisterNodeIdArgs, COMP_FAULT_MAGIC,
    DEFAULT_STEP_UNITS, ED448_JOB_LEN, MAX_COMP_FAULT_WITNESS_LEN, MAX_STEP_UNITS,
    MIN_CHALLENGER_SLASH_BOND, POP_CONTEXT, SEED_ED448_JOB, SEED_NODE_ID, SEED_SLASH_BURN_SINK,
    SIGNED_STATEMENT_LEN,
};
use dreggference_wire::pq_receipt::{fraud_stmt_digest, fraud_stmt_digest_in, MldsaJobKind};
use dreggference_wire::protocol::{close_operator_accounts, DreggError};
use pinocchio::{
    cpi::Seed,
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;
use solana_sha256_hasher::hashv;

use crate::cpi::{
    close_pda_account, create_pda_account, err, transfer_pda_lamports_indexed, verify_pda,
    writable_data,
};
use crate::processor::{
    load_bond, load_config, release_bond_dispute_count, require_program_owned,
    slash_operator_bond_indexed, store_bond,
};

#[inline(always)]
fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
}

#[inline]
fn cursor_buf(data: &mut [u8]) -> Result<&mut [u8; ED448_VERIFY_CURSOR_LEN], ProgramError> {
    (&mut data[job::CURSOR..job::LEN])
        .try_into()
        .map_err(|_| err(DreggError::Ed448JobInvalid))
}

pub(crate) fn load_node_id(acc: &AccountView, program: &Address) -> Result<OperatorNodeIdentity, ProgramError> {
    require_program_owned(acc, program)?;
    let id = OperatorNodeIdentity::unpack(&acc.try_borrow()?)
        .ok_or(err(DreggError::NodeIdentityInvalid))?;
    if verify_pda(acc.address(), &[SEED_NODE_ID, &id.operator], program)? != id.bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(id)
}

fn load_job(acc: &AccountView, program: &Address) -> Result<Ed448Job, ProgramError> {
    require_program_owned(acc, program)?;
    let h = Ed448Job::read_header(&acc.try_borrow()?).ok_or(err(DreggError::Ed448JobInvalid))?;
    if verify_pda(acc.address(), &[SEED_ED448_JOB, &h.digest, &h.owner], program)? != h.bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(h)
}

fn create_job(
    program: &Address,
    payer: &AccountView,
    job_acc: &mut AccountView,
    header: &Ed448Job,
) -> ProgramResult {
    let bump_s = [header.bump];
    create_pda_account(
        payer,
        job_acc,
        ED448_JOB_LEN,
        program,
        &[
            Seed::from(SEED_ED448_JOB),
            Seed::from(&header.digest[..]),
            Seed::from(&header.owner[..]),
            Seed::from(&bump_s),
        ],
    )?;
    header
        .write_header(&mut writable_data(job_acc)?)
        .ok_or(err(DreggError::Ed448JobInvalid))
}

/// `prev_valid_until_slot` of the operator's identity at
/// [`close_operator_accounts::NODE_ID`] (`0` when the operator never registered one): until then
/// evidence signed by the key set its last rotation replaced still convicts, so `CLOSE_OPERATOR`
/// waits for it.
#[inline(never)]
pub(crate) fn replaced_keys_valid_until(
    program: &Address,
    accounts: &[AccountView],
    op: &[u8; 32],
) -> Result<u64, ProgramError> {
    let id_acc = &accounts[close_operator_accounts::NODE_ID];
    verify_pda(id_acc.address(), &[SEED_NODE_ID, op], program)?;
    if id_acc.data_len() == 0 {
        return Ok(0);
    }
    let id = load_node_id(id_acc, program)?;
    if &id.operator != op {
        return Err(err(DreggError::NodeIdentityInvalid));
    }
    Ok(id.prev_valid_until_slot)
}

/// `CLOSE_OPERATOR`'s identity half: close the operator's `OperatorNodeIdentity` and its own
/// pending registration / rotation proof-of-possession jobs (each when present), rent to the
/// operator. Only jobs the operator opened for itself close here; a challenger's fraud job pins
/// `active_disputes` and so already blocks the close.
#[inline(never)]
pub(crate) fn close_operator_identity(
    program: &Address,
    accounts: &mut [AccountView],
    op: &[u8; 32],
) -> ProgramResult {
    use close_operator_accounts as acc;
    let generation = if accounts[acc::NODE_ID].data_len() == 0 {
        0
    } else {
        let generation = load_node_id(&accounts[acc::NODE_ID], program)?.generation;
        let (head, tail) = accounts.split_at_mut(acc::NODE_ID);
        close_pda_account(&mut tail[0], &mut head[acc::OPERATOR])?;
        generation
    };
    close_own_pop_job(program, accounts, acc::POP_JOB, &pop_job_digest(sha256, op), purpose::POP, op)?;
    close_own_pop_job(
        program,
        accounts,
        acc::ROTATE_JOB,
        &rotate_job_digest(sha256, op, generation),
        purpose::ROTATE_POP,
        op,
    )
}

/// Close the operator's own proof-of-possession job at `[SEED_ED448_JOB, digest, op]` if it
/// exists, whatever its cursor state.
fn close_own_pop_job(
    program: &Address,
    accounts: &mut [AccountView],
    idx: usize,
    digest: &[u8; 32],
    want_purpose: u8,
    op: &[u8; 32],
) -> ProgramResult {
    verify_pda(accounts[idx].address(), &[SEED_ED448_JOB, digest, op], program)?;
    if accounts[idx].data_len() == 0 {
        return Ok(());
    }
    let h = load_job(&accounts[idx], program)?;
    if &h.owner != op || &h.operator != op || h.purpose != want_purpose || h.challenger_bond != 0 {
        return Err(err(DreggError::OperatorNotClosable));
    }
    let (head, tail) = accounts.split_at_mut(idx);
    close_pda_account(&mut tail[0], &mut head[close_operator_accounts::OPERATOR])
}

/// `REGISTER_OPERATOR_NODE_ID` (`22`). Accounts (`5`):
/// `0: operator(signer, w) | 1: operator_bond(ro) | 2: node_id_pda(w) | 3: ed448_job_pda(w) |`
/// `4: system_program(ro)`.
#[inline(never)]
pub(crate) fn register_node_id(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 5 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    // `decode` refuses an all-zero `mldsa44_pk_hash`: an unpinned identity could never be slashed.
    let args = RegisterNodeIdArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let op = *accounts[0].address().as_array();
    let bond = load_bond(&accounts[1], program)?;
    if bond.operator != op {
        return Err(err(DreggError::Unauthorized));
    }

    let id_bump = verify_pda(accounts[2].address(), &[SEED_NODE_ID, &op], program)?;
    if accounts[2].data_len() != 0 {
        return Err(err(DreggError::NodeIdentityInvalid));
    }
    let digest = pop_job_digest(sha256, &op);
    let job_bump = verify_pda(accounts[3].address(), &[SEED_ED448_JOB, &digest, &op], program)?;

    let pk = Ed448VerifyingKey(args.ed448_pk);
    let identity = OperatorNodeIdentity {
        operator: op,
        operator_id: OperatorId::derive(&pk, &args.pq_root).0,
        ed448_pk: args.ed448_pk,
        x448_pk: args.x448_pk,
        pq_root: args.pq_root,
        verified: 0,
        bump: id_bump,
        mldsa44_pk_hash: args.mldsa44_pk_hash,
        prev_operator_id: [0u8; 32],
        prev_ed448_pk: [0u8; PUBLIC_KEY_LEN],
        prev_pq_root: [0u8; 32],
        prev_mldsa44_pk_hash: [0u8; 32],
        rotated_at_slot: 0,
        prev_valid_until_slot: 0,
        generation: 0,
    };
    let id_bump_s = [id_bump];
    create_pda_account(
        &accounts[0],
        &accounts[2],
        OperatorNodeIdentity::LEN,
        program,
        &[
            Seed::from(SEED_NODE_ID),
            Seed::from(&op[..]),
            Seed::from(&id_bump_s),
        ],
    )?;
    identity
        .pack(&mut writable_data(&mut accounts[2])?)
        .ok_or(err(DreggError::NodeIdentityInvalid))?;

    let (payer, rest) = accounts.split_at_mut(1);
    create_job(
        program,
        &payer[0],
        &mut rest[2],
        &Ed448Job {
            purpose: purpose::POP,
            state: job_state::RUNNING,
            sig_index: 0,
            bump: job_bump,
            owner: op,
            operator: op,
            digest,
            challenger_bond: 0,
            cluster_genesis: [0u8; 32],
        },
    )?;
    begin_pop_cursor(&mut rest[2], &identity, &args.pop_sig)
}

#[inline(never)]
fn begin_pop_cursor(
    job_acc: &mut AccountView,
    identity: &OperatorNodeIdentity,
    pop_sig: &[u8; SIGNATURE_LEN],
) -> ProgramResult {
    let msg = pop_message(
        &identity.operator,
        &identity.pq_root,
        &identity.x448_pk,
        &identity.mldsa44_pk_hash,
    );
    let mut data = writable_data(job_acc)?;
    Ed448VerifyCursor::begin(
        cursor_buf(&mut data)?,
        &Ed448VerifyingKey(identity.ed448_pk),
        POP_CONTEXT,
        &msg,
        &Ed448Signature(*pop_sig),
    )
    .map(|_| ())
    .map_err(|_| err(DreggError::NodeIdentityInvalid))
}

/// `ROTATE_OPERATOR_NODE_ID` (`21`), body [`RegisterNodeIdArgs`] (the new key set, `pop_sig`
/// over [`rotate_message`] by the new `ed448_pk`). Accounts (`4`):
/// `0: operator(signer, w) | 1: node_id_pda(ro) | 2: ed448_job_pda(w) | 3: system_program(ro)`.
///
/// Only the identity's own operator rotates it, only once it is verified, only with a nonzero
/// `ML-DSA-44` pin, and only from [`OperatorNodeIdentity::next_rotation_slot`]. The identity is
/// not touched here: the new key set waits in a [`purpose::ROTATE_POP`] job at
/// `[SEED_ED448_JOB, rotate_job_digest(operator, generation), operator]`, `STEP` verifies its
/// proof of possession, and `FINALIZE` installs it.
#[inline(never)]
pub(crate) fn rotate_node_id(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    // `decode` refuses an all-zero `mldsa44_pk_hash`.
    let args = RegisterNodeIdArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let op = *accounts[0].address().as_array();
    let identity = load_node_id(&accounts[1], program)?;
    if identity.operator != op {
        return Err(err(DreggError::Unauthorized));
    }
    if identity.verified != 1 {
        return Err(err(DreggError::NodeIdentityUnverified));
    }
    let open_from = identity
        .next_rotation_slot()
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if Clock::get()?.slot < open_from {
        return Err(err(DreggError::NodeRotationCooldown));
    }
    let digest = rotate_job_digest(sha256, &op, identity.generation);
    let job_bump = verify_pda(accounts[2].address(), &[SEED_ED448_JOB, &digest, &op], program)?;
    if accounts[2].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }
    let (payer, rest) = accounts.split_at_mut(1);
    create_job(
        program,
        &payer[0],
        &mut rest[1],
        &Ed448Job {
            purpose: purpose::ROTATE_POP,
            state: job_state::RUNNING,
            sig_index: 0,
            bump: job_bump,
            owner: op,
            operator: op,
            digest,
            challenger_bond: 0,
            cluster_genesis: [0u8; 32],
        },
    )?;
    begin_rotate_cursor(program, &mut rest[1], &identity, &args)
}

/// Park the new key set in the job's [`rotation`] region and start the cursor over
/// [`rotate_message`] under the new key.
#[inline(never)]
fn begin_rotate_cursor(
    program: &Address,
    job_acc: &mut AccountView,
    identity: &OperatorNodeIdentity,
    args: &RegisterNodeIdArgs,
) -> ProgramResult {
    let msg = rotate_message(
        program.as_array(),
        &identity.operator,
        identity.generation,
        &identity.ed448_pk,
        &args.ed448_pk,
        &args.pq_root,
        &args.x448_pk,
        &args.mldsa44_pk_hash,
    );
    let mut data = writable_data(job_acc)?;
    data[rotation::NEW_ED448_PK..rotation::NEW_X448_PK].copy_from_slice(&args.ed448_pk);
    data[rotation::NEW_X448_PK..rotation::NEW_PQ_ROOT].copy_from_slice(&args.x448_pk);
    data[rotation::NEW_PQ_ROOT..rotation::NEW_MLDSA44_PK_HASH].copy_from_slice(&args.pq_root);
    data[rotation::NEW_MLDSA44_PK_HASH..rotation::END].copy_from_slice(&args.mldsa44_pk_hash);
    Ed448VerifyCursor::begin(
        cursor_buf(&mut data)?,
        &Ed448VerifyingKey(args.ed448_pk),
        POP_CONTEXT,
        &msg,
        &Ed448Signature(args.pop_sig),
    )
    .map(|_| ())
    .map_err(|_| err(DreggError::NodeIdentityInvalid))
}

/// Split the optional `cluster_genesis` prefix of a deployment-bound fraud body. Legacy bodies
/// start directly with `DRGSLSH1`; bound bodies start with 32 genesis bytes and then that magic.
fn split_fraud_deployment(body: &[u8]) -> (Option<[u8; 32]>, &[u8]) {
    if body.len() >= 32 + SIGNED_STATEMENT_LEN + 8 && body[32..40] == FraudStatement::MAGIC {
        let genesis: [u8; 32] = body[..32].try_into().expect("32-byte prefix");
        let tag = &body[32 + SIGNED_STATEMENT_LEN..32 + SIGNED_STATEMENT_LEN + 8];
        if genesis != [0u8; 32] && (tag == &FraudStatement::MAGIC || tag == &COMP_FAULT_MAGIC) {
            return (Some(genesis), &body[32..]);
        }
    }
    (None, body)
}

/// `OPEN_ED448_FRAUD_SLASH` (`23`): opens either an equivocation proof (`purpose::EQUIVOCATION`,
/// two operator-signed statements for one slot with different payload digests) or a single-lie
/// computational fault proof (`purpose::COMPUTATIONAL_FAULT`, one operator-signed statement plus a
/// self-verifying `DRGCFLT1` mathematical witness bound to `stmt.payload_digest`).
///
/// Accounts (`7` for a computational fault, `8` for an equivocation):
/// `0: challenger(signer, w) | 1: offender_bond(w) | 2: offender_node_id(ro) |`
/// `3: ed448_job_pda(w) | 4: opslash_pda(ro, must be empty) | 5: system_program(ro) |`
/// `6: mldsa_job_a(w) | 7: mldsa_job_b(w, equivocation only)`.
///
/// `mldsa_job_a` / `mldsa_job_b` are the challenger's `ACCEPTED` `ML-DSA-44` jobs of kind
/// `FraudStatement` over [`fraud_stmt_digest`] of the first / second statement of the body.
/// Each is consumed (closed to the challenger); an operator with no pinned `ML-DSA-44` key
/// cannot be accused (`MldsaKeyNotPinned`).
///
/// Pins the offender's bond for the job's lifetime (`active_disputes += 1`, blocking
/// `WITHDRAW_UNBOND`), synchronously validates canonical Ed448 `R` decompression and `S < L` on
/// every supplied signature before opening the job, and escrows [`MIN_CHALLENGER_SLASH_BOND`]
/// lamports from `challenger` into `ed448_job_pda`; `FINALIZE` returns the bond on `ACCEPTED` or
/// forfeits it to the unspendable `[SEED_SLASH_BURN_SINK]` burn PDA on `REJECTED`.
#[inline(never)]
pub(crate) fn open_fraud(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() < 7 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let (cluster_genesis, body) = split_fraud_deployment(body);
    let keys = accused_keys(
        program,
        &accounts[1],
        &accounts[2],
        &accounts[6],
        body,
        Clock::get()?.slot,
    )?;
    let (job_purpose, digest) = classify_fraud_body(body, &keys.operator_id)?;
    if accounts.len() != 6 + statement_count(job_purpose) {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let mut bond = load_bond(&accounts[1], program)?;

    verify_pda(
        accounts[4].address(),
        &[SEED_OPSLASH, &bond.operator, &digest],
        program,
    )?;
    if accounts[4].data_len() != 0 {
        return Err(err(DreggError::ReceiptAlreadySlashed));
    }

    // Synchronously reject non-canonical `S >= L`, off-curve `R`, or 4-torsion `R` before
    // pinning `bond.active_disputes` or creating the job PDA.
    validate_open_signatures(job_purpose, body)?;

    let challenger = *accounts[0].address().as_array();
    if challenger == bond.operator {
        return Err(err(DreggError::OffenderCannotSelfChallenge));
    }
    // Per-challenger job PDA (`[SEED_ED448_JOB, digest, challenger]`): prevents a sybil from
    // squatting on `digest` with a forged job to block an honest challenger from opening in
    // parallel, while `opslash_pda([SEED_OPSLASH, operator, digest])` still enforces at-most-once
    // slashing per `(operator, digest)`.
    let job_bump = verify_pda(
        accounts[3].address(),
        &[SEED_ED448_JOB, &digest, &challenger],
        program,
    )?;
    if accounts[3].data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }
    bond.active_disputes = bond
        .active_disputes
        .checked_add(1)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    store_bond(&mut accounts[1], &bond)?;

    let (payer, rest) = accounts.split_at_mut(1);
    create_job(
        program,
        &payer[0],
        &mut rest[2],
        &Ed448Job {
            purpose: job_purpose,
            state: job_state::RUNNING,
            sig_index: 0,
            bump: job_bump,
            owner: challenger,
            operator: bond.operator,
            digest,
            challenger_bond: MIN_CHALLENGER_SLASH_BOND,
            cluster_genesis: cluster_genesis.unwrap_or([0u8; 32]),
        },
    )?;
    Transfer {
        from: &payer[0],
        to: &rest[2],
        lamports: MIN_CHALLENGER_SLASH_BOND,
    }
    .invoke()?;
    begin_fraud_cursor(program, &mut rest[2], &keys.ed448_pk, job_purpose, cluster_genesis, body)?;
    consume_statement_pq_jobs(
        program,
        accounts,
        job_purpose,
        cluster_genesis,
        body,
        &bond.operator,
        &keys.mldsa44_pk_hash,
    )
}

/// The offender's key set the proof's first statement accuses, by its `OperatorId` and (when
/// `mldsa_job_a` is initialized) its staged `ML-DSA-44` pin so pin-only rotations resolve old
/// evidence to `previous_keys_at(slot)` instead of shadowing behind `current_keys()`. Every
/// signature of the proof is then checked under that set alone.
#[inline(never)]
fn accused_keys(
    program: &Address,
    bond_acc: &AccountView,
    identity_acc: &AccountView,
    mldsa_job_a: &AccountView,
    body: &[u8],
    slot: u64,
) -> Result<NodeKeys, ProgramError> {
    let bond = load_bond(bond_acc, program)?;
    let identity = load_node_id(identity_acc, program)?;
    if identity.operator != bond.operator {
        return Err(err(DreggError::NodeIdentityInvalid));
    }
    if identity.verified != 1 {
        return Err(err(DreggError::NodeIdentityUnverified));
    }
    let stmt: &[u8; FraudStatement::WIRE_LEN] = body
        .get(..FraudStatement::WIRE_LEN)
        .and_then(|b| b.try_into().ok())
        .ok_or(err(DreggError::InvalidInstruction))?;
    let accused = FraudStatement::from_bytes(stmt)
        .map_err(|_| err(DreggError::Ed448FraudInvalid))?
        .accused_operator
        .0;
    let job_a_pin = crate::pq_receipt::peek_job_pk_hash(program, mldsa_job_a);
    let keys = identity
        .slashable_keys_for_id_and_pin_at(slot, &accused, job_a_pin.as_ref())
        .ok_or(err(DreggError::Ed448FraudInvalid))?;
    if keys.mldsa44_pk_hash == [0u8; 32] {
        return Err(err(DreggError::MldsaKeyNotPinned));
    }
    Ok(keys)
}

/// Operator-signed statements a fraud proof of `job_purpose` carries.
#[inline(always)]
fn statement_count(job_purpose: u8) -> usize {
    if job_purpose == purpose::EQUIVOCATION {
        2
    } else {
        1
    }
}

/// Consume the challenger's `ACCEPTED` `ML-DSA-44` job for every statement of the proof:
/// `accounts[6]` for the statement at the start of `body`, and for an equivocation
/// `accounts[7]` for the second statement. Each job is bound to `operator`, whose pinned key
/// its first `STEP` checked, and to [`fraud_stmt_digest`] of the exact statement bytes. Each job
/// must have verified under `pin`, the `ML-DSA-44` key of the accused key set.
#[inline(never)]
fn consume_statement_pq_jobs(
    program: &Address,
    accounts: &mut [AccountView],
    job_purpose: u8,
    cluster_genesis: Option<[u8; 32]>,
    body: &[u8],
    operator: &[u8; 32],
    pin: &[u8; 32],
) -> ProgramResult {
    let w = FraudStatement::WIRE_LEN;
    let (challenger, rest) = accounts.split_at_mut(1);
    for i in 0..statement_count(job_purpose) {
        let at = i * SIGNED_STATEMENT_LEN;
        let stmt: &[u8; FraudStatement::WIRE_LEN] = body[at..at + w]
            .try_into()
            .map_err(|_| err(DreggError::Ed448FraudInvalid))?;
        let digest = match cluster_genesis {
            Some(genesis) => fraud_stmt_digest_in(
                sha256,
                &DeploymentDomain::new(*program.as_array(), genesis),
                stmt,
            ),
            None => fraud_stmt_digest(sha256, stmt),
        };
        let pk_hash = crate::pq_receipt::consume_accepted(
            program,
            &mut rest[5 + i],
            &mut challenger[0],
            operator,
            MldsaJobKind::FraudStatement,
            &digest,
            cluster_genesis,
        )?;
        if &pk_hash != pin {
            return Err(err(DreggError::MldsaKeyNotPinned));
        }
    }
    Ok(())
}

#[inline(never)]
fn validate_sig_slice(slice: &[u8]) -> ProgramResult {
    let sig = Ed448Signature::from_slice(slice).map_err(|_| err(DreggError::Ed448FraudInvalid))?;
    sig.validate_canonical_encoding()
        .map_err(|_| err(DreggError::Ed448FraudInvalid))
}

#[inline(never)]
fn validate_open_signatures(job_purpose: u8, body: &[u8]) -> ProgramResult {
    let w = FraudStatement::WIRE_LEN;
    validate_sig_slice(&body[w..SIGNED_STATEMENT_LEN])?;
    if job_purpose == purpose::EQUIVOCATION {
        validate_sig_slice(&body[SIGNED_STATEMENT_LEN + w..2 * SIGNED_STATEMENT_LEN])?;
    }
    Ok(())
}

/// Validates either a 2-statement equivocation or a 1-statement `DRGCFLT1` computational fault
/// directly over `body` (zero large enum stack copies); returns `(purpose, replay_digest)`.
#[inline(never)]
fn classify_fraud_body(
    body: &[u8],
    operator_id: &[u8; 32],
) -> Result<(u8, [u8; 32]), ProgramError> {
    if body.len() < SIGNED_STATEMENT_LEN + 8 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let bad = || err(DreggError::Ed448FraudInvalid);
    let w = FraudStatement::WIRE_LEN;
    let stmt_a_raw: &[u8; FraudStatement::WIRE_LEN] = body[..w].try_into().unwrap();
    let tag = &body[SIGNED_STATEMENT_LEN..SIGNED_STATEMENT_LEN + 8];
    if tag == &FraudStatement::MAGIC {
        if body.len() != OpenEd448FraudArgs::BODY_LEN {
            return Err(err(DreggError::InvalidInstruction));
        }
        let stmt_b_raw: &[u8; FraudStatement::WIRE_LEN] =
            body[SIGNED_STATEMENT_LEN..SIGNED_STATEMENT_LEN + w]
                .try_into()
                .unwrap();
        let stmt_a = FraudStatement::from_bytes(stmt_a_raw).map_err(|_| bad())?;
        let stmt_b = FraudStatement::from_bytes(stmt_b_raw).map_err(|_| bad())?;
        if &stmt_a.accused_operator.0 != operator_id {
            return Err(bad());
        }
        check_equivocation_pair(&stmt_a, &stmt_b).map_err(|_| bad())?;
        Ok((purpose::EQUIVOCATION, equivocation_fraud_digest(sha256, &stmt_a)))
    } else if tag == &COMP_FAULT_MAGIC {
        let witness = &body[SIGNED_STATEMENT_LEN..];
        if witness.len() < 9 || witness.len() > MAX_COMP_FAULT_WITNESS_LEN {
            return Err(err(DreggError::InvalidInstruction));
        }
        let stmt_a = FraudStatement::from_bytes(stmt_a_raw).map_err(|_| bad())?;
        if &stmt_a.accused_operator.0 != operator_id {
            return Err(bad());
        }
        if !verify_comp_fault_witness(&stmt_a, witness) {
            return Err(bad());
        }
        Ok((
            purpose::COMPUTATIONAL_FAULT,
            computational_fraud_digest(sha256, &stmt_a),
        ))
    } else {
        Err(err(DreggError::InvalidInstruction))
    }
}

#[inline(never)]
fn begin_fraud_cursor(
    program: &Address,
    job_acc: &mut AccountView,
    ed448_pk: &[u8; PUBLIC_KEY_LEN],
    job_purpose: u8,
    cluster_genesis: Option<[u8; 32]>,
    body: &[u8],
) -> ProgramResult {
    let bad = || err(DreggError::Ed448FraudInvalid);
    let w = FraudStatement::WIRE_LEN;
    let stmt_a_raw: &[u8; FraudStatement::WIRE_LEN] = body[..w].try_into().map_err(|_| bad())?;
    let mut sig_a = [0u8; SIGNATURE_LEN];
    sig_a.copy_from_slice(&body[w..SIGNED_STATEMENT_LEN]);
    let stmt_a = FraudStatement::from_bytes(stmt_a_raw).map_err(|_| bad())?;
    let mut data = writable_data(job_acc)?;
    if job_purpose == purpose::EQUIVOCATION {
        data[job::STMT_B..job::SIG_B]
            .copy_from_slice(&body[SIGNED_STATEMENT_LEN..SIGNED_STATEMENT_LEN + w]);
        data[job::SIG_B..job::CURSOR]
            .copy_from_slice(&body[SIGNED_STATEMENT_LEN + w..2 * SIGNED_STATEMENT_LEN]);
    } else {
        data[job::STMT_B..job::CURSOR].fill(0);
    }
    match cluster_genesis {
        Some(genesis) => begin_statement_cursor_in(
            cursor_buf(&mut data)?,
            &Ed448VerifyingKey(*ed448_pk),
            &StatementDeployment::new(*program.as_array(), genesis),
            &stmt_a,
            &Ed448Signature(sig_a),
        ),
        None => begin_statement_cursor(
            cursor_buf(&mut data)?,
            &Ed448VerifyingKey(*ed448_pk),
            &stmt_a,
            &Ed448Signature(sig_a),
        ),
    }
    .map(|_| ())
    .map_err(|_| bad())
}

/// `STEP_ED448_FRAUD_SLASH` (`24`). Accounts (`2`): `0: cranker(signer) | 1: ed448_job_pda(w)`.
/// Body: empty (default budget) or `budget_units: u16 LE` (`1..=MAX_STEP_UNITS`). Permissionless.
#[inline(never)]
pub(crate) fn step(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let budget = match body {
        [] => DEFAULT_STEP_UNITS,
        [lo, hi] => u16::from_le_bytes([*lo, *hi]),
        _ => return Err(err(DreggError::InvalidInstruction)),
    };
    if budget == 0 || budget > MAX_STEP_UNITS {
        return Err(err(DreggError::InvalidInstruction));
    }
    let header = load_job(&accounts[1], program)?;
    if header.state != job_state::RUNNING {
        return Err(err(DreggError::Ed448JobInvalid));
    }
    step_job(program, &mut accounts[1], &header, budget as u32)
}

#[inline(never)]
fn step_job(
    program: &Address,
    job_acc: &mut AccountView,
    header: &Ed448Job,
    budget: u32,
) -> ProgramResult {
    let mut data = writable_data(job_acc)?;
    let (status, pk) = {
        let mut cur =
            Ed448VerifyCursor::resume(cursor_buf(&mut data)?).map_err(|_| err(DreggError::Ed448JobInvalid))?;
        (cur.step(budget), cur.verifying_key())
    };
    match status {
        Ed448VerifyStatus::Pending { .. } => {}
        Ed448VerifyStatus::Rejected(_) => data[job::STATE] = job_state::REJECTED,
        Ed448VerifyStatus::Accepted => {
            if header.purpose == purpose::EQUIVOCATION && header.sig_index == 0 {
                data[job::SIG_INDEX] = 1;
                begin_second(program, &mut data, &header.cluster_genesis, &pk)?;
            } else {
                data[job::STATE] = job_state::ACCEPTED;
            }
        }
    }
    Ok(())
}

/// First equivocation signature accepted: start the cursor for the second one.
#[inline(never)]
fn begin_second(
    program: &Address,
    data: &mut [u8],
    cluster_genesis: &[u8; 32],
    pk: &Ed448VerifyingKey,
) -> ProgramResult {
    let mut stmt_bytes = [0u8; FraudStatement::WIRE_LEN];
    stmt_bytes.copy_from_slice(&data[job::STMT_B..job::SIG_B]);
    let mut sig = [0u8; SIGNATURE_LEN];
    sig.copy_from_slice(&data[job::SIG_B..job::CURSOR]);
    let stmt_b =
        FraudStatement::from_bytes(&stmt_bytes).map_err(|_| err(DreggError::Ed448JobInvalid))?;
    let begun = if cluster_genesis == &[0u8; 32] {
        begin_statement_cursor(cursor_buf(data)?, pk, &stmt_b, &Ed448Signature(sig))
    } else {
        begin_statement_cursor_in(
            cursor_buf(data)?,
            pk,
            &StatementDeployment::new(*program.as_array(), *cluster_genesis),
            &stmt_b,
            &Ed448Signature(sig),
        )
    };
    if begun.is_err() {
        data[job::STATE] = job_state::REJECTED;
    }
    Ok(())
}

/// `FINALIZE_ED448_FRAUD_SLASH` (`25`), permissionless; dispatches on the job purpose.
///
/// PoP job, accounts (`4`): `0: caller(signer, w) | 1: ed448_job_pda(w) | 2: node_id_pda(w) |`
/// `3: operator_wallet(w)`. Accepted: `verified = 1`. Rejected: the identity is closed so the
/// operator can register again. Rent returns to the operator.
///
/// Rotation job, accounts (`5`): the PoP job's four, then `4: config(ro)` (see
/// [`finalize_rotate`]).
///
/// Fraud job, accounts (`13`): `0: caller(signer, w) | 1: ed448_job_pda(w) |`
/// `2: challenger_wallet(w) | 3: config(ro) | 4: offender_bond(w) | 5: offender_vault(w) |`
/// `6: challenger_dregg(w) | 7: treasury_dregg(w) | 8: dregg_mint(ro) |`
/// `9: token_2022_program(ro) | 10: opslash_pda(w) | 11: system_program(ro) |`
/// `12: slash_burn_sink(w)`.
/// Accepted (and not already slashed for this digest): writes the `opslash` replay marker,
/// slashes `$DREGG` from the operator vault to challenger + treasury, and returns the challenger's
/// anti-grief bond + rent. Rejected: no `$DREGG` slash, and the challenger's anti-grief bond is
/// permanently burned to `slash_burn_sink` (with remaining rent returned to `challenger_wallet`).
/// In every outcome the bond's dispute pin is released and the job PDA is closed.
#[inline(never)]
pub(crate) fn finalize(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !body.is_empty() || accounts.len() < 2 {
        return Err(err(DreggError::InvalidInstruction));
    }
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let header = load_job(&accounts[1], program)?;
    if header.state == job_state::RUNNING {
        return Err(err(DreggError::Ed448VerifyPending));
    }
    match header.purpose {
        purpose::POP => finalize_pop(program, accounts, &header),
        purpose::ROTATE_POP => finalize_rotate(program, accounts, &header),
        _ => finalize_fraud(program, accounts, &header),
    }
}

/// Rotation job. Accepted: the parked key set becomes current and the replaced one stays
/// slashable for the config's challenge window plus [`MAX_RECEIPT_FUTURE_SKEW_SLOTS`] (the
/// latest a receipt it signed can still be disputed). Rejected: the identity is unchanged. The
/// job's rent returns to the operator either way.
#[inline(never)]
fn finalize_rotate(program: &Address, accounts: &mut [AccountView], header: &Ed448Job) -> ProgramResult {
    if accounts.len() != 5 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if accounts[3].address().as_array() != &header.owner {
        return Err(err(DreggError::Unauthorized));
    }
    let identity = load_node_id(&accounts[2], program)?;
    if identity.operator != header.operator
        || header.digest != rotate_job_digest(sha256, &identity.operator, identity.generation)
    {
        return Err(err(DreggError::NodeIdentityInvalid));
    }
    if header.state == job_state::ACCEPTED {
        let slot = Clock::get()?.slot;
        let open_from = identity
            .next_rotation_slot()
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        if slot < open_from {
            return Err(err(DreggError::NodeRotationCooldown));
        }
        let window =
            rotation_accountability_slots(load_config(&accounts[4], program)?.challenge_window_slots)
                .ok_or(err(DreggError::ArithmeticOverflow))?;
        let (new, x448_pk) = parked_keys(&accounts[1])?;
        identity
            .rotated(&new, &x448_pk, slot, window)
            .ok_or(err(DreggError::ArithmeticOverflow))?
            .pack(&mut writable_data(&mut accounts[2])?)
            .ok_or(err(DreggError::NodeIdentityInvalid))?;
    }
    let (head, tail) = accounts.split_at_mut(3);
    close_pda_account(&mut head[1], &mut tail[0])
}

/// The key set a rotation job verified, with its `OperatorId`.
#[inline(never)]
fn parked_keys(job_acc: &AccountView) -> Result<(NodeKeys, [u8; X448_LEN]), ProgramError> {
    let data = job_acc.try_borrow()?;
    let bad = || err(DreggError::Ed448JobInvalid);
    let ed448_pk: [u8; PUBLIC_KEY_LEN] =
        data[rotation::NEW_ED448_PK..rotation::NEW_X448_PK].try_into().map_err(|_| bad())?;
    let x448_pk: [u8; X448_LEN] =
        data[rotation::NEW_X448_PK..rotation::NEW_PQ_ROOT].try_into().map_err(|_| bad())?;
    let pq_root: [u8; 32] =
        data[rotation::NEW_PQ_ROOT..rotation::NEW_MLDSA44_PK_HASH].try_into().map_err(|_| bad())?;
    let mldsa44_pk_hash: [u8; 32] =
        data[rotation::NEW_MLDSA44_PK_HASH..rotation::END].try_into().map_err(|_| bad())?;
    let operator_id = OperatorId::derive(&Ed448VerifyingKey(ed448_pk), &pq_root).0;
    Ok((NodeKeys { operator_id, ed448_pk, pq_root, mldsa44_pk_hash }, x448_pk))
}

#[inline(never)]
fn finalize_pop(program: &Address, accounts: &mut [AccountView], header: &Ed448Job) -> ProgramResult {
    if accounts.len() != 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if accounts[3].address().as_array() != &header.owner {
        return Err(err(DreggError::Unauthorized));
    }
    let mut identity = load_node_id(&accounts[2], program)?;
    if identity.operator != header.operator || identity.verified != 0 {
        return Err(err(DreggError::NodeIdentityInvalid));
    }
    let (head, tail) = accounts.split_at_mut(3);
    if header.state == job_state::ACCEPTED {
        identity.verified = 1;
        identity
            .pack(&mut writable_data(&mut head[2])?)
            .ok_or(err(DreggError::NodeIdentityInvalid))?;
    } else {
        close_pda_account(&mut head[2], &mut tail[0])?;
    }
    close_pda_account(&mut head[1], &mut tail[0])
}

#[inline(never)]
fn finalize_fraud(
    program: &Address,
    accounts: &mut [AccountView],
    header: &Ed448Job,
) -> ProgramResult {
    if accounts.len() != 13 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if accounts[11].address() != &pinocchio_system::ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    if accounts[2].address().as_array() != &header.owner {
        return Err(err(DreggError::Unauthorized));
    }
    verify_pda(accounts[12].address(), &[SEED_SLASH_BURN_SINK], program)?;
    if accounts[12].address().as_array() == &header.operator
        || accounts[12].address().as_array() == &header.owner
    {
        return Err(err(DreggError::Unauthorized));
    }
    if header.owner == header.operator {
        return Err(err(DreggError::OffenderCannotSelfChallenge));
    }
    let opslash_bump = verify_pda(
        accounts[10].address(),
        &[SEED_OPSLASH, &header.operator, &header.digest],
        program,
    )?;
    release_bond_dispute_count(&mut accounts[4], program, &header.operator)?;

    let already = accounts[10].data_len() != 0;
    if header.state == job_state::ACCEPTED && !already {
        let bump_s = [opslash_bump];
        create_pda_account(
            &accounts[0],
            &accounts[10],
            16,
            program,
            &[
                Seed::from(SEED_OPSLASH),
                Seed::from(&header.operator[..]),
                Seed::from(&header.digest[..]),
                Seed::from(&bump_s),
            ],
        )?;
        {
            let mut marker = writable_data(&mut accounts[10])?;
            marker[..8].copy_from_slice(&OPSLASH_DISC);
            marker[8] = header.purpose;
            marker[9..16].fill(0);
        }
        let finder = header.owner;
        slash_operator_bond_indexed(
            program,
            accounts,
            Some(&finder),
            3,
            4,
            5,
            6,
            7,
            8,
            9,
            &header.operator,
        )?;
    } else if header.state == job_state::REJECTED && header.challenger_bond > 0 {
        transfer_pda_lamports_indexed(accounts, 1, 12, header.challenger_bond)?;
    }
    let (head, tail) = accounts.split_at_mut(2);
    close_pda_account(&mut head[1], &mut tail[0])
}

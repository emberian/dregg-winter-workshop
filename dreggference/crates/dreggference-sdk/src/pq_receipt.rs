// SPDX-License-Identifier: AGPL-3.0-or-later
//! Instruction builders for `ML-DSA-44` verification jobs (`OPEN` / `WRITE` / `STEP` /
//! `CLOSE_MLDSA_RECEIPT_JOB` and `OPEN_MLDSA_FRAUD_STMT_JOB`): the gate of `OPEN_BOND_DISPUTE`
//! (a stream receipt) and of `OPEN_ED448_FRAUD_SLASH` (one job per operator-signed
//! `FraudStatement`). A job is keyed by its digest and owner, so the `WRITE`, `STEP` and `CLOSE`
//! builders serve both kinds: pass the receipt digest or [`fraud_stmt_job_digest`].
//! Use [`ix_verify_mldsa_job`] for a single 4 KiB v1 packet, or
//! [`ix_verify_mldsa_prepared`] to reuse the public key expansion.

use dreggference_wire::dregg_id::slash::FraudStatement;
use dreggference_wire::ed448_slash::host_sha256;
use dreggference_wire::pq_receipt::{
    encode_open_job_in, fraud_stmt_digest, fraud_stmt_digest_in, ix, PqAttestation, MAX_STEP_ROWS,
    MAX_WRITE_CHUNK, SEED_MLDSA_JOB,
};
use dreggference_wire::receipt::DeploymentDomain;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::ed448_slash::node_id_pda;

/// Default rows per `STEP_MLDSA_RECEIPT_JOB`: verifies all `4` rows in a single transaction
/// (`< 1.25M CU`) with `> 150k CU` headroom under Solana's 1.4M CU per-transaction ceiling.
pub const DEFAULT_STEP_ROWS: u8 = 4;
/// Two-row fallback step size (`2 + 2`) for tight multi-instruction transaction compositions.
pub const FALLBACK_STEP_ROWS: u8 = 2;

/// `[SEED_MLDSA_JOB, receipt_digest, owner]`.
pub fn mldsa_job_pda(program: &Address, receipt_digest: &[u8; 32], owner: &Address) -> Address {
    Address::find_program_address(&[SEED_MLDSA_JOB, receipt_digest, owner.as_ref()], program).0
}

/// The digest keying the `ML-DSA-44` job of a `FraudStatement`'s canonical wire bytes.
pub fn fraud_stmt_job_digest(stmt_wire: &[u8; FraudStatement::WIRE_LEN]) -> [u8; 32] {
    fraud_stmt_digest(host_sha256, stmt_wire)
}

/// Deployment-bound (`v2`) digest keying the `ML-DSA-44` job of a `FraudStatement`.
pub fn fraud_stmt_job_digest_in(
    deployment: &DeploymentDomain,
    stmt_wire: &[u8; FraudStatement::WIRE_LEN],
) -> [u8; 32] {
    fraud_stmt_digest_in(host_sha256, deployment, stmt_wire)
}

fn ix_open_mldsa_job(
    opcode: u8,
    program: &Address,
    owner: &Address,
    operator: &Address,
    digest: &[u8; 32],
) -> Instruction {
    let mut data = vec![opcode];
    data.extend_from_slice(digest);
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*owner, true),
            AccountMeta::new_readonly(node_id_pda(program, operator).0, false),
            AccountMeta::new(mldsa_job_pda(program, digest, owner), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}

pub fn ix_open_mldsa_receipt_job(
    program: &Address,
    owner: &Address,
    operator: &Address,
    receipt_digest: &[u8; 32],
) -> Instruction {
    ix_open_mldsa_job(ix::OPEN_MLDSA_RECEIPT_JOB, program, owner, operator, receipt_digest)
}

/// Open a deployment-bound (`v2`) `ML-DSA-44` receipt job (`"DRGCHN/SATTS/v2" || program || genesis || digest`).
pub fn ix_open_mldsa_receipt_job_in(
    program: &Address,
    cluster_genesis: &[u8; 32],
    owner: &Address,
    operator: &Address,
    receipt_digest: &[u8; 32],
) -> Option<Instruction> {
    let data = encode_open_job_in(ix::OPEN_MLDSA_RECEIPT_JOB, receipt_digest, cluster_genesis)?;
    let mut ix = ix_open_mldsa_receipt_job(program, owner, operator, receipt_digest);
    ix.data = data.to_vec();
    Some(ix)
}

/// Open the job verifying `operator`'s `ML-DSA-44` attestation of the fraud statement with
/// digest `stmt_digest` ([`fraud_stmt_job_digest`]).
pub fn ix_open_mldsa_fraud_stmt_job(
    program: &Address,
    owner: &Address,
    operator: &Address,
    stmt_digest: &[u8; 32],
) -> Instruction {
    ix_open_mldsa_job(ix::OPEN_MLDSA_FRAUD_STMT_JOB, program, owner, operator, stmt_digest)
}

/// Open a deployment-bound (`v2`) `ML-DSA-44` fraud-statement job (`"DRGCHN/FSTMT/v2" || program || genesis || digest`).
pub fn ix_open_mldsa_fraud_stmt_job_in(
    program: &Address,
    cluster_genesis: &[u8; 32],
    owner: &Address,
    operator: &Address,
    stmt_digest: &[u8; 32],
) -> Option<Instruction> {
    let data = encode_open_job_in(ix::OPEN_MLDSA_FRAUD_STMT_JOB, stmt_digest, cluster_genesis)?;
    let mut ix = ix_open_mldsa_fraud_stmt_job(program, owner, operator, stmt_digest);
    ix.data = data.to_vec();
    Some(ix)
}

/// Open a deployment-bound job verifying `operator`'s `ML-DSA-44` approval of a `DRGPOOL5` ledger
/// effect (`"DRGCHN/LEDGR/v2" || program || genesis || digest`): a
/// [`dreggference_wire::pool5_ledger::retain_digest`] or
/// [`dreggference_wire::pool5_ledger::ticket_spend_digest`]. The ledger arms accept only
/// deployment-bound jobs.
pub fn ix_open_mldsa_ledger_job_in(
    program: &Address,
    cluster_genesis: &[u8; 32],
    owner: &Address,
    operator: &Address,
    digest: &[u8; 32],
) -> Option<Instruction> {
    let opcode = dreggference_wire::pool5_ledger::ix::OPEN_MLDSA_LEDGER_JOB;
    let data = encode_open_job_in(opcode, digest, cluster_genesis)?;
    let mut ix = ix_open_mldsa_job(opcode, program, owner, operator, digest);
    ix.data = data.to_vec();
    Some(ix)
}

/// Open a deployment-bound job verifying `operator`'s `ML-DSA-44` receipt for one native-float matrix
/// product (`"DRGCHN/LAYER/v2" || program || genesis || digest`), `digest` a
/// [`dreggference_wire::hop_slash::HopReceipt::digest_in`]. The slash accepts no other form.
pub fn ix_open_mldsa_layer_job_in(
    program: &Address,
    cluster_genesis: &[u8; 32],
    owner: &Address,
    operator: &Address,
    digest: &[u8; 32],
) -> Option<Instruction> {
    let opcode = dreggference_wire::hop_slash::ix::OPEN_MLDSA_LAYER_JOB;
    let data = encode_open_job_in(opcode, digest, cluster_genesis)?;
    let mut ix = ix_open_mldsa_job(opcode, program, owner, operator, digest);
    ix.data = data.to_vec();
    Some(ix)
}

fn validated_open(open: Instruction) -> Option<Instruction> {
    let (&op, body) = open.data.split_first()?;
    if !matches!(
        op,
        ix::OPEN_MLDSA_RECEIPT_JOB
            | ix::OPEN_MLDSA_FRAUD_STMT_JOB
            | dreggference_wire::pool5_ledger::ix::OPEN_MLDSA_LEDGER_JOB
            | dreggference_wire::hop_slash::ix::OPEN_MLDSA_LAYER_JOB
    ) {
        return None;
    }
    dreggference_wire::pq_receipt::decode_open_job(body)?;
    (open.accounts.len() == 4).then_some(open)
}

/// Append the entire attestation to a receipt or fraud-statement OPEN.
/// Sign with the owner as sole payer using `pool_tab::build_zk_tx_v1` and
/// an inline 1.4M CU limit. The resulting job is terminal in that packet.
/// A rejected attestation can still be closed by its owner.
pub fn ix_verify_mldsa_job(open: Instruction, att: &PqAttestation) -> Option<Instruction> {
    let mut open = validated_open(open)?;
    let start = open.data.len();
    open.data.resize(start + PqAttestation::LEN, 0);
    att.write(&mut open.data[start..]);
    Some(open)
}

/// The `WRITE_MLDSA_RECEIPT_JOB` instructions staging `att` (`pk || signature`), one per
/// transaction, last chunk first: the key is complete only once every signature byte is in
/// place, so no prefix of the upload pairs the pinned key with a partial signature.
pub fn ixs_write_mldsa_receipt_job(
    program: &Address,
    owner: &Address,
    receipt_digest: &[u8; 32],
    att: &PqAttestation,
) -> Vec<Instruction> {
    let mut payload = vec![0u8; PqAttestation::LEN];
    att.write(&mut payload);
    let job = mldsa_job_pda(program, receipt_digest, owner);
    payload
        .chunks(MAX_WRITE_CHUNK)
        .enumerate()
        .rev()
        .map(|(i, chunk)| {
            let mut data = vec![ix::WRITE_MLDSA_RECEIPT_JOB];
            data.extend_from_slice(&((i * MAX_WRITE_CHUNK) as u16).to_le_bytes());
            data.extend_from_slice(chunk);
            Instruction {
                program_id: *program,
                accounts: vec![AccountMeta::new_readonly(*owner, true), AccountMeta::new(job, false)],
                data,
            }
        })
        .collect()
}

/// One `STEP_MLDSA_RECEIPT_JOB` running up to `rows` rows (`1..=4`), signed by the job's
/// `owner`: the first step, which ends the upload, needs its signature. Use
/// [`ix_crank_mldsa_receipt_job`] to crank a `RUNNING` job without it.
///
/// With the signed-Montgomery NTT verifier, all `4` rows ([`DEFAULT_STEP_ROWS`]) complete inside
/// one transaction under Solana's `1.4M` CU ceiling; smaller `rows` (`1..=3`, e.g. `2 + 2` via
/// [`FALLBACK_STEP_ROWS`]) remain supported for backwards compatibility.
pub fn ix_step_mldsa_receipt_job(
    program: &Address,
    owner: &Address,
    operator: &Address,
    receipt_digest: &[u8; 32],
    rows: u8,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(mldsa_job_pda(program, receipt_digest, owner), false),
            AccountMeta::new_readonly(node_id_pda(program, operator).0, false),
            AccountMeta::new_readonly(*owner, true),
        ],
        data: vec![ix::STEP_MLDSA_RECEIPT_JOB, rows],
    }
}

/// A permissionless `STEP_MLDSA_RECEIPT_JOB` of `owner`'s job, without its signature. The
/// program accepts it only once the owner's first step has made the job `RUNNING`.
pub fn ix_crank_mldsa_receipt_job(
    program: &Address,
    owner: &Address,
    operator: &Address,
    receipt_digest: &[u8; 32],
    rows: u8,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(mldsa_job_pda(program, receipt_digest, owner), false),
            AccountMeta::new_readonly(node_id_pda(program, operator).0, false),
        ],
        data: vec![ix::STEP_MLDSA_RECEIPT_JOB, rows],
    }
}

/// Single-transaction `STEP_MLDSA_RECEIPT_JOB` verifying all [`DEFAULT_STEP_ROWS`] (`4`) rows.
pub fn ix_step_mldsa_receipt_job_all(
    program: &Address,
    owner: &Address,
    operator: &Address,
    receipt_digest: &[u8; 32],
) -> Instruction {
    ix_step_mldsa_receipt_job(program, owner, operator, receipt_digest, DEFAULT_STEP_ROWS)
}

/// Build the minimal sequence of `STEP_MLDSA_RECEIPT_JOB` instructions covering all
/// [`MAX_STEP_ROWS`] (`4`) rows at `rows_per_step` rows per transaction (clamped to `1..=4`).
///
/// Passing [`DEFAULT_STEP_ROWS`] (`4`) emits 1 instruction (`[4]`); passing [`FALLBACK_STEP_ROWS`]
/// (`2`) emits 2 instructions (`[2, 2]`).
pub fn ixs_step_mldsa_receipt_job(
    program: &Address,
    owner: &Address,
    operator: &Address,
    receipt_digest: &[u8; 32],
    rows_per_step: u8,
) -> Vec<Instruction> {
    let chunk = rows_per_step.clamp(1, MAX_STEP_ROWS);
    let mut rem = MAX_STEP_ROWS;
    let mut out = Vec::new();
    while rem > 0 {
        let take = rem.min(chunk);
        out.push(ix_step_mldsa_receipt_job(program, owner, operator, receipt_digest, take));
        rem -= take;
    }
    out
}

pub fn ix_close_mldsa_receipt_job(program: &Address, owner: &Address, receipt_digest: &[u8; 32]) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*owner, true),
            AccountMeta::new(mldsa_job_pda(program, receipt_digest, owner), false),
        ],
        data: vec![ix::CLOSE_MLDSA_RECEIPT_JOB],
    }
}

/// Preparation is optional. Any sponsor can prepare the two public-key
/// halves for unlimited reuse, then reclaim both accounts.
pub fn mldsa_key_half(program: &Address, sponsor: &Address, pin: &[u8; 32], half: u8) -> Address {
    use dreggference_wire::pq_receipt::prepared;
    Address::find_program_address(&[prepared::MAGIC, sponsor.as_ref(), pin, &[half]], program).0
}

/// Each instruction needs its own signed v1 packet and a 1.4M CU limit.
pub fn ixs_prepare_mldsa_key(
    program: &Address,
    sponsor: &Address,
    pk: &[u8; dreggference_wire::mldsa44::MLDSA44_PK_LEN],
) -> [Instruction; 2] {
    let pin = host_sha256(&[pk]);
    [0, 1].map(|half| {
        let mut data = vec![ix::PREPARE_MLDSA_KEY, half];
        data.extend_from_slice(pk);
        Instruction {
            program_id: *program,
            accounts: vec![
                AccountMeta::new(*sponsor, true),
                AccountMeta::new(mldsa_key_half(program, sponsor, &pin, half), false),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            data,
        }
    })
}

/// Use the same OPEN instruction and terminal record, transmitting
/// only the signature. The current operator pin is checked every time.
pub fn ix_verify_mldsa_prepared(
    open: Instruction,
    sponsor: &Address,
    att: &PqAttestation,
) -> Option<Instruction> {
    let mut ix = validated_open(open)?;
    ix.data.extend_from_slice(&att.signature);
    let pin = host_sha256(&[&att.pk]);
    for half in [0, 1] {
        ix.accounts.push(AccountMeta::new_readonly(
            mldsa_key_half(&ix.program_id, sponsor, &pin, half), false,
        ));
    }
    Some(ix)
}

/// Close both halves in one transaction.
pub fn ixs_close_mldsa_key(program: &Address, sponsor: &Address, pin: &[u8; 32]) -> [Instruction; 2] {
    [0, 1].map(|half| Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*sponsor, true),
            AccountMeta::new(mldsa_key_half(program, sponsor, pin, half), false),
        ],
        data: vec![ix::CLOSE_MLDSA_KEY, half],
    })
}

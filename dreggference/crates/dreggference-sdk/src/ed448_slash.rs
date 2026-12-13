// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction builders for on-chain `Ed448` operator identity and chunked `Ed448` fraud
//! slashing (`REGISTER_OPERATOR_NODE_ID`, `ROTATE_OPERATOR_NODE_ID`,
//! `OPEN` / `STEP` / `FINALIZE_ED448_FRAUD_SLASH`).
//!
//! `OPEN_ED448_FRAUD_SLASH` consumes the challenger's `ACCEPTED` `ML-DSA-44` job of every
//! statement of the proof, so stage and run those first ([`crate::pq_receipt`]:
//! `ix_open_mldsa_fraud_stmt_job` over [`crate::pq_receipt::fraud_stmt_job_digest`]).

use dreggference_wire::dregg_id::ed448::{Ed448SigningKey, SIGNATURE_LEN};
use dreggference_wire::dregg_id::slash::FraudStatement;
use dreggference_wire::ed448_slash::{
    computational_fraud_digest, equivocation_fraud_digest, host_sha256, ix, pop_job_digest,
    pop_message, rotate_job_digest, rotate_message, OpenEd448CompFaultArgs, OpenEd448FraudArgs,
    OperatorNodeIdentity, RegisterNodeIdArgs, POP_CONTEXT, SEED_ED448_JOB, SEED_NODE_ID,
    SEED_SLASH_BURN_SINK,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::bond_dispute::opslash_pda;
use crate::pq_receipt::{fraud_stmt_job_digest, fraud_stmt_job_digest_in, mldsa_job_pda};
use crate::{config_pda, operator_bond_pda, operator_vault_pda};
use crate::token_2022_program_address;
use dreggference_wire::receipt::DeploymentDomain;

/// `[SEED_NODE_ID, operator]`.
pub fn node_id_pda(program: &Address, operator: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_NODE_ID, operator.as_ref()], program)
}

/// `[SEED_ED448_JOB, digest, owner]`: per-owner resumable verification job PDA.
pub fn ed448_job_pda(program: &Address, digest: &[u8; 32], owner: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_ED448_JOB, digest, owner.as_ref()], program)
}

/// `[SEED_SLASH_BURN_SINK]`: unspendable burn sink PDA receiving forfeited challenger bonds.
pub fn slash_burn_sink_pda(program: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_SLASH_BURN_SINK], program)
}

/// PoP job PDA of `operator`'s pending registration (`pop_job_digest` binds `operator`).
pub fn pop_job_pda(program: &Address, operator: &Address) -> Address {
    let digest = pop_job_digest(host_sha256, operator.as_array());
    ed448_job_pda(program, &digest, operator).0
}

/// Rotation PoP job PDA of `operator`'s identity at rotation count `generation`.
pub fn rotate_job_pda(program: &Address, operator: &Address, generation: u64) -> Address {
    let digest = rotate_job_digest(host_sha256, operator.as_array(), generation);
    ed448_job_pda(program, &digest, operator).0
}

/// Replay / job digest of an equivocation proof (the equivocated slot).
pub fn fraud_digest(args: &OpenEd448FraudArgs) -> Option<[u8; 32]> {
    let stmt_a = FraudStatement::from_bytes(&args.stmt_a).ok()?;
    Some(equivocation_fraud_digest(host_sha256, &stmt_a))
}

/// Replay / job digest of a single-signature computational fault proof (`purpose::COMPUTATIONAL_FAULT`).
pub fn comp_fault_digest(args: &OpenEd448CompFaultArgs) -> Option<[u8; 32]> {
    let stmt = FraudStatement::from_bytes(&args.stmt).ok()?;
    Some(computational_fraud_digest(host_sha256, &stmt))
}

/// Build the registration body, signing the proof of possession with `ed448_sk`.
/// `mldsa44_pk_hash` is `SHA-256` of the operator's `ML-DSA-44` receipt key.
pub fn register_node_id_args(
    operator: &Address,
    ed448_sk: &Ed448SigningKey,
    x448_pk: [u8; 56],
    pq_root: [u8; 32],
    mldsa44_pk_hash: [u8; 32],
) -> RegisterNodeIdArgs {
    let msg = pop_message(operator.as_array(), &pq_root, &x448_pk, &mldsa44_pk_hash);
    let sig = ed448_sk
        .sign_ctx(POP_CONTEXT, &msg)
        .expect("POP_CONTEXT is short");
    RegisterNodeIdArgs {
        ed448_pk: ed448_sk.verifying_key().0,
        x448_pk,
        pq_root,
        mldsa44_pk_hash,
        pop_sig: sig.0,
    }
}

/// Build the rotation body for `current` (the identity as it is on chain), signing the proof of
/// possession with the new key `new_ed448_sk`.
pub fn rotate_node_id_args(
    program: &Address,
    current: &OperatorNodeIdentity,
    new_ed448_sk: &Ed448SigningKey,
    new_x448_pk: [u8; 56],
    new_pq_root: [u8; 32],
    new_mldsa44_pk_hash: [u8; 32],
) -> RegisterNodeIdArgs {
    let new_ed448_pk = new_ed448_sk.verifying_key().0;
    let msg = rotate_message(
        program.as_array(),
        &current.operator,
        current.generation,
        &current.ed448_pk,
        &new_ed448_pk,
        &new_pq_root,
        &new_x448_pk,
        &new_mldsa44_pk_hash,
    );
    let sig = new_ed448_sk
        .sign_ctx(POP_CONTEXT, &msg)
        .expect("POP_CONTEXT is short");
    RegisterNodeIdArgs {
        ed448_pk: new_ed448_pk,
        x448_pk: new_x448_pk,
        pq_root: new_pq_root,
        mldsa44_pk_hash: new_mldsa44_pk_hash,
        pop_sig: sig.0,
    }
}

/// `ROTATE_OPERATOR_NODE_ID` (`21`) for an identity at rotation count `generation`. Crank the
/// job at [`rotate_job_pda`] with [`ix_step_ed448`], then [`ix_finalize_node_rotation`].
pub fn ix_rotate_operator_node_id(
    program: &Address,
    operator: &Address,
    generation: u64,
    args: &RegisterNodeIdArgs,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*operator, true),
            AccountMeta::new_readonly(node_id_pda(program, operator).0, false),
            AccountMeta::new(rotate_job_pda(program, operator, generation), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode_rotate_bytes().to_vec(),
    }
}

/// `FINALIZE_ED448_FRAUD_SLASH` (`25`) for a rotation job; permissionless, rent to `operator`.
pub fn ix_finalize_node_rotation(
    program: &Address,
    caller: &Address,
    operator: &Address,
    generation: u64,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*caller, true),
            AccountMeta::new(rotate_job_pda(program, operator, generation), false),
            AccountMeta::new(node_id_pda(program, operator).0, false),
            AccountMeta::new(*operator, false),
            AccountMeta::new_readonly(config_pda(program).0, false),
        ],
        data: vec![ix::FINALIZE_ED448_FRAUD_SLASH],
    }
}

pub fn ix_register_operator_node_id(
    program: &Address,
    operator: &Address,
    args: &RegisterNodeIdArgs,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*operator, true),
            AccountMeta::new_readonly(operator_bond_pda(program, operator).0, false),
            AccountMeta::new(node_id_pda(program, operator).0, false),
            AccountMeta::new(pop_job_pda(program, operator), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

pub fn ix_open_ed448_fraud_slash(
    program: &Address,
    challenger: &Address,
    offender: &Address,
    args: &OpenEd448FraudArgs,
) -> Instruction {
    let digest = fraud_digest(args).unwrap_or([0u8; 32]);
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new(operator_bond_pda(program, offender).0, false),
            AccountMeta::new_readonly(node_id_pda(program, offender).0, false),
            AccountMeta::new(ed448_job_pda(program, &digest, challenger).0, false),
            AccountMeta::new_readonly(opslash_pda(program, offender, &digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest(&args.stmt_a), challenger), false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest(&args.stmt_b), challenger), false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

/// Build deployment-bound (`v2`) `OPEN_ED448_FRAUD_SLASH` (`23`) for equivocation.
pub fn ix_open_ed448_fraud_slash_in(
    program: &Address,
    cluster_genesis: &[u8; 32],
    challenger: &Address,
    offender: &Address,
    args: &OpenEd448FraudArgs,
) -> Option<Instruction> {
    let data = args.encode_in(cluster_genesis)?;
    let domain = DeploymentDomain::new(*program.as_array(), *cluster_genesis);
    let digest = fraud_digest(args).unwrap_or([0u8; 32]);
    Some(Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new(operator_bond_pda(program, offender).0, false),
            AccountMeta::new_readonly(node_id_pda(program, offender).0, false),
            AccountMeta::new(ed448_job_pda(program, &digest, challenger).0, false),
            AccountMeta::new_readonly(opslash_pda(program, offender, &digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest_in(&domain, &args.stmt_a), challenger), false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest_in(&domain, &args.stmt_b), challenger), false),
        ],
        data,
    })
}

/// Build `OPEN_ED448_FRAUD_SLASH` (`23`) for a single-signature computational fault (`DRGCFLT1`).
pub fn ix_open_ed448_comp_fault_slash(
    program: &Address,
    challenger: &Address,
    offender: &Address,
    args: &OpenEd448CompFaultArgs,
) -> Option<Instruction> {
    let digest = comp_fault_digest(args).unwrap_or([0u8; 32]);
    let data = args.encode_bytes()?;
    Some(Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new(operator_bond_pda(program, offender).0, false),
            AccountMeta::new_readonly(node_id_pda(program, offender).0, false),
            AccountMeta::new(ed448_job_pda(program, &digest, challenger).0, false),
            AccountMeta::new_readonly(opslash_pda(program, offender, &digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest(&args.stmt), challenger), false),
        ],
        data,
    })
}

/// Build deployment-bound (`v2`) `OPEN_ED448_FRAUD_SLASH` (`23`) for a computational fault (`DRGCFLT1`).
pub fn ix_open_ed448_comp_fault_slash_in(
    program: &Address,
    cluster_genesis: &[u8; 32],
    challenger: &Address,
    offender: &Address,
    args: &OpenEd448CompFaultArgs,
) -> Option<Instruction> {
    let data = args.encode_in(cluster_genesis)?;
    let domain = DeploymentDomain::new(*program.as_array(), *cluster_genesis);
    let digest = comp_fault_digest(args).unwrap_or([0u8; 32]);
    Some(Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new(operator_bond_pda(program, offender).0, false),
            AccountMeta::new_readonly(node_id_pda(program, offender).0, false),
            AccountMeta::new(ed448_job_pda(program, &digest, challenger).0, false),
            AccountMeta::new_readonly(opslash_pda(program, offender, &digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(mldsa_job_pda(program, &fraud_stmt_job_digest_in(&domain, &args.stmt), challenger), false),
        ],
        data,
    })
}

/// `budget_units = None` uses the program default.
pub fn ix_step_ed448(
    program: &Address,
    cranker: &Address,
    job: &Address,
    budget_units: Option<u16>,
) -> Instruction {
    let mut data = vec![ix::STEP_ED448_FRAUD_SLASH];
    if let Some(b) = budget_units {
        data.extend_from_slice(&b.to_le_bytes());
    }
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*cranker, true),
            AccountMeta::new(*job, false),
        ],
        data,
    }
}

pub fn ix_finalize_node_id(program: &Address, caller: &Address, operator: &Address) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*caller, true),
            AccountMeta::new(pop_job_pda(program, operator), false),
            AccountMeta::new(node_id_pda(program, operator).0, false),
            AccountMeta::new(*operator, false),
        ],
        data: vec![ix::FINALIZE_ED448_FRAUD_SLASH],
    }
}

#[allow(clippy::too_many_arguments)]
pub fn ix_finalize_ed448_fraud_slash(
    program: &Address,
    caller: &Address,
    challenger: &Address,
    offender: &Address,
    digest: &[u8; 32],
    challenger_dregg: &Address,
    treasury_dregg: &Address,
    dregg_mint: &Address,
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*caller, true),
            AccountMeta::new(ed448_job_pda(program, digest, challenger).0, false),
            AccountMeta::new(*challenger, false),
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(operator_bond_pda(program, offender).0, false),
            AccountMeta::new(operator_vault_pda(program, offender).0, false),
            AccountMeta::new(*challenger_dregg, false),
            AccountMeta::new(*treasury_dregg, false),
            AccountMeta::new_readonly(*dregg_mint, false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
            AccountMeta::new(opslash_pda(program, offender, digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(slash_burn_sink_pda(program).0, false),
        ],
        data: vec![ix::FINALIZE_ED448_FRAUD_SLASH],
    }
}

/// Signed statement bytes for [`OpenEd448FraudArgs`].
pub fn signed_statement(
    stmt: &FraudStatement,
    sk: &Ed448SigningKey,
) -> ([u8; FraudStatement::WIRE_LEN], [u8; SIGNATURE_LEN]) {
    (stmt.to_bytes(), stmt.sign(sk).0)
}

/// The next transaction a registration of `want` needs, judged from what is on chain: the
/// operator's `OperatorNodeIdentity` and its registration proof-of-possession job (`None` when
/// the account does not exist). A registration is one `REGISTER` transaction, up to 64 `STEP`
/// cranks and one `FINALIZE`; deciding each from the chain lets an interrupted run resume at the
/// first transaction that did not land instead of starting over or failing on the existing PDA.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeIdRegistrationStep {
    /// No identity yet: send `REGISTER_OPERATOR_NODE_ID`.
    Register,
    /// The proof-of-possession cursor is still running: send a `STEP`.
    Step,
    /// The cursor reached a verdict: send `FINALIZE` (an accepted proof verifies the identity, a
    /// rejected one closes the identity and the job).
    Finalize { accepted: bool },
    /// The identity is registered with exactly these keys and verified.
    Done,
}

/// Plan the next registration transaction for `want` ([`NodeIdRegistrationStep`]). Refuses an
/// identity, verified or pending, that commits to other keys than `want`: rotating is a separate
/// instruction, and a pending registration with other keys must be finished with those keys (or
/// closed with the operator's bond) before another can start.
pub fn plan_node_id_registration(
    identity: Option<&OperatorNodeIdentity>,
    pop_job: Option<&dreggference_wire::ed448_slash::Ed448Job>,
    want: &RegisterNodeIdArgs,
) -> Result<NodeIdRegistrationStep, String> {
    use dreggference_wire::ed448_slash::{job_state, purpose};
    let Some(id) = identity else {
        return match pop_job {
            None => Ok(NodeIdRegistrationStep::Register),
            Some(_) => Err("a registration proof-of-possession job exists without an OperatorNodeIdentity".into()),
        };
    };
    let same_keys = id.ed448_pk == want.ed448_pk
        && id.x448_pk == want.x448_pk
        && id.pq_root == want.pq_root
        && id.mldsa44_pk_hash == want.mldsa44_pk_hash;
    if !same_keys {
        return Err(if id.verified == 1 {
            "the operator already has a verified OperatorNodeIdentity with other keys: rotate it instead".into()
        } else {
            "a pending registration with other keys exists: rerun with those keys, or close-operator to drop it".into()
        });
    }
    if id.verified == 1 {
        return Ok(NodeIdRegistrationStep::Done);
    }
    let job = pop_job.ok_or("the OperatorNodeIdentity is unverified but its proof-of-possession job is gone")?;
    if job.purpose != purpose::POP || job.owner != id.operator || job.operator != id.operator {
        return Err("the account at the registration job address is not this operator's proof-of-possession job".into());
    }
    Ok(match job.state {
        job_state::RUNNING => NodeIdRegistrationStep::Step,
        state => NodeIdRegistrationStep::Finalize { accepted: state == job_state::ACCEPTED },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::ed448_slash::{job_state, purpose, Ed448Job};

    fn want() -> RegisterNodeIdArgs {
        RegisterNodeIdArgs {
            ed448_pk: [1; 57],
            x448_pk: [2; 56],
            pq_root: [3; 32],
            mldsa44_pk_hash: [4; 32],
            pop_sig: [5; SIGNATURE_LEN],
        }
    }

    fn identity(verified: u8) -> OperatorNodeIdentity {
        let w = want();
        OperatorNodeIdentity {
            operator: [9; 32],
            operator_id: [8; 32],
            ed448_pk: w.ed448_pk,
            x448_pk: w.x448_pk,
            pq_root: w.pq_root,
            verified,
            bump: 255,
            mldsa44_pk_hash: w.mldsa44_pk_hash,
            prev_operator_id: [0; 32],
            prev_ed448_pk: [0; 57],
            prev_pq_root: [0; 32],
            prev_mldsa44_pk_hash: [0; 32],
            rotated_at_slot: 0,
            prev_valid_until_slot: 0,
            generation: 0,
        }
    }

    fn job(state: u8) -> Ed448Job {
        Ed448Job {
            purpose: purpose::POP,
            state,
            sig_index: 0,
            bump: 254,
            owner: [9; 32],
            operator: [9; 32],
            digest: [7; 32],
            challenger_bond: 0,
            cluster_genesis: [0; 32],
        }
    }

    #[test]
    fn registration_resumes_from_the_first_transaction_that_did_not_land() {
        use NodeIdRegistrationStep::*;
        let w = want();
        assert_eq!(plan_node_id_registration(None, None, &w), Ok(Register));
        // `REGISTER` landed, the run died before (or between) the `STEP` cranks.
        let pending = identity(0);
        assert_eq!(plan_node_id_registration(Some(&pending), Some(&job(job_state::RUNNING)), &w), Ok(Step));
        // Every crank landed, `FINALIZE` did not.
        assert_eq!(
            plan_node_id_registration(Some(&pending), Some(&job(job_state::ACCEPTED)), &w),
            Ok(Finalize { accepted: true })
        );
        assert_eq!(
            plan_node_id_registration(Some(&pending), Some(&job(job_state::REJECTED)), &w),
            Ok(Finalize { accepted: false })
        );
        // `FINALIZE` landed: rerunning is a no-op.
        assert_eq!(plan_node_id_registration(Some(&identity(1)), None, &w), Ok(Done));
    }

    #[test]
    fn registration_never_resumes_onto_other_keys_or_a_foreign_job() {
        let w = want();
        let mut other = identity(1);
        other.pq_root = [6; 32];
        assert!(plan_node_id_registration(Some(&other), None, &w).unwrap_err().contains("rotate"));
        other.verified = 0;
        assert!(plan_node_id_registration(Some(&other), Some(&job(job_state::RUNNING)), &w).is_err());
        let mut foreign = job(job_state::RUNNING);
        foreign.purpose = purpose::EQUIVOCATION;
        assert!(plan_node_id_registration(Some(&identity(0)), Some(&foreign), &w).is_err());
        assert!(plan_node_id_registration(Some(&identity(0)), None, &w).is_err());
        assert!(plan_node_id_registration(None, Some(&job(job_state::RUNNING)), &w).is_err());
    }
}

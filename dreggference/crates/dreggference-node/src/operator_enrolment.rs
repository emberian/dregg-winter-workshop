// SPDX-License-Identifier: AGPL-3.0-or-later
//! An operator's enrolment in the program's registry, from nothing to listed: the model record,
//! a `$DREGG` bond, the node identity (`Ed448` key, `X448` key, PQ root and the `ML-DSA-44`
//! receipt key hash, proven by the `Ed448` proof of possession run on chain) and the endpoint
//! record (where its signed offer is served and which session endpoints it signs for).
//!
//! Every step is chosen from what the chain holds, so a run stopped anywhere (a dropped
//! connection, a confirmation timeout, a crash) resumes where it stopped when rerun, and a rerun
//! on an enrolled operator sends nothing. The same function drives a public cluster over
//! JSON-RPC and the in-process VM in tests.
//!
//! What it does not do: register a model whose record is absent unless the caller hands it the
//! `REGISTER_MODEL` instruction (built from the model file by `dreggference-node register-model`'s
//! builder), or rotate an identity registered with other keys (`ROTATE_OPERATOR_NODE_ID`).

use dreggference_sdk::ed448_slash::{
    ix_finalize_node_id, ix_register_operator_node_id, ix_step_ed448, node_id_pda,
    plan_node_id_registration, pop_job_pda, NodeIdRegistrationStep,
};
use dreggference_sdk::operator_endpoint::{ix_publish_operator_endpoint, operator_endpoint_pda};
use dreggference_sdk::{ix_bond_operator, ix_compute_unit_limit, token_2022_program_address};
use dreggference_wire::ed448_slash::{Ed448Job, OperatorNodeIdentity, RegisterNodeIdArgs};
use dreggference_wire::operator_endpoint::{check_entries, OperatorEndpoint};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_signer::Signer;

use crate::chain::{derive_ata, ChainClient, ChainError};

/// Most `STEP_ED448_FRAUD_SLASH` cranks one proof-of-possession verification may take.
pub const MAX_POP_STEPS: usize = 64;
/// Consecutive failed sends retried (re-reading the chain after each) before a run stops.
pub const MAX_SEND_FAILURES: usize = 3;

/// What the operator wants the registry to say about it.
pub struct Enrolment {
    pub model_id: u64,
    /// `REGISTER_MODEL` for `model_id`, sent only if the record is absent.
    pub register_model: Option<Instruction>,
    /// Least `bonded_amount` the operator wants; a smaller bond is topped up by the difference.
    pub bond: u64,
    /// The operator's `$DREGG` token account (default: its Token-2022 associated account).
    pub dregg_account: Option<Address>,
    pub node: RegisterNodeIdArgs,
    /// Endpoint record entries ([`dreggference_wire::operator_endpoint::push_entry`]).
    pub endpoints: Vec<u8>,
}

/// What a run sent.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct EnrolmentReport {
    pub registered_model: bool,
    /// `$DREGG` atoms bonded by this run.
    pub bonded: u64,
    /// Identity transactions (register, steps, finalize) this run sent.
    pub identity_transactions: usize,
    pub published_endpoint: bool,
    pub compute_units: u64,
}

fn absent<T>(r: Result<T, ChainError>) -> Result<Option<T>, String> {
    match r {
        Ok(v) => Ok(Some(v)),
        Err(ChainError::AccountNotFound(_)) => Ok(None),
        Err(e) => Err(e.to_string()),
    }
}

/// Bring `operator`'s registry state to `want`, logging each transaction through `log`.
pub fn enrol(
    chain: &mut dyn ChainClient,
    program: &Address,
    operator: &dyn Signer,
    want: &Enrolment,
    log: &mut dyn FnMut(&str),
) -> Result<EnrolmentReport, String> {
    check_entries(&want.endpoints).map_err(|e| format!("endpoint entries: {e:?}"))?;
    let op = operator.pubkey();
    let mut report = EnrolmentReport::default();

    if absent(chain.fetch_model(program, want.model_id))?.is_none() {
        let ix = want.register_model.clone().ok_or_else(|| {
            format!("model {} is not registered; pass the register-model flags to register it", want.model_id)
        })?;
        log(&format!("register model {}", want.model_id));
        report.compute_units += chain.send_and_confirm(&[ix], operator, &[operator]).map_err(|e| e.to_string())?.compute_units;
        report.registered_model = true;
        chain.fetch_model(program, want.model_id).map_err(|e| e.to_string())?;
    }

    let bonded = absent(chain.fetch_operator_bond(program, &op))?.map_or(0, |b| b.bonded_amount);
    if bonded < want.bond {
        let amount = want.bond - bonded;
        let cfg = chain.fetch_config(program).map_err(|e| e.to_string())?;
        let mint = Address::new_from_array(cfg.dregg_mint);
        let account = want.dregg_account.unwrap_or_else(|| derive_ata(&op, &mint, &token_2022_program_address()));
        log(&format!("bond {amount} more (bonded {bonded}, want {})", want.bond));
        let ix = ix_bond_operator(program, &op, &account, &mint, amount, false);
        report.compute_units += chain.send_and_confirm(&[ix], operator, &[operator]).map_err(|e| e.to_string())?.compute_units;
        report.bonded = amount;
    }

    register_identity(chain, program, operator, &want.node, &mut report, log)?;

    let (record, _) = operator_endpoint_pda(program, &op);
    let current = chain.get_account_data(&record).map_err(|e| e.to_string())?.and_then(|d| OperatorEndpoint::unpack(&d));
    if current.as_ref().map(|r| r.entries()) != Some(&want.endpoints[..]) {
        log("publish endpoint record");
        let ix = ix_publish_operator_endpoint(program, &op, &want.endpoints);
        report.compute_units += chain.send_and_confirm(&[ix], operator, &[operator]).map_err(|e| e.to_string())?.compute_units;
        report.published_endpoint = true;
    }
    Ok(report)
}

/// Register and prove the node identity, one transaction per call of the on-chain planner.
pub fn register_identity(
    chain: &mut dyn ChainClient,
    program: &Address,
    operator: &dyn Signer,
    args: &RegisterNodeIdArgs,
    report: &mut EnrolmentReport,
    log: &mut dyn FnMut(&str),
) -> Result<(), String> {
    let op = operator.pubkey();
    // Registration and every proof-of-possession step run Ed448 arithmetic on chain, far past
    // the default 200,000 CU of a transaction.
    let budget = ix_compute_unit_limit(1_400_000);
    let node_id = node_id_pda(program, &op).0;
    let job = pop_job_pda(program, &op);
    let (mut sent, mut failures) = (0usize, 0usize);
    loop {
        let identity = chain
            .get_account_data(&node_id)
            .map_err(|e| e.to_string())?
            .map(|d| OperatorNodeIdentity::unpack(&d).ok_or("OperatorNodeIdentity does not decode"))
            .transpose()?;
        let pop_job = chain
            .get_account_data(&job)
            .map_err(|e| e.to_string())?
            .map(|d| Ed448Job::read_header(&d).ok_or("proof-of-possession job does not decode"))
            .transpose()?;
        let step = plan_node_id_registration(identity.as_ref(), pop_job.as_ref(), args)?;
        let ix = match step {
            NodeIdRegistrationStep::Done => return Ok(()),
            // Only a finalized rejection takes the identity away after this run sent anything.
            NodeIdRegistrationStep::Register if sent > 0 => {
                return Err("the Ed448 proof of possession was rejected on chain (identity closed)".into())
            }
            NodeIdRegistrationStep::Register => ix_register_operator_node_id(program, &op, args),
            NodeIdRegistrationStep::Step => ix_step_ed448(program, &op, &job, None),
            NodeIdRegistrationStep::Finalize { .. } => ix_finalize_node_id(program, &op, &op),
        };
        if sent >= MAX_POP_STEPS + 2 {
            return Err(format!("identity registration did not finish within {sent} transactions; rerun to resume"));
        }
        log(&format!("identity {step:?} (transaction {})", sent + 1));
        match chain.send_and_confirm(&[budget.clone(), ix], operator, &[operator]) {
            Ok(tx) => {
                report.compute_units += tx.compute_units;
                report.identity_transactions += 1;
                sent += 1;
                failures = 0;
                if step == (NodeIdRegistrationStep::Finalize { accepted: false }) {
                    return Err("the Ed448 proof of possession was rejected on chain (identity closed)".into());
                }
            }
            Err(e) => {
                failures += 1;
                if failures >= MAX_SEND_FAILURES {
                    return Err(format!("{step:?} failed {failures} times ({e}); rerun to resume from the chain"));
                }
                log(&format!("identity {step:?} failed ({e}); re-reading the chain"));
            }
        }
    }
}

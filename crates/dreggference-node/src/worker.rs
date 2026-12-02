// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Public workers execute masked PTQ1 rows, batched PTQ1 sumcheck jobs, or an explicitly enabled
//! diagnostic commitment. Each worker signs its result packet for the assigned committee and, for
//! `EagerPqVfhe` jobs, drives on-chain verification to settlement.

use std::collections::BTreeMap;

use dreggference_batch_sumcheck::sumcheck::BPSC_STATE_LEN;
use dreggference_batch_sumcheck::{client as batch, zero_copy_olab as zc};
use dreggference_sdk::{
    ix_post_response_zero_custodian, ix_settle_from_batch_sumcheck_sol,
    ix_settle_from_batch_sumcheck_token, ix_verify_zclb_diagnostic,
};
use dreggference_wire::protocol::{
    disc, JobMode, JobStatus, PostResponseArgs, PromptJob, NATIVE_SOL_MINT,
};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::admissibility::ModelAdmissibilityGate;
use crate::chain::{ChainClient, TxReceipt};

use crate::custodian::{PeerShareBus, WorkerResultPacket};
use crate::hrw::should_claim_job;
use crate::inference::{BatchSettlementWitness, InferenceBackend, InferenceRequest, PublicOperation};
use crate::NodeError;

/// Compute budget for every verifier transaction (the programs use `0 B` heap).
const VERIFY_CU_LIMIT: u32 = 1_400_000;
/// Upper bound on `ZCLB` step transactions before a run is declared non-convergent.
const MAX_OPENING_STEPS: usize = 2500;

/// Detailed metrics for an on-chain `EagerPqVfhe` (`Ring71 + OuterLab`) verification run.
#[derive(Clone, Debug)]
pub struct VfheVerificationReport {
    pub job_id: u64,
    pub proof_bytes: usize,
    pub upload_txs: usize,
    pub upload_total_cu: u64,
    pub verify_steps: usize,
    pub verify_max_step_cu: u64,
    pub verify_total_cu: u64,
    pub close_cu: u64,
    /// Lamports held by the temporary verifier accounts immediately before closing.
    pub temp_rent_lamports: u64,
    /// Lamports the close transaction returned to the worker, net of its own fee.
    pub rent_reclaimed_lamports: u64,
}

/// Metrics for a paid `EagerPqVfhe` settlement through `SETTLE_FROM_BATCH_SUMCHECK`
/// (`BPS2` sumcheck + range-checked IO + chained `ZCLB` static weight opening).
#[derive(Clone, Debug)]
pub struct BatchSettlementReport {
    pub job_id: u64,
    /// Account creation and buffer upload transactions.
    pub upload_txs: usize,
    pub upload_total_cu: u64,
    pub sumcheck_cu: u64,
    pub io_cu: u64,
    pub chain_cu: u64,
    pub opening_steps: usize,
    pub opening_max_step_cu: u64,
    pub settle_cu: u64,
    pub close_cu: u64,
    /// Lamports held by the five temporary verifier accounts immediately before closing.
    pub temp_rent_lamports: u64,
    /// Lamports the close transaction returned to the worker, net of its own fee.
    pub rent_reclaimed_lamports: u64,
}

/// Summary of actions taken during one polling tick of a [`WorkerNode`].
#[derive(Clone, Debug, Default)]
pub struct WorkerTickReport {
    pub jobs_executed: Vec<u64>,
    pub responses_posted_directly: Vec<(u64, TxReceipt)>,
    pub vfhe_verified: Vec<VfheVerificationReport>,
    pub batch_settled: Vec<BatchSettlementReport>,
    pub models_rejected: Vec<(u64, u64)>,
}

#[derive(Default)]
struct TxTally {
    txs: usize,
    cu: u64,
}

impl TxTally {
    fn add(&mut self, tx: &TxReceipt) -> u64 {
        self.txs += 1;
        self.cu += tx.compute_units;
        tx.compute_units
    }
}

/// Permissionless pool worker daemon.
pub struct WorkerNode<I: InferenceBackend, B: PeerShareBus> {
    pub keypair: Keypair,
    pub program_id: Address,
    pub backend: I,
    pub peer_bus: B,
    /// Pre-execution model admissibility gate (refuses unverified / inadmissible models).
    pub admissibility: ModelAdmissibilityGate,
    /// Known worker pool pubkeys used for deterministic HRW rendezvous sharding.
    pub known_workers: Vec<[u8; 32]>,
    /// Slots a runner-up worker waits before taking over an unclaimed `Open` job.
    pub failover_slots: u64,
    /// Public matrix inputs addressed by `bs58(root)` (masked PTQ1 rows and batch `B_c` words).
    pub matrix_dir: Option<std::path::PathBuf>,
    /// Work-budget parameter passed to each zero-copy `ZCLB` step transaction (default `2`).
    pub vfhe_work_budget: u8,
    /// Cached `Ring71 + OuterLab` proof bytes produced during inference for diagnostic jobs.
    pending_vfhe_proofs: BTreeMap<u64, Vec<u8>>,
    /// Cached batch sumcheck witnesses produced during inference for paid `EagerPqVfhe` jobs.
    pending_batch_settlements: BTreeMap<u64, BatchSettlementWitness>,
}

impl<I: InferenceBackend, B: PeerShareBus> WorkerNode<I, B> {
    pub fn new(
        keypair: Keypair,
        program_id: Address,
        backend: I,
        peer_bus: B,
        known_workers: Vec<[u8; 32]>,
    ) -> Self {
        Self {
            keypair,
            program_id,
            backend,
            peer_bus,
            admissibility: ModelAdmissibilityGate::strict(),
            known_workers,
            failover_slots: 12,
            matrix_dir: None,
            vfhe_work_budget: 2,
            pending_vfhe_proofs: BTreeMap::new(),
            pending_batch_settlements: BTreeMap::new(),
        }
    }

    pub fn pubkey(&self) -> Address {
        self.keypair.pubkey()
    }

    pub fn pubkey_bytes(&self) -> [u8; 32] {
        *self.keypair.pubkey().as_array()
    }

    /// Read the public matrix blob published under `root`, or `None` if it has not arrived yet.
    fn load_matrix_blob(&self, root: &[u8]) -> Result<Option<Vec<u8>>, NodeError> {
        let Some(dir) = &self.matrix_dir else {
            return Ok(None);
        };
        match std::fs::read(dir.join(bs58::encode(root).into_string())) {
            Ok(data) => Ok(Some(data)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.into()),
        }
    }

    /// Execute one polling tick:
    /// 1. Process a masked matrix, a batched sumcheck input, or a diagnostic commitment and sign
    ///    the output packet.
    /// 2. For `Responded` `EagerPqVfhe` jobs this worker executed with `vfhe_verified == 0`:
    ///    paid content-addressed jobs (`prompt_is_cid == 1`) are proven through `BPS2 + ZCLB` and
    ///    settled atomically by `SETTLE_FROM_BATCH_SUMCHECK`; zero-escrow diagnostic jobs stream
    ///    a standalone proof and bind it via `VERIFY_ZCLB_DIAGNOSTIC`. All temporary verifier
    ///    accounts are closed back to the worker.
    pub fn poll_once<C: ChainClient>(
        &mut self,
        chain: &mut C,
    ) -> Result<WorkerTickReport, NodeError> {
        let mut report = WorkerTickReport::default();
        let my_pk = self.pubkey_bytes();
        let current_slot = chain.get_slot()?;
        let accounts = chain.get_program_accounts(&self.program_id, &disc::JOB)?;

        for acc in accounts {
            let Some(job) = PromptJob::unpack(&acc.data) else {
                continue;
            };
            if job.prompt_len == 0 || (!job.is_zero_custodian() && job.committee == [[0; 32]; 3]) {
                continue;
            }
            let context = crate::custodian::PeerJob::from_job(&self.program_id, &job);
            self.peer_bus.observe_job(&context);
            let status = JobStatus::from_u8(job.status).unwrap_or(JobStatus::Open);
            let mode = JobMode::from_u8(job.mode).unwrap_or(JobMode::Optimistic);

            match status {
                JobStatus::Open if mode == JobMode::ZeroCustodian => {
                    // Direct Zero-Custodian Sovereign Mode: skip committee lease/votes completely;
                    // execute the masked PTQ1 matrix and post directly on-chain with 1 tx signer!
                    if self.backend.public_operation() != PublicOperation::MaskedMatrix
                        || job.prompt_is_cid != 1
                        || job.prompt_len != 32
                    {
                        continue;
                    }
                    let Some(public_input) = self.load_matrix_blob(&job.prompt_data[..32])? else {
                        continue;
                    };
                    let model = chain.fetch_model(&self.program_id, job.model_id)?;
                    if self
                        .admissibility
                        .check_with_weights(&model, self.backend.matrix_weights())
                        .is_err()
                    {
                        report.models_rejected.push((job.job_id, job.model_id));
                        continue;
                    }
                    let out = self.backend.infer(&InferenceRequest {
                        job_id: job.job_id,
                        model_id: job.model_id,
                        mode,
                        prompt: public_input,
                        model_ptq1_root: model.ptq1_merkle_root,
                    })?;
                    let Some(matrix) = out.matrix else {
                        continue;
                    };
                    if matrix.input_root[..] != job.prompt_data[..32] {
                        continue;
                    }
                    let dir = self.matrix_dir.as_ref().ok_or_else(|| {
                        NodeError::Dispute("missing matrix data directory".into())
                    })?;
                    let values: Vec<_> = matrix
                        .masked_output
                        .iter()
                        .flat_map(|v| v.to_le_bytes())
                        .collect();
                    crate::inference::store_matrix_blob(dir, &matrix.output_root, &values)?;
                    let args = PostResponseArgs {
                        realm: job.job_id,
                        target_episode: job.job_id,
                        job_id: job.job_id,
                        gpu_worker: my_pk,
                        settled_root: out.settled_root,
                        custody_heads: [[0; 32]; 3],
                        response_is_cid: 1,
                        response_payload: matrix.output_root.to_vec(),
                    };
                    let post_ix = ix_post_response_zero_custodian(
                        &self.program_id,
                        &self.keypair.pubkey(),
                        &args,
                    );
                    chain.send_and_confirm(&[post_ix], &self.keypair, &[&self.keypair])?;
                    report.jobs_executed.push(job.job_id);
                }
                JobStatus::Open => {
                    // Check HRW rendezvous rank + failover window.
                    if should_claim_job(
                        job.job_id,
                        &my_pk,
                        &self.known_workers,
                        job.submit_slot,
                        current_slot,
                        self.failover_slots,
                    )
                    .is_none()
                    {
                        continue;
                    }

                    // Skip if we already published a worker result packet for this job.
                    if self.peer_bus.load_worker_result(job.job_id)?.is_some() {
                        continue;
                    }

                    let lease = self.peer_bus.load_shares(job.job_id)?;
                    if crate::custodian::assigned_worker(&context, &lease) != Some(my_pk) {
                        continue;
                    }
                    let public_input = match (self.backend.public_operation(), job.prompt_is_cid) {
                        (PublicOperation::Diagnostic, 0)
                            if job.prompt_len >= 36 && &job.prompt_data[..4] == b"DFC2" =>
                        {
                            bs58::encode(&job.prompt_data[4..36])
                                .into_string()
                                .into_bytes()
                        }
                        (PublicOperation::MaskedMatrix, 1) if job.prompt_len == 32 => {
                            match self.load_matrix_blob(&job.prompt_data[..32])? {
                                Some(data) => data,
                                None => continue,
                            }
                        }
                        (PublicOperation::BatchSumcheck, 1)
                            if job.prompt_len == 32 && mode == JobMode::EagerPqVfhe =>
                        {
                            match self.load_matrix_blob(&job.prompt_data[..32])? {
                                Some(data) => data,
                                None => continue,
                            }
                        }
                        _ => continue,
                    };
                    let model = chain.fetch_model(&self.program_id, job.model_id)?;
                    if self
                        .admissibility
                        .check_with_weights(&model, self.backend.matrix_weights())
                        .is_err()
                    {
                        report.models_rejected.push((job.job_id, job.model_id));
                        continue;
                    }
                    let expected_root = match self.backend.public_operation() {
                        PublicOperation::BatchSumcheck => model.batch_sumcheck_weight_root,
                        _ => model.ptq1_merkle_root,
                    };
                    let out = self.backend.infer(&InferenceRequest {
                        job_id: job.job_id,
                        model_id: job.model_id,
                        mode,
                        prompt: public_input,
                        model_ptq1_root: expected_root,
                    })?;

                    let response = if let Some(witness) = out.batch {
                        // The published blob must be the `batch_b_root` preimage this job escrowed,
                        // and the padded batch shape must match the registered model.
                        let s = &witness.statement;
                        if s.batch_b_root[..] != job.prompt_data[..32]
                            || 1u32.checked_shl(u32::from(s.v_m)) != model.dim_m.checked_next_power_of_two()
                            || 1u32.checked_shl(u32::from(s.v_k)) != model.dim_k.checked_next_power_of_two()
                            || 1u32.checked_shl(u32::from(s.v_n)) != model.dim_n.checked_next_power_of_two()
                        {
                            continue;
                        }
                        let response = s.batch_y_root.to_vec();
                        self.pending_batch_settlements.insert(job.job_id, witness);
                        response
                    } else if let Some(matrix) = out.matrix {
                        if matrix.input_root[..] != job.prompt_data[..32] {
                            continue;
                        }
                        let dir = self.matrix_dir.as_ref().ok_or_else(|| {
                            NodeError::Dispute("missing matrix data directory".into())
                        })?;
                        let values: Vec<_> = matrix
                            .masked_output
                            .iter()
                            .flat_map(|v| v.to_le_bytes())
                            .collect();
                        crate::inference::store_matrix_blob(dir, &matrix.output_root, &values)?;
                        matrix.output_root.to_vec()
                    } else {
                        crate::custodian::diagnostic_response(&job, model.ptq1_merkle_root)?
                    };
                    if let Some(proof_bytes) = out.vfhe_proof_bytes {
                        self.pending_vfhe_proofs.insert(job.job_id, proof_bytes);
                    }
                    let pkt = WorkerResultPacket::sign(
                        &self.keypair,
                        &context,
                        out.settled_root,
                        response,
                    );
                    self.peer_bus.publish_worker_result(&pkt)?;
                    report.jobs_executed.push(job.job_id);
                }
                JobStatus::Responded if mode == JobMode::EagerPqVfhe && job.vfhe_verified == 0 => {
                    // Only the worker named by the committee's response drives verification.
                    if job.gpu_worker != my_pk {
                        continue;
                    }
                    if job.prompt_is_cid == 1 {
                        let witness = match self.pending_batch_settlements.get(&job.job_id) {
                            Some(w) => w.clone(),
                            // Daemon restart: recompute the witness from the published blob.
                            None => match self.recompute_batch_witness(chain, &job)? {
                                Some(w) => w,
                                None => continue,
                            },
                        };
                        let rep = self.prove_and_settle_batch(chain, &job, &witness)?;
                        self.pending_batch_settlements.remove(&job.job_id);
                        report.batch_settled.push(rep);
                        continue;
                    }
                    let proof_bytes = if let Some(p) = self.pending_vfhe_proofs.get(&job.job_id) {
                        p.clone()
                    } else {
                        // Allow daemon restarts: re-fetch proof via backend if available.
                        let model = chain.fetch_model(&self.program_id, job.model_id)?;
                        match self.backend.infer(&InferenceRequest {
                            job_id: job.job_id,
                            model_id: job.model_id,
                            mode,
                            prompt: Vec::new(),
                            model_ptq1_root: model.ptq1_merkle_root,
                        }) {
                            Ok(o) => match o.vfhe_proof_bytes {
                                Some(p) => p,
                                None => continue,
                            },
                            Err(_) => continue,
                        }
                    };
                    let vrep = self.stream_and_verify_ring71(chain, job.job_id, &proof_bytes)?;
                    self.pending_vfhe_proofs.remove(&job.job_id);
                    report.vfhe_verified.push(vrep);
                }
                _ => {}
            }
        }
        Ok(report)
    }

    fn recompute_batch_witness<C: ChainClient>(
        &self,
        chain: &C,
        job: &PromptJob,
    ) -> Result<Option<BatchSettlementWitness>, NodeError> {
        if self.backend.public_operation() != PublicOperation::BatchSumcheck {
            return Ok(None);
        }
        let Some(b_c) = self.load_matrix_blob(&job.prompt_data[..32])? else {
            return Ok(None);
        };
        let model = chain.fetch_model(&self.program_id, job.model_id)?;
        let out = self.backend.infer(&InferenceRequest {
            job_id: job.job_id,
            model_id: job.model_id,
            mode: JobMode::EagerPqVfhe,
            prompt: b_c,
            model_ptq1_root: model.batch_sumcheck_weight_root,
        })?;
        Ok(out.batch)
    }

    /// Allocate a verifier-owned buffer, upload `payload`, and let it auto-freeze.
    fn upload_buffer<C: ChainClient>(
        &self,
        chain: &mut C,
        verifier: &Address,
        payload: &[u8],
        tally: &mut TxTally,
    ) -> Result<Keypair, NodeError> {
        let payer = self.pubkey();
        let buf = Keypair::new();
        let space = batch::buffer_account_size(payload.len());
        let rent = chain.minimum_balance_for_rent_exemption(space)?;
        let create =
            batch::ix_create_session_account(&payer, &buf.pubkey(), rent, space as u64, verifier);
        let mut ixs = batch::build_upload_ixs(verifier, &buf.pubkey(), &payer, payload).into_iter();
        let init = ixs
            .next()
            .ok_or_else(|| NodeError::Dispute("empty verifier upload".into()))?;
        tally.add(&chain.send_and_confirm(&[create, init], &self.keypair, &[&self.keypair, &buf])?);
        for ix in ixs {
            tally.add(&chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?);
        }
        Ok(buf)
    }

    /// Close every temporary verifier account back to the worker in one transaction and
    /// account for the rent exactly: returns `(close_cu, temp_rent, reclaimed_net_of_fee)`.
    fn close_temporary_accounts<C: ChainClient>(
        &self,
        chain: &mut C,
        verifier: &Address,
        targets: &[Address],
    ) -> Result<(u64, u64, u64), NodeError> {
        let payer = self.pubkey();
        let mut temp_rent = 0u64;
        for t in targets {
            temp_rent += chain.get_lamports(t)?;
        }
        let ixs: Vec<Instruction> = targets
            .iter()
            .map(|t| batch::ix_close_account(verifier, t, &payer, &payer))
            .collect();
        let bal_before = chain.get_lamports(&payer)?;
        let tx = chain.send_and_confirm(&ixs, &self.keypair, &[&self.keypair])?;
        let bal_after = chain.get_lamports(&payer)?;
        for t in targets {
            if chain.get_lamports(t)? != 0 {
                return Err(NodeError::Dispute(format!("temporary account {t} survived close")));
            }
        }
        let reclaimed = (bal_after + tx.fee_lamports)
            .checked_sub(bal_before)
            .ok_or_else(|| NodeError::Dispute("close transaction lost lamports".into()))?;
        Ok((tx.compute_units, temp_rent, reclaimed))
    }

    /// Step a chained or standalone `ZCLB` state to `Verified`; returns `(steps, max_cu, total_cu)`.
    fn step_opening_to_verified<C: ChainClient>(
        &self,
        chain: &mut C,
        verifier: &Address,
        state: &Address,
        proof: &Address,
        job_id: u64,
    ) -> Result<(usize, u64, u64), NodeError> {
        let budget = batch::ix_set_compute_unit_limit(VERIFY_CU_LIMIT);
        let (mut steps, mut max_cu, mut total_cu) = (0usize, 0u64, 0u64);
        for _ in 0..MAX_OPENING_STEPS {
            let data = chain
                .get_account_data(state)?
                .ok_or_else(|| NodeError::Dispute(format!("ZCLB state {state} vanished")))?;
            if data.get(zc::OFF_VERIFIED) == Some(&1) {
                return Ok((steps, max_cu, total_cu));
            }
            let work = match data.get(zc::OFF_PHASE).copied().unwrap_or(0) {
                zc::PHASE_INIT_LANE | zc::PHASE_FINAL_UNPACK => self.vfhe_work_budget.max(2),
                zc::PHASE_JL_COMBINE => 3,
                _ => 1,
            };
            let step_ix = batch::ix_step_olab(verifier, state, proof, work);
            let tx = chain.send_and_confirm(&[budget.clone(), step_ix], &self.keypair, &[&self.keypair])?;
            steps += 1;
            max_cu = max_cu.max(tx.compute_units);
            total_cu += tx.compute_units;
        }
        Err(NodeError::VfheNotConverged(job_id))
    }

    /// Prove a paid `EagerPqVfhe` batch job on `dreggference-batch-sumcheck` and settle its escrow
    /// atomically through `SETTLE_FROM_BATCH_SUMCHECK` (`op 27`):
    /// 1. upload the sumcheck proof and verify it into a fresh `BPS2` state;
    /// 2. upload `B_c || Y_c || Z_wrap` and run the range-checked IO verification;
    /// 3. upload the static weight opening, chain `BPS2 -> ZCLB`, and step it to `Verified`;
    /// 4. settle (85/15 `$DREGG`, or the configured split) with no challenge window;
    /// 5. close all five temporary accounts back to the worker.
    pub fn prove_and_settle_batch<C: ChainClient>(
        &self,
        chain: &mut C,
        job: &PromptJob,
        witness: &BatchSettlementWitness,
    ) -> Result<BatchSettlementReport, NodeError> {
        let cfg = chain.fetch_config(&self.program_id)?;
        let model = chain.fetch_model(&self.program_id, job.model_id)?;
        let s = &witness.statement;
        // Pre-flight the exact on-chain binding so no rent is spent on a witness op 27 must reject.
        if cfg.batch_sumcheck_program_id == [0; 32]
            || job.prompt_is_cid != 1
            || job.prompt_len != 32
            || job.response_is_cid != 1
            || job.response_len != 32
            || s.weight_commit_root != model.batch_sumcheck_weight_root
            || s.batch_b_root[..] != job.prompt_data[..32]
            || s.batch_y_root[..] != job.response_data[..32]
        {
            return Err(NodeError::Dispute(format!(
                "batch witness does not bind job {} (model, prompt, response)",
                job.job_id
            )));
        }
        let verifier = Address::new_from_array(cfg.batch_sumcheck_program_id);
        let payer = self.pubkey();
        let budget = batch::ix_set_compute_unit_limit(VERIFY_CU_LIMIT);
        let mut uploads = TxTally::default();

        // 1. BPS2 sumcheck.
        let sc_proof = self.upload_buffer(chain, &verifier, &witness.sumcheck_proof, &mut uploads)?;
        let sc_state = Keypair::new();
        let sc_rent = chain.minimum_balance_for_rent_exemption(BPSC_STATE_LEN)?;
        let sc_tx = chain.send_and_confirm(
            &[
                budget.clone(),
                batch::ix_create_session_account(
                    &payer,
                    &sc_state.pubkey(),
                    sc_rent,
                    BPSC_STATE_LEN as u64,
                    &verifier,
                ),
                batch::ix_verify_sumcheck_staged(
                    &verifier,
                    &sc_state.pubkey(),
                    &sc_proof.pubkey(),
                    &payer,
                    s,
                ),
            ],
            &self.keypair,
            &[&self.keypair, &sc_state],
        )?;

        // 2. Range-checked IO matrices bound to (batch_b_root, batch_y_root, batch_z_root).
        let io_buf = self.upload_buffer(chain, &verifier, &witness.io_bytes, &mut uploads)?;
        let io_tx = chain.send_and_confirm(
            &[
                budget.clone(),
                batch::ix_verify_io_matrices(&verifier, &sc_state.pubkey(), &io_buf.pubkey()),
            ],
            &self.keypair,
            &[&self.keypair],
        )?;

        // 3. Chained ZCLB static weight opening at the sumcheck point.
        let op_proof = self.upload_buffer(chain, &verifier, &witness.opening_proof, &mut uploads)?;
        let op_state = Keypair::new();
        let op_space = zc::required_state_size_for_proof(&witness.opening_proof)
            .map_err(|e| NodeError::Dispute(format!("invalid static opening header: {e:?}")))?;
        let op_rent = chain.minimum_balance_for_rent_exemption(op_space)?;
        let chain_tx = chain.send_and_confirm(
            &[
                budget.clone(),
                batch::ix_create_session_account(
                    &payer,
                    &op_state.pubkey(),
                    op_rent,
                    op_space as u64,
                    &verifier,
                ),
                batch::ix_chain_sumcheck_to_olab(
                    &verifier,
                    &op_state.pubkey(),
                    &sc_state.pubkey(),
                    &op_proof.pubkey(),
                    &payer,
                ),
            ],
            &self.keypair,
            &[&self.keypair, &op_state],
        )?;
        let (opening_steps, opening_max_step_cu, _) = self.step_opening_to_verified(
            chain,
            &verifier,
            &op_state.pubkey(),
            &op_proof.pubkey(),
            job.job_id,
        )?;

        // 4. Atomic settlement: no challenge window, escrow released against the verified pair.
        let committee = job.committee.map(Address::new_from_array);
        let settle_ix = if job.payment_mint == NATIVE_SOL_MINT {
            ix_settle_from_batch_sumcheck_sol(
                &self.program_id,
                job.model_id,
                job.job_id,
                &Address::new_from_array(job.gpu_worker),
                &committee,
                &Address::new_from_array(cfg.builder_treasury),
                &Address::new_from_array(model.creator_royalty_pubkey),
                &sc_state.pubkey(),
                &op_state.pubkey(),
            )
        } else {
            let p = chain.resolve_token_payouts(&self.program_id, job)?;
            ix_settle_from_batch_sumcheck_token(
                &self.program_id,
                job.model_id,
                job.job_id,
                &p.gpu,
                &p.custodians,
                &p.treasury,
                &p.creator,
                &committee,
                &p.mint,
                &p.token_program,
                &sc_state.pubkey(),
                &op_state.pubkey(),
            )
        };
        let settle_tx =
            chain.send_and_confirm(&[budget, settle_ix], &self.keypair, &[&self.keypair])?;

        // 5. Reclaim the rent of every temporary verifier account.
        let (close_cu, temp_rent_lamports, rent_reclaimed_lamports) = self.close_temporary_accounts(
            chain,
            &verifier,
            &[
                op_state.pubkey(),
                op_proof.pubkey(),
                io_buf.pubkey(),
                sc_state.pubkey(),
                sc_proof.pubkey(),
            ],
        )?;

        Ok(BatchSettlementReport {
            job_id: job.job_id,
            upload_txs: uploads.txs,
            upload_total_cu: uploads.cu,
            sumcheck_cu: sc_tx.compute_units,
            io_cu: io_tx.compute_units,
            chain_cu: chain_tx.compute_units,
            opening_steps,
            opening_max_step_cu,
            settle_cu: settle_tx.compute_units,
            close_cu,
            temp_rent_lamports,
            rent_reclaimed_lamports,
        })
    }

    /// Stream a full standalone `Ring71 + OuterLab` proof (`r1` or full `r2` `n0 = 900`) into the
    /// zero-copy `dreggference-batch-sumcheck` (`ZCLB`, `0 B` heap) verifier, step to `Verified`,
    /// bind it to a zero-escrow diagnostic `job_id` via `VERIFY_ZCLB_DIAGNOSTIC`, and reclaim all
    /// temporary rent.
    pub fn stream_and_verify_ring71<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        proof_bytes: &[u8],
    ) -> Result<VfheVerificationReport, NodeError> {
        let cfg = chain.fetch_config(&self.program_id)?;
        let verifier = Address::new_from_array(cfg.batch_sumcheck_program_id);
        let payer = self.pubkey();
        let mut uploads = TxTally::default();

        let proof_acc = self.upload_buffer(chain, &verifier, proof_bytes, &mut uploads)?;
        let state_acc = Keypair::new();
        let state_space = zc::required_state_size_for_proof(proof_bytes)
            .map_err(|e| NodeError::Dispute(format!("invalid Ring71 proof header: {e:?}")))?;
        let state_rent = chain.minimum_balance_for_rent_exemption(state_space)?;

        let budget = batch::ix_set_compute_unit_limit(VERIFY_CU_LIMIT);
        let init_tx = chain.send_and_confirm(
            &[
                budget,
                batch::ix_create_session_account(
                    &payer,
                    &state_acc.pubkey(),
                    state_rent,
                    state_space as u64,
                    &verifier,
                ),
                batch::ix_init_olab_standalone(
                    &verifier,
                    &state_acc.pubkey(),
                    &proof_acc.pubkey(),
                    &payer,
                ),
            ],
            &self.keypair,
            &[&self.keypair, &state_acc],
        )?;
        let (steps, max_cu, total_cu) = self.step_opening_to_verified(
            chain,
            &verifier,
            &state_acc.pubkey(),
            &proof_acc.pubkey(),
            job_id,
        )?;

        // Bind the verified ZCLB state to PromptJob on `dreggference-program`.
        let consume_ix = ix_verify_zclb_diagnostic(&self.program_id, job_id, &state_acc.pubkey());
        let consume_tx = chain.send_and_confirm(&[consume_ix], &self.keypair, &[&self.keypair])?;

        let (close_cu, temp_rent_lamports, rent_reclaimed_lamports) = self.close_temporary_accounts(
            chain,
            &verifier,
            &[state_acc.pubkey(), proof_acc.pubkey()],
        )?;

        Ok(VfheVerificationReport {
            job_id,
            proof_bytes: proof_bytes.len(),
            upload_txs: uploads.txs,
            upload_total_cu: uploads.cu,
            verify_steps: steps + 1,
            verify_max_step_cu: max_cu.max(init_tx.compute_units),
            verify_total_cu: total_cu + init_tx.compute_units + consume_tx.compute_units,
            close_cu,
            temp_rent_lamports,
            rent_reclaimed_lamports,
        })
    }
}

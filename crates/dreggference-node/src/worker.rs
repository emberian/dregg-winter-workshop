// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Public workers execute masked PTQ1 rows or an explicitly enabled diagnostic commitment.
//! Each worker signs its result packet for the assigned committee.

use std::collections::BTreeMap;

use dreggference_batch_sumcheck::{client as batch, zero_copy_olab as zc};
use dreggference_sdk::ix_verify_zclb_diagnostic;
use dreggference_wire::protocol::{disc, JobMode, JobStatus, PromptJob};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::admissibility::ModelAdmissibilityGate;
use crate::chain::{ChainClient, TxReceipt};

use crate::custodian::{PeerShareBus, WorkerResultPacket};
use crate::hrw::should_claim_job;
use crate::inference::{InferenceBackend, InferenceRequest};
use crate::NodeError;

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
    pub rent_reclaimed_lamports: u64,
}

/// Summary of actions taken during one polling tick of a [`WorkerNode`].
#[derive(Clone, Debug, Default)]
pub struct WorkerTickReport {
    pub jobs_executed: Vec<u64>,
    pub responses_posted_directly: Vec<(u64, TxReceipt)>,
    pub vfhe_verified: Vec<VfheVerificationReport>,
    pub models_rejected: Vec<(u64, u64)>,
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
    pub matrix_dir: Option<std::path::PathBuf>,
    /// Work-budget parameter passed to each `VerifyRing71Step` transaction (default `2`).
    pub vfhe_work_budget: u8,
    /// Cached `Ring71 + OuterLab` proof bytes produced during inference for `EagerPqVfhe` jobs.
    pending_vfhe_proofs: BTreeMap<u64, Vec<u8>>,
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
        }
    }

    pub fn pubkey(&self) -> Address {
        self.keypair.pubkey()
    }

    pub fn pubkey_bytes(&self) -> [u8; 32] {
        *self.keypair.pubkey().as_array()
    }

    /// Execute one polling tick:
    /// 1. Process a masked matrix or a diagnostic commitment and sign the output packet.
    /// 2. Watch `Responded` `EagerPqVfhe` jobs with `vfhe_verified == 0` for which we have a
    ///    proof, stream proof chunks, step the on-chain verifier to `Verified`, and reclaim rent.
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
            if job.prompt_len == 0 || job.committee == [[0; 32]; 3] {
                continue;
            }
            let context = crate::custodian::PeerJob::from_job(&self.program_id, &job);
            self.peer_bus.observe_job(&context);
            let status = JobStatus::from_u8(job.status).unwrap_or(JobStatus::Open);
            let mode = JobMode::from_u8(job.mode).unwrap_or(JobMode::Optimistic);

            match status {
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

                    if job.committee == [[0; 32]; 3] || job.prompt_len == 0 {
                        continue;
                    }
                    let lease = self.peer_bus.load_shares(job.job_id)?;
                    if crate::custodian::assigned_worker(&context, &lease) != Some(my_pk) {
                        continue;
                    }
                    use crate::inference::PublicOperation;
                    let public_input = match (self.backend.public_operation(), job.prompt_is_cid) {
                        (PublicOperation::Diagnostic, 0)
                            if job.prompt_len >= 36 && &job.prompt_data[..4] == b"DFC2" =>
                        {
                            bs58::encode(&job.prompt_data[4..36])
                                .into_string()
                                .into_bytes()
                        }
                        (PublicOperation::MaskedMatrix, 1) if job.prompt_len == 32 => {
                            let Some(dir) = &self.matrix_dir else {
                                continue;
                            };
                            let path = dir.join(bs58::encode(&job.prompt_data[..32]).into_string());
                            match std::fs::read(path) {
                                Ok(data) => data,
                                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                                Err(e) => return Err(e.into()),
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
                    let out = self.backend.infer(&InferenceRequest {
                        job_id: job.job_id,
                        model_id: job.model_id,
                        mode,
                        prompt: public_input,
                        model_ptq1_root: model.ptq1_merkle_root,
                    })?;

                    let response = if let Some(matrix) = out.matrix {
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
                    // Only verify jobs this worker executed (or when proof is staged for this job).
                    if job.gpu_worker != my_pk {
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

    /// Stream a full `Ring71 + OuterLab` proof (`r1` or full `r2` `n0 = 900`) into the unified
    /// zero-copy `dreggference-batch-sumcheck` (`ZCLB`, `0 B` heap) verifier, step to `Verified`,
    /// bind it to `job_id` via `VERIFY_ZCLB_DIAGNOSTIC` on `dreggference-program`, and reclaim
    /// 100% of temporary rent lamports.
    pub fn stream_and_verify_ring71<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        proof_bytes: &[u8],
    ) -> Result<VfheVerificationReport, NodeError> {
        let cfg = chain.fetch_config(&self.program_id)?;
        let verifier = Address::new_from_array(cfg.batch_sumcheck_program_id);
        let payer = self.pubkey();

        let proof_acc = Keypair::new();
        let state_acc = Keypair::new();
        let proof_space = batch::buffer_account_size(proof_bytes.len());
        let state_space = zc::required_state_size_for_proof(proof_bytes)
            .map_err(|e| NodeError::Dispute(format!("invalid Ring71 proof header: {e:?}")))?;
        let proof_rent = chain.minimum_balance_for_rent_exemption(proof_space)?;
        let state_rent = chain.minimum_balance_for_rent_exemption(state_space)?;

        let mut upload_txs = 0usize;
        let mut upload_total_cu = 0u64;
        for (acc, rent, space) in [
            (&proof_acc, proof_rent, proof_space),
            (&state_acc, state_rent, state_space),
        ] {
            let ix = batch::ix_create_session_account(
                &payer,
                &acc.pubkey(),
                rent,
                space as u64,
                &verifier,
            );
            let tx = chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair, acc])?;
            upload_txs += 1;
            upload_total_cu += tx.compute_units;
        }

        let up_ixs = batch::build_upload_ixs(&verifier, &proof_acc.pubkey(), &payer, proof_bytes);
        for (i, ix) in up_ixs.into_iter().enumerate() {
            let tx = if i == 0 {
                chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair, &proof_acc])?
            } else {
                chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?
            };
            upload_txs += 1;
            upload_total_cu += tx.compute_units;
        }

        let budget = batch::ix_set_compute_unit_limit(1_000_000);
        let init_ix =
            batch::ix_init_olab_standalone(&verifier, &state_acc.pubkey(), &proof_acc.pubkey(), &payer);
        let init_tx = chain.send_and_confirm(
            &[budget.clone(), init_ix],
            &self.keypair,
            &[&self.keypair, &state_acc],
        )?;

        let mut verify_steps = 1usize;
        let mut verify_max_step_cu = init_tx.compute_units;
        let mut verify_total_cu = init_tx.compute_units;
        let mut done = false;

        for _ in 0..2500 {
            let Some(data) = chain.get_account_data(&state_acc.pubkey())? else {
                break;
            };
            if data.get(zc::OFF_VERIFIED) == Some(&1) {
                done = true;
                break;
            }
            let phase = data.get(zc::OFF_PHASE).copied().unwrap_or(0);
            let work = match phase {
                zc::PHASE_INIT_LANE | zc::PHASE_FINAL_UNPACK => self.vfhe_work_budget.max(2),
                zc::PHASE_JL_COMBINE => 3,
                _ => 1,
            };
            let step_ix = batch::ix_step_olab(&verifier, &state_acc.pubkey(), &proof_acc.pubkey(), work);
            let tx = chain.send_and_confirm(&[budget.clone(), step_ix], &self.keypair, &[&self.keypair])?;
            verify_steps += 1;
            verify_max_step_cu = verify_max_step_cu.max(tx.compute_units);
            verify_total_cu += tx.compute_units;
        }
        if !done {
            return Err(NodeError::VfheNotConverged(job_id));
        }

        // Bind the verified ZCLB state to PromptJob on `dreggference-program`.
        let consume_ix = ix_verify_zclb_diagnostic(&self.program_id, job_id, &state_acc.pubkey());
        let consume_tx = chain.send_and_confirm(&[consume_ix], &self.keypair, &[&self.keypair])?;
        verify_total_cu += consume_tx.compute_units;

        let bal_before = chain.get_lamports(&payer)?;
        let mut close_cu = 0u64;
        for target in [state_acc.pubkey(), proof_acc.pubkey()] {
            let close_ix = batch::ix_close_account(&verifier, &target, &payer, &payer);
            let close_tx = chain.send_and_confirm(&[close_ix], &self.keypair, &[&self.keypair])?;
            close_cu += close_tx.compute_units;
        }
        let bal_after = chain.get_lamports(&payer)?;

        Ok(VfheVerificationReport {
            job_id,
            proof_bytes: proof_bytes.len(),
            upload_txs,
            upload_total_cu,
            verify_steps,
            verify_max_step_cu,
            verify_total_cu,
            close_cu,
            rent_reclaimed_lamports: bal_after.saturating_sub(bal_before),
        })
    }
}

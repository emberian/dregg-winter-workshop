// SPDX-License-Identifier: Apache-2.0 OR MIT
//! 3-custodian pool daemon (`CustodianNode`) & zero-central-infrastructure peer exchange
//! (`PeerShareBus`: `InMemoryShareBus` for in-process / `LiteSVM` + `DirShareBus` for multi-process
//! localnet & devnet daemons).
//!
//! Responsibilities of a bonded `$DREGG` (`XkeTX`) custodian participant:
//! 1. Watch `Open` `PromptJob` accounts where `job.committee` contains its operator pubkey.
//! 2. Compute & Ed25519-sign its deterministic partial decryption share ([`CustodyPartialShare`]).
//! 3. Verify signed worker completion packets ([`WorkerResultPacket`]) and submit `PostResponse`
//!    on-chain when acting as committee responder (anchoring `settled_commits_root` for
//!    `Optimistic` jobs and `outer_lab_statement_digest` for `EagerPqVfhe` jobs).
//! 4. Collaborate with the other 2 custodians on `ChallengeErasure` to sign and stage a full
//!    `1,072 B` custodian-attested [`ErasureReceipt`] (`ProofBuffer` + `SubmitErasureReceipt` +
//!    `CloseProofBuffer`) chained to `job.settled_root`.
//! 5. Watch `Responded` / `Challenged` jobs and automatically dispute corrupt responses
//!    (`DisputeWinningTile` for inadmissible `PTQ1_0` tiles or `SlashErasureTimeout` for
//!    non-responsive/corrupt custodians), slashing cheaters `50/50` to challenger & Builder Treasury.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use dreggference_sdk::{
    build_erasure_receipt_upload_ixs, build_proof_upload_ixs,
    build_submit_erasure_receipt_precompile_ixs, compute_budget_ixs, ix_challenge_erasure,
    ix_close_proof_buffer, ix_dispute_winning_tile, ix_post_response, ix_slash_erasure_timeout,
    ix_submit_erasure_receipt,
};
use dreggference_wire::erasure::{settled_commits_root, ErasureReceipt};
use dreggference_wire::keccak::TurboShake256;
use dreggference_wire::pouw::{
    check_block_inadmissible_fast, decode_ptq1_block_mod_p, merkle_verify, ptq1_block_leaf_hash,
    Prime, TileDisputeBundle, TileOpeningKind, PRIMES18, TILE,
};
use dreggference_wire::protocol::{
    disc, JobMode, JobStatus, PostResponseArgs, ProofKind, PromptJob,
};
use ed25519_dalek::{Signature, Signer as EdSigner, Verifier, VerifyingKey};
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::admissibility::ModelAdmissibilityGate;
use crate::chain::{ChainClient, TxReceipt};
use crate::crypto::{
    compute_custody_partial_share, keypair_to_signing_key, verify_custody_partial_share,
    CustodyPartialShare, PromptCiphertext,
};
use crate::erasure_engine::{ErasureFault, ThreeCustodianRealm};
use crate::NodeError;

/// Ed25519-signed worker inference output handed off to the assigned custodian committee
/// so a permissionless GPU worker (holding zero `$DREGG` bond) can have its encrypted completion
/// posted on-chain by the bonded committee and receive the 70% GPU payout upon settlement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkerResultPacket {
    pub job_id: u64,
    pub model_id: u64,
    pub gpu_worker: [u8; 32],
    pub settled_root: [u8; 32],
    pub response_payload: Vec<u8>,
    pub worker_signature: Vec<u8>,
}

fn worker_result_digest(
    job_id: u64,
    model_id: u64,
    gpu_worker: &[u8; 32],
    settled_root: &[u8; 32],
    response_payload: &[u8],
) -> [u8; 32] {
    let mut h = TurboShake256::new(0x47);
    h.absorb(b"dreggference/worker-result/v1")
        .absorb_u64(job_id)
        .absorb_u64(model_id)
        .absorb(gpu_worker)
        .absorb(settled_root)
        .absorb_u64(response_payload.len() as u64)
        .absorb(response_payload);
    h.digest32()
}

impl WorkerResultPacket {
    pub fn sign(
        worker_kp: &Keypair,
        job_id: u64,
        model_id: u64,
        settled_root: [u8; 32],
        response_payload: Vec<u8>,
    ) -> Self {
        let gpu_worker: [u8; 32] = worker_kp.to_bytes()[32..64].try_into().unwrap();
        let digest = worker_result_digest(
            job_id,
            model_id,
            &gpu_worker,
            &settled_root,
            &response_payload,
        );
        let sig = keypair_to_signing_key(worker_kp).sign(&digest);
        Self {
            job_id,
            model_id,
            gpu_worker,
            settled_root,
            response_payload,
            worker_signature: sig.to_bytes().to_vec(),
        }
    }

    pub fn verify(&self) -> Result<(), NodeError> {
        let vk = VerifyingKey::from_bytes(&self.gpu_worker)
            .map_err(|_| NodeError::InvalidSignature("invalid worker pubkey".into()))?;
        let sig_bytes: [u8; 64] = self
            .worker_signature
            .as_slice()
            .try_into()
            .map_err(|_| NodeError::InvalidSignature("worker signature length != 64".into()))?;
        let sig = Signature::from_bytes(&sig_bytes);
        let digest = worker_result_digest(
            self.job_id,
            self.model_id,
            &self.gpu_worker,
            &self.settled_root,
            &self.response_payload,
        );
        vk.verify(&digest, &sig)
            .map_err(|_| NodeError::InvalidSignature("worker result signature mismatch".into()))
    }
}

/// One custodian's strict Ed25519 attestation over `ErasureReceipt::attestation_digest()`
/// exchanged over the untrusted peer bus so the 3-custodian committee can assemble a
/// `1,072 B` custodian-attested [`ErasureReceipt`] without sharing private keys.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ErasureAttestationShare {
    pub job_id: u64,
    pub realm: u64,
    pub target_episode: u64,
    pub committee_idx: u8,
    pub custodian_pk: [u8; 32],
    pub attestation_digest: [u8; 32],
    pub signature: Vec<u8>,
}

/// Off-chain peer exchange bus for signed [`CustodyPartialShare`]s, [`WorkerResultPacket`]s,
/// and [`ErasureAttestationShare`]s. Every artifact carries an Ed25519 signature verified
/// against on-chain pubkeys, so the bus itself is completely untrusted.
pub trait PeerShareBus: Send + Sync {
    fn publish_share(&self, share: &CustodyPartialShare) -> Result<(), NodeError>;
    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyPartialShare>, NodeError>;
    fn publish_worker_result(&self, packet: &WorkerResultPacket) -> Result<(), NodeError>;
    fn load_worker_result(&self, job_id: u64) -> Result<Option<WorkerResultPacket>, NodeError>;
    fn publish_erasure_sig(&self, share: &ErasureAttestationShare) -> Result<(), NodeError>;
    fn load_erasure_sigs(&self, job_id: u64) -> Result<Vec<ErasureAttestationShare>, NodeError>;
}

/// Thread-safe in-memory peer bus for `LiteSVM` tests and embedded single-process demos.
#[derive(Clone, Default)]
pub struct InMemoryShareBus {
    inner: Arc<Mutex<InMemoryBusState>>,
}

#[derive(Default)]
struct InMemoryBusState {
    shares: BTreeMap<(u64, u8), CustodyPartialShare>,
    results: BTreeMap<u64, WorkerResultPacket>,
    erasure_sigs: BTreeMap<(u64, u8), ErasureAttestationShare>,
}

impl InMemoryShareBus {
    pub fn new() -> Self {
        Self::default()
    }
}

impl PeerShareBus for InMemoryShareBus {
    fn publish_share(&self, share: &CustodyPartialShare) -> Result<(), NodeError> {
        let mut st = self.inner.lock().unwrap();
        st.shares.insert((share.job_id, share.committee_idx), share.clone());
        Ok(())
    }

    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyPartialShare>, NodeError> {
        let st = self.inner.lock().unwrap();
        Ok(st
            .shares
            .iter()
            .filter(|((jid, _), _)| *jid == job_id)
            .map(|(_, s)| s.clone())
            .collect())
    }

    fn publish_worker_result(&self, packet: &WorkerResultPacket) -> Result<(), NodeError> {
        let mut st = self.inner.lock().unwrap();
        st.results.insert(packet.job_id, packet.clone());
        Ok(())
    }

    fn load_worker_result(&self, job_id: u64) -> Result<Option<WorkerResultPacket>, NodeError> {
        let st = self.inner.lock().unwrap();
        Ok(st.results.get(&job_id).cloned())
    }

    fn publish_erasure_sig(&self, share: &ErasureAttestationShare) -> Result<(), NodeError> {
        let mut st = self.inner.lock().unwrap();
        st.erasure_sigs
            .insert((share.job_id, share.committee_idx), share.clone());
        Ok(())
    }

    fn load_erasure_sigs(&self, job_id: u64) -> Result<Vec<ErasureAttestationShare>, NodeError> {
        let st = self.inner.lock().unwrap();
        Ok(st
            .erasure_sigs
            .iter()
            .filter(|((jid, _), _)| *jid == job_id)
            .map(|(_, s)| s.clone())
            .collect())
    }
}

/// Atomic filesystem-backed peer rendezvous directory for independent OS daemon processes
/// (`dreggference-node custodian` + `dreggference-node worker`) on localnet or devnet.
#[derive(Clone, Debug)]
pub struct DirShareBus {
    dir: PathBuf,
}

impl DirShareBus {
    pub fn new(dir: impl AsRef<Path>) -> Result<Self, NodeError> {
        let dir = dir.as_ref().to_path_buf();
        std::fs::create_dir_all(&dir)?;
        Ok(Self { dir })
    }

    fn write_atomic(&self, filename: &str, bytes: &[u8]) -> Result<(), NodeError> {
        let dst = self.dir.join(filename);
        let tmp = self.dir.join(format!(".{filename}.tmp.{}", std::process::id()));
        std::fs::write(&tmp, bytes)?;
        std::fs::rename(&tmp, &dst)?;
        Ok(())
    }
}

impl PeerShareBus for DirShareBus {
    fn publish_share(&self, share: &CustodyPartialShare) -> Result<(), NodeError> {
        let bytes = serde_json::to_vec_pretty(share)
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        self.write_atomic(
            &format!("job_{}_share_{}.json", share.job_id, share.committee_idx),
            &bytes,
        )
    }

    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyPartialShare>, NodeError> {
        let mut out = Vec::new();
        for idx in 0..3u8 {
            let p = self.dir.join(format!("job_{job_id}_share_{idx}.json"));
            if p.exists() {
                let raw = std::fs::read(&p)?;
                let s: CustodyPartialShare = serde_json::from_slice(&raw)
                    .map_err(|e| NodeError::Serialization(e.to_string()))?;
                out.push(s);
            }
        }
        Ok(out)
    }

    fn publish_worker_result(&self, packet: &WorkerResultPacket) -> Result<(), NodeError> {
        let bytes = serde_json::to_vec_pretty(packet)
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        self.write_atomic(&format!("job_{}_worker_result.json", packet.job_id), &bytes)
    }

    fn load_worker_result(&self, job_id: u64) -> Result<Option<WorkerResultPacket>, NodeError> {
        let p = self.dir.join(format!("job_{job_id}_worker_result.json"));
        if !p.exists() {
            return Ok(None);
        }
        let raw = std::fs::read(&p)?;
        let pkt: WorkerResultPacket = serde_json::from_slice(&raw)
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        Ok(Some(pkt))
    }

    fn publish_erasure_sig(&self, share: &ErasureAttestationShare) -> Result<(), NodeError> {
        let bytes = serde_json::to_vec_pretty(share)
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        self.write_atomic(
            &format!("job_{}_erasure_sig_{}.json", share.job_id, share.committee_idx),
            &bytes,
        )
    }

    fn load_erasure_sigs(&self, job_id: u64) -> Result<Vec<ErasureAttestationShare>, NodeError> {
        let mut out = Vec::new();
        for idx in 0..3u8 {
            let p = self.dir.join(format!("job_{job_id}_erasure_sig_{idx}.json"));
            if p.exists() {
                let raw = std::fs::read(&p)?;
                let s: ErasureAttestationShare = serde_json::from_slice(&raw)
                    .map_err(|e| NodeError::Serialization(e.to_string()))?;
                out.push(s);
            }
        }
        Ok(out)
    }
}

/// Summary of actions taken during one polling tick of a [`CustodianNode`].
#[derive(Clone, Debug, Default)]
pub struct CustodianTickReport {
    pub shares_published: Vec<u64>,
    pub responses_posted: Vec<(u64, TxReceipt)>,
    pub erasure_sigs_published: Vec<u64>,
    pub erasures_answered: Vec<(u64, Vec<TxReceipt>)>,
    pub disputes_slashed: Vec<(u64, Vec<TxReceipt>)>,
    pub models_rejected: Vec<(u64, u64)>,
}

/// Bonded `$DREGG` custodian daemon participant.
pub struct CustodianNode<B: PeerShareBus> {
    pub keypair: Keypair,
    pub program_id: Address,
    pub peer_bus: B,
    /// Pre-response model admissibility gate (refuses unverified / inadmissible models).
    pub admissibility: ModelAdmissibilityGate,
    /// If `true`, this custodian refuses to sign or submit erasure attestations (for adversarial timeout tests).
    pub simulate_unresponsive_erasure: bool,
}

impl<B: PeerShareBus> CustodianNode<B> {
    pub fn new(keypair: Keypair, program_id: Address, peer_bus: B) -> Self {
        Self {
            keypair,
            program_id,
            peer_bus,
            admissibility: ModelAdmissibilityGate::strict(),
            simulate_unresponsive_erasure: false,
        }
    }

    pub fn pubkey(&self) -> Address {
        self.keypair.pubkey()
    }

    pub fn pubkey_bytes(&self) -> [u8; 32] {
        *self.keypair.pubkey().as_array()
    }

    /// Inspect all on-chain `PromptJob`s and execute one tick of custodian duties:
    /// - Publish signed partial decryption shares for assigned `Open` jobs.
    /// - Submit `PostResponse` if this custodian is the designated committee responder (`committee[0]`)
    ///   and a verified [`WorkerResultPacket`] is available on the peer bus.
    /// - Sign and assemble `1,072 B` custodian-attested [`ErasureReceipt`]s for `Challenged` jobs
    ///   (uploading into `ProofBuffer` via `build_erasure_receipt_upload_ixs`, calling
    ///   `SubmitErasureReceipt`, and reclaiming rent via `CloseProofBuffer`).
    pub fn poll_once<C: ChainClient>(
        &mut self,
        chain: &mut C,
    ) -> Result<CustodianTickReport, NodeError> {
        let mut report = CustodianTickReport::default();
        let my_pk = self.pubkey_bytes();
        let accounts = chain.get_program_accounts(&self.program_id, &disc::JOB)?;

        for acc in accounts {
            let Some(job) = PromptJob::unpack(&acc.data) else {
                continue;
            };
            let Some(my_committee_idx) = job.committee.iter().position(|pk| pk == &my_pk) else {
                continue;
            };
            let status = JobStatus::from_u8(job.status).unwrap_or(JobStatus::Open);
            let mode = JobMode::from_u8(job.mode).unwrap_or(JobMode::Optimistic);

            match status {
                JobStatus::Open => {
                    // Enforce pre-response model admissibility BEFORE decrypting or posting!
                    let Ok(model) = chain.fetch_model(&self.program_id, job.model_id) else {
                        report.models_rejected.push((job.job_id, job.model_id));
                        continue;
                    };
                    if self.admissibility.check_model(&model).is_err() {
                        report.models_rejected.push((job.job_id, job.model_id));
                        continue;
                    }

                    // 1. Compute and publish our signed partial decryption share if prompt is encrypted inline.
                    if job.prompt_is_cid == 0 && job.prompt_len > 0 {
                        let raw = &job.prompt_data[..job.prompt_len as usize];
                        if let Ok(env) = PromptCiphertext::from_bytes(raw) {
                            let existing = self.peer_bus.load_shares(job.job_id)?;
                            let already = existing.iter().any(|s| {
                                s.custodian_pk == my_pk
                                    && verify_custody_partial_share(
                                        s,
                                        &job.committee,
                                        job.job_id,
                                        job.model_id,
                                        &env,
                                    )
                                    .is_ok()
                            });
                            if !already {
                                let share = compute_custody_partial_share(
                                    &self.keypair,
                                    &job.committee,
                                    job.job_id,
                                    job.model_id,
                                    &env,
                                )?;
                                self.peer_bus.publish_share(&share)?;
                                report.shares_published.push(job.job_id);
                            }
                        }
                    }

                    // 2. If we are lead committee member (`committee[0]`) and worker produced a
                    //    valid signed `WorkerResultPacket`, post `PostResponse` on-chain!
                    //    For Optimistic jobs, anchor `settled_root` to the 3-custodian pre-erasure
                    //    state commitment root `settled_commits_root(prev_commits)` binding both
                    //    the worker's PTQ1_0 output root and the prompt custody state!
                    //    For EagerPqVfhe jobs, preserve `pkt.settled_root` (`outer_lab_statement_digest`).
                    if my_committee_idx == 0 {
                        if let Some(pkt) = self.peer_bus.load_worker_result(job.job_id)? {
                            if pkt.job_id == job.job_id
                                && pkt.model_id == job.model_id
                                && pkt.verify().is_ok()
                            {
                                let onchain_settled_root = match mode {
                                    JobMode::Optimistic => {
                                        let prompt_slice = &job.prompt_data[..job.prompt_len as usize];
                                        let realm = ThreeCustodianRealm::for_job(
                                            job.job_id,
                                            &job.committee,
                                            prompt_slice,
                                            &pkt.settled_root,
                                        );
                                        realm.settled_root()
                                    }
                                    JobMode::EagerPqVfhe => pkt.settled_root,
                                };
                                let ix = ix_post_response(
                                    &self.program_id,
                                    &self.pubkey(),
                                    &PostResponseArgs {
                                        job_id: job.job_id,
                                        gpu_worker: pkt.gpu_worker,
                                        settled_root: onchain_settled_root,
                                        response_is_cid: 0,
                                        response_payload: pkt.response_payload,
                                    },
                                );
                                let receipt = chain.send_and_confirm(
                                    &[ix],
                                    &self.keypair,
                                    &[&self.keypair],
                                )?;
                                report.responses_posted.push((job.job_id, receipt));
                            }
                        }
                    }
                }
                JobStatus::Challenged => {
                    if job.erasure_resolved == 0 && !self.simulate_unresponsive_erasure {
                        if let Some(mut base_receipt) = self.build_erasure_core_for_job(&job)? {
                            let digest = base_receipt.attestation_digest();
                            let existing = self.peer_bus.load_erasure_sigs(job.job_id)?;
                            let already_signed = existing.iter().any(|s| {
                                s.committee_idx == my_committee_idx as u8
                                    && s.custodian_pk == my_pk
                                    && s.attestation_digest == digest
                            });
                            if !already_signed {
                                let sk = keypair_to_signing_key(&self.keypair);
                                let sig = sk.sign(&digest).to_bytes().to_vec();
                                self.peer_bus.publish_erasure_sig(&ErasureAttestationShare {
                                    job_id: job.job_id,
                                    realm: job.erasure_realm,
                                    target_episode: job.erasure_target_episode,
                                    committee_idx: my_committee_idx as u8,
                                    custodian_pk: my_pk,
                                    attestation_digest: digest,
                                    signature: sig,
                                })?;
                                report.erasure_sigs_published.push(job.job_id);
                            }

                            // Targeted custodian assembles all 3 strict Ed25519 attestations,
                            // stages the 1,072 B receipt into ProofBuffer, verifies on-chain,
                            // and reclaims rent!
                            if job.erasure_target_operator == my_pk {
                                let all_sigs = self.peer_bus.load_erasure_sigs(job.job_id)?;
                                let mut sig_slots: [Option<[u8; 64]>; 3] = [None, None, None];
                                for s in &all_sigs {
                                    let idx = s.committee_idx as usize;
                                    if idx < 3
                                        && s.custodian_pk == job.committee[idx]
                                        && s.attestation_digest == digest
                                    {
                                        if let Ok(arr) = s.signature.as_slice().try_into() {
                                            sig_slots[idx] = Some(arr);
                                        }
                                    }
                                }
                                if let [Some(s0), Some(s1), Some(s2)] = sig_slots {
                                    base_receipt.custodian_pks = job.committee;
                                    base_receipt.signatures = [s0, s1, s2];
                                    base_receipt
                                        .verify(&job.committee, &base_receipt.prev_commits)
                                        .map_err(|e| NodeError::Erasure(format!("{e:?}")))?;
                                    let txs = self.submit_attested_erasure_receipt(
                                        chain,
                                        job.job_id,
                                        &base_receipt,
                                    )?;
                                    report.erasures_answered.push((job.job_id, txs));
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(report)
    }

    /// Reconstruct the anchored pre-erasure custody realm for `job`, execute real 3-custodian
    /// unlearning on `job.erasure_target_episode`, and return the unattested `ErasureReceipt`
    /// (`prev_commits` populated and matching `settled_commits_root(&prev_commits) == job.settled_root`).
    pub fn build_erasure_core_for_job(
        &self,
        job: &PromptJob,
    ) -> Result<Option<ErasureReceipt>, NodeError> {
        let Some(pkt) = self.peer_bus.load_worker_result(job.job_id)? else {
            return Ok(None);
        };
        let prompt_slice = &job.prompt_data[..job.prompt_len as usize];
        let mut realm = ThreeCustodianRealm::for_job(
            job.job_id,
            &job.committee,
            prompt_slice,
            &pkt.settled_root,
        );
        if settled_commits_root(&realm.current_commits()) != job.settled_root {
            return Ok(None);
        }
        realm.set_realm_id(job.erasure_realm);
        let receipt = realm
            .revoke_episode(job.erasure_target_episode, ErasureFault::Honest)
            .map_err(|e| NodeError::Erasure(e.to_string()))?;
        Ok(Some(receipt))
    }

    /// Upload a full `1,072 B` custodian-attested [`ErasureReceipt`] into `ProofBuffer`
    /// (`<= 960 B` chunks), invoke `SubmitErasureReceipt` (using Solana's native `Ed25519SigVerify`
    /// precompile + `Instructions` sysvar on live RPC clusters, or standalone in-SBF strict Ed25519
    /// verification on `LiteSVM`), and reclaim temporary `ProofBuffer` rent via `CloseProofBuffer`.
    pub fn submit_attested_erasure_receipt<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        receipt: &ErasureReceipt,
    ) -> Result<Vec<TxReceipt>, NodeError> {
        let bytes = receipt.to_bytes();
        let mut txs = Vec::new();
        for ix in build_erasure_receipt_upload_ixs(&self.program_id, &self.pubkey(), job_id, &bytes)
        {
            txs.push(chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?);
        }
        if chain.supports_ed25519_precompile() {
            let mut verify_ixs = vec![
                solana_compute_budget_interface::ComputeBudgetInstruction::set_compute_unit_limit(
                    400_000,
                ),
            ];
            verify_ixs.extend(build_submit_erasure_receipt_precompile_ixs(
                &self.program_id,
                &self.pubkey(),
                job_id,
                receipt,
            ));
            txs.push(chain.send_and_confirm(&verify_ixs, &self.keypair, &[&self.keypair])?);
        } else {
            let mut verify_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
            verify_ixs.push(ix_submit_erasure_receipt(
                &self.program_id,
                &self.pubkey(),
                job_id,
            ));
            txs.push(chain.send_and_confirm(&verify_ixs, &self.keypair, &[&self.keypair])?);
        }
        let close_ix = ix_close_proof_buffer(&self.program_id, &self.pubkey(), job_id, false);
        txs.push(chain.send_and_confirm(&[close_ix], &self.keypair, &[&self.keypair])?);
        Ok(txs)
    }

    /// Watchdog helper: verify a candidate [`TileDisputeBundle`] locally and, if it proves an
    /// inadmissible `PTQ1_0` block (e.g., forged stacked Walsh-Hadamard `H_128` tile) committed
    /// under `model.ptq1_merkle_root`, upload the bundle into `ProofBuffer` and submit
    /// `DisputeWinningTile` to objectively slash `offender`'s `$DREGG` bond `50/50` to challenger
    /// & Builder Treasury, then reclaim proof-buffer rent.
    #[allow(clippy::too_many_arguments)]
    pub fn auto_dispute_inadmissible_tile<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        offender: &Address,
        bundle_bytes: &[u8],
        challenger_dregg_ata: &Address,
        treasury_dregg_ata: &Address,
        dregg_mint: &Address,
    ) -> Result<Vec<TxReceipt>, NodeError> {
        let job = chain
            .fetch_job(&self.program_id, job_id)?
            .ok_or(NodeError::JobNotFound(job_id))?;
        let model = chain.fetch_model(&self.program_id, job.model_id)?;

        // Locally verify fraud proof BEFORE paying tx fees!
        let bundle = TileDisputeBundle::from_bytes(bundle_bytes)
            .ok_or_else(|| NodeError::Dispute("invalid TileDisputeBundle encoding".into()))?;
        match &bundle.opening {
            TileOpeningKind::InadmissiblePtq1Block {
                prime_idx,
                bl,
                bj,
                off_diag_idx,
                opening,
            } => {
                let leaf = ptq1_block_leaf_hash(*bl as usize, *bj as usize, &opening.blocks, &opening.q);
                let idx = (*bl as usize) * (bundle.dims.n / TILE) + (*bj as usize);
                if !merkle_verify(&model.ptq1_merkle_root, leaf, idx, &opening.path) {
                    return Err(NodeError::Dispute(
                        "block opening does not match registered model Merkle root".into(),
                    ));
                }
                let prime = Prime::new(PRIMES18[*prime_idx as usize]);
                let mat = decode_ptq1_block_mod_p(&opening.blocks, &opening.q, &prime);
                if !check_block_inadmissible_fast(&mat, TILE, &prime, *off_diag_idx) {
                    return Err(NodeError::Dispute(
                        "block is admissible; refusing to submit frivolous fraud dispute".into(),
                    ));
                }
            }
            _ => {
                return Err(NodeError::Dispute(
                    "expected InadmissiblePtq1Block fraud bundle".into(),
                ));
            }
        }

        let mut receipts = Vec::new();
        for ix in build_proof_upload_ixs(
            &self.program_id,
            &self.pubkey(),
            job_id,
            ProofKind::WinningTileDispute,
            bundle_bytes,
        ) {
            receipts.push(chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?);
        }

        let mut dispute_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
        dispute_ixs.push(ix_dispute_winning_tile(
            &self.program_id,
            &self.pubkey(),
            job.model_id,
            job_id,
            offender,
            Some((challenger_dregg_ata, treasury_dregg_ata, dregg_mint)),
        ));
        receipts.push(chain.send_and_confirm(&dispute_ixs, &self.keypair, &[&self.keypair])?);

        // Reclaim temporary ProofBuffer rent cleanly.
        let close_ix = ix_close_proof_buffer(&self.program_id, &self.pubkey(), job_id, false);
        receipts.push(chain.send_and_confirm(&[close_ix], &self.keypair, &[&self.keypair])?);

        Ok(receipts)
    }

    /// Watchdog helper: open an erasure challenge against a suspect custodian on `job_id`.
    pub fn open_erasure_challenge<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        suspect: &Address,
        realm: u64,
        target_episode: u64,
    ) -> Result<TxReceipt, NodeError> {
        let ix = ix_challenge_erasure(
            &self.program_id,
            &self.pubkey(),
            job_id,
            suspect,
            realm,
            target_episode,
        );
        Ok(chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?)
    }

    /// Watchdog helper: slash a non-responsive custodian after `erasure_window_slots` expires.
    pub fn slash_expired_erasure<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        offender: &Address,
        challenger_dregg_ata: &Address,
        treasury_dregg_ata: &Address,
        dregg_mint: &Address,
    ) -> Result<TxReceipt, NodeError> {
        let ix = ix_slash_erasure_timeout(
            &self.program_id,
            &self.pubkey(),
            job_id,
            offender,
            challenger_dregg_ata,
            treasury_dregg_ata,
            dregg_mint,
        );
        Ok(chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?)
    }
}

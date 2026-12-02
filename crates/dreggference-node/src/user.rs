// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Owner-side escrow, prompt encryption, authenticated custody, erasure and settlement.

use std::time::{Duration, Instant};

use dreggference_sdk::{
    ix_challenge_erasure, ix_settle_job_sol, ix_settle_job_token,
    ix_settle_job_zero_custodian_sol, ix_settle_job_zero_custodian_token, ix_submit_prompt_sol,
    ix_submit_prompt_token,
};
use dreggference_wire::protocol::{
    JobMode, JobStatus, PromptJob, SubmitPromptArgs, NATIVE_SOL_MINT,
};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::chain::{ChainClient, TxReceipt};
use crate::crypto::{decrypt_response_as_user, ResponseCiphertext};
use crate::NodeError;

/// Payment configuration for `SubmitPrompt`.
#[derive(Clone, Debug)]
pub enum PaymentSource {
    NativeSol {
        lamports: u64,
    },
    Token {
        user_token_account: Address,
        mint: Address,
        token_program: Address,
        amount: u64,
        decimals: u8,
    },
}

/// The owner retains the ciphertext. Its one-time key moves into private custody.
pub struct SealedPrompt {
    pub ciphertext: Vec<u8>,
    key: Option<zeroize::Zeroizing<[u8; 32]>>,
}

impl SealedPrompt {
    fn seal(
        program: &Address,
        user: &Address,
        model: u64,
        prompt: &[u8],
    ) -> Result<Self, NodeError> {
        use chacha20poly1305::{
            aead::{Aead, Payload},
            KeyInit, XChaCha20Poly1305,
        };
        use rand_core::{OsRng, RngCore};
        let mut key = zeroize::Zeroizing::new([0u8; 32]);
        let mut nonce = [0u8; 24];
        OsRng.fill_bytes(&mut *key);
        OsRng.fill_bytes(&mut nonce);
        let aad = [
            b"dreggference/private-text/v3".as_slice(),
            program.as_ref(),
            user.as_ref(),
            &model.to_le_bytes(),
        ]
        .concat();
        let encrypted = XChaCha20Poly1305::new((&*key).into())
            .encrypt(
                (&nonce).into(),
                Payload {
                    aad: &aad,
                    msg: prompt,
                },
            )
            .map_err(|_| NodeError::Erasure("prompt sealing failed".into()))?;
        Ok(Self {
            ciphertext: [nonce.as_slice(), &encrypted].concat(),
            key: Some(key),
        })
    }

    pub fn commitment(&self) -> [u8; 32] {
        let mut h = dreggference_wire::keccak::TurboShake256::new(0x41);
        h.absorb(b"dreggference/sealed-prompt/v3")
            .absorb(&self.ciphertext);
        h.digest32()
    }
}
pub struct SubmittedPrompt {
    pub job_id: u64,
    pub committee: [[u8; 32]; 3],
    pub receipt: TxReceipt,
    pub sealed_prompt: Option<SealedPrompt>,
}

/// Decrypted confidential response recovered by the user.
#[derive(Clone, Debug)]
pub struct DecryptedResponse {
    pub job_id: u64,
    pub completion: Vec<u8>,
    pub settled_root: [u8; 32],
    pub gpu_worker: Address,
    pub status: JobStatus,
}

/// High-level user client operating over any [`ChainClient`] (`LiteSVM` or real Solana RPC).
pub struct UserClient<'a, C: ChainClient> {
    pub chain: &'a mut C,
    pub program_id: Address,
}

impl<'a, C: ChainClient> UserClient<'a, C> {
    pub fn new(chain: &'a mut C, program_id: Address) -> Self {
        Self { chain, program_id }
    }

    /// Escrow a private job, then assign its committee from the future beacon.
    pub fn submit_encrypted_prompt(
        &mut self,
        user: &Keypair,
        model_id: u64,
        mode: JobMode,
        payment: PaymentSource,
        prompt: &[u8],
    ) -> Result<SubmittedPrompt, NodeError> {
        let sealed = SealedPrompt::seal(&self.program_id, &user.pubkey(), model_id, prompt)?;
        let mut payload = [b"DFC2".as_slice(), &sealed.commitment()].concat();
        if payload.len() + sealed.ciphertext.len()
            <= dreggference_wire::protocol::MAX_INLINE_PAYLOAD
        {
            payload.extend_from_slice(&sealed.ciphertext);
        }
        let mut submitted = self.submit_input(user, model_id, mode, payment, false, payload)?;
        submitted.sealed_prompt = Some(sealed);
        Ok(submitted)
    }
    pub fn submit_masked_matrix(
        &mut self,
        user: &Keypair,
        model_id: u64,
        payment: PaymentSource,
        rows: &crate::inference::MaskedMatrixInput,
        public_dir: &std::path::Path,
    ) -> Result<SubmittedPrompt, NodeError> {
        crate::inference::store_matrix_blob(public_dir, &rows.input_root, &rows.public_b_i40)?;
        self.submit_input(
            user,
            model_id,
            JobMode::Optimistic,
            payment,
            true,
            rows.input_root.to_vec(),
        )
    }
    /// Publish masked `PTJ1` rows and submit a direct `JobMode::ZeroCustodian` job:
    /// skips `ASSIGN_COMMITTEE` (0 slot-beacon wait, 0 custodian collusion surface).
    pub fn submit_zero_custodian_matrix(
        &mut self,
        user: &Keypair,
        model_id: u64,
        payment: PaymentSource,
        rows: &crate::inference::MaskedMatrixInput,
        public_dir: &std::path::Path,
    ) -> Result<SubmittedPrompt, NodeError> {
        crate::inference::store_matrix_blob(public_dir, &rows.input_root, &rows.public_b_i40)?;
        self.submit_input(
            user,
            model_id,
            JobMode::ZeroCustodian,
            payment,
            true,
            rows.input_root.to_vec(),
        )
    }
    /// Publish batched `B_c` activations (canonical little-endian `Fp61` words, `2^(v_p + v_m + v_k)`
    /// of them for `dims = [v_p, v_m, v_k, v_n]`) under their `batch_b_root` and escrow a paid
    /// `EagerPqVfhe` job addressed by that root. The worker settles it through
    /// `SETTLE_FROM_BATCH_SUMCHECK` once the batched sumcheck and weight opening verify on-chain.
    pub fn submit_batch_matrix(
        &mut self,
        user: &Keypair,
        model_id: u64,
        payment: PaymentSource,
        dims: [u8; 4],
        b_c_bytes: &[u8],
        public_dir: &std::path::Path,
    ) -> Result<SubmittedPrompt, NodeError> {
        let root = dreggference_batch_sumcheck::sumcheck::hash_batch_matrix(
            dreggference_batch_sumcheck::sumcheck::DOMAIN_BATCH_B,
            dims,
            b_c_bytes,
        );
        crate::inference::store_matrix_blob(public_dir, &root, b_c_bytes)?;
        self.submit_input(user, model_id, JobMode::EagerPqVfhe, payment, true, root.to_vec())
    }
    fn submit_input(
        &mut self,
        user: &Keypair,
        model_id: u64,
        mode: JobMode,
        payment: PaymentSource,
        cid: bool,
        payload: Vec<u8>,
    ) -> Result<SubmittedPrompt, NodeError> {
        let cfg = self.chain.fetch_config(&self.program_id)?;
        let job_id = cfg.next_job_id;

        let (ix, _escrow_amount) = match payment {
            PaymentSource::NativeSol { lamports } => {
                let args = SubmitPromptArgs {
                    model_id,
                    mode: mode as u8,
                    escrow_amount: lamports,
                    payment_decimals: 9,
                    prompt_is_cid: u8::from(cid),
                    prompt_payload: payload.clone(),
                };
                (
                    ix_submit_prompt_sol(&self.program_id, &user.pubkey(), job_id, &args),
                    lamports,
                )
            }
            PaymentSource::Token {
                user_token_account,
                mint,
                token_program,
                amount,
                decimals,
            } => {
                let args = SubmitPromptArgs {
                    model_id,
                    mode: mode as u8,
                    escrow_amount: amount,
                    payment_decimals: decimals,
                    prompt_is_cid: u8::from(cid),
                    prompt_payload: payload.clone(),
                };
                (
                    ix_submit_prompt_token(
                        &self.program_id,
                        &user.pubkey(),
                        job_id,
                        &user_token_account,
                        &mint,
                        &token_program,
                        &args,
                    ),
                    amount,
                )
            }
        };

        let receipt = self.chain.send_and_confirm(&[ix], user, &[user])?;
        let job = self
            .chain
            .fetch_job(&self.program_id, job_id)?
            .ok_or(NodeError::JobNotFound(job_id))?;

        if mode == JobMode::ZeroCustodian {
            // Zero-Custodian Sovereign Mode skips `ASSIGN_COMMITTEE` completely (0 slot-beacon wait!).
            return Ok(SubmittedPrompt {
                job_id,
                committee: [[0; 32]; 3],
                sealed_prompt: None,
                receipt,
            });
        }

        let beacon_slot = job.submit_slot + dreggference_wire::protocol::COMMITTEE_DELAY_SLOTS;
        self.chain.wait_for_slot(beacon_slot + 1)?;
        self.chain.send_and_confirm(
            &[dreggference_sdk::ix_assign_committee(
                &self.program_id,
                job_id,
            )],
            user,
            &[user],
        )?;
        let job = self
            .chain
            .fetch_job(&self.program_id, job_id)?
            .ok_or(NodeError::JobNotFound(job_id))?;
        Ok(SubmittedPrompt {
            job_id,
            committee: job.committee,
            sealed_prompt: None,
            receipt,
        })
    }

    /// Ingest private episode features through the three pinned custody sessions.
    pub fn ingest_private_episode(
        &self,
        user: &Keypair,
        submitted: &mut SubmittedPrompt,
        private_input: &[u8],
        workers: &[[u8; 32]],
        bus: &dyn crate::custodian::PeerShareBus,
        timeout: Duration,
    ) -> Result<crate::custody_mesh::OwnerSession, NodeError> {
        let job_id = submitted.job_id;
        let job = self
            .chain
            .fetch_job(&self.program_id, job_id)?
            .ok_or(NodeError::JobNotFound(job_id))?;
        bus.observe_job(&crate::custodian::PeerJob::from_job(&self.program_id, &job));
        let (worker, _) = crate::hrw::rank_workers(job_id, workers)
            .into_iter()
            .next()
            .ok_or_else(|| NodeError::Dispute("worker roster required".into()))?;
        let assignment = crate::custodian::CustodyNotice::sign(
            user,
            self.program_id.to_bytes(),
            job_id,
            3,
            crate::custodian::PublicShare::WorkerAssignment(worker),
        );
        let start = Instant::now();
        let placement = loop {
            if let Some(p) = crate::custodian::assigned_placement(
                &self.program_id,
                &job,
                &bus.load_shares(job_id)?,
            ) {
                break p;
            }
            if start.elapsed() > timeout {
                return Err(NodeError::PollTimeout(job_id));
            }
            std::thread::sleep(Duration::from_millis(50));
        };
        // Endpoints are advertised only after peers observe the assigned job on chain.
        // An earlier lease broadcast can race that observation and all peers correctly refuse it.
        bus.publish_share(&assignment)?;
        let mut session = crate::custody_mesh::OwnerSession::connect(placement, user)?;
        if let Some(sealed) = &mut submitted.sealed_prompt {
            if job.prompt_is_cid != 0
                || job.prompt_len < 36
                || &job.prompt_data[..4] != b"DFC2"
                || job.prompt_data[4..36] != sealed.commitment()
            {
                return Err(NodeError::Erasure(
                    "ciphertext differs from the submitted commitment".into(),
                ));
            }
            let key = sealed
                .key
                .as_ref()
                .ok_or_else(|| NodeError::Erasure("prompt key already ingested".into()))?;
            // The private rank-one update x * e0^T stores every key bit, losslessly.
            let x = zeroize::Zeroizing::new(std::array::from_fn::<i64, 256, _>(|i| {
                i64::from((key[i / 8] >> (i % 8)) & 1)
            }));
            let mut basis = [0; 256];
            basis[0] = 1;
            session.ingest(&x[..], &basis)?;
        } else {
            // Numeric jobs retain an episode feature vector; their input is masked independently.
            let mut h = dreggference_wire::keccak::TurboShake256::new(0x42);
            h.absorb(b"dreggference/private-matrix-episode/v1")
                .absorb(self.program_id.as_ref())
                .absorb_u64(job_id)
                .absorb(private_input);
            let mut stream = h.reader();
            let mut vector =
                || std::array::from_fn::<i64, 256, _>(|_| i64::from(stream.next_byte() % 15) - 7);
            session.ingest(&vector(), &vector())?;
        }
        Ok(session)
    }

    /// Wait for the assigned worker's signed result before retiring the input episode.
    pub fn retire_completed_episode(
        &self,
        user: &Keypair,
        submitted: &mut SubmittedPrompt,
        session: &mut crate::custody_mesh::OwnerSession,
        bus: &dyn crate::custodian::PeerShareBus,
        timeout: Duration,
    ) -> Result<(), NodeError> {
        let job_id = submitted.job_id;
        let job = self
            .chain
            .fetch_job(&self.program_id, job_id)?
            .ok_or(NodeError::JobNotFound(job_id))?;
        let context = crate::custodian::PeerJob::from_job(&self.program_id, &job);
        let start = Instant::now();
        loop {
            if let Some(packet) = bus.load_worker_result(job_id)? {
                let assigned =
                    crate::custodian::assigned_worker(&context, &bus.load_shares(job_id)?);
                if assigned == Some(packet.gpu_worker)
                    && packet.matches(&context)
                    && packet.verify().is_ok()
                {
                    break;
                }
            }
            if start.elapsed() >= timeout {
                return Err(NodeError::PollTimeout(job_id));
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        let receipt = session.prepare_retirement()?;
        if let Some(sealed) = &mut submitted.sealed_prompt {
            sealed.key.take();
        }
        bus.publish_share(&crate::custodian::CustodyNotice::sign(
            user,
            self.program_id.to_bytes(),
            job_id,
            3,
            crate::custodian::PublicShare::ErasureCertificate(receipt.to_bytes()),
        ))?;
        Ok(())
    }
    /// Decrypt and authenticate the on-chain response for `job_id`.
    pub fn decrypt_job_response(
        &self,
        user: &Keypair,
        job_id: u64,
    ) -> Result<Option<DecryptedResponse>, NodeError> {
        let job = self
            .chain
            .fetch_job(&self.program_id, job_id)?
            .ok_or(NodeError::JobNotFound(job_id))?;
        let status = JobStatus::from_u8(job.status).unwrap_or(JobStatus::Open);
        if status == JobStatus::Open || job.response_len == 0 {
            return Ok(None);
        }
        let raw = &job.response_data[..job.response_len as usize];
        let completion = if let Some(public) = raw.strip_prefix(b"DFD1") {
            public.to_vec()
        } else {
            let env = ResponseCiphertext::from_bytes(raw)?;
            decrypt_response_as_user(
                self.program_id.as_array(),
                user,
                job.job_id,
                job.model_id,
                &env,
            )?
        };
        Ok(Some(DecryptedResponse {
            job_id: job.job_id,
            completion,
            settled_root: job.settled_root,
            gpu_worker: Address::new_from_array(job.gpu_worker),
            status,
        }))
    }

    /// Poll Solana RPC until `PostResponse` arrives for `job_id`, then decrypt the completion.
    pub fn poll_and_decrypt_response(
        &self,
        user: &Keypair,
        job_id: u64,
        poll_interval: Duration,
        timeout: Duration,
    ) -> Result<DecryptedResponse, NodeError> {
        let start = Instant::now();
        loop {
            if let Some(resp) = self.decrypt_job_response(user, job_id)? {
                return Ok(resp);
            }
            if start.elapsed() >= timeout {
                return Err(NodeError::PollTimeout(job_id));
            }
            std::thread::sleep(poll_interval);
        }
    }

    /// Request an on-chain `ChallengeErasure` against `target_operator` on `job_id`,
    /// requiring a valid `688 B` `ErasureReceipt` within `erasure_window_slots`.
    pub fn request_erasure_challenge(
        &mut self,
        challenger: &Keypair,
        job_id: u64,
    ) -> Result<TxReceipt, NodeError> {
        let ix = ix_challenge_erasure(
            &self.program_id,
            &challenger.pubkey(),
            job_id,
            &self
                .chain
                .fetch_job(&self.program_id, job_id)?
                .ok_or(NodeError::JobNotFound(job_id))?
                .committee,
        );
        Ok(self
            .chain
            .send_and_confirm(&[ix], challenger, &[challenger])?)
    }

    /// Settle a completed native-SOL job once the challenge window elapses (or `vfhe_verified == 1`).
    pub fn settle_sol_job(
        &mut self,
        payer: &Keypair,
        job: &PromptJob,
    ) -> Result<TxReceipt, NodeError> {
        if job.payment_mint != NATIVE_SOL_MINT {
            return Err(NodeError::InvalidPaymentMint);
        }
        let cfg = self.chain.fetch_config(&self.program_id)?;
        let model = self.chain.fetch_model(&self.program_id, job.model_id)?;
        let ix = if job.is_zero_custodian() {
            ix_settle_job_zero_custodian_sol(
                &self.program_id,
                job.model_id,
                job.job_id,
                &Address::new_from_array(job.gpu_worker),
                &Address::new_from_array(cfg.builder_treasury),
                &Address::new_from_array(model.creator_royalty_pubkey),
            )
        } else {
            let committee = [
                Address::new_from_array(job.committee[0]),
                Address::new_from_array(job.committee[1]),
                Address::new_from_array(job.committee[2]),
            ];
            ix_settle_job_sol(
                &self.program_id,
                job.model_id,
                job.job_id,
                &Address::new_from_array(job.gpu_worker),
                &committee,
                &Address::new_from_array(cfg.builder_treasury),
                &Address::new_from_array(model.creator_royalty_pubkey),
            )
        };
        Ok(self.chain.send_and_confirm(&[ix], payer, &[payer])?)
    }

    /// Settle a completed SPL / Token-2022 job once ready, respecting `auto_compound` vaults.
    #[allow(clippy::too_many_arguments)]
    pub fn settle_token_job(
        &mut self,
        payer: &Keypair,
        job: &PromptJob,
        gpu_payout_ta: &Address,
        custodian_payout_tas: &[Address; 3],
        treasury_payout_ta: &Address,
        creator_payout_ta: &Address,
        token_program: &Address,
    ) -> Result<TxReceipt, NodeError> {
        let payment_mint = Address::new_from_array(job.payment_mint);
        let ix = if job.is_zero_custodian() {
            ix_settle_job_zero_custodian_token(
                &self.program_id,
                job.model_id,
                job.job_id,
                gpu_payout_ta,
                treasury_payout_ta,
                creator_payout_ta,
                &Address::new_from_array(job.gpu_worker),
                &payment_mint,
                token_program,
            )
        } else {
            let committee = [
                Address::new_from_array(job.committee[0]),
                Address::new_from_array(job.committee[1]),
                Address::new_from_array(job.committee[2]),
            ];
            ix_settle_job_token(
                &self.program_id,
                job.model_id,
                job.job_id,
                gpu_payout_ta,
                custodian_payout_tas,
                treasury_payout_ta,
                creator_payout_ta,
                &committee,
                &payment_mint,
                token_program,
            )
        };
        Ok(self.chain.send_and_confirm(&[ix], payer, &[payer])?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use chacha20poly1305::{
        aead::{Aead, Payload},
        KeyInit, XChaCha20Poly1305,
    };
    #[test]
    fn text_ciphertext_authenticates_the_private_prompt_and_context() {
        let program = Address::new_unique();
        let user = Address::new_unique();
        let text = b"private session text";
        let a = SealedPrompt::seal(&program, &user, 11, text).unwrap();
        let b = SealedPrompt::seal(&program, &user, 11, text).unwrap();
        assert_ne!(a.commitment(), b.commitment());
        let cipher = XChaCha20Poly1305::new((&**a.key.as_ref().unwrap()).into());
        let aad = [
            b"dreggference/private-text/v3".as_slice(),
            program.as_ref(),
            user.as_ref(),
            &11u64.to_le_bytes(),
        ]
        .concat();
        let (nonce, body) = a.ciphertext.split_at(24);
        assert_eq!(
            cipher
                .decrypt(
                    nonce.into(),
                    Payload {
                        aad: &aad,
                        msg: body
                    }
                )
                .unwrap(),
            text
        );
        assert!(cipher
            .decrypt(
                nonce.into(),
                Payload {
                    aad: b"other",
                    msg: body
                }
            )
            .is_err());
        assert!(!a.ciphertext.windows(text.len()).any(|w| w == text));
    }
}

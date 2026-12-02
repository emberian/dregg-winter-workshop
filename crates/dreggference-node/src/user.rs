// SPDX-License-Identifier: Apache-2.0 OR MIT
//! User client for `dreggference`:
//! - Encrypts prompts directly to the active 3-custodian committee pubkeys (`3-of-3` X25519 + TurboSHAKE256 AEAD)
//! - Submits `SubmitPrompt` (`Optimistic` or `EagerPqVfhe`) with native SOL or SPL / Token-2022 escrow
//! - Polls for `PostResponse` and decrypts & authenticates the exact completion
//! - Optionally opens an `ErasureChallenge` (`688 B` `ErasureReceipt`) or settles completed jobs.

use std::time::{Duration, Instant};

use dreggference_sdk::{
    ix_challenge_erasure, ix_settle_job_sol, ix_settle_job_token, ix_submit_prompt_sol,
    ix_submit_prompt_token,
};
use dreggference_wire::protocol::{
    JobMode, JobStatus, PromptJob, SubmitPromptArgs, MAX_INLINE_PAYLOAD, NATIVE_SOL_MINT,
};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::chain::{ChainClient, TxReceipt};
use crate::crypto::{
    decrypt_response_as_user, derive_ephem_secret, encrypt_prompt_for_committee, ResponseCiphertext,
};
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

/// Result of submitting an encrypted confidential prompt on-chain.
#[derive(Clone, Debug)]
pub struct SubmittedPrompt {
    pub job_id: u64,
    pub committee: [[u8; 32]; 3],
    pub receipt: TxReceipt,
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

    /// Encrypt `plaintext_prompt` to the 3 active custodian pubkeys and submit `SubmitPrompt`.
    ///
    /// If `explicit_committee` is `None`, the 3 active operators from `OperatorRegistry` are used
    /// (requires exactly 3 active custodians in the pool when encrypting pre-submission, or callers
    /// can pass a target 3-custodian committee).
    #[allow(clippy::too_many_arguments)]
    pub fn submit_encrypted_prompt(
        &mut self,
        user: &Keypair,
        model_id: u64,
        mode: JobMode,
        payment: PaymentSource,
        plaintext_prompt: &[u8],
        slot_entropy: [u8; 32],
        explicit_committee: Option<[[u8; 32]; 3]>,
    ) -> Result<SubmittedPrompt, NodeError> {
        let cfg = self.chain.fetch_config(&self.program_id)?;
        let job_id = cfg.next_job_id;

        let target_committee = match explicit_committee {
            Some(c) => c,
            None => {
                let reg = self.chain.fetch_registry(&self.program_id)?;
                let active = reg.active_slice();
                if active.len() < 3 {
                    return Err(NodeError::InsufficientCustodians(active.len()));
                }
                [active[0], active[1], active[2]]
            }
        };

        let mut salt = Vec::with_capacity(48);
        salt.extend_from_slice(&job_id.to_le_bytes());
        salt.extend_from_slice(&model_id.to_le_bytes());
        salt.extend_from_slice(&slot_entropy);
        let ephem_secret = derive_ephem_secret(b"dreggference/user-prompt-ephem/v1", user, &salt);

        let envelope = encrypt_prompt_for_committee(
            &target_committee,
            model_id,
            plaintext_prompt,
            ephem_secret,
        )?;
        let payload = envelope.to_bytes();
        if payload.len() > MAX_INLINE_PAYLOAD {
            return Err(NodeError::PayloadTooLarge {
                len: payload.len(),
                max: MAX_INLINE_PAYLOAD,
            });
        }

        let (ix, _escrow_amount) = match payment {
            PaymentSource::NativeSol { lamports } => {
                let args = SubmitPromptArgs {
                    model_id,
                    mode: mode as u8,
                    escrow_amount: lamports,
                    payment_decimals: 9,
                    prompt_is_cid: 0,
                    slot_entropy,
                    prompt_payload: payload,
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
                    prompt_is_cid: 0,
                    slot_entropy,
                    prompt_payload: payload,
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

        Ok(SubmittedPrompt {
            job_id,
            committee: job.committee,
            receipt,
        })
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
        let env = ResponseCiphertext::from_bytes(raw)?;
        let completion = decrypt_response_as_user(user, job.job_id, job.model_id, &env)?;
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
        target_operator: &Address,
        realm: u64,
        target_episode: u64,
    ) -> Result<TxReceipt, NodeError> {
        let ix = ix_challenge_erasure(
            &self.program_id,
            &challenger.pubkey(),
            job_id,
            target_operator,
            realm,
            target_episode,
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
        let committee = [
            Address::new_from_array(job.committee[0]),
            Address::new_from_array(job.committee[1]),
            Address::new_from_array(job.committee[2]),
        ];
        let ix = ix_settle_job_sol(
            &self.program_id,
            job.model_id,
            job.job_id,
            &Address::new_from_array(job.gpu_worker),
            &committee,
            &Address::new_from_array(cfg.builder_treasury),
            &Address::new_from_array(model.creator_royalty_pubkey),
        );
        Ok(self.chain.send_and_confirm(&[ix], payer, &[payer])?)
    }

    /// Settle a completed SPL / Token-2022 job once ready, respecting custodian `auto_compound` vaults.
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
        let committee = [
            Address::new_from_array(job.committee[0]),
            Address::new_from_array(job.committee[1]),
            Address::new_from_array(job.committee[2]),
        ];
        let payment_mint = Address::new_from_array(job.payment_mint);
        let ix = ix_settle_job_token(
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
        );
        Ok(self.chain.send_and_confirm(&[ix], payer, &[payer])?)
    }
}

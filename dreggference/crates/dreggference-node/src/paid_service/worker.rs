//! The worker holds only the funded opening and its own generation state.
//! Recovery can redeliver already earned work without loading the model.
use super::{config, LiveLease, PaidModel, REGISTERED};
use crate::bonsai_engine::{
    meter::{VrfServerCommitment, WorkerGeneration, WorkerJournal, WorkerMeter},
    stapled_prompt_digest_for_tokens, StapledInferenceBundle, StapledStepChain,
};
use dreggference_wire::tab_voucher::TabTickVoucher;
use std::path::{Path, PathBuf};

struct Job<'a> {
    model: &'a PaidModel,
    prompt: Vec<u32>,
    temp: u32,
    cache: PathBuf,
    generation: Option<WorkerGeneration<'a>>,
}

/// One local lease. Keep the journal path private and stable across restarts.
/// The row cache is disposable and may be shared by the same registered model.
pub struct PaidWorker<'a> {
    meter: WorkerMeter,
    expiry: u64,
    job: Option<Job<'a>>,
}

impl PaidWorker<'static> {
    /// Recover an existing payment or a pending reply. This handle can never
    /// generate another pass. Resume generation separately with a pinned tick.
    pub fn recover(
        lease: &LiveLease,
        worker: [u8; 32],
        rate: u64,
        path: &Path,
    ) -> Result<Self, String> {
        Self::admit(lease, worker, rate, WorkerJournal::Resume(path))
    }
}

impl<'a> PaidWorker<'a> {
    fn admit(
        lease: &LiveLease,
        worker: [u8; 32],
        rate: u64,
        journal: WorkerJournal<'_>,
    ) -> Result<Self, String> {
        let meter = WorkerMeter::open(
            lease.scope,
            lease.leaf,
            lease.asset,
            worker,
            rate,
            lease.terms,
            &lease.secret,
            lease.salt,
            journal,
        )
        .map_err(|_| "worker rejected lease or payment history")?;
        Ok(Self {
            meter,
            expiry: lease.terms.expiry_slot,
            job: None,
        })
    }

    /// Admit a funded lease with the worker's independently supplied owner
    /// and rate. Delay preprocessing until an unpaid response is resolved.
    #[allow(clippy::too_many_arguments)]
    pub fn open(
        model: &'a PaidModel,
        lease: &LiveLease,
        worker: [u8; 32],
        rate: u64,
        prompt: &[u32],
        temp: u32,
        journal: WorkerJournal<'_>,
        cache: &Path,
    ) -> Result<Self, String> {
        if prompt.is_empty()
            || prompt
                .iter()
                .any(|&t| t as usize >= model.weights.config.vocab_size)
        {
            return Err("invalid inference prompt".into());
        }
        let mut service = Self::admit(lease, worker, rate, journal)?;
        service.job = Some(Job {
            model,
            prompt: prompt.to_vec(),
            temp,
            cache: cache.to_owned(),
            generation: None,
        });
        Ok(service)
    }

    fn prepare(&mut self, slot: u64) -> Result<(), String> {
        if slot >= self.expiry {
            return Err("expired worker lease".into());
        }
        let job = self.job.as_mut().ok_or("collection-only worker")?;
        if job.generation.is_none() {
            let model: &'a PaidModel = job.model;
            job.generation = Some(
                self.meter
                    .registered_generation(
                        &model.weights,
                        &config(),
                        &job.prompt,
                        job.temp,
                        REGISTERED,
                        &job.cache,
                    )
                    .map_err(|_| "worker cannot start or restore this generation")?,
            );
        }
        Ok(())
    }

    /// Repeated offers return the same commitment, including after restart.
    pub fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, String> {
        self.prepare(slot)?;
        if let Some(commitment) = self.meter.pending_offer() {
            return Ok(commitment);
        }
        self.meter
            .offer(slot)
            .map_err(|_| "worker busy or exhausted".into())
    }

    /// A lost reply may be retried only with the original challenge. Always
    /// return the exact saved bytes. Do not rerun the sampler on a retry.
    pub fn respond(&mut self, nonce: [u8; 32], slot: u64) -> Result<Vec<u8>, String> {
        if self.meter.pending_offer().is_none() {
            let bytes = self.pending_response()?;
            let saved = StapledInferenceBundle::from_bytes_for::<true>(&bytes)
                .map_err(|_| "invalid saved replay bundle")?;
            if saved.vrf_sample.client_nonce != nonce
                || saved.model_commitment != REGISTERED
                || saved.step_index != u64::from(self.voucher().tick)
            {
                return Err("pending response does not match request".into());
            }
            if let Some(job) = &self.job {
                let mut chain =
                    StapledStepChain::new(stapled_prompt_digest_for_tokens(&job.prompt));
                for (i, &token) in self.meter.accepted_tokens().iter().enumerate() {
                    chain.advance(i as u64, token);
                }
                if saved.prompt_digest != chain.prompt_digest()
                    || saved.step_chain_digest != chain.digest()
                    || saved.temperature_q16 != job.temp
                {
                    return Err("pending response belongs to another generation".into());
                }
            }
            return Ok(bytes);
        }
        self.prepare(slot)?;
        let generation = self
            .job
            .as_mut()
            .and_then(|job| job.generation.as_mut())
            .ok_or("worker generation unavailable")?;
        generation
            .respond(&mut self.meter, nonce, slot)
            .map(|(_, bytes)| bytes)
            .map_err(|_| "worker failed to prove response".into())
    }

    /// Retrieve the already journaled response for payment recovery. This
    /// does not require the model, a challenge, or a still-live service slot.
    pub fn pending_response(&self) -> Result<Vec<u8>, String> {
        self.meter
            .pending_response()
            .map_err(|_| "no readable pending response".into())
    }

    /// True for a new payment, false for an exact retry.
    pub fn acknowledge(&mut self, frame: &[u8]) -> Result<bool, String> {
        self.meter
            .acknowledge(frame)
            .map_err(|_| "worker rejected payment".into())
    }

    pub fn voucher(&self) -> TabTickVoucher {
        self.meter.voucher()
    }
}

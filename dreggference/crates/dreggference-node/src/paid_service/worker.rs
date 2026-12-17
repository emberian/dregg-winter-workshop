//! The worker holds only the funded opening and its own generation state.
//! Recovery can redeliver already earned work without loading the model.
use super::{LiveLease, PaidModel, BONSAI_2B};
use crate::bonsai_engine::{
    meter::GenerationHandoff,
    meter::{VrfServerCommitment, WorkerGeneration, WorkerJournal, WorkerMeter},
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
    leaf: [u8; 32],
    index: u64,
    observed_slot: u64,
    job: Option<Job<'a>>,
    serving_key: Option<crate::receipt_pq::ReceiptPqKey>,
    signed_replay: bool,
    session_lease: [u8; 32],
    /// The lease every signed receipt names: the funded lease's binding, or an open run's own.
    receipt_lease: [u8; 32],
    /// An open run: the buyer's `(client, server)` draw nonces for each step.
    open: Option<Vec<([u8; 32], [u8; 32])>>,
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
    /// Install the operator identity owned by this serving actor. A worker
    /// without this key cannot execute an authenticated purchase.
    pub fn with_session_key(mut self, key: crate::receipt_pq::ReceiptPqKey) -> Self {
        self.serving_key = Some(key);
        self
    }

    /// Select locally replayed operator signatures for this generation.
    /// Their offers and paid prefixes are disjoint from stapled proofs.
    pub fn with_signed_replay(mut self) -> Self {
        if !self.signed_replay {
            if let Some(job) = &mut self.job {
                job.generation = None;
            }
            self.signed_replay = true;
        }
        self
    }

    /// Serve this lease as an open run: signed replay in which the buyer fixes both draw nonces
    /// of every step (`draws[step] = (client, server)`) and the lease each receipt names. The
    /// worker then chooses nothing, so the same weights, prompt, temperature, lease and nonces
    /// give the same receipt bytes before the signature, as `open::OpenRun` issues them.
    pub fn with_open_run(mut self, lease: [u8; 32], draws: Vec<([u8; 32], [u8; 32])>) -> Self {
        self = self.with_signed_replay();
        self.receipt_lease = lease;
        self.open = Some(draws);
        self
    }

    /// The buyer's draw nonces of the step the worker is at, in an open run.
    fn open_draw(&self) -> Result<Option<([u8; 32], [u8; 32])>, String> {
        let Some(draws) = &self.open else {
            return Ok(None);
        };
        let step = self.meter.accepted_tokens().len();
        draws.get(step).copied().map(Some).ok_or_else(|| "open run has no draw for this step".into())
    }

    pub fn authenticate_session(
        &self,
        challenge: &super::session::SessionChallenge,
    ) -> Result<super::session::SessionResponse, String> {
        if challenge.is_signed_replay() != self.signed_replay {
            return Err("serving profile differs from the funded offer".into());
        }
        challenge.answer_for_worker(
            self.serving_key
                .as_ref()
                .ok_or("worker has no operator identity")?,
            self.session_lease,
        )
    }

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
            leaf: lease.leaf,
            index: lease.index,
            observed_slot: lease.observed_slot,
            job: None,
            signed_replay: false,
            serving_key: None,
            session_lease: super::session::lease_binding(lease),
            receipt_lease: super::session::lease_binding(lease),
            open: None,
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
                .any(|&t| t as usize >= model.weights.model().config.vocab_size)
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

    /// Attach the controller-authenticated prefix before starting or
    /// reconstructing an inherited generation. Redelivery alone needs no grant.
    pub fn accept_handoff(&mut self, grant: &GenerationHandoff) -> Result<(), String> {
        if self.signed_replay {
            return Err("signed replay does not support handoff".into());
        }
        self.meter
            .accept_handoff(grant)
            .map_err(|_| "invalid worker handoff".into())
    }

    fn prepare(&mut self, slot: u64) -> Result<(), String> {
        if slot < self.observed_slot || slot >= self.expiry {
            return Err("worker slot outside live lease".into());
        }
        let job = self.job.as_mut().ok_or("collection-only worker")?;
        if job.generation.is_none() {
            let model: &'a PaidModel = job.model;
            if self.signed_replay {
                let key = self
                    .serving_key
                    .as_ref()
                    .ok_or("signed replay requires an operator key")?;
                job.generation = Some(
                    model
                        .weights
                        .signed_generation(
                            &mut self.meter,
                            &job.prompt,
                            job.temp,
                            self.receipt_lease,
                            key,
                            &model.registration,
                        )
                        .map_err(|e| e.to_string())?,
                );
                return Ok(());
            }
            job.generation = Some(
                model
                    .weights
                    .generation(&mut self.meter, &job.prompt, job.temp, &job.cache)
                    .map_err(|_| {
                        "worker cannot restore generation. Check cache access and reattach any original handoff"
                    })?,
            );
        }
        Ok(())
    }

    /// Repeated offers return the same commitment, including after restart.
    pub fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, String> {
        if slot < self.observed_slot || slot >= self.expiry {
            return Err("worker slot outside live lease".into());
        }
        if let Some(commitment) = self.meter.pending_offer() {
            let job = self.job.as_ref().ok_or("collection-only worker")?;
            if job.generation.is_some() {
                return Ok(commitment);
            }
            if self.signed_replay {
                let key = self
                    .serving_key
                    .as_ref()
                    .ok_or("signed replay requires an operator key")?;
                job.model
                    .weights
                    .signed_session(&self.meter, &job.prompt, job.temp, self.receipt_lease, key)
                    .map_err(|e| e.to_string())?;
                return self.meter.pinned_offer().map_err(|e| e.to_string());
            }
            return job
                .model
                .weights
                .offer(&self.meter, &job.prompt, job.temp, slot)
                .map_err(|_| {
                    "offer differs from registered generation. For migrated work reattach the original handoff".into()
                });
        }
        self.prepare(slot)?;
        match self.open_draw()? {
            Some((_, server)) => self.meter.offer_fixed(slot, server),
            None => self.meter.offer(slot),
        }
        .map_err(|_| "worker busy or exhausted".into())
    }

    /// A lost reply may be retried only with the original challenge. Always
    /// return the exact saved bytes. Do not rerun the sampler on a retry.
    pub fn respond(&mut self, nonce: [u8; 32], slot: u64) -> Result<Vec<u8>, String> {
        if self.meter.pending_offer().is_none() {
            if self.signed_replay {
                let key = self
                    .serving_key
                    .as_ref()
                    .ok_or("signed replay requires an operator key")?;
                let job = self.job.as_ref().ok_or("collection-only worker")?;
                job.model
                    .weights
                    .signed_session(&self.meter, &job.prompt, job.temp, self.receipt_lease, key)
                    .map_err(|e| e.to_string())?;
                return self
                    .meter
                    .pending_signed(
                        &job.prompt,
                        job.temp,
                        nonce,
                        self.receipt_lease,
                        key,
                        &job.model.registration,
                    )
                    .map_err(|_| "pending response does not match request".into());
            }
            // A collection-only handle has no model. Its saved stapled
            // response is redelivered only under the pinned 2B registration.
            let commitment = self
                .job
                .as_ref()
                .map_or(BONSAI_2B.commitment, |job| job.model.registration.commitment);
            let job = self
                .job
                .as_ref()
                .map(|job| (job.prompt.as_slice(), job.temp));
            return self
                .meter
                .pending_for(nonce, commitment, job)
                .map_err(|_| "pending response does not match request".into());
        }
        self.prepare(slot)?;
        if self.open_draw()?.is_some_and(|(client, _)| client != nonce) {
            return Err("open run challenge differs from the buyer's fixed draw".into());
        }
        let generation = self
            .job
            .as_mut()
            .and_then(|job| job.generation.as_mut())
            .ok_or("worker generation unavailable")?;
        generation
            .respond_with(
                &mut self.meter,
                nonce,
                slot,
                if self.signed_replay {
                    self.serving_key.as_ref()
                } else {
                    None
                },
            )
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

    /// Reconcile the buyer's committed decision without advancing an
    /// unrelated response. A repeated delivery preserves the next offer.
    pub fn reconcile_payment(
        &mut self,
        frame: &[u8],
        expected_tick: u32,
        digest: [u8; 32],
    ) -> Result<bool, String> {
        self.meter
            .acknowledge_confirmed(frame, expected_tick, digest)
            .map_err(|_| "worker receipt does not match confirmed payment".into())
    }

    /// Persist validated authorization for recovery before the journal
    /// advances. Invalid payments never reach the recording callback.
    pub fn reconcile_recorded(
        &mut self,
        frame: &[u8],
        tick: u32,
        digest: [u8; 32],
        record: impl FnOnce() -> Result<(), String>,
    ) -> Result<bool, String> {
        self.meter
            .acknowledge_recorded(frame, tick, digest, record)
            .map_err(|e| e.to_string())
    }

    pub fn accepted_tokens(&self) -> &[u32] {
        self.meter.accepted_tokens()
    }

    pub fn paid_frame(&self) -> Option<dreggference_wire::tab_voucher::TabTickFrame> {
        self.meter.paid_frame()
    }

    /// Digest of the response the latest payment acknowledged, which a claim
    /// ([`Self::prepare_claim`]) must name.
    pub fn paid_digest(&self) -> Option<[u8; 32]> {
        self.meter.paid_digest()
    }

    pub(super) fn lease_identity(&self) -> ([u8; 32], u64) {
        (self.leaf, self.index)
    }

    pub(super) fn matches_lease(&self, leaf: [u8; 32], index: u64) -> bool {
        self.leaf == leaf && self.index == index
    }

    pub(super) fn check_claim(
        &self,
        lease: &LiveLease,
        tick: u32,
        digest: [u8; 32],
    ) -> Result<(), String> {
        if !self.matches_lease(lease.leaf, lease.index)
            || self.observed_slot > lease.observed_slot
            || self.voucher().allowance_id != lease.scope
            || self.voucher().tick != tick
            || self.meter.paid_digest() != Some(digest)
            || tick == 0
        {
            return Err("claim does not match fresh lease and payment".into());
        }
        Ok(())
    }

    pub fn voucher(&self) -> TabTickVoucher {
        self.meter.voucher()
    }
}

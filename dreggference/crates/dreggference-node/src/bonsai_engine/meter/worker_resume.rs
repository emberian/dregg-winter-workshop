//! Restore a funded worker from its accepted tokens. Proofs are kept only
//! while unpaid. The model, prompt and sampling policy come from the worker.
use super::super::SharedStapledWeightCache;
use super::super::{
    engine_err, run_stapled_bonsai_pass, stapled_prompt_digest_for_tokens, BonsaiGgufModel,
    BonsaiModelState, BonsaiRunConfig, ClearFp32Backend, InferenceError, SeedSource,
    StapledBonsaiBackend, StapledStepChain, STAPLED_REPLAY_MAGIC,
};
use super::{handoff::GenerationHandoff, journal::Journal, replay, VrfServerCommitment};
use crate::{paid_service::Registration, receipt_pq::ReceiptPqKey};
use dreggference_wire::{
    pool5_payword::{
        Pool5PayWordChannelTerms, ShieldedPayWordVerifier, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
    receipt::sha256,
    tab_voucher::{TabTickFrame, TabTickVoucher, TAB_TICK_WIRE_BYTES as FRAME},
};
use std::{
    path::Path,
    sync::{Mutex, OnceLock},
};

/// One immutable model and execution regime. Independent leases share only
/// public preprocessing. A verifier-only model never allocates a worker map.
pub(crate) struct RegisteredWorkerCache {
    model: BonsaiGgufModel,
    config: BonsaiRunConfig,
    root: [u8; 32],
    plan: OnceLock<[u8; 32]>,
    packed: OnceLock<SharedStapledWeightCache>,
    preparing: Mutex<()>,
}

impl RegisteredWorkerCache {
    pub(crate) fn new(model: BonsaiGgufModel, config: BonsaiRunConfig, root: [u8; 32]) -> Self {
        Self {
            model,
            config,
            root,
            plan: OnceLock::new(),
            packed: OnceLock::new(),
            preparing: Mutex::new(()),
        }
    }

    pub(crate) fn model(&self) -> &BonsaiGgufModel {
        &self.model
    }

    pub(crate) fn into_model(self) -> BonsaiGgufModel {
        self.model
    }

    /// Bind the verifier to this exact local registration. Scales still
    /// come directly from authenticated PTQ1 bytes. Neither constructing
    /// a verifier nor recovering a client can start worker preparation.
    pub(crate) fn verifier(
        &self,
        count: usize,
    ) -> Result<super::super::StapledReplayModel<'_>, InferenceError> {
        let mut verifier = super::super::StapledReplayModel::from_registered_commitment(
            &self.model,
            self.root,
            count,
        )?;
        verifier.registered = Some(self);
        Ok(verifier)
    }

    /// The verifier may predate worker preparation. Look up at restore
    /// time without waiting for an unrelated lease to finish packing.
    pub(super) fn ready_weights(&self) -> Option<SharedStapledWeightCache> {
        self.packed.get().cloned()
    }

    pub(super) fn plan_for(&self, config: &BonsaiRunConfig) -> [u8; 32] {
        // These are exactly the runtime inputs to replay::fingerprint.
        // A verifier can also be used with a different execution regime.
        if config.chunk_w != self.config.chunk_w
            || config.decayed_ef != self.config.decayed_ef
            || config.act_bits != self.config.act_bits
        {
            return replay::fingerprint(&self.model, config, &self.root);
        }
        *self
            .plan
            .get_or_init(|| replay::fingerprint(&self.model, &self.config, &self.root))
    }

    fn plan(&self) -> Result<[u8; 32], InferenceError> {
        self.config.validate()?;
        Ok(self.plan_for(&self.config))
    }

    pub(super) fn prepare(&self, path: &Path) -> Result<SharedStapledWeightCache, InferenceError> {
        self.prepare_with(path, |weights, cache| {
            super::weight_cache::checkpoint(weights, cache, path)
        })
    }

    fn prepare_with(
        &self,
        path: &Path,
        persist: impl FnOnce(&[&super::super::BonsaiPtq1Weight], &SharedStapledWeightCache),
    ) -> Result<SharedStapledWeightCache, InferenceError> {
        if let Some(cache) = self.ready_weights() {
            return Ok(cache);
        }
        // Serialize first use so concurrent requests cannot each allocate
        // a full model. Publish only an independently root-checked result.
        // An ordinary preparation failure leaves the slot empty for retry.
        let guard = self
            .preparing
            .lock()
            .map_err(|_| engine_err("worker cache unavailable"))?;
        if let Some(cache) = self.ready_weights() {
            return Ok(cache);
        }
        let weights = self.model.worker_weights(false, true);
        let (cache, rebuilt) =
            super::weight_cache::load_or_build(&weights, self.root, std::fs::File::open(path))?;
        self.packed
            .set(cache.clone())
            .map_err(|_| engine_err("duplicate worker cache publication"))?;
        drop(guard);
        // The map is already verified. New leases need not wait for
        // serialization, fsync or publication of a disposable disk copy.
        if rebuilt {
            persist(&weights, &cache);
        }
        Ok(cache)
    }

    pub(crate) fn offer(
        &self,
        worker: &WorkerMeter,
        prompt: &[u32],
        temperature_q16: u32,
        slot: u64,
    ) -> Result<VrfServerCommitment, InferenceError> {
        worker.check_offer(prompt, temperature_q16, slot, || self.plan())
    }

    // Signed replay keeps the registered model and draws, but the stored
    // session must never reopen as an OuterLab71 offer or under a new signer.
    pub(crate) fn signed_session(
        &self,
        worker: &WorkerMeter,
        prompt: &[u32],
        temp: u32,
        lease: [u8; 32],
        key: &ReceiptPqKey,
    ) -> Result<[u8; 32], InferenceError> {
        if worker.handoff.is_some() || worker.migrated_step.is_some() {
            return Err(engine_err("signed replay cannot inherit a generation"));
        }
        let plan = sha256(&[
            b"DRGPAYW/generation/signed-replay/v1",
            super::signed::MAGIC,
            &self.plan()?,
            &lease,
            &key.pk_hash(),
        ]);
        worker.session_for(plan, prompt, temp)
    }

    pub(crate) fn signed_generation<'a>(
        &'a self,
        worker: &mut WorkerMeter,
        prompt: &[u32],
        temperature_q16: u32,
        lease: [u8; 32],
        key: &ReceiptPqKey,
        registration: &Registration,
    ) -> Result<WorkerGeneration<'a>, InferenceError> {
        worker.check_generation()?;
        if self.root != registration.commitment || self.plan()? != registration.plan {
            return Err(engine_err("worker model differs from its registration"));
        }
        let session = self.signed_session(worker, prompt, temperature_q16, lease, key)?;
        let (state, input, chain) = replay::rebuild(
            &self.verifier(registration.projections)?,
            &self.config,
            prompt,
            &worker.accepted,
        )?;
        worker.bind_generation(session)?;
        Ok(WorkerGeneration {
            model: &self.model,
            state,
            input,
            chain,
            temperature_q16,
            session,
            backend: GenerationBackend::Signed {
                lease,
                signer: key.pk_hash(),
                pin: registration.pin(),
            },
            poisoned: false,
        })
    }

    pub(crate) fn generation<'a>(
        &'a self,
        worker: &mut WorkerMeter,
        prompt: &[u32],
        temperature_q16: u32,
        path: &Path,
    ) -> Result<WorkerGeneration<'a>, InferenceError> {
        worker.check_generation()?;
        let session = worker.session_for(self.plan()?, prompt, temperature_q16)?;
        // Check the generation before any cache I/O. No shared lock is
        // held while replaying history or proving the next draw.
        let cache = self.prepare(path)?;
        worker.restore_generation(
            &self.model,
            &self.config,
            prompt,
            temperature_q16,
            self.root,
            session,
            cache,
        )
    }
}

/// Supply the unspent leaf commitment from a trusted snapshot and the worker's
/// own rate, asset and owner. Keep the opening privately for settlement.
pub struct WorkerMeter {
    verifier: ShieldedPayWordVerifier,
    terms: Pool5PayWordChannelTerms,
    phase: Phase,
    journal: Journal,
    lease: [u8; 32],
    session: [u8; 32],
    accepted: Vec<u32>,
    paid_digest: Option<[u8; 32]>,
    // Only pending migrated responses need a global checkpoint. It lets a
    // collector retry without the model, prompt or inherited token sequence.
    migrated_step: Option<(u8, [u8; 32])>,
    handoff: Option<GenerationHandoff>,
    can_generate: bool,
}

enum Phase {
    Ready,
    Offered([u8; 32]),
    // Only recovery retains the checksummed journal buffer. Its first
    // consumer takes ownership. Acknowledgment drops it even if unread.
    AwaitingPayment(u32, [u8; 32], Mutex<Option<Vec<u8>>>),
    Failed,
}

/// Creation never overwrites a live lease. Restart never creates an empty
/// journal when the authoritative one is missing.
pub enum WorkerJournal<'a> {
    Create(&'a Path),
    /// Recover the last voucher or retry an outstanding payment. Without
    /// an independent paid frontier this cannot authorize further work.
    Resume(&'a Path),
    /// The tick comes from a trusted source independent of this snapshot.
    /// If a challenge is in flight, also match its original offer before
    /// responding. A tick alone cannot distinguish two offers at that tick.
    ResumeAt(&'a Path, u32),
}

// Snapshot = highest verified frame (zero before tick 1), session binding,
// exactly tick accepted token IDs, then optionally the outstanding offer
// or one unpaid token and its response. No separate token count.
const HEADER: usize = FRAME + 32;
const OFFER: u8 = 1;
const RESPONSE: u8 = 2;
const MIGRATED_RESPONSE: u8 = 4;
// Older frame-only journals remain usable for collection without inventing
// a digest for a response already compacted away.
const PAID_DIGEST: u8 = 3;

impl WorkerMeter {
    #[allow(clippy::too_many_arguments)]
    pub fn open(
        scope: [u8; 32],
        unspent_leaf: [u8; 32],
        asset: [u8; 32],
        worker: [u8; 32],
        price: u64,
        terms: Pool5PayWordChannelTerms,
        secret: &[u8; 32],
        salt: [u8; 24],
        store: WorkerJournal,
    ) -> Result<Self, InferenceError> {
        let amount = terms
            .unit_price
            .checked_mul(terms.max_ticks)
            .ok_or_else(|| engine_err("channel amount overflow"))?;
        if terms.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64
            || terms.payee_owner_root != worker
            || terms.unit_price != price
            || terms.channel_note(asset, amount, secret, salt).commitment() != unspent_leaf
        {
            return Err(engine_err("worker funding mismatch"));
        }
        let verifier = ShieldedPayWordVerifier::new(terms, scope, terms.max_ticks as u32)
            .map_err(|e| engine_err(format!("invalid channel: {e:?}")))?;
        let (path, create, expected) = match store {
            WorkerJournal::Create(p) => (p, true, None),
            WorkerJournal::Resume(p) => (p, false, None),
            WorkerJournal::ResumeAt(p, tick) => (p, false, Some(tick)),
        };
        let lease = sha256(&[b"DRGPAYW/worker/v2", &scope, &unspent_leaf]);
        let binding = blake3::keyed_hash(secret, &lease);
        let journal = Journal::lock(path, b"worker", &scope, binding.as_bytes())?;
        let mut meter = Self {
            verifier,
            terms,
            journal,
            lease,
            phase: Phase::Ready,
            session: [0; 32],
            accepted: Vec::new(),
            paid_digest: None,
            migrated_step: None,
            handoff: None,
            can_generate: create || expected.is_some(),
        };
        if create {
            meter.journal.save(&[&[0; HEADER]], true)?;
        } else {
            meter.restore()?;
            if expected.is_some_and(|tick| tick != meter.voucher().tick) {
                return Err(engine_err("unexpected worker payment frontier"));
            }
        }
        Ok(meter)
    }

    fn restore(&mut self) -> Result<(), InferenceError> {
        let data = self.journal.read()?;
        if data.len() < HEADER {
            return Err(engine_err("short worker journal"));
        }
        if data[..FRAME] != [0; FRAME] {
            self.verifier
                .verify_wire_tick(&data[..FRAME])
                .map_err(|e| engine_err(format!("invalid worker payment: {e:?}")))?;
        }
        self.session.copy_from_slice(&data[FRAME..HEADER]);
        let tick = self.voucher().tick as usize;
        let end = HEADER + 4 * tick;
        if data.len() < end || (self.session == [0; 32] && data.len() != HEADER) {
            return Err(engine_err("inconsistent worker history"));
        }
        self.accepted = data[HEADER..end]
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
            .collect();
        let mut tail = &data[end..];
        if tail.first() == Some(&PAID_DIGEST) {
            if tick == 0 || tail.len() < 33 {
                return Err(engine_err("invalid payment digest"));
            }
            self.paid_digest = Some(tail[1..33].try_into().unwrap());
            tail = &tail[33..];
        }
        self.phase = match tail {
            [] => Phase::Ready,
            _ if tick as u64 >= self.terms.max_ticks => {
                return Err(engine_err("exhausted lease has pending work"))
            }
            [OFFER, secret @ ..] if secret.len() == 32 => {
                Phase::Offered(secret.try_into().unwrap())
            }
            [tag, a, b, c, d, body @ ..] if matches!(*tag, RESPONSE | MIGRATED_RESPONSE) => {
                let bytes = if *tag == MIGRATED_RESPONSE {
                    if body.len() < 33 || body[0] as usize <= tick {
                        return Err(engine_err("invalid inherited step"));
                    }
                    self.migrated_step = Some((body[0], body[1..33].try_into().unwrap()));
                    &body[33..]
                } else {
                    body
                };
                if !bytes.starts_with(STAPLED_REPLAY_MAGIC)
                    && !(*tag == RESPONSE && bytes.starts_with(super::signed::MAGIC))
                {
                    return Err(engine_err("invalid pending response"));
                }
                let token = u32::from_le_bytes([*a, *b, *c, *d]);
                let digest = sha256(&[bytes]);
                Phase::AwaitingPayment(token, digest, Mutex::new(Some(data)))
            }
            _ => return Err(engine_err("invalid pending worker record")),
        };
        Ok(())
    }

    /// Repeat delivery without another model pass or another random draw.
    pub fn pending_response(&self) -> Result<Vec<u8>, InferenceError> {
        let Phase::AwaitingPayment(token, digest, ref snapshot) = self.phase else {
            return Err(engine_err("no pending response"));
        };
        // The original locked snapshot has already passed the journal MAC,
        // payment and digest checks. Subsequent deliveries read and validate
        // the durable evidence again. No proof buffer survives a fresh draw.
        let recovered = snapshot
            .lock()
            .map_err(|_| engine_err("worker snapshot unavailable"))?
            .take();
        let cached = recovered.is_some();
        let mut data = match recovered {
            Some(data) => data,
            None => self.journal.read()?,
        };
        let prefix = self.response_prefix(token);
        if !data.starts_with(&prefix) || (!cached && sha256(&[&data[prefix.len()..]]) != digest) {
            return Err(engine_err("pending worker response changed"));
        }
        data.copy_within(prefix.len().., 0);
        data.truncate(data.len() - prefix.len());
        Ok(data)
    }

    fn response_prefix(&self, token: u32) -> Vec<u8> {
        let mut prefix = self.snapshot_prefix();
        prefix.push(if self.migrated_step.is_some() {
            MIGRATED_RESPONSE
        } else {
            RESPONSE
        });
        prefix.extend_from_slice(&token.to_le_bytes());
        if let Some((step, digest)) = self.migrated_step {
            prefix.push(step);
            prefix.extend_from_slice(&digest);
        }
        prefix
    }

    /// Match an exact retry against the global generation position. The
    /// voucher tick only counts this worker's paid suffix. When a handoff
    /// is attached, independently reconstruct the entire chain as well.
    pub(crate) fn pending_for(
        &self,
        nonce: [u8; 32],
        model: [u8; 32],
        job: Option<(&[u32], u32)>,
    ) -> Result<Vec<u8>, InferenceError> {
        let bytes = self.pending_response()?;
        let saved = super::super::StapledInferenceBundle::from_bytes_for::<true>(&bytes)
            .map_err(|_| engine_err("invalid saved replay bundle"))?;
        if saved.vrf_sample.client_nonce != nonce
            || saved.model_commitment != model
            || saved.vrf_sample.step_index != saved.step_index
            || job.is_some_and(|(prompt, temp)| {
                saved.prompt_digest != stapled_prompt_digest_for_tokens(prompt)
                    || saved.temperature_q16 != temp
            })
        {
            return Err(engine_err("pending response does not match request"));
        }
        if let Some((step, digest)) = self.migrated_step {
            if saved.step_index != u64::from(step) || saved.step_chain_digest != digest {
                return Err(engine_err(
                    "pending migrated response differs from checkpoint",
                ));
            }
        }
        if self.migrated_step.is_none() || self.handoff.is_some() {
            let chain = self.paid_chain(saved.prompt_digest);
            if saved.step_index != chain.steps_taken() || saved.step_chain_digest != chain.digest()
            {
                return Err(engine_err("pending response differs from paid prefix"));
            }
        }
        Ok(bytes)
    }

    /// Replay the durable bytes, including the original signature. Validate
    /// the saved token as well, since it becomes the next input upon payment.
    pub(crate) fn pending_signed(
        &self,
        prompt: &[u32],
        temp: u32,
        challenge: [u8; 32],
        lease: [u8; 32],
        key: &ReceiptPqKey,
        registration: &Registration,
    ) -> Result<Vec<u8>, InferenceError> {
        let Phase::AwaitingPayment(token, _, _) = self.phase else {
            return Err(engine_err("no pending signed reply"));
        };
        let bytes = self.pending_response()?;
        let chain = self.paid_chain(stapled_prompt_digest_for_tokens(prompt));
        let pin = registration.pin();
        if super::signed::retry(&pin, &bytes, &chain, temp, challenge, lease, key)? != token {
            return Err(engine_err("signed reply differs from pending token"));
        }
        Ok(bytes)
    }

    fn paid_chain(&self, prompt: [u8; 32]) -> StapledStepChain {
        let mut chain = StapledStepChain::new(prompt);
        for (step, &token) in self.inherited().iter().chain(&self.accepted).enumerate() {
            chain.advance(step as u64, token);
        }
        chain
    }

    fn snapshot_prefix(&self) -> Vec<u8> {
        let mut data = vec![0; FRAME];
        if let Some(frame) = self.paid_frame() {
            data.copy_from_slice(&frame.to_wire_bytes());
        }
        data.extend_from_slice(&self.session);
        for token in &self.accepted {
            data.extend_from_slice(&token.to_le_bytes());
        }
        if let Some(digest) = self.paid_digest {
            data.push(PAID_DIGEST);
            data.extend_from_slice(&digest);
        }
        data
    }

    pub fn voucher(&self) -> TabTickVoucher {
        self.verifier.current_voucher()
    }

    /// The last durable payment, even when a later response is awaiting payment.
    /// A voucher's own wire encoding has a different magic from a tick frame.
    pub fn paid_frame(&self) -> Option<TabTickFrame> {
        let v = self.voucher();
        (v.tick != 0).then_some(TabTickFrame {
            tab_id: v.tab_id,
            allowance_id: v.allowance_id,
            tick: v.tick,
            preimage: v.preimage,
        })
    }

    /// Reconcile only an already issued buyer decision. Do not disturb a
    /// newer pending offer or reply when the previous ACK was lost.
    pub(super) fn reconcile(
        &mut self,
        frame: TabTickFrame,
        tokens: &[u32],
        digest: [u8; 32],
    ) -> Result<(), InferenceError> {
        let paid = self.accepted.len();
        if !tokens.starts_with(&self.accepted) || tokens.len() != frame.tick as usize {
            return Err(engine_err("paid token prefix differs"));
        }
        if tokens.len() != paid {
            let Phase::AwaitingPayment(token, _, _) = self.phase else {
                return Err(engine_err("missing unpaid reply"));
            };
            if tokens.len() != paid + 1 || tokens[paid] != token {
                return Err(engine_err("pending reply differs from authorized payment"));
            }
        }
        self.acknowledge_confirmed(&frame.to_wire_bytes(), frame.tick, digest)?;
        Ok(())
    }

    pub fn accepted_tokens(&self) -> &[u32] {
        &self.accepted
    }

    /// Install the payer-authorized prefix before opening the generation.
    /// After a restart, reattach the same externally pinned packet. The
    /// worker journal binds its digest but never bills inherited tokens.
    pub fn accept_handoff(&mut self, packet: &GenerationHandoff) -> Result<(), InferenceError> {
        if !self.can_generate
            || self.handoff.is_some()
            || !matches!(
                self.phase,
                Phase::Ready | Phase::Offered(_) | Phase::AwaitingPayment(..)
            )
            || !packet.targets(&self.terms, self.voucher().allowance_id)
            || (self.session != [0; 32] && self.session != packet.worker_session(&self.lease))
        {
            return Err(engine_err("unexpected worker handoff"));
        }
        self.handoff = Some(packet.clone());
        Ok(())
    }

    fn inherited(&self) -> &[u32] {
        self.handoff.as_ref().map_or(&[], GenerationHandoff::tokens)
    }

    fn session_for(
        &self,
        plan: [u8; 32],
        prompt: &[u32],
        temperature_q16: u32,
    ) -> Result<[u8; 32], InferenceError> {
        let prompt_digest = stapled_prompt_digest_for_tokens(prompt);
        let session = if let Some(h) = &self.handoff {
            if !h.matches_job(plan, prompt_digest, temperature_q16) {
                return Err(engine_err(
                    "wrong continuation model, prompt or temperature",
                ));
            }
            h.worker_session(&self.lease)
        } else {
            sha256(&[
                b"DRGPAYW/generation/v1",
                &self.lease,
                &plan,
                &prompt_digest,
                &temperature_q16.to_le_bytes(),
            ])
        };
        if session == [0; 32] || (self.session != [0; 32] && self.session != session) {
            return Err(engine_err(
                "worker session mismatch. Check the model, prompt, sampling policy and original handoff",
            ));
        }
        Ok(session)
    }

    /// Validate an outstanding offer against the same model and policy used
    /// at admission without opening the row cache or replaying the prefix.
    #[cfg(test)]
    pub(crate) fn registered_offer(
        &self,
        model: &BonsaiGgufModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        root: [u8; 32],
        slot: u64,
    ) -> Result<VrfServerCommitment, InferenceError> {
        self.check_offer(prompt, temperature_q16, slot, || {
            config.validate()?;
            Ok(replay::fingerprint(model, config, &root))
        })
    }

    pub(crate) fn pinned_offer(&self) -> Result<VrfServerCommitment, InferenceError> {
        if !self.can_generate || self.session == [0; 32] {
            return Err(engine_err("worker lease unavailable"));
        }
        self.pending_offer()
            .ok_or_else(|| engine_err("missing worker offer"))
    }

    fn check_offer(
        &self,
        prompt: &[u32],
        temperature_q16: u32,
        slot: u64,
        plan: impl FnOnce() -> Result<[u8; 32], InferenceError>,
    ) -> Result<VrfServerCommitment, InferenceError> {
        if slot >= self.terms.expiry_slot {
            return Err(engine_err("worker lease unavailable"));
        }
        let commitment = self.pinned_offer()?;
        self.session_for(plan()?, prompt, temperature_q16)?;
        Ok(commitment)
    }

    /// Rebuild only after acknowledging any outstanding response. Payment
    /// recovery and collection remain possible without a model or prompt.
    pub fn generation<'a>(
        &mut self,
        model: &'a BonsaiGgufModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
    ) -> Result<WorkerGeneration<'a>, InferenceError> {
        self.start_generation(model, config, prompt, temperature_q16, None)
    }

    /// Use only with independently authenticated model bytes and a fixed
    /// commitment. The path holds disposable public row preprocessing.
    pub fn registered_generation<'a>(
        &mut self,
        model: &'a BonsaiGgufModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        root: [u8; 32],
        path: &Path,
    ) -> Result<WorkerGeneration<'a>, InferenceError> {
        self.start_generation(model, config, prompt, temperature_q16, Some((root, path)))
    }

    fn start_generation<'a>(
        &mut self,
        model: &'a BonsaiGgufModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        registered: Option<([u8; 32], &Path)>,
    ) -> Result<WorkerGeneration<'a>, InferenceError> {
        self.check_generation()?;
        let (session, cache, commitment) = match registered {
            Some((root, path)) => {
                config.validate()?;
                let plan = replay::fingerprint(model, config, &root);
                let session = self.session_for(plan, prompt, temperature_q16)?;
                let cache =
                    super::weight_cache::prepare(&model.worker_weights(false, true), root, path)?;
                (session, cache, root)
            }
            None => {
                let (plan, cache, root) = replay::prepare_worker(model, config)?;
                (
                    self.session_for(plan, prompt, temperature_q16)?,
                    cache,
                    root,
                )
            }
        };
        self.restore_generation(
            model,
            config,
            prompt,
            temperature_q16,
            commitment,
            session,
            cache,
        )
    }

    fn check_generation(&self) -> Result<(), InferenceError> {
        if !self.can_generate || !matches!(self.phase, Phase::Ready | Phase::Offered(_)) {
            return Err(engine_err(
                "replay requires a pinned lease and no unpaid response",
            ));
        }
        Ok(())
    }

    fn bind_generation(&mut self, session: [u8; 32]) -> Result<(), InferenceError> {
        if self.session == [0; 32] {
            self.phase = Phase::Failed;
            self.session = session;
            self.journal.save(&[&self.snapshot_prefix()], false)?;
            self.phase = Phase::Ready;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn restore_generation<'a>(
        &mut self,
        model: &'a BonsaiGgufModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        commitment: [u8; 32],
        session: [u8; 32],
        cache: SharedStapledWeightCache,
    ) -> Result<WorkerGeneration<'a>, InferenceError> {
        let history = [self.inherited(), &self.accepted].concat();
        let (state, input, chain) =
            replay::rebuild_cached(model, config, prompt, &history, &cache)?;
        self.bind_generation(session)?;
        let backend = StapledBonsaiBackend::with_shared_cache(
            ClearFp32Backend::default(),
            "Bonsai",
            config.act_bits,
            None,
            cache,
            commitment,
        )
        .for_meter();
        Ok(WorkerGeneration {
            model,
            state,
            input,
            chain,
            temperature_q16,
            session,
            backend: GenerationBackend::Stapled(backend),
            poisoned: false,
        })
    }

    /// Commit before seeing the client challenge. At most one unpaid pass.
    pub fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, InferenceError> {
        let secret = SeedSource::OsEntropy.draw(b"dreggference/inference/worker-nonce");
        self.offer_secret(slot, secret)
    }

    /// Commit to a server nonce the buyer fixed: an open run, in which both draw nonces of
    /// every step come from the buyer and the worker chooses nothing.
    pub fn offer_fixed(&mut self, slot: u64, secret: [u8; 32]) -> Result<VrfServerCommitment, InferenceError> {
        self.offer_secret(slot, secret)
    }

    fn offer_secret(&mut self, slot: u64, secret: [u8; 32]) -> Result<VrfServerCommitment, InferenceError> {
        if !self.can_generate
            || !matches!(self.phase, Phase::Ready)
            || self.session == [0; 32]
            || slot >= self.terms.expiry_slot
            || u64::from(self.voucher().tick) >= self.terms.max_ticks
            || self.inherited().len() + self.accepted.len() >= super::handoff::MAX_GENERATION_STEPS
        {
            return Err(engine_err(
                "worker is uninitialized, busy, expired or exhausted",
            ));
        }
        self.phase = Phase::Failed;
        self.journal
            .save(&[&self.snapshot_prefix(), &[OFFER], &secret], false)?;
        self.phase = Phase::Offered(secret);
        Ok(VrfServerCommitment::commit(&secret))
    }

    /// Recover the committed draw after losing a challenge or restarting.
    /// Keep the journal private until the response reveals the nonce.
    pub fn pending_offer(&self) -> Option<VrfServerCommitment> {
        match self.phase {
            Phase::Offered(secret) => Some(VrfServerCommitment::commit(&secret)),
            _ => None,
        }
    }

    /// Check the independently confirmed decision on both first delivery
    /// and retry, including when a newer response is already outstanding.
    pub fn acknowledge_confirmed(
        &mut self,
        frame: &[u8],
        tick: u32,
        digest: [u8; 32],
    ) -> Result<bool, InferenceError> {
        self.acknowledge_recorded(frame, tick, digest, || Ok(()))
    }

    /// Record the independent operator decision after validating the exact
    /// response and voucher, but before publishing the new worker snapshot.
    pub(crate) fn acknowledge_recorded(
        &mut self,
        frame: &[u8],
        tick: u32,
        digest: [u8; 32],
        record: impl FnOnce() -> Result<(), String>,
    ) -> Result<bool, InferenceError> {
        let received = TabTickFrame::from_wire_bytes(frame)
            .map_err(|_| engine_err("invalid payment frame"))?;
        let current = self.voucher().tick;
        let saved = match self.phase {
            Phase::AwaitingPayment(_, pending, _) if tick == current + 1 => Some(pending),
            _ if tick == current => self.paid_digest,
            _ => None,
        };
        if tick == 0 || received.tick != tick || saved != Some(digest) {
            return Err(engine_err("payment and confirmed response differ"));
        }
        self.acknowledge_inner(frame, record)
    }

    pub fn paid_digest(&self) -> Option<[u8; 32]> {
        self.paid_digest
    }

    /// Acknowledge the next token and its payment in the same replacement.
    /// An exact retry returns false without clearing a newer response.
    pub fn acknowledge(&mut self, frame: &[u8]) -> Result<bool, InferenceError> {
        self.acknowledge_inner(frame, || Ok(()))
    }

    fn acknowledge_inner(
        &mut self,
        frame: &[u8],
        record: impl FnOnce() -> Result<(), String>,
    ) -> Result<bool, InferenceError> {
        let received = TabTickFrame::from_wire_bytes(frame)
            .map_err(|_| engine_err("invalid payment frame"))?;
        let v = self.voucher();
        if self.paid_frame() == Some(received) {
            record().map_err(engine_err)?;
            return Ok(false);
        }
        let Phase::AwaitingPayment(token, digest, _) = self.phase else {
            return Err(engine_err("unexpected payment"));
        };
        if received.tick != v.tick + 1 {
            return Err(engine_err("out-of-order payment"));
        }
        let mut next = self.verifier;
        next.verify_wire_tick(frame)
            .map_err(|e| engine_err(format!("invalid payment: {e:?}")))?;
        record().map_err(engine_err)?;
        let mut snapshot = self.snapshot_prefix();
        snapshot.truncate(HEADER + self.accepted.len() * 4);
        snapshot[..FRAME].copy_from_slice(frame);
        snapshot.extend_from_slice(&token.to_le_bytes());
        snapshot.push(PAID_DIGEST);
        snapshot.extend_from_slice(&digest);
        self.phase = Phase::Failed;
        self.journal.save(&[&snapshot], false)?;
        self.verifier = next;
        self.accepted.push(token);
        self.migrated_step = None;
        self.paid_digest = Some(digest);
        self.phase = Phase::Ready;
        Ok(true)
    }
}

enum GenerationBackend {
    Stapled(StapledBonsaiBackend<ClearFp32Backend>),
    Signed {
        lease: [u8; 32],
        signer: [u8; 32],
        pin: super::signed::Pin,
    },
}

/// Worker-owned forward state. Callers may inspect the current input and
/// chain but cannot substitute an unchecked state or input into the next pass.
pub struct WorkerGeneration<'a> {
    model: &'a BonsaiGgufModel,
    backend: GenerationBackend,
    state: BonsaiModelState,
    input: Vec<u32>,
    chain: StapledStepChain,
    temperature_q16: u32,
    session: [u8; 32],
    poisoned: bool,
}

impl WorkerGeneration<'_> {
    pub fn state(&self) -> &BonsaiModelState {
        &self.state
    }
    pub fn input(&self) -> &[u32] {
        &self.input
    }
    pub fn chain(&self) -> &StapledStepChain {
        &self.chain
    }

    /// Generate one provisional token. The worker can use this continuation
    /// for another step only once the corresponding frame is acknowledged.
    pub fn respond(
        &mut self,
        worker: &mut WorkerMeter,
        challenge: [u8; 32],
        slot: u64,
    ) -> Result<(u32, Vec<u8>), InferenceError> {
        self.respond_with(worker, challenge, slot, None)
    }
    pub(crate) fn respond_with(
        &mut self,
        worker: &mut WorkerMeter,
        challenge: [u8; 32],
        slot: u64,
        signing_key: Option<&ReceiptPqKey>,
    ) -> Result<(u32, Vec<u8>), InferenceError> {
        if slot >= worker.terms.expiry_slot {
            return Err(engine_err("expired worker offer"));
        }
        let Phase::Offered(secret) = worker.phase else {
            return Err(engine_err("missing offer"));
        };
        let expected = worker.paid_chain(self.chain.prompt_digest());
        if !worker.can_generate
            || self.poisoned
            || worker.session != self.session
            || self.chain != expected
        {
            return Err(engine_err("worker generation diverged from paid history"));
        }
        // A prover or I/O error can leave the KV state ahead of the durable
        // tip. Even pairing this object with a reopened meter must then fail.
        worker.phase = Phase::Failed;
        self.poisoned = true;
        let (token, bytes) = match (&mut self.backend, signing_key) {
            (GenerationBackend::Stapled(backend), None) => {
                let pass = run_stapled_bonsai_pass(
                    self.model,
                    backend,
                    &mut self.state,
                    &self.input,
                    &self.chain,
                    self.temperature_q16,
                    challenge,
                    VrfServerCommitment::commit(&secret),
                    secret,
                    self.chain.steps_taken(),
                    None,
                )?;
                (
                    pass.bundle.selected_token,
                    super::census::encode(pass.bundle),
                )
            }
            (GenerationBackend::Signed { lease, signer, pin }, Some(key))
                if *signer == key.pk_hash() =>
            {
                super::signed::issue(
                    pin,
                    self.model,
                    &mut self.state,
                    &self.input,
                    &self.chain,
                    self.temperature_q16,
                    challenge,
                    secret,
                    *lease,
                    key,
                )?
            }
            _ => return Err(engine_err("wrong generation backend or signer")),
        };
        if !worker.inherited().is_empty() {
            let step = u8::try_from(expected.steps_taken())
                .map_err(|_| engine_err("step bound exceeded"))?;
            worker.migrated_step = Some((step, expected.digest()));
        }
        let prefix = worker.response_prefix(token);
        worker.journal.save(&[&prefix, &bytes], false)?;
        self.chain.advance(self.chain.steps_taken(), token);
        self.input.clear();
        self.input.push(token);
        self.poisoned = false;
        worker.phase = Phase::AwaitingPayment(token, sha256(&[&bytes]), Mutex::new(None));
        Ok((token, bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_engine::fixtures::synth_bonsai_model;

    fn worker(seed: u8, journal: WorkerJournal<'_>) -> WorkerMeter {
        let terms =
            Pool5PayWordChannelTerms::open_from_seed(&[seed; 32], 4, 2, 500, [4; 32], [5; 32])
                .unwrap();
        let leaf = terms
            .channel_note([7; 32], 8, &[8; 32], [9; 24])
            .commitment();
        WorkerMeter::open(
            [6; 32], leaf, [7; 32], [4; 32], 2, terms, &[8; 32], [9; 24], journal,
        )
        .unwrap()
    }

    #[cfg(unix)]
    impl WorkerMeter {
        // Journal boundary fixture for the operator payment recovery test.
        // No inference or proof verification is claimed by this test.
        pub(crate) fn persist_pending_for_test(&mut self, token: u32) -> [u8; 32] {
            self.session = [3; 32];
            let bytes = [STAPLED_REPLAY_MAGIC.as_slice(), &[17; 1024]].concat();
            self.journal
                .save(&[&self.response_prefix(token), &bytes], false)
                .unwrap();
            sha256(&[&bytes])
        }
    }

    #[test]
    fn payment_recording_follows_validation_and_precedes_snapshot() {
        use dreggference_wire::pool5_payword::ShieldedPayWordPayer;
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("worker");
        let mut meter = worker(1, WorkerJournal::Create(&file));
        let digest = [19; 32];
        meter.phase = Phase::AwaitingPayment(23, digest, Mutex::new(None));
        let mut payer =
            ShieldedPayWordPayer::new([1; 32], [6; 32], 4, 2, 500, [4; 32], [5; 32]).unwrap();
        let mut frame = payer.issue_tick(1).unwrap();
        let good = frame.to_wire_bytes();
        frame.preimage[0] ^= 1;
        let invalid = frame.to_wire_bytes();
        let before = std::fs::read(&file).unwrap();
        for (wire, hash) in [(&invalid, digest), (&good, [20; 32])] {
            assert!(meter
                .acknowledge_recorded(wire, 1, hash, || panic!("recorded unverified payment"))
                .is_err());
        }
        assert!(meter
            .acknowledge_recorded(&good, 1, digest, || Err("unavailable storage".into()))
            .is_err());
        assert_eq!(meter.voucher().tick, 0);
        assert_eq!(std::fs::read(&file).unwrap(), before);
        assert!(meter
            .acknowledge_recorded(&good, 1, digest, || {
                assert_eq!(std::fs::read(&file).unwrap(), before);
                Ok(())
            })
            .unwrap());
        assert_eq!(meter.voucher().tick, 1);
        assert!(!meter.acknowledge_confirmed(&good, 1, digest).unwrap());
    }

    #[test]
    fn restored_pending_buffer_is_taken_once_and_disk_stays_authoritative() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("worker");
        let mut fresh = worker(1, WorkerJournal::Create(&path));
        fresh.session = [3; 32];
        fresh.migrated_step = Some((2, [77; 32]));
        let bytes = [STAPLED_REPLAY_MAGIC.as_slice(), &[17; 1024]].concat();
        fresh
            .journal
            .save(&[&fresh.response_prefix(9), &bytes], false)
            .unwrap();
        drop(fresh);
        let recovered = worker(1, WorkerJournal::Resume(&path));
        let held = || match &recovered.phase {
            Phase::AwaitingPayment(_, _, pending) => {
                pending.lock().unwrap().as_ref().map(|v| v.as_ptr())
            }
            _ => panic!("missing pending response"),
        };
        let ptr = held().unwrap();
        let first = recovered.pending_response().unwrap();
        assert_eq!(first.as_ptr(), ptr);
        assert_eq!(first, bytes);
        assert!(held().is_none());
        assert_eq!(recovered.pending_response().unwrap(), bytes);
        // Even another validly checksummed record cannot change the digest
        // of this worker's outstanding delivery.
        let mut changed = bytes;
        changed[100] ^= 1;
        recovered
            .journal
            .save(&[&recovered.response_prefix(9), &changed], false)
            .unwrap();
        assert!(recovered.pending_response().is_err());
    }

    #[test]
    fn registered_replay_respects_execution_regime_and_pins() {
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let cfg = BonsaiRunConfig::default();
        let count = model.worker_weights(false, true).len();
        let (plan, _, root) = replay::prepare_worker(&model, &cfg).unwrap();
        let shared = RegisteredWorkerCache::new(model, cfg.clone(), root);
        assert!(shared.verifier(count - 1).is_err());
        let verifier = shared.verifier(count).unwrap();
        assert!(shared.plan.get().is_none());
        assert_eq!(replay::model_plan(&verifier, &cfg), plan);
        assert_eq!(shared.plan.get(), Some(&plan));
        for alternate in [
            BonsaiRunConfig {
                chunk_w: 8,
                ..cfg.clone()
            },
            BonsaiRunConfig {
                decayed_ef: false,
                ..cfg.clone()
            },
            BonsaiRunConfig {
                act_bits: 8,
                ..cfg.clone()
            },
        ] {
            let expected = replay::fingerprint(shared.model(), &alternate, &root);
            assert_ne!(expected, plan);
            assert_eq!(replay::model_plan(&verifier, &alternate), expected);
            assert_eq!(shared.plan.get(), Some(&plan));
        }
        // No map is built or waited on by a verifier-only caller.
        let _guard = shared.preparing.lock().unwrap();
        assert!(shared.ready_weights().is_none());
    }

    #[test]
    fn registered_worker_publishes_before_disk_checkpoint() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("rows");
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let cfg = BonsaiRunConfig::default();
        let root = replay::prepare_worker(&model, &cfg).unwrap().2;
        let shared = RegisteredWorkerCache::new(model, cfg, root);
        let mut called = false;
        shared
            .prepare_with(&path, |weights, checked| {
                called = true;
                assert!(shared.preparing.try_lock().is_ok());
                let other = shared.prepare(&path).unwrap();
                assert!(std::sync::Arc::ptr_eq(checked, &other));
                assert!(!path.exists());
                super::super::weight_cache::checkpoint(weights, checked, &path);
            })
            .unwrap();
        assert!(called && path.is_file());
    }

    #[test]
    fn registered_worker_reuses_only_public_preparation() {
        use std::{sync::Arc, time::Instant};
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("rows");
        let other = dir.path().join("unused");
        let first = dir.path().join("first");
        let second = dir.path().join("second");
        let fresh = || synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let model = fresh();
        let cfg = BonsaiRunConfig::default();
        let root = replay::prepare_worker(&model, &cfg).unwrap().2;
        let shared = RegisteredWorkerCache::new(model, cfg, root);
        let mut a = worker(1, WorkerJournal::Create(&first));
        assert!(shared.plan.get().is_none());
        assert!(shared.ready_weights().is_none());
        let start = Instant::now();
        let ga = shared.generation(&mut a, &[1, 2], 65536, &path).unwrap();
        let cold = start.elapsed();
        let offer = a.offer(401).unwrap();
        assert!(path.is_file());
        let mut b = worker(2, WorkerJournal::Create(&second));
        let start = Instant::now();
        let gb = shared.generation(&mut b, &[3, 4], 0, &other).unwrap();
        let warm = start.elapsed();
        assert!(!other.exists());
        let (GenerationBackend::Stapled(left), GenerationBackend::Stapled(right)) =
            (&ga.backend, &gb.backend)
        else {
            panic!("expected stapled generations")
        };
        assert!(Arc::ptr_eq(
            left.shared_cache.as_ref().unwrap(),
            right.shared_cache.as_ref().unwrap()
        ));
        assert_ne!(ga.session, gb.session);
        assert_eq!(ga.input(), &[1, 2]);
        assert_eq!(gb.input(), &[3, 4]);
        assert!(b.pending_offer().is_none());
        drop((a, b, ga, gb));
        drop(shared);
        let restarted = RegisteredWorkerCache::new(fresh(), BonsaiRunConfig::default(), root);
        let mut a = worker(1, WorkerJournal::ResumeAt(&first, 0));
        assert_eq!(restarted.offer(&a, &[1, 2], 65536, 403).unwrap(), offer);
        assert!(restarted.offer(&a, &[1, 2], 0, 403).is_err());
        assert!(restarted.offer(&a, &[1, 2], 65536, 500).is_err());
        assert!(restarted
            .generation(&mut a, &[2, 1], 65536, &other)
            .is_err());
        assert!(restarted.ready_weights().is_none());
        assert!(!other.exists());
        let start = Instant::now();
        let restored = restarted.generation(&mut a, &[1, 2], 65536, &path).unwrap();
        let disk = start.elapsed();
        assert_eq!(restored.input(), &[1, 2]);
        assert_eq!(a.pending_offer(), Some(offer));
        eprintln!("registered worker first {cold:?}, same-model second lease {warm:?}, disk restore after offer validation {disk:?}");
        let mut wrong = root;
        wrong[0] ^= 1;
        let changed = RegisteredWorkerCache::new(fresh(), BonsaiRunConfig::default(), wrong);
        assert!(changed.prepare(&path).is_err());
        assert!(changed.ready_weights().is_none());
    }

    #[test]
    fn compact_prover_matches_audit() {
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let cfg = BonsaiRunConfig::default();
        let (_, cache, commitment) = replay::prepare_worker(&model, &cfg).unwrap();
        let backend = || {
            StapledBonsaiBackend::with_shared_cache(
                ClearFp32Backend::default(),
                "Bonsai",
                cfg.act_bits,
                None,
                cache.clone(),
                commitment,
            )
        };
        use crate::bonsai_engine::{StapledReplayModel, StapledReplayVerifier};
        let count = model.worker_weights(false, true).len();
        let registered =
            StapledReplayModel::from_registered_commitment(&model, commitment, count).unwrap();
        assert!(
            StapledReplayModel::from_registered_commitment(&model, commitment, count - 1).is_err()
        );
        let mut other = commitment;
        other[0] ^= 1;
        let wrong = StapledReplayModel::from_registered_commitment(&model, other, count).unwrap();
        let mut audit = backend();
        let mut compact = backend().for_meter();
        let mut a = BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
        let mut b = BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
        let mut input = vec![3, 4];
        let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(&input));
        let mut verifier =
            StapledReplayVerifier::new(&registered, &cfg, &input, chain.prompt_digest()).unwrap();
        let mut mismatch =
            StapledReplayVerifier::new(&wrong, &cfg, &input, chain.prompt_digest()).unwrap();
        for step in 0..2u64 {
            let secret = [51 + step as u8; 32];
            let prove = |backend: &mut StapledBonsaiBackend<ClearFp32Backend>,
                         state: &mut BonsaiModelState| {
                run_stapled_bonsai_pass(
                    &model,
                    backend,
                    state,
                    &input,
                    &chain,
                    65536,
                    [72; 32],
                    VrfServerCommitment::commit(&secret),
                    secret,
                    step,
                    None,
                )
                .unwrap()
            };
            let full = prove(&mut audit, &mut a);
            let live = prove(&mut compact, &mut b);
            assert!(a.state_bit_eq(&b, false));
            assert_eq!(full.logits, live.logits);
            assert!(!full.records.is_empty());
            assert!(live.records.is_empty());
            let mut omitted = 0;
            for record in &full.records {
                assert_eq!(record.x_fp, record.proof.x_vec);
                assert_eq!(record.y_fp, record.proof.y_vec);
                let scales = &record
                    .proof
                    .weight_opening
                    .scale_opening
                    .as_ref()
                    .unwrap()
                    .scales_fp;
                assert!(!scales.is_empty());
                // Lower bound on retained heap savings, excluding capacity,
                // duplicate openings, and proof metadata.
                omitted += std::mem::size_of_val(scales.as_slice())
                    + 3 * std::mem::size_of_val(record.x_fp.as_slice())
                    + 2 * std::mem::size_of_val(record.y_fp.as_slice());
            }
            for projection in &live.bundle.projections {
                assert_eq!(projection.proof.x_vec.capacity(), 0);
                let scales = &projection
                    .proof
                    .weight_opening
                    .scale_opening
                    .as_ref()
                    .unwrap()
                    .scales_fp;
                assert_eq!(scales.capacity(), 0);
            }
            let token = live.bundle.selected_token;
            let expected = full.bundle.into_replay_bytes();
            let actual = live.bundle.into_replay_bytes();
            assert!(actual == expected, "changed DRGRPLY2 bytes at step {step}");
            eprintln!(
                "step {step}: {} B replay, at least {omitted} B omitted from retained buffers",
                actual.len()
            );
            let commit = VrfServerCommitment::commit(&secret);
            if step == 0 {
                assert!(mismatch
                    .verify_next_replay_bytes(actual.clone(), [72; 32], commit, step, 65536)
                    .is_err());
            }
            let verdict = verifier
                .verify_next_replay_bytes(actual, [72; 32], commit, step, 65536)
                .unwrap();
            assert_eq!(verdict.selected_token(), token);
            chain.advance(step, token);
            input = vec![token];
        }
    }
}

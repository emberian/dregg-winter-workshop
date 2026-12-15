//! Restore a funded worker from its accepted tokens. Proofs are kept only
//! while unpaid. The model, prompt and sampling policy come from the worker.
use super::super::{
    engine_err, run_stapled_bonsai_pass, stapled_prompt_digest_for_tokens, BonsaiGgufModel,
    BonsaiModelState, BonsaiRunConfig, ClearFp32Backend, InferenceError, SeedSource,
    StapledBonsaiBackend, StapledStepChain, STAPLED_REPLAY_MAGIC,
};
use super::{handoff::GenerationHandoff, journal::Journal, replay, VrfServerCommitment};
use dreggference_wire::{
    pool5_payword::{
        Pool5PayWordChannelTerms, ShieldedPayWordVerifier, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
    receipt::sha256,
    tab_voucher::{TabTickFrame, TabTickVoucher, TAB_TICK_WIRE_BYTES as FRAME},
};
use std::path::Path;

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
    AwaitingPayment(u32, [u8; 32]),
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
                if !bytes.starts_with(STAPLED_REPLAY_MAGIC) {
                    return Err(engine_err("invalid pending response"));
                }
                Phase::AwaitingPayment(u32::from_le_bytes([*a, *b, *c, *d]), sha256(&[bytes]))
            }
            _ => return Err(engine_err("invalid pending worker record")),
        };
        Ok(())
    }

    /// Repeat delivery without another model pass or another random draw.
    pub fn pending_response(&self) -> Result<Vec<u8>, InferenceError> {
        let Phase::AwaitingPayment(token, digest) = self.phase else {
            return Err(engine_err("no pending response"));
        };
        let mut data = self.journal.read()?;
        let prefix = self.response_prefix(token);
        if !data.starts_with(&prefix) || sha256(&[&data[prefix.len()..]]) != digest {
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
            let Phase::AwaitingPayment(token, _) = self.phase else {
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
                "worker model, prompt or sampling policy changed",
            ));
        }
        Ok(session)
    }

    /// Validate an outstanding offer against the same model and policy used
    /// at admission without opening the row cache or replaying the prefix.
    pub(crate) fn registered_offer(
        &self,
        model: &BonsaiGgufModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        root: [u8; 32],
        slot: u64,
    ) -> Result<VrfServerCommitment, InferenceError> {
        if !self.can_generate || self.session == [0; 32] || slot >= self.terms.expiry_slot {
            return Err(engine_err("worker lease unavailable"));
        }
        let commitment = self
            .pending_offer()
            .ok_or_else(|| engine_err("missing worker offer"))?;
        config.validate()?;
        self.session_for(
            replay::fingerprint(model, config, &root),
            prompt,
            temperature_q16,
        )?;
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
        if !self.can_generate || !matches!(self.phase, Phase::Ready | Phase::Offered(_)) {
            return Err(engine_err(
                "replay requires a pinned lease and no unpaid response",
            ));
        }
        let (plan, cache, commitment) = match registered {
            Some((root, path)) => {
                config.validate()?;
                let cache =
                    super::weight_cache::prepare(&model.worker_weights(false, true), root, path)?;
                (replay::fingerprint(model, config, &root), cache, root)
            }
            None => replay::prepare_worker(model, config)?,
        };
        let session = self.session_for(plan, prompt, temperature_q16)?;
        let history = [self.inherited(), &self.accepted].concat();
        let (state, input, chain) =
            replay::rebuild_cached(model, config, prompt, &history, &cache)?;
        if self.session == [0; 32] {
            self.phase = Phase::Failed;
            self.session = session;
            self.journal.save(&[&self.snapshot_prefix()], false)?;
            self.phase = Phase::Ready;
        }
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
            backend,
            poisoned: false,
        })
    }

    /// Commit before seeing the client challenge. At most one unpaid pass.
    pub fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, InferenceError> {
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
        let secret = SeedSource::OsEntropy.draw(b"dreggference/inference/worker-nonce");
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
        let received = TabTickFrame::from_wire_bytes(frame)
            .map_err(|_| engine_err("invalid payment frame"))?;
        let current = self.voucher().tick;
        let saved = match self.phase {
            Phase::AwaitingPayment(_, pending) if tick == current + 1 => Some(pending),
            _ if tick == current => self.paid_digest,
            _ => None,
        };
        if tick == 0 || received.tick != tick || saved != Some(digest) {
            return Err(engine_err("payment and confirmed response differ"));
        }
        self.acknowledge(frame)
    }

    pub fn paid_digest(&self) -> Option<[u8; 32]> {
        self.paid_digest
    }

    /// Acknowledge the next token and its payment in the same replacement.
    /// An exact retry returns false without clearing a newer response.
    pub fn acknowledge(&mut self, frame: &[u8]) -> Result<bool, InferenceError> {
        let received = TabTickFrame::from_wire_bytes(frame)
            .map_err(|_| engine_err("invalid payment frame"))?;
        let v = self.voucher();
        if self.paid_frame() == Some(received) {
            return Ok(false);
        }
        let Phase::AwaitingPayment(token, digest) = self.phase else {
            return Err(engine_err("unexpected payment"));
        };
        if received.tick != v.tick + 1 {
            return Err(engine_err("out-of-order payment"));
        }
        let mut next = self.verifier;
        next.verify_wire_tick(frame)
            .map_err(|e| engine_err(format!("invalid payment: {e:?}")))?;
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

/// Worker-owned forward state. Callers may inspect the current input and
/// chain but cannot substitute an unchecked state or input into the next pass.
pub struct WorkerGeneration<'a> {
    model: &'a BonsaiGgufModel,
    backend: StapledBonsaiBackend<ClearFp32Backend>,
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
        let pass = run_stapled_bonsai_pass(
            self.model,
            &mut self.backend,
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
        let token = pass.bundle.selected_token;
        let bytes = super::census::encode(pass.bundle);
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
        worker.phase = Phase::AwaitingPayment(token, sha256(&[&bytes]));
        Ok((token, bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_engine::fixtures::synth_bonsai_model;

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

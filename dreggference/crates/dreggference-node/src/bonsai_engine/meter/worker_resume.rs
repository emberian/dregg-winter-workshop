//! Restore a funded worker from its accepted tokens. Proofs are kept only
//! while unpaid. The model, prompt and sampling policy come from the worker.
use super::super::{
    engine_err, run_stapled_bonsai_pass, stapled_prompt_digest_for_tokens, BonsaiGgufModel,
    BonsaiModelState, BonsaiRunConfig, ClearFp32Backend, InferenceError, SeedSource,
    StapledBonsaiBackend, StapledStepChain, STAPLED_REPLAY_MAGIC,
};
use super::{journal::Journal, replay, VrfServerCommitment};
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
    can_generate: bool,
}

enum Phase {
    Ready,
    Offered([u8; 32]),
    AwaitingPayment(u32),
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
        self.phase = match &data[end..] {
            [] => Phase::Ready,
            _ if tick as u64 >= self.terms.max_ticks => {
                return Err(engine_err("exhausted lease has pending work"))
            }
            [OFFER, secret @ ..] if secret.len() == 32 => {
                Phase::Offered(secret.try_into().unwrap())
            }
            [RESPONSE, a, b, c, d, bytes @ ..] if bytes.starts_with(STAPLED_REPLAY_MAGIC) => {
                Phase::AwaitingPayment(u32::from_le_bytes([*a, *b, *c, *d]))
            }
            _ => return Err(engine_err("invalid pending worker record")),
        };
        Ok(())
    }

    /// Repeat delivery without another model pass or another random draw.
    pub fn pending_response(&self) -> Result<Vec<u8>, InferenceError> {
        let Phase::AwaitingPayment(token) = self.phase else {
            return Err(engine_err("no pending response"));
        };
        let mut data = self.journal.read()?;
        let mut prefix = self.snapshot_prefix();
        prefix.push(RESPONSE);
        prefix.extend_from_slice(&token.to_le_bytes());
        if !data.starts_with(&prefix) || !data[prefix.len()..].starts_with(STAPLED_REPLAY_MAGIC) {
            return Err(engine_err("pending worker response changed"));
        }
        data.copy_within(prefix.len().., 0);
        data.truncate(data.len() - prefix.len());
        Ok(data)
    }

    fn snapshot_prefix(&self) -> Vec<u8> {
        let mut data = vec![0; FRAME];
        let v = self.voucher();
        if v.tick != 0 {
            data.copy_from_slice(
                &TabTickFrame {
                    tab_id: v.tab_id,
                    allowance_id: v.allowance_id,
                    tick: v.tick,
                    preimage: v.preimage,
                }
                .to_wire_bytes(),
            );
        }
        data.extend_from_slice(&self.session);
        for token in &self.accepted {
            data.extend_from_slice(&token.to_le_bytes());
        }
        data
    }

    pub fn voucher(&self) -> TabTickVoucher {
        self.verifier.current_voucher()
    }

    pub fn accepted_tokens(&self) -> &[u32] {
        &self.accepted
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
        if !self.can_generate || !matches!(self.phase, Phase::Ready | Phase::Offered(_)) {
            return Err(engine_err(
                "replay requires a pinned lease and no unpaid response",
            ));
        }
        let (plan, cache, commitment) = replay::prepare_worker(model, config)?;
        let session = sha256(&[
            b"DRGPAYW/generation/v1",
            &self.lease,
            &plan,
            &stapled_prompt_digest_for_tokens(prompt),
            &temperature_q16.to_le_bytes(),
        ]);
        if session == [0; 32] || (self.session != [0; 32] && self.session != session) {
            return Err(engine_err(
                "worker model, prompt or sampling policy changed",
            ));
        }
        let (state, input, chain) =
            replay::rebuild_cached(model, config, prompt, &self.accepted, &cache)?;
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
        );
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

    /// Acknowledge the next token and its payment in the same replacement.
    /// An exact retry returns false without clearing a newer response.
    pub fn acknowledge(&mut self, frame: &[u8]) -> Result<bool, InferenceError> {
        let received = TabTickFrame::from_wire_bytes(frame)
            .map_err(|_| engine_err("invalid payment frame"))?;
        let v = self.voucher();
        if v.tick != 0
            && received.tick == v.tick
            && received.preimage == v.preimage
            && received.tab_id == v.tab_id
            && received.allowance_id == v.allowance_id
        {
            return Ok(false);
        }
        let Phase::AwaitingPayment(token) = self.phase else {
            return Err(engine_err("unexpected payment"));
        };
        if received.tick != v.tick + 1 {
            return Err(engine_err("out-of-order payment"));
        }
        let mut next = self.verifier;
        next.verify_wire_tick(frame)
            .map_err(|e| engine_err(format!("invalid payment: {e:?}")))?;
        let mut snapshot = self.snapshot_prefix();
        snapshot[..FRAME].copy_from_slice(frame);
        snapshot.extend_from_slice(&token.to_le_bytes());
        self.phase = Phase::Failed;
        self.journal.save(&[&snapshot], false)?;
        self.verifier = next;
        self.accepted.push(token);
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
        let mut expected = StapledStepChain::new(self.chain.prompt_digest());
        for (step, &token) in worker.accepted.iter().enumerate() {
            expected.advance(step as u64, token);
        }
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
        let bytes = pass.bundle.into_replay_bytes();
        let prefix = worker.snapshot_prefix();
        worker
            .journal
            .save(&[&prefix, &[RESPONSE], &token.to_le_bytes(), &bytes], false)?;
        self.chain.advance(self.chain.steps_taken(), token);
        self.input.clear();
        self.input.push(token);
        self.poisoned = false;
        worker.phase = Phase::AwaitingPayment(token);
        Ok((token, bytes))
    }
}

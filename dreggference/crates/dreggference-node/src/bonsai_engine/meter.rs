//! One funded Pool5 channel per generation. A worker supplies a commitment
//! before learning the challenge, then returns one serialized Bonsai pass.
//! The client holds the payer and independently replays with local weights.

mod journal;
mod policy;
use dreggference_wire::tab_voucher::TAB_TICK_WIRE_BYTES as FRAME;
use journal::Journal;
pub use policy::{InferenceCall, InferencePolicy};
use std::path::Path;

use super::{
    engine_err, stapled_prompt_digest_for_tokens, BonsaiRunConfig, InferenceError,
    Pool5PayWordChannelTerms, SeedSource, StapledReplayModel, StapledReplayVerifier, TabTickFrame,
    TabTickSession,
};
pub use bonsai_model::four_russians_sumcheck::VrfServerCommitment;
use dreggference_wire::{pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS, receipt::sha256};

pub struct InferenceMeter<'a> {
    replay: StapledReplayVerifier<'a>,
    channel: TabTickSession,
    outbox: Journal,
    failed: bool,
    model_plan: [u8; 32],
    temperature_q16: u32,
    pending: Option<(VrfServerCommitment, [u8; 32])>,
}

impl<'a> InferenceMeter<'a> {
    /// Call before funding. Pin the resulting terms in the channel note.
    /// The worker must independently check that note against the funded pool.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        model: &'a StapledReplayModel<'a>,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        scope: [u8; 32],
        max_ticks: u32,
        unit_price: u64,
        expiry: u64,
        worker: [u8; 32],
        buyer: [u8; 32],
        outbox: &Path,
    ) -> Result<Self, InferenceError> {
        // The wire hash chain supports longer runs than the registered
        // settlement circuit. Even a timeout would fail for oversized terms.
        if max_ticks as usize > POOL5_PAYWORD_DEFAULT_MAX_STEPS {
            return Err(engine_err("channel exceeds Pool5 settlement circuit"));
        }
        let replay = StapledReplayVerifier::new(
            model,
            config,
            prompt,
            stapled_prompt_digest_for_tokens(prompt),
        )?;
        let channel = TabTickSession::new_shielded_pool5(
            SeedSource::OsEntropy.draw(b"dreggference/inference/pay-seed"),
            scope,
            max_ticks,
            unit_price,
            expiry,
            worker,
            buyer,
        )?;
        let outbox = Journal::lock(
            outbox,
            b"client",
            &scope,
            &channel.shielded_terms().expect("always Pool5").app_tag(),
        )?;
        outbox.save(&[], true)?;
        let plan = model.model.verifiable_model_plan_digest(
            super::VerifiableTokenMode::ChunkBuf,
            config.chunk_buf_config(),
            config.act_bits,
            (super::ScaleQuantMode::ColMaxNorm7, config.act_bits),
        );
        Ok(Self {
            model_plan: sha256(&[&model.model_commitment(), &plan]),
            outbox,
            failed: false,
            replay,
            channel,
            temperature_q16,
            pending: None,
        })
    }

    pub fn terms(&self) -> &Pool5PayWordChannelTerms {
        self.channel.shielded_terms().expect("always Pool5")
    }

    pub fn released(&self) -> u32 {
        self.channel.released_ticks()
    }

    fn challenge(
        &mut self,
        commit: VrfServerCommitment,
        slot: u64,
    ) -> Result<[u8; 32], InferenceError> {
        if self.failed
            || self.pending.is_some()
            || self.channel.remaining_ticks() == 0
            || slot >= self.terms().expiry_slot
        {
            return Err(engine_err("pending response, exhausted or expired channel"));
        }
        let nonce = sha256(&[
            b"dreggference/inference/challenge/v1",
            &self.terms().app_tag(),
            &self.replay.chain().digest(),
            &SeedSource::OsEntropy.draw(b"dreggference/inference/nonce"),
        ]);
        self.pending = Some((commit, nonce));
        Ok(nonce)
    }

    /// Return only the replayed token and its cumulative payment. A failed
    /// replay may poison the forward state. Stop this generation on error.
    fn accept(
        &mut self,
        response: Vec<u8>,
        slot: u64,
    ) -> Result<(u32, TabTickFrame), InferenceError> {
        if slot >= self.terms().expiry_slot {
            return Err(engine_err("expired channel"));
        }
        let (commit, nonce) = self
            .pending
            .take()
            .ok_or_else(|| engine_err("unsolicited response"))?;
        self.failed = true;
        let digest = sha256(&[&response]);
        let verdict = self
            .replay
            .verify_next_replay_bytes(
                response,
                nonce,
                commit,
                self.released().into(),
                self.temperature_q16,
            )
            .map_err(|e| engine_err(e.to_string()))?;
        let frame = self.channel.release_stapled_verified_tick(&verdict)?;
        let token = verdict.selected_token();
        self.outbox.save(
            &[&digest, &token.to_le_bytes(), &frame.to_wire_bytes()],
            false,
        )?;
        self.failed = false;
        Ok((token, frame))
    }

    /// After a crash, redeliver only the last payment for the exact accepted
    /// response. No payer seed or authority to issue a new tick is persisted.
    pub fn recover_payment(
        path: &Path,
        scope: [u8; 32],
        terms: Pool5PayWordChannelTerms,
        response: &[u8],
    ) -> Result<(u32, TabTickFrame), InferenceError> {
        let journal = Journal::lock(path, b"client", &scope, &terms.app_tag())?;
        Self::read_payment(&journal, scope, terms, response)
    }

    /// Redelivery while the payer is still running. Never consumes a
    /// pending challenge or advances either the replay state or the meter.
    pub fn last_payment(&self, response: &[u8]) -> Result<(u32, TabTickFrame), InferenceError> {
        Self::read_payment(
            &self.outbox,
            self.channel.current_voucher().allowance_id,
            *self.terms(),
            response,
        )
    }

    fn read_payment(
        journal: &Journal,
        scope: [u8; 32],
        terms: Pool5PayWordChannelTerms,
        response: &[u8],
    ) -> Result<(u32, TabTickFrame), InferenceError> {
        let data = journal.read()?;
        if data.len() != 36 + FRAME || data[..32] != sha256(&[response]) {
            return Err(engine_err("no saved payment for this response"));
        }
        let mut verifier = super::ShieldedPayWordVerifier::new(
            terms,
            scope,
            POOL5_PAYWORD_DEFAULT_MAX_STEPS as u32,
        )
        .map_err(|_| engine_err("bad payment terms"))?;
        verifier
            .verify_wire_tick(&data[36..])
            .map_err(|_| engine_err("bad saved payment"))?;
        let token = u32::from_le_bytes(data[32..36].try_into().unwrap());
        let frame =
            TabTickFrame::from_wire_bytes(&data[36..]).map_err(|_| engine_err("bad frame"))?;
        Ok((token, frame))
    }
}

/// Worker-side admission. Supply the unspent leaf commitment from a trusted
/// snapshot, and the worker's own asset, rate and owner. Retain the opening
/// privately for settlement. The latest verified frame alone restores the
/// cumulative amount, even if earlier frames have been discarded.
pub struct WorkerMeter {
    verifier: super::ShieldedPayWordVerifier,
    terms: Pool5PayWordChannelTerms,
    phase: Phase,
    journal: Journal,
}

enum Phase {
    Ready,
    Offered([u8; 32]),
    AwaitingPayment,
    Failed,
}

/// Creation never overwrites a live lease. Restart never creates an empty
/// journal when the authoritative one is missing.
pub enum WorkerJournal<'a> {
    Create(&'a Path),
    Resume(&'a Path),
}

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
        let mut verifier =
            super::ShieldedPayWordVerifier::new(terms, scope, terms.max_ticks as u32)
                .map_err(|e| engine_err(format!("invalid channel: {e:?}")))?;
        let (path, create) = match store {
            WorkerJournal::Create(p) => (p, true),
            WorkerJournal::Resume(p) => (p, false),
        };
        let journal = Journal::lock(path, b"worker", &scope, &terms.app_tag())?;
        let phase = if create {
            journal.save(&[&[0; FRAME]], true)?;
            Phase::Ready
        } else {
            let data = journal.read()?;
            let frame = data
                .get(..FRAME)
                .ok_or_else(|| engine_err("short worker journal"))?;
            if frame != [0; FRAME] {
                verifier
                    .verify_wire_tick(frame)
                    .map_err(|e| engine_err(format!("invalid journal: {e:?}")))?;
            }
            if data.len() == FRAME {
                Phase::Ready
            } else {
                Phase::AwaitingPayment
            }
        };
        Ok(Self {
            verifier,
            terms,
            phase,
            journal,
        })
    }

    /// Repeat delivery without another model pass or another random draw.
    pub fn pending_response(&self) -> Result<Vec<u8>, InferenceError> {
        if !matches!(self.phase, Phase::AwaitingPayment) {
            return Err(engine_err("no pending response"));
        }
        let mut data = self.journal.read()?;
        if data.len() <= FRAME {
            return Err(engine_err("missing pending response"));
        }
        Ok(data.split_off(FRAME))
    }

    pub fn voucher(&self) -> super::TabTickVoucher {
        self.verifier.current_voucher()
    }

    /// Commit before seeing the client challenge. At most one unpaid pass.
    pub fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, InferenceError> {
        if !matches!(self.phase, Phase::Ready)
            || slot >= self.terms.expiry_slot
            || u64::from(self.voucher().tick) >= self.terms.max_ticks
        {
            return Err(engine_err("outstanding pass, expired or exhausted channel"));
        }
        let secret = SeedSource::OsEntropy.draw(b"dreggference/inference/worker-nonce");
        self.phase = Phase::Offered(secret);
        Ok(VrfServerCommitment::commit(&secret))
    }

    /// Run the ordinary stapled prover with the committed nonce. Mark the
    /// step outstanding until the client delivers its next cumulative frame.
    #[allow(clippy::too_many_arguments)]
    pub fn respond<B: super::BonsaiProjectionBackend>(
        &mut self,
        model: &super::BonsaiGgufModel,
        backend: &mut super::StapledBonsaiBackend<B>,
        state: &mut super::BonsaiModelState,
        input: &[u32],
        chain: &super::StapledStepChain,
        temperature_q16: u32,
        challenge: [u8; 32],
    ) -> Result<(u32, Vec<u8>), InferenceError> {
        let Phase::Offered(secret) = self.phase else {
            return Err(engine_err("missing offer"));
        };
        let step = u64::from(self.voucher().tick);
        if chain.steps_taken() != step {
            return Err(engine_err("worker generation diverged from payment"));
        }
        self.phase = Phase::Failed;
        let pass = super::run_stapled_bonsai_pass(
            model,
            backend,
            state,
            input,
            chain,
            temperature_q16,
            challenge,
            VrfServerCommitment::commit(&secret),
            secret,
            step,
            None,
        )?;
        let token = pass.bundle.selected_token;
        let bytes = pass.bundle.into_replay_bytes();
        let v = self.voucher();
        let tip = if v.tick == 0 {
            [0; FRAME]
        } else {
            TabTickFrame {
                tab_id: v.tab_id,
                allowance_id: v.allowance_id,
                tick: v.tick,
                preimage: v.preimage,
            }
            .to_wire_bytes()
        };
        self.journal.save(&[&tip, &bytes], false)?;
        self.phase = Phase::AwaitingPayment;
        Ok((token, bytes))
    }

    /// Returns false for an exact retry of the last acknowledgement. It
    /// cannot clear a newer outstanding response.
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
        if !matches!(self.phase, Phase::AwaitingPayment) || received.tick != v.tick + 1 {
            return Err(engine_err("unexpected payment"));
        }
        let mut next = self.verifier;
        next.verify_wire_tick(frame)
            .map_err(|e| engine_err(format!("invalid payment: {e:?}")))?;
        self.phase = Phase::Failed;
        self.journal.save(&[frame], false)?;
        self.verifier = next;
        self.phase = Phase::Ready;
        Ok(true)
    }
}

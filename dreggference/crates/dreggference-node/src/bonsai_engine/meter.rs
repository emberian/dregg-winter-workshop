//! One funded Pool5 channel per generation. A worker supplies a commitment
//! before learning the challenge, then returns one serialized Bonsai pass.
//! The client holds the payer and independently replays with local weights.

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
        Ok(Self {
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

    pub fn challenge(
        &mut self,
        commit: VrfServerCommitment,
        slot: u64,
    ) -> Result<[u8; 32], InferenceError> {
        if self.pending.is_some()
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
    pub fn accept(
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
        Ok((verdict.selected_token(), frame))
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
}

enum Phase {
    Ready,
    Offered([u8; 32]),
    AwaitingPayment,
    Failed,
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
        last_frame: Option<&[u8]>,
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
        if let Some(frame) = last_frame {
            verifier
                .verify_wire_tick(frame)
                .map_err(|e| engine_err(format!("invalid journal: {e:?}")))?;
        }
        Ok(Self {
            verifier,
            terms,
            phase: Phase::Ready,
        })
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
        self.phase = Phase::AwaitingPayment;
        Ok((pass.bundle.selected_token, pass.bundle.into_replay_bytes()))
    }

    pub fn acknowledge(&mut self, frame: &[u8]) -> Result<(), InferenceError> {
        if !matches!(self.phase, Phase::AwaitingPayment)
            || TabTickFrame::from_wire_bytes(frame)
                .map_err(|_| engine_err("invalid payment frame"))?
                .tick
                != self.voucher().tick + 1
        {
            return Err(engine_err("unexpected payment"));
        }
        self.verifier
            .verify_wire_tick(frame)
            .map_err(|e| engine_err(format!("invalid payment: {e:?}")))?;
        self.phase = Phase::Ready;
        Ok(())
    }
}

//! Restart at a paid step boundary. The upper bound of 16 steps per lease keeps the
//! accepted token prefix small. Rebuild the portable model state locally,
//! never trusting a worker-supplied cache or saving an unused payment word.
mod transfer;

use std::path::Path;
use zeroize::Zeroizing;

use super::super::{
    engine_err, stapled_prompt_digest_for_tokens, BonsaiModelState, BonsaiRunConfig,
    InferenceError, SeedSource, ShieldedPayWordVerifier, StapledReplayModel, StapledReplayVerifier,
    StapledStepChain, TabTickFrame, TabTickSession,
};
use super::{handoff::GenerationHandoff, journal::Journal, replay, VrfServerCommitment};
use dreggference_wire::{
    pool5_payword::{
        payword_chan_domain, Pool5PayWordChannelTerms, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
    receipt::sha256,
    tab_voucher::TAB_TICK_WIRE_BYTES as FRAME,
};

type Digest = [u8; 32];
type Pending = Option<(VrfServerCommitment, Digest)>;

// salt | last response digest | last frame (zero initially) | local tokens LE | optional continuation digest | optional (commit, nonce) | MAC.
// Journal adds its own checksum, also usable for redelivery without custody.
const HEADER: usize = 64 + FRAME;
const MAC: usize = 32;
const ROLE: &[u8] = b"client-v2";

#[derive(Clone)]
struct Checkpoint {
    salt: Digest,
    digest: Digest,
    frame: [u8; FRAME],
    tokens: Vec<u32>,
    continuation: Option<Digest>,
}

impl Checkpoint {
    fn save(
        &self,
        journal: &Journal,
        key: &Digest,
        pending: Pending,
        create: bool,
    ) -> Result<(), InferenceError> {
        let mut body = Vec::with_capacity(HEADER + 4 * self.tokens.len());
        body.extend_from_slice(&self.salt);
        body.extend_from_slice(&self.digest);
        body.extend_from_slice(&self.frame);
        for token in &self.tokens {
            body.extend_from_slice(&token.to_le_bytes());
        }
        if let Some(pin) = self.continuation {
            body.extend_from_slice(&pin);
        }
        if let Some((commit, nonce)) = pending {
            body.extend_from_slice(&commit.0);
            body.extend_from_slice(&nonce);
        }
        let mac = blake3::keyed_hash(key, &body);
        journal.save(&[&body, mac.as_bytes()], create)
    }

    fn decode(data: &[u8], limit: u64) -> Result<(Self, Pending), InferenceError> {
        if !(1..=POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64).contains(&limit)
            || data.len() < HEADER + MAC
        {
            return Err(engine_err("invalid client checkpoint"));
        }
        let frame: [u8; FRAME] = data[64..HEADER].try_into().unwrap();
        let count = if frame == [0; FRAME] {
            0
        } else {
            let frame = TabTickFrame::from_wire_bytes(&frame)
                .map_err(|_| engine_err("bad client checkpoint frame"))?;
            if frame.tick == 0 || u64::from(frame.tick) > limit {
                return Err(engine_err("client checkpoint tick out of range"));
            }
            frame.tick as usize
        };
        let end = HEADER + 4 * count;
        let extra = data
            .get(end..data.len() - MAC)
            .ok_or_else(|| engine_err("short client token history"))?;
        // Exactly one 32-byte grant and/or one 64-byte pending request.
        let (continuation, request) = match extra.len() {
            32 | 96 => (Some(extra[..32].try_into().unwrap()), &extra[32..]),
            _ => (None, extra),
        };
        let pending = match request {
            [] => None,
            pair if pair.len() == 64 && count < limit as usize => Some((
                VrfServerCommitment(pair[..32].try_into().unwrap()),
                pair[32..].try_into().unwrap(),
            )),
            _ => return Err(engine_err("invalid client checkpoint length")),
        };
        let tokens = data[HEADER..end]
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
            .collect();
        Ok((
            Self {
                salt: data[..32].try_into().unwrap(),
                digest: data[32..64].try_into().unwrap(),
                frame,
                tokens,
                continuation,
            },
            pending,
        ))
    }

    fn redeliver(&self, response: &[u8]) -> Result<(u32, TabTickFrame), InferenceError> {
        if self.digest != sha256(&[response]) {
            return Err(engine_err("no saved payment for this response"));
        }
        let frame = TabTickFrame::from_wire_bytes(&self.frame)
            .map_err(|_| engine_err("bad saved payment frame"))?;
        let token = self
            .tokens
            .last()
            .ok_or_else(|| engine_err("no payment yet"))?;
        if frame.tick as usize != self.tokens.len() {
            return Err(engine_err("payment and generation lengths differ"));
        }
        Ok((*token, frame))
    }
}

pub(super) enum Decision {
    Stapled(super::super::StapledVerdict),
    Recomputed(super::signed::Checked),
}
pub struct InferenceMeter<'a> {
    receipt: Option<Box<super::signed::Identity>>,
    /// An open run: the lease every receipt names and the `(client, server)` draw nonces this
    /// buyer fixed for each step.
    open: Option<(Digest, Vec<(Digest, Digest)>)>,
    pub(super) replay: StapledReplayVerifier<'a>,
    pub(super) channel: TabTickSession,
    outbox: Journal,
    checkpoint: Checkpoint,
    inherited: Vec<u32>,
    mac_key: Zeroizing<Digest>,
    failed: bool,
    pub(super) model_plan: Digest,
    pub(super) temperature_q16: u32,
    pub(super) pending: Pending,
}

/// An offline snapshot of one buyer's durable decisions. A MAC protects
/// the contents, while freshness still needs an independent checkpoint.
pub struct IssuedHistory {
    _lock: Journal,
    // An empty checkpoint has no frame from which to recover these IDs.
    tab_id: Digest,
    allowance_id: Digest,
    tip: Checkpoint,
    pending: bool,
}
impl IssuedHistory {
    pub fn authorized(&self) -> u32 {
        self.tip.tokens.len() as u32
    }
    pub fn pending(&self) -> bool {
        self.pending
    }
    /// Read-only check for local inspection. Equal tick counts alone
    /// cannot establish an acknowledgement. The worker must retain the
    /// matching decision or the exact response still awaiting payment.
    /// This does not establish ledger freshness or admit new work.
    pub fn delivery_matches(&self, worker: &super::WorkerMeter) -> bool {
        let tip = worker.voucher();
        if tip.tab_id != self.tab_id
            || tip.allowance_id != self.allowance_id
            || !self.tip.tokens.starts_with(worker.accepted_tokens())
            || tip.tick as usize != worker.accepted_tokens().len()
        {
            return false;
        }
        if self.authorized() == 0 {
            return tip.tick == 0;
        }
        let Ok(frame) = TabTickFrame::from_wire_bytes(&self.tip.frame) else {
            return false;
        };
        if frame.tick != self.authorized()
            || frame.tab_id != tip.tab_id
            || frame.allowance_id != tip.allowance_id
        {
            return false;
        }
        match frame.tick.checked_sub(tip.tick) {
            Some(0) => {
                worker.paid_frame() == Some(frame) && worker.paid_digest() == Some(self.tip.digest)
            }
            Some(1) if !self.pending => worker
                .pending_response()
                .is_ok_and(|bytes| sha256(&[&bytes]) == self.tip.digest),
            _ => false,
        }
    }

    pub fn reconcile(
        &self,
        expected_tick: u32,
        worker: &mut super::WorkerMeter,
    ) -> Result<&[u32], InferenceError> {
        if expected_tick == 0 || expected_tick != self.authorized() {
            return Err(engine_err("unexpected authorized tick"));
        }
        let frame = TabTickFrame::from_wire_bytes(&self.tip.frame)
            .map_err(|_| engine_err("invalid payment"))?;
        worker.reconcile(frame, &self.tip.tokens, self.tip.digest)?;
        Ok(&self.tip.tokens)
    }
}

impl<'a> InferenceMeter<'a> {
    /// The commitment of this meter's own verifier.
    pub(crate) fn model_commitment(&self) -> Digest {
        self.replay.committed.model_commitment()
    }

    /// Authenticated serving session, pinned for this meter's lifetime.
    /// Only a verifier opened by the owner of a registration can accept
    /// signed replay. That owner's caller compares the plan with its pin.
    pub(crate) fn set_receipt(
        &mut self,
        identity: Option<super::signed::Identity>,
    ) -> Result<(), InferenceError> {
        if self.receipt.is_some() && self.receipt.as_deref() != identity.as_ref() {
            return Err(engine_err("changed receipt authority"));
        }
        if let Some(pin) = identity {
            if self.replay.committed.registered.is_none() || !self.inherited.is_empty() {
                return Err(engine_err(
                    "signed replay requires a registered single-operator order",
                ));
            }
            self.receipt = Some(Box::new(pin));
        }
        Ok(())
    }
    /// Buy this order as an open run: every receipt names `lease`, and step `i` is drawn with
    /// the buyer's nonces `draws[i] = (client, server)`. Its receipts are read under the operator
    /// key the signed-replay session pins ([`Self::set_receipt`]) and the run's lease; a response
    /// without that session is refused. Setting the same run again changes nothing.
    pub(crate) fn set_open_run(
        &mut self,
        lease: Digest,
        draws: Vec<(Digest, Digest)>,
    ) -> Result<(), InferenceError> {
        if draws.is_empty() || self.open.as_ref().is_some_and(|o| *o != (lease, draws.clone())) {
            return Err(engine_err("an open run needs one draw per step and cannot change"));
        }
        self.open = Some((lease, draws));
        Ok(())
    }

    /// Call before funding. Retain the high-entropy custody secret separately
    /// from this journal. Every opening generates a fresh per-lease salt.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        model: &'a StapledReplayModel<'a>,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        scope: Digest,
        max_ticks: u32,
        unit_price: u64,
        expiry: u64,
        worker: Digest,
        buyer: Digest,
        outbox: &Path,
        custody: &Digest,
    ) -> Result<Self, InferenceError> {
        let checkpoint = Checkpoint {
            salt: SeedSource::OsEntropy.draw(b"dreggference/inference/lease"),
            digest: [0; 32],
            frame: [0; FRAME],
            tokens: Vec::new(),
            continuation: None,
        };
        let (replay, channel, model_plan, mac_key) = Self::initialize(
            model,
            config,
            prompt,
            temperature_q16,
            scope,
            max_ticks.into(),
            unit_price,
            expiry,
            worker,
            buyer,
            custody,
            &checkpoint.salt,
        )?;
        let outbox = Journal::lock(
            outbox,
            ROLE,
            &scope,
            &channel.shielded_terms().unwrap().app_tag(),
        )?;
        checkpoint.save(&outbox, &mac_key, None, true)?;
        Ok(Self {
            model_plan,
            outbox,
            mac_key,
            checkpoint,
            inherited: Vec::new(),
            replay,
            channel,
            temperature_q16,
            failed: false,
            receipt: None,
            open: None,
            pending: None,
        })
    }

    /// The expected tick and response digest must come from an independent
    /// trusted frontier. A valid MAC alone cannot detect an older snapshot.
    /// Resume only an unspent lease. If an outstanding request exists,
    /// pin its exact nonce from the live controller to prevent re-rolling.
    #[allow(clippy::too_many_arguments)]
    pub fn resume(
        model: &'a StapledReplayModel<'a>,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        outbox: &Path,
        custody: &Digest,
        expected_tick: u32,
        expected_digest: Digest,
        expected_pending: Option<Digest>,
    ) -> Result<Self, InferenceError> {
        Self::resume_with_prefix(
            model,
            config,
            prompt,
            temperature_q16,
            scope,
            terms,
            outbox,
            custody,
            expected_tick,
            expected_digest,
            expected_pending,
            None,
        )
    }

    /// Reopen a successor lease. Supply the same independently authenticated
    /// packet as at the handoff. The expected tick remains lease-local.
    #[allow(clippy::too_many_arguments)]
    pub fn resume_handoff(
        model: &'a StapledReplayModel<'a>,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        outbox: &Path,
        custody: &Digest,
        expected_tick: u32,
        expected_digest: Digest,
        expected_pending: Option<Digest>,
        handoff: &GenerationHandoff,
    ) -> Result<Self, InferenceError> {
        Self::resume_with_prefix(
            model,
            config,
            prompt,
            temperature_q16,
            scope,
            terms,
            outbox,
            custody,
            expected_tick,
            expected_digest,
            expected_pending,
            Some(handoff),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn resume_with_prefix(
        model: &'a StapledReplayModel<'a>,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        outbox: &Path,
        custody: &Digest,
        expected_tick: u32,
        expected_digest: Digest,
        expected_pending: Option<Digest>,
        handoff: Option<&GenerationHandoff>,
    ) -> Result<Self, InferenceError> {
        let outbox = Journal::lock(outbox, ROLE, &scope, &terms.app_tag())?;
        let data = outbox.read()?;
        let (checkpoint, pending) = Checkpoint::decode(&data, terms.max_ticks)?;
        let (mut replay, mut channel, model_plan, mac_key) = Self::initialize(
            model,
            config,
            prompt,
            temperature_q16,
            scope,
            terms.max_ticks,
            terms.unit_price,
            terms.expiry_slot,
            terms.payee_owner_root,
            terms.payer_refund_owner_root,
            custody,
            &checkpoint.salt,
        )?;
        let (body, tag) = data.split_at(data.len() - MAC);
        if blake3::keyed_hash(&mac_key, body) != blake3::Hash::from_bytes(tag.try_into().unwrap())
            || channel.shielded_terms() != Some(&terms)
            || checkpoint.continuation != handoff.map(GenerationHandoff::digest)
            || expected_tick as usize != checkpoint.tokens.len()
            || expected_digest != checkpoint.digest
            || expected_pending != pending.map(|(_, nonce)| nonce)
        {
            return Err(engine_err(
                "client history, lease or expected frontier mismatch",
            ));
        }

        // Reconstruct the private cursor in isolation. Never send, publish or
        // save any frame during recovery. Only return a fully consistent pair.
        let mut tip = [0; FRAME];
        for _ in &checkpoint.tokens {
            tip = channel.issue_and_verify_next_tick()?.to_wire_bytes();
        }
        if checkpoint.frame != tip {
            return Err(engine_err(
                "restored payment does not match accepted prefix",
            ));
        }
        let inherited = if let Some(h) = handoff {
            if !h.targets(&terms, scope)
                || !h.matches_job(model_plan, replay.chain().prompt_digest(), temperature_q16)
            {
                return Err(engine_err("wrong successor or inherited job"));
            }
            h.tokens().to_vec()
        } else {
            Vec::new()
        };
        if !checkpoint.tokens.is_empty() || !inherited.is_empty() {
            let history = [inherited.as_slice(), &checkpoint.tokens].concat();
            (replay.state, replay.pending_input, replay.chain) =
                replay::rebuild(model, config, prompt, &history)?;
        }
        Ok(Self {
            model_plan,
            outbox,
            mac_key,
            checkpoint,
            inherited,
            replay,
            channel,
            temperature_q16,
            failed: false,
            receipt: None,
            open: None,
            pending,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn initialize(
        model: &'a StapledReplayModel<'a>,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        scope: Digest,
        max_ticks: u64,
        unit_price: u64,
        expiry: u64,
        worker: Digest,
        buyer: Digest,
        custody: &Digest,
        salt: &Digest,
    ) -> Result<
        (
            StapledReplayVerifier<'a>,
            TabTickSession,
            Digest,
            Zeroizing<Digest>,
        ),
        InferenceError,
    > {
        if !(1..=POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64).contains(&max_ticks) {
            return Err(engine_err("channel exceeds Pool5 settlement circuit"));
        }
        if custody == &[0; 32] {
            return Err(engine_err("missing client custody"));
        }
        if prompt
            .iter()
            .any(|&t| t as usize >= model.model.config.vocab_size)
        {
            return Err(engine_err("prompt token exceeds model vocabulary"));
        }
        let prompt_digest = stapled_prompt_digest_for_tokens(prompt);
        let replay = StapledReplayVerifier::new(model, config, prompt, prompt_digest)?;
        let model_plan = replay::model_plan(model, config);
        let domain = payword_chan_domain(max_ticks, unit_price, expiry, &worker, &buyer);
        let (pay_seed, mac_key) = Self::job_keys(
            custody,
            salt,
            scope,
            domain,
            model_plan,
            prompt_digest,
            temperature_q16,
        );
        let channel = TabTickSession::new_shielded_pool5(
            *pay_seed,
            scope,
            max_ticks as u32,
            unit_price,
            expiry,
            worker,
            buyer,
        )?;
        Ok((replay, channel, model_plan, mac_key))
    }

    fn job_keys(
        custody: &Digest,
        salt: &Digest,
        scope: Digest,
        domain: Digest,
        model_plan: Digest,
        prompt_digest: Digest,
        temperature_q16: u32,
    ) -> (Zeroizing<Digest>, Zeroizing<Digest>) {
        // A fully exhausted PayWord chain discloses its last preimage. This
        // must never authorize another lease or authenticate a checkpoint.
        let mut keys = blake3::Hasher::new_keyed(custody);
        keys.update(b"DRGPAYW/client-keys/v1")
            .update(salt)
            .update(&scope)
            .update(&domain)
            .update(&model_plan)
            .update(&prompt_digest)
            .update(&temperature_q16.to_le_bytes());
        let mut material = keys.finalize_xof();
        let mut pay_seed = Zeroizing::new([0; 32]);
        let mut mac_key = Zeroizing::new([0; 32]);
        material.fill(&mut *pay_seed);
        material.fill(&mut *mac_key);
        (pay_seed, mac_key)
    }

    /// A new controller snapshot must be reopenable under the payer's
    /// existing custody. Check before advancing either state machine.
    pub(crate) fn matches_custody(&self, custody: &Digest) -> bool {
        let (_, key) = Self::job_keys(
            custody,
            &self.checkpoint.salt,
            self.channel.current_voucher().allowance_id,
            self.terms().chan_domain(),
            self.model_plan,
            self.chain().prompt_digest(),
            self.temperature_q16,
        );
        blake3::Hash::from_bytes(*key) == blake3::Hash::from_bytes(*self.mac_key)
    }

    /// Read authenticated local history without loading the model or creating
    /// authority for another request. Retain the journal lock until done.
    pub fn issued_history(
        path: &Path,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        model_plan: Digest,
        prompt: &[u32],
        temperature_q16: u32,
        custody: &Digest,
    ) -> Result<IssuedHistory, InferenceError> {
        let verified = Self::locked_snapshot(
            path,
            scope,
            terms,
            model_plan,
            prompt,
            temperature_q16,
            custody,
        )?;
        if verified.tip.continuation.is_some() {
            return Err(engine_err("unconfirmed buyer checkpoint"));
        }
        Ok(IssuedHistory {
            _lock: verified.journal,
            tab_id: terms.app_tag(),
            allowance_id: scope,
            tip: verified.tip,
            pending: verified.pending.is_some(),
        })
    }

    /// Open the exact client context while retaining its exclusive lock.
    /// Reconciliation checks existing authority without issuing any preimages.
    fn locked_snapshot(
        path: &Path,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        model_plan: Digest,
        prompt: &[u32],
        temperature_q16: u32,
        custody: &Digest,
    ) -> Result<transfer::LockedSnapshot, InferenceError> {
        if *custody == [0; 32] {
            return Err(engine_err("missing client custody"));
        }
        let journal = Journal::lock(path, ROLE, &scope, &terms.app_tag())?;
        let data = journal.read()?;
        let (tip, pending) = Checkpoint::decode(&data, terms.max_ticks)?;
        let (seed, key) = Self::job_keys(
            custody,
            &tip.salt,
            scope,
            terms.chan_domain(),
            model_plan,
            stapled_prompt_digest_for_tokens(prompt),
            temperature_q16,
        );
        let (body, tag) = data.split_at(data.len() - MAC);
        if blake3::keyed_hash(&key, body) != blake3::Hash::from_bytes(tag.try_into().unwrap())
            || Pool5PayWordChannelTerms::open_from_seed(
                &seed,
                terms.max_ticks,
                terms.unit_price,
                terms.expiry_slot,
                terms.payee_owner_root,
                terms.payer_refund_owner_root,
            )
            .map_err(|_| engine_err("invalid recovery terms"))?
                != terms
        {
            return Err(engine_err("unconfirmed buyer checkpoint"));
        }
        if !tip.tokens.is_empty() {
            let mut verifier = ShieldedPayWordVerifier::new(terms, scope, terms.max_ticks as u32)
                .map_err(|_| engine_err("bad recovery terms"))?;
            verifier
                .verify_wire_tick(&tip.frame)
                .map_err(|_| engine_err("invalid saved payment"))?;
        }
        Ok(transfer::LockedSnapshot {
            journal,
            tip,
            pending,
            key,
        })
    }

    pub fn plan_digest(&self) -> Digest {
        self.model_plan
    }

    pub fn handoff_digest(&self) -> Option<Digest> {
        self.checkpoint.continuation
    }

    pub fn inherited_tokens(&self) -> &[u32] {
        &self.inherited
    }

    pub(super) fn transfer_into(
        mut self,
        target: &mut InferenceMeter<'_>,
        packet: GenerationHandoff,
    ) -> Result<GenerationHandoff, InferenceError> {
        // Tombstone the donor. The new link targets only the successor,
        // so neither a plain resume nor a resume with this grant can spend
        // another donor tick. Its last payment is still redeliverable.
        let pin = Some(packet.digest());
        self.checkpoint.continuation = pin;
        self.checkpoint
            .save(&self.outbox, &self.mac_key, None, false)?;
        target.failed = true;
        target.checkpoint.continuation = pin;
        target
            .checkpoint
            .save(&target.outbox, &target.mac_key, None, false)?;
        target.inherited = packet.tokens().to_vec();
        target.replay.state = self.replay.state;
        target.replay.pending_input = self.replay.pending_input;
        target.replay.chain = self.replay.chain;
        target.failed = false;
        Ok(packet)
    }

    pub fn terms(&self) -> &Pool5PayWordChannelTerms {
        self.channel.shielded_terms().expect("always Pool5")
    }

    pub fn released(&self) -> u32 {
        self.checkpoint.tokens.len() as u32
    }

    pub fn tokens(&self) -> &[u32] {
        &self.checkpoint.tokens
    }
    /// Redeliver the last durable payment without requiring the proof body.
    /// This never advances the cursor and never issues a new preimage.
    pub(crate) fn issued_frame(&self) -> Option<TabTickFrame> {
        let frame = TabTickFrame::from_wire_bytes(&self.checkpoint.frame).ok()?;
        (frame.tick > 0 && frame.tick == self.released()).then_some(frame)
    }

    pub fn last_response_digest(&self) -> Digest {
        self.checkpoint.digest
    }
    pub fn state(&self) -> &BonsaiModelState {
        &self.replay.state
    }
    pub fn chain(&self) -> &StapledStepChain {
        self.replay.chain()
    }

    pub(super) fn challenge(
        &mut self,
        commit: VrfServerCommitment,
        slot: u64,
    ) -> Result<[u8; 32], InferenceError> {
        if self.failed
            || self.pending.is_some()
            || self.channel.remaining_ticks() == 0
            || self.chain().steps_taken() >= super::handoff::MAX_GENERATION_STEPS as u64
            || slot >= self.terms().expiry_slot
        {
            return Err(engine_err("pending response, exhausted or expired channel"));
        }
        let nonce = match &self.open {
            // In an open run both nonces of a step are the buyer's: the worker must have
            // committed to the server nonce the buyer fixed.
            Some((_, draws)) => {
                let step = usize::try_from(self.chain().steps_taken())
                    .map_err(|_| engine_err("step bound exceeded"))?;
                let (client, server) = *draws
                    .get(step)
                    .ok_or_else(|| engine_err("open run has no draw for this step"))?;
                if commit != VrfServerCommitment::commit(&server) {
                    return Err(engine_err(
                        "worker committed to another server nonce than the open run fixed",
                    ));
                }
                client
            }
            None => sha256(&[
                b"dreggference/inference/challenge/v1",
                &self.terms().app_tag(),
                &self.replay.chain().digest(),
                &SeedSource::OsEntropy.draw(b"dreggference/inference/nonce"),
            ]),
        };
        self.pending = Some((commit, nonce));
        Ok(nonce)
    }

    /// Finish an authenticated, pinned request on the prior decision.
    /// Never generate a nonce or replace a different outstanding challenge.
    pub(crate) fn commit_admission(
        &mut self,
        offer: VrfServerCommitment,
        nonce: Digest,
    ) -> Result<(), InferenceError> {
        if self.failed
            || self.channel.remaining_ticks() == 0
            || self.pending.is_some_and(|p| p != (offer, nonce))
        {
            return Err(engine_err("cannot replace an inference challenge"));
        }
        self.pending = Some((offer, nonce));
        self.save_pending()
    }

    pub(crate) fn restore_admission(
        &mut self,
        offer: VrfServerCommitment,
        nonce: Digest,
    ) -> Result<(), InferenceError> {
        if self.pending == Some((offer, nonce)) {
            return Ok(());
        }
        self.commit_admission(offer, nonce)
    }

    /// Save the challenge before the controller exposes it. In case of a
    /// failed sync the caller must reopen against the authoritative frontier.
    pub(super) fn save_pending(&mut self) -> Result<(), InferenceError> {
        if self.failed || self.pending.is_none() {
            return Err(engine_err("no challenge to persist"));
        }
        self.failed = true;
        self.checkpoint
            .save(&self.outbox, &self.mac_key, self.pending, false)?;
        self.failed = false;
        Ok(())
    }

    /// Replay may mutate the forward state. Leave the durable snapshot at
    /// the pending challenge until the controller has accepted the result.
    pub(super) fn verify_response(
        &mut self,
        response: Vec<u8>,
        slot: u64,
    ) -> Result<Decision, InferenceError> {
        if self.failed || slot >= self.terms().expiry_slot {
            return Err(engine_err("failed or expired channel"));
        }
        let (commit, nonce) = self
            .pending
            .take()
            .ok_or_else(|| engine_err("unsolicited response"))?;
        self.failed = true;
        let global_step = self.chain().steps_taken();
        if self.open.is_some() && self.receipt.is_none() {
            return Err(engine_err("an open run is signed replay: no operator key is pinned"));
        }
        if let Some(identity) = &self.receipt {
            // An open run's receipts name the run's lease, not the order's.
            let identity = match &self.open {
                Some((lease, _)) => (identity.0, *lease),
                None => **identity,
            };
            return super::signed::verify(
                &mut self.replay,
                &identity,
                self.model_plan,
                self.temperature_q16,
                nonce,
                commit,
                response,
            )
            .map(Decision::Recomputed);
        }
        self.replay
            .verify_next_replay_bytes(response, nonce, commit, global_step, self.temperature_q16)
            .map(Decision::Stapled)
            .map_err(|e| engine_err(e.to_string()))
    }

    /// The only payment write. If it fails, recover from the last complete
    /// snapshot and the authoritative callback, never this advanced cursor.
    pub(super) fn pay_confirmed(
        &mut self,
        verdict: Decision,
        digest: Digest,
    ) -> Result<(u32, TabTickFrame), InferenceError> {
        let position = self.inherited.len() as u64 + u64::from(self.released());
        let (token, frame) = match verdict {
            Decision::Stapled(v) if self.receipt.is_none() && v.step_index() == position => (
                v.selected_token(),
                self.channel.release_stapled_verified_tick(&v)?,
            ),
            Decision::Recomputed(v)
                if self.receipt.is_some()
                    && v.payment().0 == position
                    && sha256(&[&v.bytes]) == digest =>
            {
                self.outbox.retain_receipt(position, &v.bytes)?;
                (v.payment().1, self.channel.issue_and_verify_next_tick()?)
            }
            _ => {
                return Err(engine_err(
                    "payment cursor or profile differs from verified step",
                ))
            }
        };
        let mut next = self.checkpoint.clone();
        next.digest = digest;
        next.frame = frame.to_wire_bytes();
        next.tokens.push(token);
        next.save(&self.outbox, &self.mac_key, None, false)?;
        self.checkpoint = next;
        self.failed = false;
        Ok((token, frame))
    }

    /// Redelivery only. This checks the chain word and matching response
    /// against trusted local storage. Only resume authenticates the history
    /// under external custody and checks an independently pinned frontier.
    pub fn recover_payment(
        path: &Path,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        response: &[u8],
    ) -> Result<(u32, TabTickFrame), InferenceError> {
        Self::saved_payment(path, scope, terms)?.redeliver(response)
    }

    /// Re-send the last already issued frame if the worker lost its copy.
    /// Supply the latest tick and digest from the authoritative controller.
    /// This never advances the chain and grants no settlement authority.
    pub fn recover_confirmed_frame(
        path: &Path,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
        tick: u32,
        digest: Digest,
    ) -> Result<TabTickFrame, InferenceError> {
        let checkpoint = Self::saved_payment(path, scope, terms)?;
        let frame = TabTickFrame::from_wire_bytes(&checkpoint.frame)
            .map_err(|_| engine_err("bad payment frame"))?;
        // Decode already sizes the token history from the wire tick. Check
        // the exported frame directly against the independent receipt too.
        if frame.tick != tick
            || checkpoint.digest != digest
            || checkpoint.tokens.len() != tick as usize
        {
            return Err(engine_err("payment does not match controller receipt"));
        }
        Ok(frame)
    }

    fn saved_payment(
        path: &Path,
        scope: Digest,
        terms: Pool5PayWordChannelTerms,
    ) -> Result<Checkpoint, InferenceError> {
        let journal = Journal::lock(path, ROLE, &scope, &terms.app_tag())?;
        let (checkpoint, _) = Checkpoint::decode(&journal.read()?, terms.max_ticks)?;
        let mut verifier = ShieldedPayWordVerifier::new(terms, scope, terms.max_ticks as u32)
            .map_err(|_| engine_err("bad payment terms"))?;
        verifier
            .verify_wire_tick(&checkpoint.frame)
            .map_err(|_| engine_err("bad saved payment"))?;
        Ok(checkpoint)
    }

    /// Live retries use only the last durably accepted payment.
    pub fn last_payment(&self, response: &[u8]) -> Result<(u32, TabTickFrame), InferenceError> {
        self.checkpoint.redeliver(response)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_delivery_still_requires_the_matching_tab_and_scope() {
        use super::super::{WorkerJournal, WorkerMeter};
        use crate::bonsai_engine::fixtures::synth_bonsai_model;

        let dir = tempfile::tempdir().unwrap();
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let model = StapledReplayModel::commit(&model).unwrap();
        let config = BonsaiRunConfig::default();
        let prompt = [1, 2];
        let custody = [11; 32];
        let scope = [12; 32];
        let buyer = |name: &str| {
            let path = dir.path().join(name);
            let meter = InferenceMeter::new(
                &model, &config, &prompt, 65536, scope, 2, 1, 500, [4; 32], [5; 32], &path,
                &custody,
            )
            .unwrap();
            let terms = *meter.terms();
            let plan = meter.plan_digest();
            drop(meter);
            let history =
                InferenceMeter::issued_history(&path, scope, terms, plan, &prompt, 65536, &custody)
                    .unwrap();
            assert_eq!(history.authorized(), 0);
            (history, terms)
        };
        let worker = |name: &str, terms: Pool5PayWordChannelTerms, allowance| {
            let path = dir.path().join(name);
            let leaf = terms
                .channel_note([7; 32], 2, &[8; 32], [9; 24])
                .commitment();
            WorkerMeter::open(
                allowance,
                leaf,
                [7; 32],
                [4; 32],
                1,
                terms,
                &[8; 32],
                [9; 24],
                WorkerJournal::Create(&path),
            )
            .unwrap()
        };
        // Fresh buyer journals have distinct salts even for the same job.
        let (a, terms_a) = buyer("buyer-a");
        let (b, terms_b) = buyer("buyer-b");
        let wa = worker("worker-a", terms_a, scope);
        let wb = worker("worker-b", terms_b, scope);
        let wrong_scope = worker("wrong-scope", terms_a, [13; 32]);
        assert!(a.delivery_matches(&wa));
        assert!(b.delivery_matches(&wb));
        assert!(!a.delivery_matches(&wb));
        assert!(!b.delivery_matches(&wa));
        assert!(!a.delivery_matches(&wrong_scope));
    }

    #[test]
    fn registered_client_recovery_pack_cost_and_parity() {
        use super::super::RegisteredWorkerCache;
        use crate::bonsai_engine::fixtures::synth_bonsai_model;
        use std::time::Instant;

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("client");
        let rows = dir.path().join("rows");
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let cfg = BonsaiRunConfig {
            chunk_w: 8,
            ..Default::default()
        };
        let count = model.worker_weights(false, true).len();
        let root = replay::prepare_worker(&model, &cfg).unwrap().2;
        let owner = RegisteredWorkerCache::new(model, cfg.clone(), root);
        // Create the buyer before any worker is online.
        let registered = owner.verifier(count).unwrap();
        let prompt = [1];
        let scope = [31; 32];
        let custody = [32; 32];
        let digest = [33; 32];
        let terms = {
            let mut client = InferenceMeter::new(
                &registered,
                &cfg,
                &prompt,
                65536,
                scope,
                16,
                1,
                500,
                [34; 32],
                [35; 32],
                &path,
                &custody,
            )
            .unwrap();
            // Isolate recovery. Seed a synthetic accepted history with a
            // real authenticated journal, payment cursor and final frame.
            for token in 2..=17 {
                let frame = client.channel.issue_and_verify_next_tick().unwrap();
                client.checkpoint.frame = frame.to_wire_bytes();
                client.checkpoint.tokens.push(token);
            }
            client.checkpoint.digest = digest;
            client
                .checkpoint
                .save(&client.outbox, &client.mac_key, None, false)
                .unwrap();
            *client.terms()
        };
        let before = std::fs::read(&path).unwrap();
        let resume = |label: &str, expected_packs| {
            let mut samples = [std::time::Duration::ZERO; 3];
            let mut result = None;
            for sample in &mut samples {
                replay::LOCAL_PACKS.set(0);
                let start = Instant::now();
                let meter = InferenceMeter::resume(
                    &registered,
                    &cfg,
                    &prompt,
                    65536,
                    scope,
                    terms,
                    &path,
                    &custody,
                    16,
                    digest,
                    None,
                )
                .unwrap();
                *sample = start.elapsed();
                assert_eq!(replay::LOCAL_PACKS.get(), expected_packs);
                assert_eq!(meter.released(), 16);
                assert_eq!(meter.replay.pending_input, [17]);
                result = Some((meter.state().clone(), meter.chain().digest()));
            }
            samples.sort();
            eprintln!(
                "registered client recovery {label} packs={expected_packs} median={:?}",
                samples[1]
            );
            result.unwrap()
        };
        // Two eight-row windows through all trunk matrices, never LM head.
        let cold = resume("verifier-only", 2 * (count - 1));
        assert!(!rows.exists());
        assert!(owner.ready_weights().is_none());
        owner.prepare(&rows).unwrap();
        let warm = resume("local worker ready", 0);
        assert!(cold.0.state_bit_eq(&warm.0, false));
        assert_eq!(cold.1, warm.1);
        assert_eq!(std::fs::read(&path).unwrap(), before);
    }

    #[test]
    fn client_resume_rejects_rechecksummed_history_at_exhaustion() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("client");
        let model = crate::bonsai_engine::fixtures::synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let model = StapledReplayModel::commit(&model).unwrap();
        let cfg = BonsaiRunConfig::default();
        let prompt = [1, 2];
        let scope = [0x31; 32];
        let custody = [0x32; 32];
        let digest = [0x33; 32];
        let terms = {
            let mut client = InferenceMeter::new(
                &model, &cfg, &prompt, 65536, scope, 2, 1, 500, [0x34; 32], [0x35; 32], &path,
                &custody,
            )
            .unwrap();
            // Fabricate only the prior acceptance history. Use the real
            // cursor to make the final frame verifiable even after tampering.
            client.channel.issue_and_verify_next_tick().unwrap();
            let frame = client.channel.issue_and_verify_next_tick().unwrap();
            assert_eq!(frame.tick, 2);
            assert_ne!(frame.preimage, custody);
            assert_ne!(frame.preimage, *client.mac_key);
            client.checkpoint.digest = digest;
            client.checkpoint.tokens = vec![3, 4];
            client.checkpoint.frame = frame.to_wire_bytes();
            client
                .checkpoint
                .save(&client.outbox, &client.mac_key, None, false)
                .unwrap();
            *client.terms()
        };
        let recover =
            |tick| InferenceMeter::recover_confirmed_frame(&path, scope, terms, tick, digest);
        assert_eq!(recover(2).unwrap().tick, 2);
        assert!(recover(1).is_err());
        // Keep the genuine tick-2 frame but delete one token. The public
        // checksum must be valid so the decoder sees the truncated history.
        let original = {
            let journal = Journal::lock(&path, ROLE, &scope, &terms.app_tag()).unwrap();
            let data = journal.read().unwrap();
            journal
                .save(&[&data[..HEADER], &data[HEADER + 4..]], false)
                .unwrap();
            let short = journal.read().unwrap();
            assert_eq!(short.len(), HEADER + 4 + MAC);
            assert!(Checkpoint::decode(&short, terms.max_ticks).is_err());
            data
        };
        assert!(recover(1).is_err());
        assert!(recover(2).is_err());
        Journal::lock(&path, ROLE, &scope, &terms.app_tag())
            .unwrap()
            .save(&[&original], false)
            .unwrap();
        assert_eq!(recover(2).unwrap().tick, 2);
        let resume = || {
            InferenceMeter::resume(
                &model, &cfg, &prompt, 65536, scope, terms, &path, &custody, 2, digest, None,
            )
        };
        {
            let client = resume().unwrap();
            assert_eq!(client.tokens(), &[3, 4]);
            let mut data = client.outbox.read().unwrap();
            // Keep the final token, tick, payword and response digest intact.
            // Rewrite an earlier token and regenerate the public checksum.
            data[HEADER] ^= 1;
            client.outbox.save(&[&data], false).unwrap();
            let rechecked = client.outbox.read().unwrap();
            let (altered, _) = Checkpoint::decode(&rechecked, terms.max_ticks).unwrap();
            assert_eq!(altered.tokens, [2, 4]);
        }
        assert!(resume().is_err());
    }
}

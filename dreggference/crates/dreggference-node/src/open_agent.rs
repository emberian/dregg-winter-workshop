// SPDX-License-Identifier: AGPL-3.0-or-later
//! Open-weights cognition for a `CommonsMind` agent: the worker that thinks,
//! the host that reads its receipts, and the keeper step between them.
//!
//! A thought is bought the way a signed-replay order is, with every choice
//! taken away from the seller. The prompt is the agent's own tokens
//! (constitution, cortex, sealed mail). The temperature and the weights are
//! the constitution's. Both draw nonces of each step come from the beacon
//! seed. The worker signs one `DRGRPL01` receipt per token, each carrying
//! the episode's lease, and the keeper step binds those tokens into the
//! agent's next cortex.
//!
//! Who recomputes: any [`OpenHost`] that holds the weights, which a keeper
//! should before it stakes a step on a worker's receipts. A host without
//! them still checks that the bonded worker signed this thought for this
//! episode and nothing else ([`OpenHost::weights`] is `None`). It learns
//! nothing about whether the weights give those tokens. That is what any
//! holder of the weights can settle later from the retained step alone,
//! because a receipt that differs from its recomputation was signed by the
//! worker. Taking that receipt to the bond court is not built here.
//!
//! A thought can instead be proved. [`OpenAgent::keeper_step_proved`] runs
//! the constitution's integer model (`dsig_hypergraph::clear_infer`) on the
//! same prompt under the beacon seed's draws and attaches one certificate
//! that the model samples exactly that thought. A host holding the model
//! file ([`ProvedHost`]) accepts the step on the certificate: no worker, no
//! bond, no recomputation. Signed replay stays the fast path and is not a
//! proof.
//!
//! Where a signed thought comes from is a [`Thinker`]: a worker in process
//! ([`OpenWorker`]), or the market ([`BoughtThought`]). To buy, the agent
//! places [`OpenAgent::open_run`] as an ordinary market order (signed offer,
//! registry, the operator's route) under its spending grant from its buyer;
//! the operator serves it as an open run (`paid_service::market_rpc::OpenRun`)
//! and the order's receipts are the thought's.
//!
//! The agent pays from its keyless vault. An accepted self-scheduled step
//! hands its keeper a slice of the epoch's [`AuthGrant`] and opens the
//! step's pay channel to the worker. The keeper holds the channel's PayWord
//! seed and releases a tick per token it has recomputed.
//!
//! An episode's thought also decides the agent's tool calls ([`tool_episode`],
//! `PanZk.ToolCall.Episode`): each token that indexes an intent of the agent's pinned plan is
//! one call to a web2 service under the agent's own tool grant (the spec pins the plan's digest), made through the tool desk
//! ([`crate::tool_desk::ToolDesk::episode`]) and checked by a receiver of the accepted step
//! ([`crate::tool_desk::witness::verify_episode`]).
//!
//! [`AuthGrant`]: panzk_zkvm::bushel_host::AuthGrant
use crate::{
    bonsai_engine::{
        meter::signed::{
            open::{self, OpenRun},
            Pin,
        },
        BonsaiGgufModel,
    },
    receipt_pq::ReceiptPqKey,
};
use dreggference_wire::{
    mldsa44::MLDSA44_PK_LEN,
    tab_voucher::vault::{ChannelTerms, PayChannel, UserVault},
};
use panzk_zkvm::{
    bushel_host::{Digest50, PrincipalId},
    commons_mind::{
        clear_infer, cortex_digest, decide_open_worker, next_cortex, prove_thought,
        CanaryRefutation, CognitionEvidence,
        CommonsMindCognitionVerifier, CommonsMindError, CommonsMindSpec, CommonsMindState,
        CommonsMindTreasuryAdapter, DeprecationClaim, HostInboxAnchor, KeeperStepBundle,
        KeeperStepCheck, OpenPrompt, OpenReceiptFacts, OpenWeightsPin, SealedBeaconWitness,
        WakeupKind,
    },
    prefix_umem::{BlindFrameSpine, PrefixRadixUmem, UmemRegionSlot},
};
use std::collections::BTreeMap;

pub mod keeper;

/// Weights with the plan and commitment their receipts name.
pub struct OpenModel {
    model: BonsaiGgufModel,
    pin: Pin,
}

impl OpenModel {
    /// Packs the weights once to commit to them.
    pub fn new(model: BonsaiGgufModel) -> Result<Self, String> {
        let pin = open::pin_of(&model).map_err(|e| e.to_string())?;
        Ok(Self { model, pin })
    }

    /// The pin a constitution names to think with these weights.
    pub fn pin(
        &self,
        temperature_q16: u32,
        max_thought_tokens: u32,
        cortex_window: u32,
    ) -> OpenWeightsPin {
        OpenWeightsPin {
            plan: self.pin.plan,
            model: self.pin.model,
            temperature_q16,
            max_thought_tokens,
            cortex_window,
        }
    }

    pub fn vocab(&self) -> usize {
        self.model.config.vocab_size
    }

    fn run<'a>(
        &'a self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        seed: &Digest50,
        tokens: &'a [u32],
    ) -> OpenRun<'a> {
        OpenRun {
            model: &self.model,
            pin: self.pin,
            prompt: tokens,
            temperature: spec.open_weights.temperature_q16,
            lease: spec.open_weights_lease(canonical_prompt, seed),
        }
    }
}

/// A worker: weights and the key its bond is registered under.
pub struct OpenWorker<'a> {
    pub weights: &'a OpenModel,
    pub key: &'a ReceiptPqKey,
}

impl OpenWorker<'_> {
    /// Generate `count` tokens from `prompt` for the episode whose canonical
    /// prompt and beacon seed are given, and sign each step.
    pub fn think(
        &self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        seed: &Digest50,
        prompt: &OpenPrompt,
        count: usize,
    ) -> Result<(Vec<u32>, Vec<Vec<u8>>), String> {
        let tokens = prompt.tokens();
        self.weights
            .run(spec, canonical_prompt, seed, &tokens)
            .issue(
                count,
                |step| CommonsMindSpec::open_weights_draw(seed, step),
                self.key,
            )
            .map_err(|e| e.to_string())
    }
}

/// Where a keeper gets a thought: `count` tokens from `prompt` for the episode whose canonical
/// prompt and beacon seed are given, with one signed receipt per token.
pub trait Thinker {
    fn think(
        &self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        seed: &Digest50,
        prompt: &OpenPrompt,
        count: usize,
    ) -> Result<(Vec<u32>, Vec<Vec<u8>>), String>;
}

impl Thinker for OpenWorker<'_> {
    fn think(
        &self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        seed: &Digest50,
        prompt: &OpenPrompt,
        count: usize,
    ) -> Result<(Vec<u32>, Vec<Vec<u8>>), String> {
        OpenWorker::think(self, spec, canonical_prompt, seed, prompt, count)
    }
}

/// A thought bought from the market: the receipts of an order that a market operator served as
/// an open run (`paid_service::market_rpc::OpenRun`), with the lease and draws of
/// [`OpenAgent::open_run`] for this episode, read back from the buyer's order directory. The
/// keeper takes the tokens the receipts sign after checking, under the worker's key, that every
/// receipt names this episode's lease and prompt, its step and both nonces the beacon seed
/// gives; the host then reads and, with weights, recomputes them as it does any thought.
pub struct BoughtThought {
    pub receipts: Vec<Vec<u8>>,
    pub worker: [u8; MLDSA44_PK_LEN],
}

impl Thinker for BoughtThought {
    fn think(
        &self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        seed: &Digest50,
        prompt: &OpenPrompt,
        count: usize,
    ) -> Result<(Vec<u32>, Vec<Vec<u8>>), String> {
        let asked = open::chain_of(&prompt.tokens()).prompt_digest();
        if self.receipts.len() != count {
            return Err(format!("bought {} receipts for a {count}-token thought", self.receipts.len()));
        }
        let lease = spec.open_weights_lease(canonical_prompt, seed);
        let mut thought = Vec::with_capacity(count);
        for (step, bytes) in self.receipts.iter().enumerate() {
            let signed = open::read(bytes, &self.worker).map_err(|e| e.to_string())?;
            let (client, server) = CommonsMindSpec::open_weights_draw(seed, step as u64);
            if signed.lease != lease
                || signed.prompt != asked
                || signed.step != step as u64
                || signed.client_nonce != client
                || signed.server_nonce != server
                || signed.temperature != spec.open_weights.temperature_q16
            {
                return Err(format!("receipt {step} is not this episode's step"));
            }
            thought.push(signed.token);
        }
        Ok((thought, self.receipts.clone()))
    }
}

/// A registered worker: its receipt key and the bond it has posted.
pub type BondedWorker = ([u8; MLDSA44_PK_LEN], u64);

/// The host's reading of open-weights evidence.
pub struct OpenHost<'a> {
    /// Bond id to worker.
    pub workers: &'a BTreeMap<[u8; 32], BondedWorker>,
    /// The weights, when this host recomputes.
    pub weights: Option<&'a OpenModel>,
}

fn rejected(why: impl Into<String>) -> CommonsMindError {
    CommonsMindError::VerifierRejected(why.into())
}

impl CommonsMindCognitionVerifier for OpenHost<'_> {
    fn verify_cognition(
        &self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        evidence: &CognitionEvidence,
    ) -> Result<(), CommonsMindError> {
        let CognitionEvidence::DreggWorkerScanSlash {
            worker_bond_id,
            sealed_beacon,
            prompt,
            thought,
            receipts,
            ..
        } = evidence
        else {
            return Err(rejected("this host reads open-weights evidence only"));
        };
        let worker = self.workers.get(worker_bond_id);
        decide_open_worker(spec, worker.map(|w| w.1))?;
        let (key, _) = worker.ok_or_else(|| rejected("worker is not registered"))?;
        if receipts.len() != thought.len() {
            return Err(rejected("not one receipt per token"));
        }
        let seed = &sealed_beacon.derived_seed;
        let tokens = prompt.tokens();
        let lease = spec.open_weights_lease(canonical_prompt, seed);
        let draw = |step| CommonsMindSpec::open_weights_draw(seed, step);
        let mut chain = open::chain_of(&tokens);
        for (index, (bytes, &token)) in receipts.iter().zip(thought).enumerate() {
            let index = index as u64;
            let facts = match open::read(bytes, key) {
                Ok(signed) => OpenReceiptFacts {
                    index,
                    step: signed.step,
                    temperature_q16: signed.temperature,
                    signature: true,
                    plan: signed.pin.plan == spec.open_weights.plan,
                    model: signed.pin.model == spec.open_weights.model,
                    prompt: signed.prompt == chain.prompt_digest(),
                    lease: signed.lease == lease,
                    chain: signed.chain == chain.digest(),
                    draw: (signed.client_nonce, signed.server_nonce) == draw(index),
                    token: signed.token == token,
                },
                // Nothing a receipt says is read before its signature holds.
                Err(_) => OpenReceiptFacts {
                    index,
                    step: index,
                    temperature_q16: spec.open_weights.temperature_q16,
                    signature: false,
                    plan: false,
                    model: false,
                    prompt: false,
                    lease: false,
                    chain: false,
                    draw: false,
                    token: false,
                },
            };
            facts.decide(spec)?;
            chain.advance(index, token);
        }
        let Some(weights) = self.weights else {
            return Ok(());
        };
        if (weights.pin.plan, weights.pin.model)
            != (spec.open_weights.plan, spec.open_weights.model)
        {
            return Err(rejected("this host's weights are not the constitution's"));
        }
        weights
            .run(spec, canonical_prompt, seed, &tokens)
            .recompute(receipts, key, draw)
            .map_err(|(index, e)| {
                rejected(format!(
                    "replay receipt {index} is not what the weights give: {e}"
                ))
            })?;
        Ok(())
    }

    fn verify_canary(
        &self,
        _spec: &CommonsMindSpec,
        _claim: &DeprecationClaim,
        _canary: &CanaryRefutation,
    ) -> Result<(), CommonsMindError> {
        Err(rejected("an open-weights host has no frontier canary"))
    }
}

/// The floor leaf of an agent whose cortex is `cortex`.
pub fn floor_page(cortex: &[u32], log_words: u8) -> PrefixRadixUmem {
    PrefixRadixUmem::Leaf(UmemRegionSlot::RwTwistPage {
        log_words,
        page_commit: cortex_digest(cortex),
        twist_root: None,
    })
}

/// An agent as its host holds it: the spec, the accepted state, the keyless
/// vault, the tree, and the tokens the constitution digest and the floor
/// page open to. All of it is public.
pub struct OpenAgent {
    pub spec: CommonsMindSpec,
    pub state: CommonsMindState,
    pub vault: UserVault,
    pub tree: PrefixRadixUmem,
    pub constitution: Vec<u32>,
    pub cortex: Vec<u32>,
    pub floor_log_words: u8,
}

/// What the host did when it accepted a step.
pub struct Accepted {
    pub check: KeeperStepCheck,
    /// The channel the step opened to its worker, if it carried terms.
    pub channel: Option<PayChannel>,
    /// What left the vault for the keeper.
    pub keeper_fee: u64,
}

pub use panzk_zkvm::commons_mind::ProvedHost;

/// The tool-call episode of an accepted open-weights keeper step (`PanZk.ToolCall.Episode`) under
/// the agent's plan: the agent, the step's canonical prompt digest and beacon seed, its thought
/// and sealed mail, its epoch (also the era its calls are decided at), and the tool grant's meter
/// `start` before it. `None` unless `plan` is the plan the agent's spec pins
/// ([`CommonsMindSpec::tool_plan`]), and for a step whose cognition is not open-weights.
pub fn tool_episode(
    spec: &CommonsMindSpec,
    plan: &dregg_toolcall::ToolPlan,
    bundle: &KeeperStepBundle,
    start: u64,
) -> Option<dregg_toolcall::Episode> {
    if spec.tool_plan != Some(plan.digest()) {
        return None;
    }
    let (CognitionEvidence::DreggWorkerScanSlash { prompt_digest, sealed_beacon, prompt, thought, .. }
    | CognitionEvidence::OpenWeightsProved { prompt_digest, sealed_beacon, prompt, thought, .. }) =
        &bundle.cognition
    else {
        return None;
    };
    Some(dregg_toolcall::Episode {
        agent: spec.instance_id,
        canonical: *prompt_digest,
        seed: sealed_beacon.derived_seed,
        thought: thought.clone(),
        mail: prompt.mail.clone(),
        epoch: bundle.epoch,
        start,
        era: bundle.epoch,
    })
}

/// What a keeper buys for one episode: the canonical prompt digest, the beacon seed and the
/// prompt every step of the thought is drawn from.
pub struct Episode {
    pub canonical: Digest50,
    pub seed: Digest50,
    pub prompt: OpenPrompt,
}

/// The order a buyer agent places for an episode's thought as an open run: the lease every
/// receipt must name, the prompt as raw token ids and the `(client, server)` nonces of each
/// step, all fixed by the episode so no party chooses a draw.
pub struct OpenRunOrder {
    pub lease: [u8; 32],
    pub tokens: Vec<u32>,
    pub temperature_q16: u32,
    pub draws: Vec<([u8; 32], [u8; 32])>,
}

impl OpenAgent {
    /// The episode a keeper's step for `inbox` and `mail` thinks about.
    pub fn episode(&self, inbox: &HostInboxAnchor, mail: &[Vec<u32>]) -> Result<Episode, String> {
        let spec = &self.spec;
        let beacon = inbox.beacon.ok_or("open-weights step needs a beacon")?;
        let pre_root = *self.state.current_tree_root();
        let cortex_pre = cortex_digest(&self.cortex);
        let episode_seq = self.state.episode_seq();
        Ok(Episode {
            canonical: spec.canonical_prompt_digest(&cortex_pre, &inbox.sealed_inbox_root, episode_seq),
            seed: spec.open_weights_seed(&pre_root, &inbox.sealed_inbox_root, &beacon.value),
            prompt: OpenPrompt {
                constitution: self.constitution.clone(),
                cortex: self.cortex.clone(),
                mail: mail.to_vec(),
            },
        })
    }

    /// The open-run order for a `thought_tokens`-token thought about `episode`, which the agent
    /// buys from the market like any buyer (signed offer, registry, operator route) under its
    /// spending grant; [`BoughtThought`] reads the order's receipts back.
    pub fn open_run(&self, episode: &Episode, thought_tokens: usize) -> OpenRunOrder {
        OpenRunOrder {
            lease: self.spec.open_weights_lease(&episode.canonical, &episode.seed),
            tokens: episode.prompt.tokens(),
            temperature_q16: self.spec.open_weights.temperature_q16,
            draws: (0..thought_tokens as u64).map(|step| CommonsMindSpec::open_weights_draw(&episode.seed, step)).collect(),
        }
    }

    /// A keeper's step for mail the host sealed and the beacon it then read
    /// (both in `inbox`; `mail` is what the sealed root opens to). The
    /// keeper asks `worker` for `thought_tokens` tokens and steps the floor
    /// page to the cortex they give.
    #[allow(clippy::too_many_arguments)]
    pub fn keeper_step(
        &self,
        worker: &dyn Thinker,
        worker_bond_id: [u8; 32],
        keeper: PrincipalId,
        inbox: &HostInboxAnchor,
        mail: &[Vec<u32>],
        wakeup: WakeupKind,
        proposed_spend: u64,
        thought_tokens: usize,
        pay_channel_terms: Option<ChannelTerms>,
    ) -> Result<KeeperStepBundle, String> {
        let Episode { canonical, seed, prompt } = self.episode(inbox, mail)?;
        let (thought, receipts) = worker.think(&self.spec, &canonical, &seed, &prompt, thought_tokens)?;
        let sealed_beacon = self.sealed_beacon(inbox, seed)?;
        self.step_to(
            keeper,
            inbox,
            wakeup,
            proposed_spend,
            pay_channel_terms,
            &thought.clone(),
            CognitionEvidence::DreggWorkerScanSlash {
                worker_bond_id,
                prompt_digest: canonical,
                sealed_beacon,
                prompt,
                thought,
                receipts,
            },
        )
    }

    /// A keeper's step whose thought is proved instead of signed: the keeper runs `model`, the
    /// integer model the constitution pins, on the episode's prompt under the beacon seed's
    /// draws, and the step carries one certificate that the model samples exactly that thought.
    /// The step names no worker; a [`ProvedHost`] accepts it on the certificate.
    #[allow(clippy::too_many_arguments)]
    pub fn keeper_step_proved(
        &self,
        model: &clear_infer::Model,
        keeper: PrincipalId,
        inbox: &HostInboxAnchor,
        mail: &[Vec<u32>],
        wakeup: WakeupKind,
        proposed_spend: u64,
        thought_tokens: u32,
    ) -> Result<KeeperStepBundle, String> {
        let Episode { canonical, seed, prompt } = self.episode(inbox, mail)?;
        let (thought, certificate) =
            prove_thought(&self.spec, model, &seed, &prompt, thought_tokens).map_err(|e| e.to_string())?;
        let sealed_beacon = self.sealed_beacon(inbox, seed)?;
        self.step_to(
            keeper,
            inbox,
            wakeup,
            proposed_spend,
            None,
            &thought.clone(),
            CognitionEvidence::OpenWeightsProved {
                prompt_digest: canonical,
                sealed_beacon,
                prompt,
                thought,
                certificate,
            },
        )
    }

    fn sealed_beacon(&self, inbox: &HostInboxAnchor, seed: Digest50) -> Result<SealedBeaconWitness, String> {
        let beacon = inbox.beacon.ok_or("open-weights step needs a beacon")?;
        Ok(SealedBeaconWitness {
            sealed_inbox_root: inbox.sealed_inbox_root,
            seal_slot: inbox.seal_slot,
            beacon_slot: beacon.slot,
            state_root: *self.state.current_tree_root(),
            beacon: beacon.value,
            derived_seed: seed,
        })
    }

    /// The step that appends `thought` to the cortex on the floor page, with `cognition` as its
    /// evidence.
    #[allow(clippy::too_many_arguments)]
    fn step_to(
        &self,
        keeper: PrincipalId,
        inbox: &HostInboxAnchor,
        wakeup: WakeupKind,
        proposed_spend: u64,
        pay_channel_terms: Option<ChannelTerms>,
        thought: &[u32],
        cognition: CognitionEvidence,
    ) -> Result<KeeperStepBundle, String> {
        let spec = &self.spec;
        let after = next_cortex(&self.cortex, thought, spec.open_weights.cortex_window);
        let post = self
            .tree
            .set_at(
                &spec.floor_prefix,
                floor_page(&after, self.floor_log_words),
            )
            .map_err(|e| e.to_string())?;
        let blind_frame =
            BlindFrameSpine::of_step(spec.target(), &spec.floor_prefix, &self.tree, &post, None)
                .map_err(|e| e.to_string())?;
        Ok(KeeperStepBundle {
            keeper,
            epoch: self.state.current_epoch(),
            episode_seq: self.state.episode_seq(),
            wakeup,
            pre_tree_root: *self.state.current_tree_root(),
            post_tree_root: post.root(),
            cortex_pre_root: cortex_digest(&self.cortex),
            sealed_inbox_root: inbox.sealed_inbox_root,
            cognition,
            proposed_spend,
            blind_frame,
            pay_channel_terms,
            deltas: Vec::new(),
        })
    }

    /// The host's side: check `bundle` against the state, the vault and
    /// `inbox` with `host`, and on acceptance advance the state, the tree,
    /// the cortex and the vault together. A refused step changes nothing.
    pub fn apply(
        &mut self,
        host: &dyn CommonsMindCognitionVerifier,
        inbox: HostInboxAnchor,
        bundle: &KeeperStepBundle,
    ) -> Result<Accepted, CommonsMindError> {
        let (CognitionEvidence::DreggWorkerScanSlash { thought, .. }
        | CognitionEvidence::OpenWeightsProved { thought, .. }) = &bundle.cognition
        else {
            return Err(rejected("this host reads open-weights evidence only"));
        };
        let spec = &self.spec;
        let after = next_cortex(&self.cortex, thought, spec.open_weights.cortex_window);
        let post = self
            .tree
            .set_at(
                &spec.floor_prefix,
                floor_page(&after, self.floor_log_words),
            )
            .map_err(CommonsMindError::Umem)?;
        // State and vault are both tried on copies: neither moves unless
        // the step is accepted and the vault takes its channel.
        let mut state = self.state.clone();
        let check = state.apply_keeper_step(spec, &self.vault, inbox, host, bundle)?;
        let mut vault = self.vault;
        let channel = vault.open_or_settle_channel(spec, bundle, &check)?;
        let keeper_fee = (self.vault.free_balance - vault.free_balance)
            - (vault.reserved_balance - self.vault.reserved_balance);
        self.state = state;
        self.vault = vault;
        self.tree = post;
        self.cortex = after;
        Ok(Accepted {
            check,
            channel,
            keeper_fee,
        })
    }
}

#[cfg(test)]
mod tests;

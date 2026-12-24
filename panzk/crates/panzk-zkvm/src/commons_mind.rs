//! `CommonsMind`: an operatorless public agent living in a [`PrefixRadixUmem`] region.
//!
//! Two substrates: 2-phase sealed-inbox + beacon open-weights `DreggWorker` `ScanSlash` AND ticketed `(t, N)` threshold
//! deferred-decryption `panzk-zktls::threshold_notary` frontier APIs, anti-mail-pump escrow,
//! floor-reserve protection on `S_floor * S_ext`, and `Immutable | SelfTimelocked` upgrades. It is
//! for thoughts that need a worker's receipt or a provider's transcript. An agent whose thoughts
//! everybody can recompute needs no lease and no court: [`crate::solana_squared::agent`].
//!
//! What a keeper step may take from the vault or the mail escrow, and which conditions an
//! open-weights step, its worker and each of its receipts must meet, are decided by functions
//! compiled from `PanZk.Bushel.CommonsMindDecide` and linked by `build.rs`. This file passes them
//! words and the outcomes of its digest comparisons and has no copy of those rules.
//!
//! # Open-weights cognition
//!
//! An open-weights thought is public: the prompt is the token sequence `constitution ‖ cortex ‖
//! mail`, each part opened against the digest the spec, the floor page or the host's sealed inbox
//! holds; the sampling randomness of every step is derived from the beacon seed, so no party
//! chooses it; the evidence is one worker-signed replay receipt per generated token; and the
//! post-state's cortex is the pre-state's with those tokens appended. Three kinds of reader:
//!
//! * the envelope here needs no weights: it checks the openings, the seal and beacon ordering,
//!   the seed, the length of the thought and the next cortex;
//! * a [`CommonsMindCognitionVerifier`] without weights also checks every receipt's signature
//!   under the bonded worker's key and its plan, model, prompt, lease, step, chain, temperature,
//!   draw nonces and token against the step. It then knows a named, bonded worker signed exactly
//!   this thought for exactly this episode, and nothing about whether the model produces it;
//! * a verifier holding the weights recomputes every step and compares the receipts whole.
//!   Since nothing in a step is chosen by the worker, a receipt that differs from the
//!   recomputation is itself the evidence against the worker's bond.
//!
//! Signed replay ([`CognitionEvidence::DreggWorkerScanSlash`]) is the fast path and it is not a
//! proof: a reader either recomputes the model or relies on the worker's bond. The proved path is
//! [`CognitionEvidence::OpenWeightsProved`]: the same opened prompt, beacon seed and thought, with
//! one certificate that the pinned integer model (`dsig_hypergraph::clear_infer`) samples exactly
//! that thought from that prompt under the seed's draws ([`verify_proved_thought`]). It names no
//! worker and needs no bond; its reader holds the model file and does not run the model.
//!
//! This module is an application of [`crate::prefix_umem`]: it pins a floor prefix and an
//! extension prefix of the agent's tree and checks a keeper's step against them, the keyless
//! `UserVault` and the cognition evidence. The tree, its PCM and its blind frames know nothing of
//! it.
//!
//! [`PrefixRadixUmem`]: crate::prefix_umem::PrefixRadixUmem

use dregg_tab::Digest32;
use dregg_tab::vault::{ChannelTerms, PayChannel, UserVault};
use dregg_authmesh::Meter;
use dreggference_wire::receipt::sha256;
use panzk_zktls::threshold_notary::{ExchangeWire, NotaryCommittee, ThresholdSessionAttestation};

use crate::bushel_host::{
    AssetDelta, AuthGrant, BushelId, Digest50, GrantScope, InstanceId, PrincipalId, Target,
    digest50, words_bytes,
};
use crate::prefix_umem::{BitPrefix, BlindFrameSpine, PrefixUmemError, UmemRegionSlot};
pub use dsig_hypergraph::clear_infer;

// Compiled from panzk/lean/PanZk/Bushel/CommonsMindDecide.lean by build.rs. spend64_iff,
// mail64_iff, openEnvelope64_iff, openWorker64_iff and openReceipt64_iff there relate each
// export to its statement over natural numbers, and epoch_run bounds any run of dww_cm_spend.
// Words and bytes in, one word or byte out: every bit pattern is valid and no pointer crosses.
unsafe extern "C" {
    safe fn dww_cm_spend(epoch_spent: u64, proposed: u64, max_epoch_spend: u64, vault_free: u64, floor_reserve: u64) -> u8;
    safe fn dww_cm_spent_after(epoch_spent: u64, proposed: u64) -> u64;
    safe fn dww_cm_free_after(vault_free: u64, proposed: u64) -> u64;
    safe fn dww_cm_mail(escrow: u64, min_mail_gas: u64, proposed: u64) -> u8;
    safe fn dww_cm_mail_after(escrow: u64, min_mail_gas: u64) -> u64;
    #[allow(clippy::too_many_arguments)]
    safe fn dww_cm_open_envelope(
        seal_slot: u64, beacon_slot: u64, thought: u64, max_thought: u64,
        inbox: u8, sealed_at: u8, beacon: u8, state: u8, seed: u8,
        constitution: u8, cortex: u8, mail: u8, next: u8,
    ) -> u8;
    safe fn dww_cm_open_worker(bond: u64, min_bond: u64, registered: u8) -> u8;
    #[allow(clippy::too_many_arguments)]
    safe fn dww_cm_open_receipt(
        index: u64, step: u64, temperature: u64, pinned_temperature: u64,
        signature: u8, plan: u8, model: u8, prompt: u8, lease: u8, chain: u8, draw: u8, token: u8,
    ) -> u8;
}

/// The operation bit of an agent's [`AuthGrant`] that lets its holder spend from the vault.
pub const COMMONS_SPEND_BIT: u32 = 0;

/// Why a `CommonsMind` step was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommonsMindError {
    /// The step's blind frame is malformed or does not match the bundle (see [`PrefixUmemError`]).
    Umem(PrefixUmemError),
    /// The step violated its epoch spend cap (`CLOSURE` Theorem 2).
    EpochSpendCapExceeded {
        epoch_spent: u64,
        proposed: u64,
        max_epoch_spend: u64,
    },
    /// The step attempted to spend below the immutable genesis `floor_reserve`.
    FloorReserveBreach {
        next_vault_free: u64,
        floor_reserve: u64,
    },
    /// External mail attempted to draw from the `UserVault` treasury instead of `mail_gas_escrow`,
    /// or lacked sufficient escrowed mail gas (`mail-pays-its-own-gas` invariant).
    MailPumpRejected(&'static str),
    /// The step attempted to spend more than the keyless `UserVault`'s free balance.
    InsufficientVaultFree { proposed: u64, vault_free: u64 },
    /// `UserVault` does not match the keyless PDA descriptor pinned by `CommonsMindSpec`.
    VaultMismatch(&'static str),
    /// Cognition receipt is mismatched to `canonical_prompt`, missing 2-phase seed / `temp = 0`
    /// pin / bonded deferred-decryption lease, or fails `(t, N)` threshold verification.
    InvalidCognition(&'static str),
    /// Floor and extension prefixes of a `CommonsMindSpec` are not spatially disjoint.
    InvalidSpecLayout,
    /// Lifecycle or successor/deprecation transition violated the `SuccessorDeprecation` rules.
    InvalidLifecycle(&'static str),
    /// External verifier (cognition, spine, or treasury) rejected the step.
    VerifierRejected(String),
    /// The bundle does not extend the state the host holds: wrong current tree root, epoch,
    /// sealed inbox or beacon.
    AnchorMismatch(&'static str),
    /// The frontier step's sealed batch refused the lease action.
    Lease(LeaseRefusal),
}

impl From<PrefixUmemError> for CommonsMindError {
    fn from(e: PrefixUmemError) -> Self {
        Self::Umem(e)
    }
}

impl core::fmt::Display for CommonsMindError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Umem(e) => write!(f, "umem: {e}"),
            Self::EpochSpendCapExceeded { epoch_spent, proposed, max_epoch_spend } => write!(
                f,
                "epoch spend cap exceeded: {epoch_spent} + {proposed} > {max_epoch_spend}"
            ),
            Self::FloorReserveBreach { next_vault_free, floor_reserve } => {
                write!(f, "floor reserve breach: {next_vault_free} < {floor_reserve}")
            }
            Self::MailPumpRejected(msg) => write!(f, "mail-pump invariant violated: {msg}"),
            Self::InsufficientVaultFree { proposed, vault_free } => {
                write!(f, "insufficient UserVault free balance: {proposed} > {vault_free}")
            }
            Self::VaultMismatch(msg) => write!(f, "keyless UserVault mismatch: {msg}"),
            Self::InvalidCognition(msg) => write!(f, "invalid cognition evidence: {msg}"),
            Self::InvalidSpecLayout => write!(f, "floor and extension prefixes must be disjoint"),
            Self::InvalidLifecycle(msg) => write!(f, "invalid CommonsMind lifecycle transition: {msg}"),
            Self::VerifierRejected(msg) => write!(f, "verifier rejected step: {msg}"),
            Self::AnchorMismatch(msg) => write!(f, "keeper step is not anchored to the host state: {msg}"),
            Self::Lease(r) => write!(f, "sealed batch refused the lease action: {r:?}"),
        }
    }
}

impl std::error::Error for CommonsMindError {}

/// First-class cognition substrates of `CommonsMind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CognitionSubstrate {
    /// Frontier API behind a ticketed `(t, N)` threshold deferred-decryption notary (`panzk-zktls`).
    FrontierZkTls,
    /// Open-weights `DreggWorker` (`ScanSlash`) under 2-phase sealed-inbox + public beacon seed.
    OpenWeights,
}

/// Constitutional upgrade policy pinned at genesis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstitutionMode {
    Immutable,
    SelfTimelocked { timelock_eras: u64 },
}

/// Whether a turn was triggered by external mail (gas paid strictly from `mail_gas_escrow`) or
/// by a `SelfScheduledWakeup` emitted by the agent's own prior thought (eligible for `UserVault`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WakeupKind {
    ExternalMail { mail_gas_escrow: u64 },
    SelfScheduledWakeup,
}

impl WakeupKind {
    /// What a step of this kind that spends `proposed` leaves: the epoch's spending, the vault's free balance and, for mail, the escrow.
    /// An error when the agent does not pay for it (`CommonsMindDecide.mail64`, `spend64`). It is a comparison of a few numbers, so a
    /// keeper asks it before it has a worker think, and a host before it recomputes a thought.
    pub fn paid(
        &self,
        spec: &CommonsMindSpec,
        vault_free: u64,
        epoch_spent: u64,
        proposed: u64,
    ) -> Result<(u64, u64, Option<u64>), CommonsMindError> {
        match *self {
            WakeupKind::ExternalMail { mail_gas_escrow } => {
                match dww_cm_mail(mail_gas_escrow, spec.min_mail_gas, proposed) {
                    0 => Ok((
                        epoch_spent,
                        vault_free,
                        Some(dww_cm_mail_after(mail_gas_escrow, spec.min_mail_gas)),
                    )),
                    1 => Err(CommonsMindError::MailPumpRejected("external mail cannot draw from UserVault treasury")),
                    _ => Err(CommonsMindError::MailPumpRejected("insufficient escrowed mail gas")),
                }
            }
            WakeupKind::SelfScheduledWakeup => {
                match dww_cm_spend(epoch_spent, proposed, spec.max_epoch_spend, vault_free, spec.floor_reserve) {
                    0 => Ok((
                        dww_cm_spent_after(epoch_spent, proposed),
                        dww_cm_free_after(vault_free, proposed),
                        None,
                    )),
                    1 => Err(CommonsMindError::EpochSpendCapExceeded { epoch_spent, proposed, max_epoch_spend: spec.max_epoch_spend }),
                    2 => Err(CommonsMindError::InsufficientVaultFree { proposed, vault_free }),
                    // Refusal 3 comes only after the balance covers the spend.
                    _ => Err(CommonsMindError::FloorReserveBreach {
                        next_vault_free: dww_cm_free_after(vault_free, proposed),
                        floor_reserve: spec.floor_reserve,
                    }),
                }
            }
        }
    }
}

/// Keyless Solana `UserVault` PDA treasury descriptor (`dreggference_wire::pay_channel`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeylessVaultTreasury {
    pub settle_dom: Digest32,
    pub vault_owner_pda: Digest32,
    pub vault_nonce: Digest32,
    pub asset_mint: Digest32,
    pub asset_decimals: u8,
}

impl KeylessVaultTreasury {
    pub fn matches_vault(&self, vault: &UserVault) -> Result<(), CommonsMindError> {
        if vault.settle_dom != self.settle_dom {
            return Err(CommonsMindError::VaultMismatch("settle_dom mismatch"));
        }
        if vault.owner != self.vault_owner_pda {
            return Err(CommonsMindError::VaultMismatch("owner does not match keyless PDA"));
        }
        if vault.nonce != self.vault_nonce {
            return Err(CommonsMindError::VaultMismatch("vault nonce mismatch"));
        }
        if vault.asset != self.asset_mint || vault.asset_decimals != self.asset_decimals {
            return Err(CommonsMindError::VaultMismatch("asset mint or decimals mismatch"));
        }
        Ok(())
    }
}

/// Explicit trust/access structure of a frontier `zkTLS` notary lease.
///
/// `FPASS-0-a3`: there is no implicit "some enclave somewhere" mode. Production frontier cognition
/// must name both its independent-TEE quorum and its threshold notary committee. The single-enclave
/// shape exists only as a visibly flagged development/soundness opt-in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotaryAccessStructure {
    /// Hardened split-key mode: at least `min_tees_of_m.0` of `min_tees_of_m.1` independent TEE
    /// vendors plus a `committee_t_of_n.0`-of-`committee_t_of_n.1` threshold notary committee.
    TeeAndCommittee { min_tees_of_m: (u8, u8), committee_t_of_n: (u8, u8) },
    /// Development-only soundness harness. The boolean must be `true`; making the caller write it
    /// keeps the soundness reduction explicit instead of an undocumented trust assumption.
    SingleEnclaveSoundness { dev_opt_in: bool },
}

impl NotaryAccessStructure {
    pub fn validate(&self, committee: &NotaryCommittee) -> Result<(), CommonsMindError> {
        match *self {
            Self::TeeAndCommittee { min_tees_of_m, committee_t_of_n } => {
                if min_tees_of_m.0 == 0 || min_tees_of_m.0 > min_tees_of_m.1 {
                    return Err(CommonsMindError::InvalidCognition("invalid TEE access quorum"));
                }
                if committee_t_of_n.0 == 0 || committee_t_of_n.0 > committee_t_of_n.1 {
                    return Err(CommonsMindError::InvalidCognition("invalid notary access quorum"));
                }
                if committee_t_of_n.0 as usize != committee.threshold()
                    || committee_t_of_n.1 as usize != committee.size()
                {
                    return Err(CommonsMindError::InvalidCognition("notary access structure does not match committee"));
                }
                Ok(())
            }
            Self::SingleEnclaveSoundness { dev_opt_in } => {
                if !dev_opt_in {
                    Err(CommonsMindError::InvalidCognition("single-enclave mode requires explicit dev opt-in"))
                } else {
                    Ok(())
                }
            }
        }
    }
}

/// What open-weights cognition runs and how much of it one episode may hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenWeightsPin {
    /// The registered execution plan and weight commitment every receipt must name.
    pub plan: Digest32,
    pub model: Digest32,
    /// Sampling temperature in `Q16`, the same for every step.
    pub temperature_q16: u32,
    /// Most tokens one episode may generate.
    pub max_thought_tokens: u32,
    /// Most cortex tokens carried from one episode to the next (the newest are kept).
    pub cortex_window: u32,
}

fn token_digest(label: &[u8], tokens: &[u32]) -> Digest50 {
    let bytes: Vec<u8> = tokens.iter().flat_map(|t| t.to_le_bytes()).collect();
    digest50(label, &[&(tokens.len() as u64).to_le_bytes(), &bytes])
}

/// The [`CommonsMindSpec::constitution_digest`] of an open-weights agent whose constitution is
/// `tokens`.
pub fn constitution_digest(tokens: &[u32]) -> Digest50 {
    token_digest(b"bushel.commons_mind.constitution.tokens.v1", tokens)
}

/// The `page_commit` of the floor page of an agent whose cortex is `tokens`.
pub fn cortex_digest(tokens: &[u32]) -> Digest50 {
    token_digest(b"bushel.commons_mind.cortex.tokens.v1", tokens)
}

/// The sealed inbox root of the ordered mail `mail`, each a token sequence. A host seals with
/// this function so that a step can open the root to what the model reads.
pub fn sealed_inbox_root(mail: &[Vec<u32>]) -> Digest50 {
    let digests: Vec<u8> = mail
        .iter()
        .flat_map(|m| token_digest(b"bushel.commons_mind.mail.tokens.v1", m))
        .collect();
    digest50(b"bushel.commons_mind.sealed_inbox.v1", &[&(mail.len() as u64).to_le_bytes(), &digests])
}

/// The cortex after a thought: the old cortex with the thought appended, cut to its newest
/// `window` tokens.
pub fn next_cortex(cortex: &[u32], thought: &[u32], window: u32) -> Vec<u32> {
    let all = [cortex, thought].concat();
    all[all.len().saturating_sub(window as usize)..].to_vec()
}

/// The tokens an open-weights prompt is made of, in the order the model reads them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OpenPrompt {
    pub constitution: Vec<u32>,
    pub cortex: Vec<u32>,
    pub mail: Vec<Vec<u32>>,
}

impl OpenPrompt {
    pub fn tokens(&self) -> Vec<u32> {
        let mut all = [&self.constitution[..], &self.cortex[..]].concat();
        for m in &self.mail {
            all.extend_from_slice(m);
        }
        all
    }
}

/// Immutable genesis specification of a `CommonsMind` operatorless public agent (zero admin key).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommonsMindSpec {
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub constitution_digest: Digest50,
    pub constitution_mode: ConstitutionMode,
    pub initial_substrate: CognitionSubstrate,
    pub floor_prefix: BitPrefix,
    pub extension_prefix: BitPrefix,
    /// `CLOSURE` Theorem 2 per-epoch hard spend cap.
    pub max_epoch_spend: u64,
    /// Minimum floor reserve protected on `S_floor` (`vault.free_balance >= floor_reserve`).
    pub floor_reserve: u64,
    /// Minimum gas escrowed by external `post_mail` senders (`mail-pays-its-own-gas`).
    pub min_mail_gas: u64,
    /// Silent epochs before constitutional fallback switches from `FrontierZkTls` to `OpenWeights`.
    pub dormancy_eras: u64,
    /// Minimum keeper bond posted per ticketed `(t, N)` frontier notary lease (forfeited on abandon).
    pub min_lease_bond: u64,
    /// `(t, N)` threshold deferred-decryption notary committee (`panzk_zktls::threshold_notary`).
    pub notary_committee: NotaryCommittee,
    /// Explicit frontier trust/access structure (`FPASS-0-a3`).
    pub frontier_access: NotaryAccessStructure,
    /// Number of distinct episodes that must reaffirm one successor pin before migration.
    pub successor_reaffirmations_k: u32,
    /// Length of the bonded deprecation challenge window, in eras.
    pub deprecation_window_eras: u64,
    pub min_worker_bond: u64,
    pub treasury: KeylessVaultTreasury,
    pub open_weights: OpenWeightsPin,
    /// The digest of the agent's tool plan (`PanZk.ToolCall.Episode`, `ToolPlan.digest`): the web2
    /// calls its thoughts make and the terms of its own tool grant. `None`: it calls no tool.
    pub tool_plan: Option<Digest32>,
}

impl CommonsMindSpec {
    pub fn target(&self) -> Target {
        Target::index(self.bushel_id, self.instance_id)
    }

    /// The agent's whole spending authority in `epoch`: itself as root and holder, on itself,
    /// the units `[0, max_epoch_spend)`, expiring with the epoch. No key stands behind it. The
    /// host that accepts a keeper step is what hands a slice of it to that keeper
    /// ([`KeeperStepCheck::spend_grant`]).
    pub fn epoch_grant(&self, epoch: u64) -> AuthGrant {
        AuthGrant {
            root: self.instance_id,
            holder: self.instance_id,
            scope: GrantScope::on(Target::index(self.bushel_id, self.instance_id)),
            ops_mask: 1 << COMMONS_SPEND_BIT,
            offset: 0,
            cap: self.max_epoch_spend,
            expiry_era: epoch,
            caveats: Vec::new(),
        }
    }

    /// What every receipt of one open-weights episode carries as its lease: this agent, its
    /// canonical prompt (which covers the episode number, the cortex and the sealed inbox) and
    /// its seed. A receipt for another agent, episode, inbox or beacon has another lease.
    pub fn open_weights_lease(&self, canonical_prompt: &Digest50, seed: &Digest50) -> Digest32 {
        sha256(&[
            b"bushel.commons_mind.open_lease.v1",
            &words_bytes(&[self.bushel_id, self.instance_id]),
            canonical_prompt,
            seed,
        ])
    }

    /// The two draw nonces of step `step` of an open-weights episode with seed `seed`: the one
    /// a buyer would choose and the one a worker would commit to. Both are public functions of
    /// the seed, so the token each step samples is fixed once the beacon is.
    pub fn open_weights_draw(seed: &Digest50, step: u64) -> (Digest32, Digest32) {
        let nonce = |label: &[u8]| sha256(&[label, seed, &step.to_le_bytes()]);
        (
            nonce(b"bushel.commons_mind.open_draw.client.v1"),
            nonce(b"bushel.commons_mind.open_draw.server.v1"),
        )
    }

    pub fn validate(&self) -> Result<(), CommonsMindError> {
        if !self.floor_prefix.is_disjoint_from(&self.extension_prefix) {
            return Err(CommonsMindError::InvalidSpecLayout);
        }
        if self.successor_reaffirmations_k == 0 || self.deprecation_window_eras == 0 {
            return Err(CommonsMindError::InvalidLifecycle("successor reaffirmation and deprecation window must be nonzero"));
        }
        self.frontier_access.validate(&self.notary_committee)
    }

    /// Deterministic `canonical_prompt(constitution, cortex, sealed_inbox, episode_seq)`.
    pub fn canonical_prompt_digest(
        &self,
        cortex_pre_root: &Digest50,
        sealed_inbox_root: &Digest50,
        episode_seq: u64,
    ) -> Digest50 {
        digest50(
            b"bushel.commons_mind.canonical_prompt.v2",
            &[
                &words_bytes(&[self.bushel_id, self.instance_id, episode_seq]),
                &self.constitution_digest,
                cortex_pre_root,
                sealed_inbox_root,
            ],
        )
    }

    /// Deterministic open-weights seed `H(state_root, sealed_frontier_digest, beacon_value)`.
    ///
    /// `CognitionAntiReroll`: the state root and sealed inbox frontier are fixed before the beacon
    /// is revealed, so this function deliberately has no producer-controlled epoch or cortex input.
    pub fn open_weights_seed(
        &self,
        state_root: &Digest50,
        sealed_frontier_digest: &Digest50,
        beacon_value: &Digest32,
    ) -> Digest50 {
        digest50(
            b"bushel.commons_mind.open_seed.v2",
            &[state_root, sealed_frontier_digest, beacon_value],
        )
    }
}

/// 2-phase sealed-inbox + public beacon commitment defeating open-weights frontier grinding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SealedBeaconWitness {
    pub sealed_inbox_root: Digest50,
    /// Slot at which the inbox frontier was sealed.
    pub seal_slot: u64,
    /// Slot at which the public randomness beacon was revealed; must be strictly after `seal_slot`.
    pub beacon_slot: u64,
    /// State root committed before the beacon reveal.
    pub state_root: Digest50,
    pub beacon: Digest32,
    pub derived_seed: Digest50,
}

/// A public randomness beacon value the host read from its own chain view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedBeacon {
    pub slot: u64,
    pub value: Digest32,
}

/// What the host knows about the turn independently of the keeper: the inbox frontier it sealed,
/// the slot it sealed it at, and (for open-weights cognition) the beacon revealed after the seal.
/// The keeper's bundle must repeat these values; it cannot choose them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostInboxAnchor {
    pub sealed_inbox_root: Digest50,
    pub seal_slot: u64,
    pub beacon: Option<VerifiedBeacon>,
}

/// Everything [`KeeperStepBundle::validate_envelope`] compares a bundle against. The first three
/// fields come from [`CommonsMindState`], `inbox` from the host.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeeperStepAnchor {
    pub current_tree_root: Digest50,
    pub current_epoch: u64,
    pub epoch_spent: u64,
    pub inbox: HostInboxAnchor,
}

/// Ticketed `(t, N)` threshold deferred-decryption notary lease defeating frontier peek-and-discard.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TicketedNotaryLease {
    pub episode_seq: u64,
    pub lease_holder: PrincipalId,
    pub lease_bond_posted: u64,
    /// Canonical non-streaming HTTP/1.1 frontier request. The secret bearer token is redacted in
    /// the value but the pinned `Authorization: Bearer ` template remains visible.
    pub canonical_request: Vec<u8>,
    pub prompt_digest: Digest50,
    pub wire: Box<ExchangeWire>,
    pub attestation: Box<ThresholdSessionAttestation>,
}

/// Authenticated cognition receipt stapled onto a `CommonsMind` turn (both substrates first-class).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CognitionEvidence {
    /// Open-weights `DreggWorker` thought under 2-phase sealed inbox + beacon: the opened prompt,
    /// the tokens generated from it, and one worker-signed replay receipt per token. The receipt
    /// bytes are the worker's wire format and are read by the [`CommonsMindCognitionVerifier`].
    /// A receipt that a holder of the weights cannot recompute is the `ScanSlash` evidence
    /// against `worker_bond_id`.
    DreggWorkerScanSlash {
        worker_bond_id: Digest32,
        prompt_digest: Digest50,
        sealed_beacon: SealedBeaconWitness,
        prompt: OpenPrompt,
        thought: Vec<u32>,
        receipts: Vec<Vec<u8>>,
    },
    /// Frontier API `(t, N)` threshold deferred-decryption notary lease (`panzk-zktls::threshold_notary`).
    ThresholdDeferredNotary(Box<TicketedNotaryLease>),
    /// Open-weights thought under the same sealed inbox and beacon, proved in the clear: the
    /// opened prompt, the tokens generated from it, and one certificate that the model pinned by
    /// [`OpenWeightsPin::model`] samples exactly those tokens after that prompt with the draws of
    /// the beacon seed ([`proved_draw`]) at the pinned temperature. Checked by
    /// [`verify_proved_thought`]; no worker is named.
    OpenWeightsProved {
        prompt_digest: Digest50,
        sealed_beacon: SealedBeaconWitness,
        prompt: OpenPrompt,
        thought: Vec<u32>,
        certificate: Vec<u8>,
    },
}

impl CognitionEvidence {
    pub fn prompt_digest(&self) -> &Digest50 {
        match self {
            Self::DreggWorkerScanSlash { prompt_digest, .. }
            | Self::OpenWeightsProved { prompt_digest, .. } => prompt_digest,
            Self::ThresholdDeferredNotary(lease) => &lease.prompt_digest,
        }
    }
}

/// Permissionless keeper submission progressing a `CommonsMind` agent by one verified episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeeperStepBundle {
    pub keeper: PrincipalId,
    pub epoch: u64,
    pub episode_seq: u64,
    pub wakeup: WakeupKind,
    pub pre_tree_root: Digest50,
    pub post_tree_root: Digest50,
    pub cortex_pre_root: Digest50,
    pub sealed_inbox_root: Digest50,
    pub cognition: CognitionEvidence,
    pub proposed_spend: u64,
    pub blind_frame: BlindFrameSpine,
    pub pay_channel_terms: Option<ChannelTerms>,
    pub deltas: Vec<AssetDelta>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeeperStepCheck {
    pub canonical_prompt: Digest50,
    pub next_epoch_spent: u64,
    pub next_vault_free: u64,
    pub next_mail_gas_escrow: Option<u64>,
}

impl KeeperStepCheck {
    /// The slice of [`CommonsMindSpec::epoch_grant`] the accepted step `bundle` handed to its
    /// keeper: what the Authmesh meter debits on the epoch grant, from the epoch total before
    /// the step to the total after it. `None` for a step that spent nothing.
    /// `PanZk.Zkvm.SovereignAgent.spend_debits_epoch_grant` says the meter admits every positive spend
    /// the treasury decision accepted and ends at the same total, so slices of one epoch's
    /// accepted steps are adjacent, each attenuates the epoch grant, and no two share a unit.
    pub fn spend_grant(&self, spec: &CommonsMindSpec, bundle: &KeeperStepBundle) -> Option<AuthGrant> {
        if self.next_mail_gas_escrow.is_some() || bundle.proposed_spend == 0 {
            return None;
        }
        let epoch = spec.epoch_grant(bundle.epoch);
        let before = self.next_epoch_spent.checked_sub(bundle.proposed_spend)?;
        let mut meter = Meter::at(before);
        if !meter.debit(&epoch, bundle.proposed_spend) || meter.spent() != self.next_epoch_spent {
            return None;
        }
        Some(AuthGrant { holder: bundle.keeper, offset: before, cap: bundle.proposed_spend, ..epoch })
    }
}

/// Whether the leaf `slot` is a read/write page committing to `cortex`.
fn page_commits(slot: &UmemRegionSlot, cortex: &Digest50) -> bool {
    matches!(slot, UmemRegionSlot::RwTwistPage { page_commit, .. } if page_commit == cortex)
}

/// What a verifier of open-weights evidence established about the receipt at position `index`
/// of a run (`CommonsMindDecide.OpenReceipt`): the step and temperature it signs, whether its
/// signature verifies under the bonded worker's key, and whether each other field equals the
/// value the step fixes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenReceiptFacts {
    pub index: u64,
    pub step: u64,
    pub temperature_q16: u32,
    pub signature: bool,
    pub plan: bool,
    pub model: bool,
    pub prompt: bool,
    pub lease: bool,
    pub chain: bool,
    pub draw: bool,
    pub token: bool,
}

impl OpenReceiptFacts {
    /// `CommonsMindDecide.openReceipt64`: accept, or name the first field that is wrong.
    pub fn decide(&self, spec: &CommonsMindSpec) -> Result<(), CommonsMindError> {
        let wrong = match dww_cm_open_receipt(
            self.index,
            self.step,
            self.temperature_q16.into(),
            spec.open_weights.temperature_q16.into(),
            self.signature.into(),
            self.plan.into(),
            self.model.into(),
            self.prompt.into(),
            self.lease.into(),
            self.chain.into(),
            self.draw.into(),
            self.token.into(),
        ) {
            0 => return Ok(()),
            1 => "signature under the bonded worker's key",
            2 => "plan",
            3 => "model",
            4 => "prompt",
            5 => "lease",
            6 => "step",
            7 => "chain",
            8 => "temperature",
            9 => "draw nonces",
            _ => "token",
        };
        Err(CommonsMindError::VerifierRejected(format!(
            "replay receipt {}: wrong {wrong}",
            self.index
        )))
    }
}

/// The public 32-bit draw of step `step` of an open-weights thought proved in the clear: a word
/// of the step's two draw nonces ([`CommonsMindSpec::open_weights_draw`]), so no party chooses it
/// once the beacon seed is fixed.
pub fn proved_draw(seed: &Digest50, step: u64) -> u32 {
    let (client, server) = CommonsMindSpec::open_weights_draw(seed, step);
    let d = sha256(&[b"bushel.commons_mind.open_draw.word.v1", &client, &server]);
    u32::from_le_bytes([d[0], d[1], d[2], d[3]])
}

/// The pin of a constitution that thinks with the integer model `model`: the model file's
/// commitment, which fixes the program, its tables and its weights, is also its plan.
pub fn proved_pin(
    model: &clear_infer::Model,
    temperature_q16: u32,
    max_thought_tokens: u32,
    cortex_window: u32,
) -> OpenWeightsPin {
    OpenWeightsPin {
        plan: model.commitment(),
        model: model.commitment(),
        temperature_q16,
        max_thought_tokens,
        cortex_window,
    }
}

/// A host that holds the model file: it decides [`CognitionEvidence::OpenWeightsProved`] by its
/// certificate and accepts nothing else. It keeps no worker registry and never runs the model.
pub struct ProvedHost<'a> {
    pub model: &'a clear_infer::Model,
}

impl CommonsMindCognitionVerifier for ProvedHost<'_> {
    fn verify_cognition(
        &self,
        spec: &CommonsMindSpec,
        _canonical_prompt: &Digest50,
        evidence: &CognitionEvidence,
    ) -> Result<(), CommonsMindError> {
        verify_proved_thought(spec, self.model, evidence)
    }

    fn verify_canary(
        &self,
        _spec: &CommonsMindSpec,
        _claim: &DeprecationClaim,
        _canary: &CanaryRefutation,
    ) -> Result<(), CommonsMindError> {
        Err(CommonsMindError::VerifierRejected("a proved open-weights host has no frontier canary".into()))
    }
}

/// The inverse temperature the integer model reads, in units of `1 / 256`, for a `Q16`
/// temperature: `2^24 / temperature`, at most the model's bound of `1024` (a temperature of a
/// quarter or below, zero included, samples at the bound).
pub fn open_weights_inv_t(temperature_q16: u32) -> u32 {
    ((1u32 << 24) / temperature_q16.max(1)).min(1024)
}

/// Prove an open-weights thought of `tokens` tokens in the clear: the tokens `model` samples
/// after `prompt` with the draws of `seed` at the pinned temperature, and their certificate, one
/// block proof. Prompt and thought together must fit the model's context.
pub fn prove_thought(
    spec: &CommonsMindSpec,
    model: &clear_infer::Model,
    seed: &Digest50,
    prompt: &OpenPrompt,
    tokens: u32,
) -> Result<(Vec<u32>, Vec<u8>), CommonsMindError> {
    let draws: Vec<u32> = (0..u64::from(tokens)).map(|i| proved_draw(seed, i)).collect();
    model
        .prove_block(open_weights_inv_t(spec.open_weights.temperature_q16), &prompt.tokens(), &draws)
        .map_err(|e| CommonsMindError::VerifierRejected(format!("thought cannot be proved: {e:?}")))
}

/// What a [`CommonsMindCognitionVerifier`] holding the model file decides about
/// [`CognitionEvidence::OpenWeightsProved`]: `model` is the one the constitution pins, and the
/// certificate shows that it samples exactly `thought` after the opened prompt, from a fresh
/// state, with the draws of the evidence's seed at the pinned temperature. The envelope has
/// already tied the prompt, the seed and the thought to the state, the inbox and the beacon.
pub fn verify_proved_thought(
    spec: &CommonsMindSpec,
    model: &clear_infer::Model,
    evidence: &CognitionEvidence,
) -> Result<(), CommonsMindError> {
    let CognitionEvidence::OpenWeightsProved { sealed_beacon, prompt, thought, certificate, .. } = evidence else {
        return Err(CommonsMindError::InvalidCognition("evidence is not a proved open-weights thought"));
    };
    if model.commitment() != spec.open_weights.model {
        return Err(CommonsMindError::VerifierRejected("model file is not the pinned model".into()));
    }
    let draws: Vec<u32> =
        (0..thought.len() as u64).map(|i| proved_draw(&sealed_beacon.derived_seed, i)).collect();
    model
        .verify_block(
            open_weights_inv_t(spec.open_weights.temperature_q16),
            &prompt.tokens(),
            &draws,
            thought,
            certificate,
        )
        .map_err(|e| CommonsMindError::VerifierRejected(format!("thought certificate: {e:?}")))
}

/// `CommonsMindDecide.openWorker64`: the worker of open-weights evidence is registered with the
/// host (`bond` is what it has posted) and its bond is at least `spec.min_worker_bond`.
pub fn decide_open_worker(spec: &CommonsMindSpec, bond: Option<u64>) -> Result<(), CommonsMindError> {
    match dww_cm_open_worker(bond.unwrap_or(0), spec.min_worker_bond, bond.is_some().into()) {
        0 => Ok(()),
        1 => Err(CommonsMindError::VerifierRejected("worker is not registered".into())),
        _ => Err(CommonsMindError::VerifierRejected("worker bond is below the minimum".into())),
    }
}

impl KeeperStepBundle {
    /// Pure, fail-closed envelope validation against `spec`, the keyless `UserVault`, the state and
    /// host values in `anchor`, and the host's cognition `verifier`. Enforces:
    /// 1. `spec` spatial layout and keyless `UserVault` match;
    /// 2. `blind_frame` structure, target, active prefix (`spec.floor_prefix`), and pre/post root
    ///    alignment; `pre_tree_root` is the state's current root and `epoch` the current epoch;
    /// 3. The step is paid for ([`WakeupKind::paid`]): `ExternalMail` cannot draw from `UserVault`
    ///    (`proposed_spend == 0`) and deducts `min_mail_gas` from `mail_gas_escrow`
    ///    (`CommonsMindDecide.mail64`); for `SelfScheduledWakeup` (`CommonsMindDecide.spend64`,
    ///    `CLOSURE` Theorem 2) `epoch_spent + proposed_spend <= max_epoch_spend`,
    ///    `proposed_spend <= vault.free_balance`, and
    ///    `vault.free_balance - proposed_spend >= floor_reserve`. Nothing a step
    ///    carries is read before that;
    /// 4. `canonical_prompt` binding over the host's sealed inbox root, plus substrate-specific
    ///    anti-grinding checks:
    ///    - `DreggWorkerScanSlash`: `CommonsMindDecide.openEnvelope64` over the seal slot and
    ///      beacon against the host's, the beacon following the seal, the exact
    ///      `open_weights_seed`, the constitution, cortex and mail tokens against their digests,
    ///      the length of the thought, and the post-state's cortex;
    ///    - `ThresholdDeferredNotary`: matching `(episode_seq, lease_holder)`, `lease_bond >= min_lease_bond`,
    ///      the canonical HTTP/1.1 request, and `ThresholdSessionAttestation::verify(&spec.notary_committee, &wire)`;
    ///    - `OpenWeightsProved`: the same envelope, the thought counted by its tokens;
    /// 5. `verifier.verify_cognition` accepts the evidence. It may recompute the thought, so it is asked last.
    pub fn validate_envelope(
        &self,
        spec: &CommonsMindSpec,
        vault: &UserVault,
        anchor: &KeeperStepAnchor,
        verifier: &dyn CommonsMindCognitionVerifier,
    ) -> Result<KeeperStepCheck, CommonsMindError> {
        let epoch_spent = anchor.epoch_spent;
        spec.validate()?;
        spec.treasury.matches_vault(vault)?;
        self.blind_frame.validate_structure()?;

        if self.blind_frame.target != spec.target() {
            return Err(PrefixUmemError::RootMismatch("blind_frame target mismatch").into());
        }
        if self.blind_frame.active_prefix != spec.floor_prefix {
            return Err(PrefixUmemError::RootMismatch("blind_frame does not step the floor prefix").into());
        }
        if self.blind_frame.pre_tree_root != self.pre_tree_root
            || self.blind_frame.post_tree_root != self.post_tree_root
        {
            return Err(PrefixUmemError::RootMismatch("bundle and blind_frame roots diverge").into());
        }
        if self.pre_tree_root != anchor.current_tree_root {
            return Err(CommonsMindError::AnchorMismatch("pre_tree_root is not the current tree root"));
        }
        if self.epoch != anchor.current_epoch {
            return Err(CommonsMindError::AnchorMismatch("bundle epoch is not the current epoch"));
        }
        if self.sealed_inbox_root != anchor.inbox.sealed_inbox_root {
            return Err(CommonsMindError::AnchorMismatch("sealed inbox root is not the host's sealed inbox"));
        }

        let (next_epoch_spent, next_vault_free, next_mail_gas_escrow) =
            self.wakeup.paid(spec, vault.free_balance, epoch_spent, self.proposed_spend)?;

        let canonical_prompt = spec.canonical_prompt_digest(
            &self.cortex_pre_root,
            &self.sealed_inbox_root,
            self.episode_seq,
        );
        if self.cognition.prompt_digest() != &canonical_prompt {
            return Err(CommonsMindError::InvalidCognition("prompt digest mismatch"));
        }

        // What an open-weights step opens, and how many tokens of thought its evidence covers.
        let open_weights = match &self.cognition {
            CognitionEvidence::DreggWorkerScanSlash { sealed_beacon, prompt, thought, receipts, .. } => {
                // The thought is counted by its receipts: one per token, or the count is refused.
                Some((sealed_beacon, prompt, thought, if receipts.len() == thought.len() { thought.len() as u64 } else { 0 }))
            }
            CognitionEvidence::OpenWeightsProved { sealed_beacon, prompt, thought, .. } => {
                Some((sealed_beacon, prompt, thought, thought.len() as u64))
            }
            CognitionEvidence::ThresholdDeferredNotary(_) => None,
        };
        match &self.cognition {
            CognitionEvidence::DreggWorkerScanSlash { .. } | CognitionEvidence::OpenWeightsProved { .. } => {
                let (sealed_beacon, prompt, thought, thought_len) =
                    open_weights.expect("both open-weights variants were opened above");
                let beacon = anchor.inbox.beacon.ok_or(CommonsMindError::AnchorMismatch(
                    "open-weights step without a host-verified beacon",
                ))?;
                let expected_seed = spec.open_weights_seed(
                    &sealed_beacon.state_root,
                    &sealed_beacon.sealed_inbox_root,
                    &sealed_beacon.beacon,
                );
                let cortex_post = cortex_digest(&next_cortex(
                    &prompt.cortex,
                    thought,
                    spec.open_weights.cortex_window,
                ));
                let refusal = match dww_cm_open_envelope(
                    anchor.inbox.seal_slot,
                    beacon.slot,
                    thought_len,
                    spec.open_weights.max_thought_tokens.into(),
                    (sealed_beacon.sealed_inbox_root == self.sealed_inbox_root).into(),
                    (sealed_beacon.seal_slot == anchor.inbox.seal_slot).into(),
                    (sealed_beacon.beacon_slot == beacon.slot && sealed_beacon.beacon == beacon.value).into(),
                    (sealed_beacon.state_root == self.pre_tree_root).into(),
                    (sealed_beacon.derived_seed == expected_seed).into(),
                    (constitution_digest(&prompt.constitution) == spec.constitution_digest).into(),
                    (cortex_digest(&prompt.cortex) == self.cortex_pre_root
                        && page_commits(&self.blind_frame.pre_active_slot, &self.cortex_pre_root))
                    .into(),
                    (sealed_inbox_root(&prompt.mail) == self.sealed_inbox_root).into(),
                    page_commits(&self.blind_frame.post_active_slot, &cortex_post).into(),
                ) {
                    0 => None,
                    1 => Some(CommonsMindError::InvalidCognition("sealed inbox mismatch")),
                    2 => Some(CommonsMindError::AnchorMismatch("inbox seal slot is not the host's")),
                    3 => Some(CommonsMindError::AnchorMismatch("beacon is not the host-verified beacon")),
                    4 => Some(CommonsMindError::InvalidCognition("beacon revealed before or at inbox seal")),
                    5 => Some(CommonsMindError::InvalidCognition("pre-beacon state root mismatch")),
                    6 => Some(CommonsMindError::InvalidCognition("beacon seed mismatch")),
                    7 => Some(CommonsMindError::InvalidCognition("constitution tokens do not open the constitution digest")),
                    8 => Some(CommonsMindError::InvalidCognition("cortex tokens do not open the floor page")),
                    9 => Some(CommonsMindError::InvalidCognition("mail tokens do not open the sealed inbox")),
                    10 => Some(CommonsMindError::InvalidCognition("thought is empty, over the constitution's bound, or not covered token for token by its evidence")),
                    _ => Some(CommonsMindError::InvalidCognition("post-state cortex is not the pre-state cortex with the thought appended")),
                };
                if let Some(refusal) = refusal {
                    return Err(refusal);
                }
            }
            CognitionEvidence::ThresholdDeferredNotary(lease) => {
                if lease.episode_seq != self.episode_seq || lease.lease_holder != self.keeper {
                    return Err(CommonsMindError::InvalidCognition("ticketed lease mismatch"));
                }
                if lease.lease_bond_posted < spec.min_lease_bond {
                    return Err(CommonsMindError::InvalidCognition("insufficient lease bond"));
                }
                validate_frontier_http11_request(&lease.canonical_request)
                    .map_err(CommonsMindError::InvalidCognition)?;
                lease
                    .attestation
                    .verify(&spec.notary_committee, &lease.wire)
                    .map_err(|e| CommonsMindError::VerifierRejected(format!("{e:?}")))?;
            }
        }
        verifier.verify_cognition(spec, &canonical_prompt, &self.cognition)?;

        if let Some(terms) = &self.pay_channel_terms {
            let reservation = terms.reservation().map_err(|e| {
                CommonsMindError::VaultMismatch(match e {
                    dregg_tab::vault::VaultError::Overflow => "channel reservation overflow",
                    _ => "invalid PayChannel terms",
                })
            })?;
            if reservation > self.proposed_spend {
                return Err(CommonsMindError::EpochSpendCapExceeded {
                    epoch_spent,
                    proposed: reservation,
                    max_epoch_spend: self.proposed_spend,
                });
            }
        }

        Ok(KeeperStepCheck {
            canonical_prompt,
            next_epoch_spent,
            next_vault_free,
            next_mail_gas_escrow,
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Canonical frontier HTTP/1.1 request validator
// ---------------------------------------------------------------------------------------------

fn json_string_end(bytes: &[u8], quote: usize) -> Option<usize> {
    let mut i = quote + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return Some(i + 1),
            _ => i += 1,
        }
    }
    None
}

fn json_key_value_positions(bytes: &[u8]) -> Vec<(Vec<u8>, usize)> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            if let Some(end) = json_string_end(bytes, i) {
                let mut j = end;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() { j += 1; }
                if j < bytes.len() && bytes[j] == b':' {
                    out.push((bytes[i + 1..end - 1].to_vec(), j + 1));
                }
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn json_value_token<'a>(bytes: &'a [u8], mut pos: usize) -> &'a [u8] {
    while pos < bytes.len() && bytes[pos].is_ascii_whitespace() { pos += 1; }
    let start = pos;
    while pos < bytes.len() && !matches!(bytes[pos], b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n') {
        pos += 1;
    }
    &bytes[start..pos]
}

/// Validate the exact frontier request shape that may be attested through `zkTLS`.
///
/// This is deliberately syntactic rather than provider-convenient: HTTP/2/3 and streaming are not
/// representable in the non-streaming zkTLS transcript; the bearer-header template is pinned so a
/// Sybil cannot manufacture a malformed-header `400`; and a positive nonzero `temperature` is
/// mandatory so the keeper cannot shadow-preview the completion with deterministic sampling.
pub fn validate_frontier_http11_request(request: &[u8]) -> Result<(), &'static str> {
    let text = core::str::from_utf8(request).map_err(|_| "frontier request must be UTF-8")?;
    let (head, body) = text.split_once("\r\n\r\n").ok_or("frontier request must use CRLF header termination")?;
    let mut lines = head.split("\r\n");
    let request_line = lines.next().ok_or("missing HTTP request line")?;
    let parts: Vec<_> = request_line.split(' ').collect();
    if parts.len() != 3 || parts[2] != "HTTP/1.1" {
        return Err("frontier request must be HTTP/1.1");
    }
    if parts[0] != "POST" || !parts[1].starts_with('/') {
        return Err("frontier request must be a POST origin-form request");
    }

    let mut authorization_exact = 0usize;
    let mut content_length = None::<usize>;
    let mut content_type_json = false;
    for line in lines {
        let (name, value) = line.split_once(':').ok_or("malformed HTTP header")?;
        let lower = name.to_ascii_lowercase();
        if lower == "authorization" {
            if name != "Authorization" || !value.starts_with(" Bearer ") || value.trim_end() == " Bearer" {
                return Err("Authorization header must use the pinned `Authorization: Bearer ` template");
            }
            authorization_exact += 1;
        }
        if lower == "transfer-encoding" || lower == "upgrade" {
            return Err("streaming/upgrade transfer headers are not attestable");
        }
        if lower == "connection" && value.to_ascii_lowercase().contains("upgrade") {
            return Err("connection upgrade is not attestable");
        }
        if lower == "accept" && value.to_ascii_lowercase().contains("text/event-stream") {
            return Err("server-sent events are not non-streaming");
        }
        if lower == "content-length" {
            if content_length.is_some() { return Err("duplicate Content-Length"); }
            content_length = Some(value.trim().parse::<usize>().map_err(|_| "invalid Content-Length")?);
        }
        if lower == "content-type" && value.to_ascii_lowercase().starts_with(" application/json") {
            content_type_json = true;
        }
    }
    if authorization_exact != 1 {
        return Err("exactly one pinned Authorization bearer header is required");
    }
    if !content_type_json {
        return Err("frontier request must be application/json");
    }
    if content_length.ok_or("missing Content-Length")? != body.len() {
        return Err("Content-Length does not match canonical request body");
    }

    let keys = json_key_value_positions(body.as_bytes());
    let stream_positions: Vec<_> = keys.iter().filter(|(k, _)| k == b"stream").map(|(_, p)| *p).collect();
    if stream_positions.len() != 1 {
        return Err("canonical request must contain exactly one stream field");
    }
    if json_value_token(body.as_bytes(), stream_positions[0]) != b"false" {
        return Err("canonical request must pin stream:false");
    }
    let temperature_positions: Vec<_> = keys.iter().filter(|(k, _)| k == b"temperature").map(|(_, p)| *p).collect();
    if temperature_positions.len() != 1 {
        return Err("canonical request must contain exactly one nonzero temperature field");
    }
    let tok = json_value_token(body.as_bytes(), temperature_positions[0]);
    let temperature = core::str::from_utf8(tok).ok().and_then(|v| v.parse::<f64>().ok())
        .ok_or("temperature must be a JSON number")?;
    if !temperature.is_finite() || temperature == 0.0 {
        return Err("temperature:0 deterministic preview is forbidden");
    }
    if temperature < 0.0 {
        return Err("temperature must be positive ordinary sampling");
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Lifecycle, successor reaffirmation, deprecation canary, and integrated batch state
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommonsMindLifecycle {
    Active,
    Hibernating,
    Migrated,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SuccessorProposal {
    pin: Digest50,
    episodes: std::collections::BTreeSet<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeprecationClaim {
    pub claimant: PrincipalId,
    pub successor_pin: Digest50,
    pub bond: u64,
    pub claim_era: u64,
}

/// A trivial-canary `200 OK` offered against a pending deprecation claim: an unleased exchange
/// with the frontier provider, notarised by the `(t, N)` committee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanaryRefutation {
    pub refuter: PrincipalId,
    pub era: u64,
    pub wire: Box<ExchangeWire>,
    pub attestation: Box<ThresholdSessionAttestation>,
}

/// The outcome of a refuted deprecation claim: the claimant's bond is slashed to the refuter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeprecationRefuted {
    pub claimant: PrincipalId,
    pub refuter: PrincipalId,
    pub slashed_bond: u64,
}

/// Coupled Veil `CommonsMind` keeper state. This is the Rust counterpart of the coupled
/// `veil/CommonsMind.lean` machine: lifecycle and treasury accounting are not comments around
/// keeper evidence but state transitions enforced here.
///
/// The state holds the agent's current tree root and epoch, so a keeper step is checked against
/// what the state last accepted rather than against values the keeper supplies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommonsMindState {
    pub lifecycle: CommonsMindLifecycle,
    pub substrate: CognitionSubstrate,
    pub agent_treasury: u64,
    pub mail_gas_escrow: u64,
    epoch_spent: u64,
    episode_seq: u64,
    pub silent_eras: u64,
    pub self_wakeup_pending: bool,
    pub sealed_batch: Option<SealedInboxBatch>,
    pub forfeited_lease_fees: u64,
    current_tree_root: Digest50,
    current_epoch: u64,
    successor_proposal: Option<SuccessorProposal>,
    /// The last applied episode that cast a successor vote; each episode votes at most once.
    last_successor_vote: Option<u64>,
    deprecation_claim: Option<DeprecationClaim>,
}

impl CommonsMindState {
    pub fn new(
        spec: &CommonsMindSpec,
        genesis_tree_root: Digest50,
        genesis_epoch: u64,
        agent_treasury: u64,
        mail_gas_escrow: u64,
    ) -> Self {
        Self {
            lifecycle: CommonsMindLifecycle::Active,
            substrate: spec.initial_substrate,
            agent_treasury,
            mail_gas_escrow,
            epoch_spent: 0,
            episode_seq: 0,
            silent_eras: 0,
            self_wakeup_pending: false,
            sealed_batch: None,
            forfeited_lease_fees: 0,
            current_tree_root: genesis_tree_root,
            current_epoch: genesis_epoch,
            successor_proposal: None,
            last_successor_vote: None,
            deprecation_claim: None,
        }
    }

    pub fn current_tree_root(&self) -> &Digest50 {
        &self.current_tree_root
    }

    pub fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    pub fn epoch_spent(&self) -> u64 {
        self.epoch_spent
    }

    /// The sequence number the next keeper step must carry.
    pub fn episode_seq(&self) -> u64 {
        self.episode_seq
    }

    /// The anchor a bundle for the next step is validated against, given the host's inbox view.
    pub fn anchor(&self, inbox: HostInboxAnchor) -> KeeperStepAnchor {
        KeeperStepAnchor {
            current_tree_root: self.current_tree_root,
            current_epoch: self.current_epoch,
            epoch_spent: self.epoch_spent,
            inbox,
        }
    }

    pub fn deprecation_claim(&self) -> Option<&DeprecationClaim> {
        self.deprecation_claim.as_ref()
    }

    pub fn successor_reaffirmation_count(&self) -> usize {
        self.successor_proposal.as_ref().map_or(0, |p| p.episodes.len())
    }

    /// Silence only hibernates. It never changes the substrate and never auto-migrates.
    pub fn observe_silent_era(&mut self, spec: &CommonsMindSpec) {
        self.silent_eras += 1;
        if self.lifecycle == CommonsMindLifecycle::Active && self.silent_eras >= spec.dormancy_eras {
            self.lifecycle = CommonsMindLifecycle::Hibernating;
        }
    }

    /// Enter `new_epoch` and reset the per-epoch spend. Epochs only move forward, so the
    /// `CLOSURE` cap cannot be refreshed by re-entering the current epoch.
    pub fn roll_epoch(&mut self, new_epoch: u64) -> Result<(), CommonsMindError> {
        if new_epoch <= self.current_epoch {
            return Err(CommonsMindError::InvalidLifecycle("epochs must strictly increase"));
        }
        self.current_epoch = new_epoch;
        self.epoch_spent = 0;
        Ok(())
    }

    pub fn fund_mail_gas(&mut self, amount: u64) -> Result<(), CommonsMindError> {
        self.mail_gas_escrow = self.mail_gas_escrow.checked_add(amount)
            .ok_or(CommonsMindError::MailPumpRejected("mail gas escrow overflow"))?;
        Ok(())
    }

    /// Only an active episode may schedule a treasury-funded wakeup. Hibernation freezes the keyless treasury.
    pub fn schedule_self_wakeup(&mut self) -> Result<(), CommonsMindError> {
        if self.lifecycle != CommonsMindLifecycle::Active {
            return Err(CommonsMindError::InvalidLifecycle("treasury is frozen while hibernating or migrated"));
        }
        self.self_wakeup_pending = true;
        Ok(())
    }

    /// Validate and apply one keeper step, including direct `SealedInboxBatch` integration for
    /// frontier `zkTLS` cognition. The bundle must start from the current tree root and epoch and
    /// repeat the host's `inbox` anchor; a frontier step is accepted only for the current lease
    /// holder. On success the tree root advances to `bundle.post_tree_root` and a frontier step
    /// consumes exactly its sealed batch. On error nothing changes.
    pub fn apply_keeper_step(
        &mut self,
        spec: &CommonsMindSpec,
        vault: &UserVault,
        inbox: HostInboxAnchor,
        verifier: &dyn CommonsMindCognitionVerifier,
        bundle: &KeeperStepBundle,
    ) -> Result<KeeperStepCheck, CommonsMindError> {
        if self.lifecycle != CommonsMindLifecycle::Active {
            return Err(CommonsMindError::InvalidLifecycle("keeper steps require an active mind"));
        }
        if bundle.episode_seq != self.episode_seq {
            return Err(CommonsMindError::InvalidLifecycle("episode sequence mismatch"));
        }
        // What the step says of the state is compared before its evidence is read.
        match bundle.wakeup {
            WakeupKind::ExternalMail { mail_gas_escrow } if mail_gas_escrow != self.mail_gas_escrow => {
                return Err(CommonsMindError::MailPumpRejected("bundle escrow does not match state escrow"));
            }
            WakeupKind::SelfScheduledWakeup if !self.self_wakeup_pending => {
                return Err(CommonsMindError::InvalidLifecycle("self wakeup was not scheduled by a prior episode"));
            }
            _ => {}
        }
        let check = bundle.validate_envelope(spec, vault, &self.anchor(inbox), verifier)?;
        let frontier = matches!(bundle.cognition, CognitionEvidence::ThresholdDeferredNotary(_));
        if frontier {
            let batch = self.sealed_batch.as_ref()
                .ok_or(CommonsMindError::InvalidLifecycle("frontier cognition has no sealed inbox batch"))?;
            if batch.lease_holder() != Some(bundle.keeper) {
                return Err(CommonsMindError::InvalidLifecycle("frontier keeper does not hold the batch lease"));
            }
        }
        let next_mail_gas_escrow = match bundle.wakeup {
            WakeupKind::ExternalMail { .. } => Some(check.next_mail_gas_escrow.ok_or(
                CommonsMindError::MailPumpRejected("external mail step without an escrow remainder"),
            )?),
            WakeupKind::SelfScheduledWakeup => None,
        };
        // Last fallible action: `execute` checks the holder before it changes the batch.
        if frontier {
            let batch = self.sealed_batch.as_mut()
                .ok_or(CommonsMindError::InvalidLifecycle("frontier cognition has no sealed inbox batch"))?;
            batch.execute(bundle.keeper).map_err(CommonsMindError::Lease)?;
        }
        match next_mail_gas_escrow {
            Some(rem) => self.mail_gas_escrow = rem,
            None => {
                self.self_wakeup_pending = false;
                self.agent_treasury = check.next_vault_free;
            }
        }
        self.epoch_spent = check.next_epoch_spent;
        self.current_tree_root = bundle.post_tree_root;
        self.episode_seq += 1;
        self.silent_eras = 0;
        Ok(check)
    }

    /// Report the lease holder's three-way HTTP fault. Credential faults forfeit the lease fee;
    /// transient faults are retryable at zero penalty; prompt rejection feeds the distinct-keeper
    /// poison quorum implemented by `SealedInboxBatch`.
    pub fn report_frontier_fault(
        &mut self,
        keeper: PrincipalId,
        fault: HttpFault,
        lease_fee: u64,
    ) -> Result<(), CommonsMindError> {
        let batch = self.sealed_batch.as_mut()
            .ok_or(CommonsMindError::InvalidLifecycle("no sealed batch"))?;
        let forfeits = batch.report_fault(keeper, fault)
            .map_err(|_| CommonsMindError::InvalidLifecycle("fault reporter is not the batch lease holder"))?;
        if forfeits {
            self.forfeited_lease_fees = self.forfeited_lease_fees.checked_add(lease_fee)
                .ok_or(CommonsMindError::MailPumpRejected("forfeited lease fee overflow"))?;
        }
        Ok(())
    }

    /// Record the successor vote of the episode just applied: reaffirm one successor pin, or
    /// cancel the pending proposal by dissenting (`None`). The episode is the state's own last
    /// applied one and votes at most once, so the `k` reaffirmations are `k` distinct accepted
    /// episodes and no caller can name episodes of its choosing.
    pub fn record_successor_episode(
        &mut self,
        spec: &CommonsMindSpec,
        reaffirmed_pin: Option<Digest50>,
    ) -> Result<(), CommonsMindError> {
        if self.lifecycle != CommonsMindLifecycle::Active {
            return Err(CommonsMindError::InvalidLifecycle("successor votes require an active mind"));
        }
        let episode = self.episode_seq.checked_sub(1)
            .ok_or(CommonsMindError::InvalidLifecycle("no episode has been applied yet"))?;
        if self.last_successor_vote == Some(episode) {
            return Err(CommonsMindError::InvalidLifecycle("this episode already cast its successor vote"));
        }
        self.last_successor_vote = Some(episode);
        let Some(pin) = reaffirmed_pin else {
            self.successor_proposal = None;
            return Ok(());
        };
        let mut proposal = self.successor_proposal.take().unwrap_or(SuccessorProposal { pin, episodes: Default::default() });
        if proposal.pin != pin {
            return Ok(());
        }
        proposal.episodes.insert(episode);
        if proposal.episodes.len() >= spec.successor_reaffirmations_k as usize {
            self.lifecycle = CommonsMindLifecycle::Migrated;
        } else {
            self.successor_proposal = Some(proposal);
        }
        Ok(())
    }

    pub fn claim_deprecation(
        &mut self,
        spec: &CommonsMindSpec,
        claimant: PrincipalId,
        successor_pin: Digest50,
        bond: u64,
        era: u64,
    ) -> Result<(), CommonsMindError> {
        if bond < spec.min_worker_bond {
            return Err(CommonsMindError::InvalidLifecycle("deprecation claim is underbonded"));
        }
        if self.deprecation_claim.is_some() {
            return Err(CommonsMindError::InvalidLifecycle("deprecation claim already active"));
        }
        self.deprecation_claim = Some(DeprecationClaim { claimant, successor_pin, bond, claim_era: era });
        Ok(())
    }

    /// A successful unleased trivial-canary `200 OK` inside the challenge window
    /// `[claim_era, claim_era + deprecation_window_eras]` refutes the universal-negative deprecation
    /// claim: the claimant bond is slashed to the refuter. The claimant cannot refute itself, and
    /// `verifier` must accept the canary (its notarised exchange, status and refuter binding).
    /// On error the claim stays pending.
    pub fn refute_deprecation_with_canary(
        &mut self,
        spec: &CommonsMindSpec,
        verifier: &dyn CommonsMindCognitionVerifier,
        canary: &CanaryRefutation,
    ) -> Result<DeprecationRefuted, CommonsMindError> {
        let claim = self.deprecation_claim.as_ref()
            .ok_or(CommonsMindError::InvalidLifecycle("no active deprecation claim"))?;
        let window_end = claim.claim_era.saturating_add(spec.deprecation_window_eras);
        if canary.era < claim.claim_era || canary.era > window_end {
            return Err(CommonsMindError::InvalidLifecycle("canary refutation outside challenge window"));
        }
        if canary.refuter == claim.claimant {
            return Err(CommonsMindError::InvalidLifecycle("a claimant cannot refute its own claim"));
        }
        verifier.verify_canary(spec, claim, canary)?;
        let refuted = DeprecationRefuted {
            claimant: claim.claimant,
            refuter: canary.refuter,
            slashed_bond: claim.bond,
        };
        self.deprecation_claim = None;
        Ok(refuted)
    }

    /// If the window closes with no canary refutation, the bonded universal-negative claim survives
    /// and migration to its pinned successor is authorized.
    pub fn finalize_deprecation(&mut self, spec: &CommonsMindSpec, era: u64) -> Result<(), CommonsMindError> {
        let Some(claim) = &self.deprecation_claim else {
            return Err(CommonsMindError::InvalidLifecycle("no active deprecation claim"));
        };
        if era <= claim.claim_era.saturating_add(spec.deprecation_window_eras) {
            return Err(CommonsMindError::InvalidLifecycle("deprecation challenge window still open"));
        }
        self.deprecation_claim = None;
        self.lifecycle = CommonsMindLifecycle::Migrated;
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// Sealed inbox batches: three-way HTTP fault split, poison quorum and binary split
// ---------------------------------------------------------------------------------------------

/// How the frontier provider answered the lease holder's attempt on a sealed batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HttpFault {
    /// `401 / 403 / 429`: the keeper's credential. The batch is not consumed and the keeper
    /// forfeits its lease fee.
    Credential,
    /// `5xx`: the provider. The batch is not consumed and nobody pays.
    Transient,
    /// `400 / 413 / 422`: the prompt. Counted once per keeper towards the poison quorum. The
    /// caller reports it only from an attested exchange whose request used the pinned
    /// `Authorization` header template, so a keeper cannot make one with a malformed header.
    PromptRejected,
}

/// Why an action on a sealed batch was refused. Nothing changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseRefusal {
    /// `lo > hi`, or a poison quorum of zero keepers.
    BadBatch,
    /// The batch was executed or quarantined.
    Resolved,
    /// Another lease is live.
    LeaseHeld,
    /// The keeper already attested a prompt rejection of this batch: it has nothing new to say
    /// about it, and leasing it again would only keep others out.
    AlreadyAttested400,
    /// The poison quorum is reached: the batch waits for [`SealedInboxBatch::resolve_400_quorum`],
    /// and no lease may delay that.
    PoisonQuorumReached,
    /// The caller does not hold the lease.
    NotLeaseHolder,
    /// Fewer keepers than the quorum attested a prompt rejection, or a lease is live.
    QuorumNotReached,
}

/// What a resolved poison quorum did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuorumResolution {
    /// The batch was narrowed to its lower half `[lo, hi]`; the rest returns to the queue.
    Split { lo: u64, hi: u64 },
    /// The batch was one message: it is refused as poison.
    Quarantined { mail: u64 },
}

/// How a batch ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchEnd {
    Executed { lo: u64, hi: u64 },
    Quarantined { mail: u64 },
}

/// A sealed span `[lo, hi]` of queued mail with its lease and its prompt-rejection attestations
/// (`veil/CommonsMind/HttpFaultBinarySplit.lean`).
///
/// A lease is refused to a keeper that already attested a rejection of the batch, and to
/// everyone once `poison_quorum_m` keepers have. Without the first rule one keeper re-leases and
/// re-attests forever while the count stands still; without the second, leases taken after the
/// quorum keep `resolve_400_quorum` (which needs the lease free) from ever running. The model
/// checker found both as lassos, and with both rules proves that a batch with a poison message
/// reaches its quarantine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedInboxBatch {
    lo: u64,
    hi: u64,
    poison_quorum_m: u32,
    lease_holder: Option<PrincipalId>,
    obs400_keepers: std::collections::BTreeSet<PrincipalId>,
    end: Option<BatchEnd>,
}

impl SealedInboxBatch {
    /// Seal the queued mail `[lo, hi]`; `poison_quorum_m >= 1` keepers must attest a prompt
    /// rejection before the batch splits.
    pub fn seal(lo: u64, hi: u64, poison_quorum_m: u32) -> Result<Self, LeaseRefusal> {
        if lo > hi || poison_quorum_m == 0 {
            return Err(LeaseRefusal::BadBatch);
        }
        Ok(Self { lo, hi, poison_quorum_m, lease_holder: None, obs400_keepers: Default::default(), end: None })
    }

    pub fn span(&self) -> (u64, u64) {
        (self.lo, self.hi)
    }

    pub fn lease_holder(&self) -> Option<PrincipalId> {
        self.lease_holder
    }

    pub fn end(&self) -> Option<BatchEnd> {
        self.end
    }

    /// The keepers that attested a prompt rejection of the batch as it is now.
    pub fn obs400_keepers(&self) -> impl Iterator<Item = PrincipalId> + '_ {
        self.obs400_keepers.iter().copied()
    }

    fn quorum_reached(&self) -> bool {
        self.obs400_keepers.len() >= self.poison_quorum_m as usize
    }

    fn live(&self) -> Result<(), LeaseRefusal> {
        if self.end.is_some() { Err(LeaseRefusal::Resolved) } else { Ok(()) }
    }

    fn holder(&self, keeper: PrincipalId) -> Result<(), LeaseRefusal> {
        self.live()?;
        if self.lease_holder == Some(keeper) { Ok(()) } else { Err(LeaseRefusal::NotLeaseHolder) }
    }

    /// `acquire_lease`.
    pub fn acquire_lease(&mut self, keeper: PrincipalId) -> Result<(), LeaseRefusal> {
        self.live()?;
        if self.lease_holder.is_some() {
            return Err(LeaseRefusal::LeaseHeld);
        }
        if self.obs400_keepers.contains(&keeper) {
            return Err(LeaseRefusal::AlreadyAttested400);
        }
        if self.quorum_reached() {
            return Err(LeaseRefusal::PoisonQuorumReached);
        }
        self.lease_holder = Some(keeper);
        Ok(())
    }

    /// The lease holder's attempt failed with `fault`: the lease is released and the batch is
    /// not consumed. Returns whether the keeper forfeits its lease fee.
    pub fn report_fault(&mut self, keeper: PrincipalId, fault: HttpFault) -> Result<bool, LeaseRefusal> {
        self.holder(keeper)?;
        self.lease_holder = None;
        if fault == HttpFault::PromptRejected {
            self.obs400_keepers.insert(keeper);
        }
        Ok(fault == HttpFault::Credential)
    }

    /// `http_200_execute`: the lease holder's attempt succeeded and the batch is consumed.
    pub fn execute(&mut self, keeper: PrincipalId) -> Result<BatchEnd, LeaseRefusal> {
        self.holder(keeper)?;
        self.lease_holder = None;
        self.obs400_keepers.clear();
        let end = BatchEnd::Executed { lo: self.lo, hi: self.hi };
        self.end = Some(end);
        Ok(end)
    }

    /// `resolve_400_quorum`: with the quorum reached and no lease live, a batch of several
    /// messages narrows to its lower half with a fresh attestation set, and a batch of one is
    /// quarantined. Anyone may call it.
    pub fn resolve_400_quorum(&mut self) -> Result<QuorumResolution, LeaseRefusal> {
        self.live()?;
        if self.lease_holder.is_some() || !self.quorum_reached() {
            return Err(LeaseRefusal::QuorumNotReached);
        }
        self.obs400_keepers.clear();
        if self.lo < self.hi {
            self.hi = self.lo + (self.hi - self.lo) / 2;
            Ok(QuorumResolution::Split { lo: self.lo, hi: self.hi })
        } else {
            self.end = Some(BatchEnd::Quarantined { mail: self.lo });
            Ok(QuorumResolution::Quarantined { mail: self.lo })
        }
    }
}

/// The host's cryptographic verdicts on keeper-supplied evidence. Every keeper step and every
/// canary goes through it; there is no path on which evidence is accepted unverified.
///
/// - `DreggWorkerScanSlash`: `worker_bond_id` is a registered worker with a live bond of at least
///   `spec.min_worker_bond` ([`decide_open_worker`]); every receipt verifies under that worker's
///   key and signs the pinned plan and model, the opened prompt, this episode's lease, its own
///   position, the run's chain, the pinned temperature, the seed's draw nonces and the listed
///   token ([`OpenReceiptFacts::decide`]); and, when the host holds the weights, recomputing each
///   step gives the same receipt;
/// - `ThresholdDeferredNotary`: `lease_bond_posted` is actually escrowed for this lease;
/// - `OpenWeightsProved`: the certificate verifies against the model file the host holds, whose
///   pin is `spec.open_weights.model` ([`verify_proved_thought`]).
pub trait CommonsMindCognitionVerifier {
    fn verify_cognition(
        &self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        evidence: &CognitionEvidence,
    ) -> Result<(), CommonsMindError>;

    /// The canary's `(t, N)` attestation verifies against `spec.notary_committee` for exactly its
    /// wire, the opened response is a `200 OK` to the pinned trivial canary request, and the
    /// exchange is bound to `canary.refuter`.
    fn verify_canary(
        &self,
        spec: &CommonsMindSpec,
        claim: &DeprecationClaim,
        canary: &CanaryRefutation,
    ) -> Result<(), CommonsMindError>;
}

pub trait CommonsMindTreasuryAdapter {
    fn open_or_settle_channel(
        &mut self,
        spec: &CommonsMindSpec,
        bundle: &KeeperStepBundle,
        check: &KeeperStepCheck,
    ) -> Result<Option<PayChannel>, CommonsMindError>;
}

/// The keyless vault as its own treasury. For an accepted step that spends, it opens the step's
/// channel, which moves `cap_ticks * unit_price` from the free balance to a reservation only the
/// channel's payee can settle, and what the step proposed beyond that reservation leaves the
/// vault for the caller to pay `bundle.keeper`. The free balance is then the step's
/// `next_vault_free`. A step that spends nothing, or a vault that moved since the step was
/// checked, changes nothing.
impl CommonsMindTreasuryAdapter for UserVault {
    fn open_or_settle_channel(
        &mut self,
        _spec: &CommonsMindSpec,
        bundle: &KeeperStepBundle,
        check: &KeeperStepCheck,
    ) -> Result<Option<PayChannel>, CommonsMindError> {
        if check.next_mail_gas_escrow.is_some() || bundle.proposed_spend == 0 {
            return Ok(None);
        }
        let mut next = *self;
        let refused = |_| CommonsMindError::VaultMismatch("vault refused the step's channel or fee");
        let (channel, reserved) = match &bundle.pay_channel_terms {
            Some(terms) => {
                let reserved = terms.reservation().map_err(refused)?;
                (Some(next.open_channel(terms, 0).map_err(refused)?), reserved)
            }
            None => (None, 0),
        };
        // `validate_envelope` accepted the step only with `reserved <= proposed_spend`.
        let fee = bundle.proposed_spend.checked_sub(reserved).ok_or(CommonsMindError::VaultMismatch(
            "channel reservation exceeds the step's spend",
        ))?;
        if fee > 0 {
            next.withdraw_free(fee).map_err(refused)?;
        }
        if next.free_balance != check.next_vault_free {
            return Err(CommonsMindError::VaultMismatch("vault moved since the step was checked"));
        }
        *self = next;
        Ok(channel)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prefix_umem::{PrefixRadixUmem, UmemRegionSlot};
    use dsig_twist::UmemRoot;

    fn test_pin() -> OpenWeightsPin {
        OpenWeightsPin {
            plan: [0x51; 32],
            model: [0x52; 32],
            temperature_q16: 65_536,
            max_thought_tokens: 3,
            cortex_window: 4,
        }
    }

    fn cortex_page(cortex: &[u32]) -> PrefixRadixUmem {
        PrefixRadixUmem::Leaf(UmemRegionSlot::RwTwistPage {
            log_words: 10,
            page_commit: cortex_digest(cortex),
            twist_root: None,
        })
    }

    fn sample_tree() -> PrefixRadixUmem {
        PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(10, UmemRoot::D32([0x11; 32]))),
            PrefixRadixUmem::branch(
                PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [0x22; 50] }),
                PrefixRadixUmem::Leaf(UmemRegionSlot::RoShoutPage { log_words: 8, table_commit: [0x33; 50] }),
            ),
        )
    }

    /// A host verdict for tests: cognition is accepted unless `reject_cognition`, and a canary
    /// only from a refuter in `canary_refuters`.
    struct HostVerdict {
        reject_cognition: bool,
        canary_refuters: Vec<PrincipalId>,
    }

    impl CommonsMindCognitionVerifier for HostVerdict {
        fn verify_cognition(
            &self,
            _spec: &CommonsMindSpec,
            _canonical_prompt: &Digest50,
            _evidence: &CognitionEvidence,
        ) -> Result<(), CommonsMindError> {
            if self.reject_cognition {
                Err(CommonsMindError::VerifierRejected("host rejected the cognition".into()))
            } else {
                Ok(())
            }
        }

        fn verify_canary(
            &self,
            _spec: &CommonsMindSpec,
            _claim: &DeprecationClaim,
            canary: &CanaryRefutation,
        ) -> Result<(), CommonsMindError> {
            if self.canary_refuters.contains(&canary.refuter) {
                Ok(())
            } else {
                Err(CommonsMindError::VerifierRejected("canary not bound to refuter".into()))
            }
        }
    }

    const ACCEPT: HostVerdict = HostVerdict { reject_cognition: false, canary_refuters: Vec::new() };

    fn canary(refuter: PrincipalId, era: u64) -> CanaryRefutation {
        use panzk_zktls::key_schedule::WireRecord;
        let record = || WireRecord { ciphertext: vec![0u8; 32], tag: [0u8; 16] };
        let transcript = panzk_zktls::threshold_notary::SessionExchangeTranscript {
            threshold: 2,
            committee_size: 3,
            committee_digest: [0u8; 50],
            share_commitments: vec![[0u8; 50]; 3],
            sni_hostname: b"api.example".to_vec(),
            timestamp_unix_s: 0,
            hello_hash: [0u8; 32],
            handshake_hash: [0u8; 32],
            server_handshake_traffic_secret: [0u8; 32],
            request_seq: 0,
            request_digest: [0u8; 50],
            response_seq: 0,
            response_digest: [0u8; 50],
        };
        CanaryRefutation {
            refuter,
            era,
            wire: Box::new(ExchangeWire { request_seq: 0, request: record(), response_seq: 0, response: record() }),
            attestation: Box::new(ThresholdSessionAttestation::assemble(transcript, Vec::new())),
        }
    }

    /// The two lassos of `veil/CommonsMind/HttpFaultBinarySplit.lean`, and the run to quarantine.
    #[test]
    fn keepers_that_attested_400_cannot_lease_again_and_a_quorum_closes_leasing() {
        use HttpFault::{Credential, PromptRejected, Transient};
        assert_eq!(SealedInboxBatch::seal(3, 2, 2), Err(LeaseRefusal::BadBatch));
        assert_eq!(SealedInboxBatch::seal(0, 3, 0), Err(LeaseRefusal::BadBatch));
        // Mail 0 is poison in the batch [0, 3]; the quorum is two keepers.
        let mut b = SealedInboxBatch::seal(0, 3, 2).unwrap();
        b.acquire_lease(1).unwrap();
        assert_eq!(b.acquire_lease(2), Err(LeaseRefusal::LeaseHeld));
        assert_eq!(b.report_fault(2, PromptRejected), Err(LeaseRefusal::NotLeaseHolder));
        assert_eq!(b.resolve_400_quorum(), Err(LeaseRefusal::QuorumNotReached));
        assert_eq!(b.report_fault(1, PromptRejected), Ok(false));

        // Lasso 1: keeper 1 leases and attests again and again; the count stays at one.
        assert_eq!(b.acquire_lease(1), Err(LeaseRefusal::AlreadyAttested400));
        assert_eq!(b.obs400_keepers().collect::<Vec<_>>(), vec![1]);
        assert_eq!(b.resolve_400_quorum(), Err(LeaseRefusal::QuorumNotReached));

        // Credential and transient faults release the lease, count nothing, and only the first
        // costs the keeper its fee.
        b.acquire_lease(3).unwrap();
        assert_eq!(b.report_fault(3, Credential), Ok(true));
        b.acquire_lease(3).unwrap();
        assert_eq!(b.report_fault(3, Transient), Ok(false));
        assert_eq!(b.obs400_keepers().count(), 1);

        b.acquire_lease(2).unwrap();
        assert_eq!(b.resolve_400_quorum(), Err(LeaseRefusal::QuorumNotReached));
        b.report_fault(2, PromptRejected).unwrap();

        // Lasso 2: with the quorum reached, a lease by anyone (attested or fresh) would hold
        // off the resolution.
        for keeper in [1, 2, 3, 4] {
            assert!(matches!(b.acquire_lease(keeper), Err(LeaseRefusal::AlreadyAttested400 | LeaseRefusal::PoisonQuorumReached)));
        }
        assert_eq!(b.acquire_lease(4), Err(LeaseRefusal::PoisonQuorumReached));
        assert_eq!(b.lease_holder(), None);
        assert_eq!(b.resolve_400_quorum(), Ok(QuorumResolution::Split { lo: 0, hi: 1 }));

        // The narrowed batch starts with no attestation: the same keepers may lease it.
        assert_eq!(b.obs400_keepers().count(), 0);
        for (level, expected) in [QuorumResolution::Split { lo: 0, hi: 0 }, QuorumResolution::Quarantined { mail: 0 }].into_iter().enumerate() {
            for keeper in [1, 2] {
                b.acquire_lease(keeper).unwrap();
                b.report_fault(keeper, PromptRejected).unwrap();
                assert_eq!(b.acquire_lease(keeper), Err(LeaseRefusal::AlreadyAttested400), "level {level}");
            }
            assert_eq!(b.resolve_400_quorum(), Ok(expected));
        }
        assert_eq!(b.end(), Some(BatchEnd::Quarantined { mail: 0 }));
        assert_eq!(b.acquire_lease(4), Err(LeaseRefusal::Resolved));
        assert_eq!(b.resolve_400_quorum(), Err(LeaseRefusal::Resolved));

        // Every schedule ends: each keeper attests a batch at most once, so a batch of `n`
        // messages sees at most `m` attestations per level and `1 + log2(n)` levels. Here every
        // keeper retries greedily on a batch whose every prefix is rejected.
        let (m, keepers) = (3u32, 5u64);
        let mut b = SealedInboxBatch::seal(0, 1023, m).unwrap();
        let (mut attestations, mut resolutions) = (0u32, 0u32);
        while b.end().is_none() {
            let before = attestations;
            for keeper in 0..keepers {
                if b.acquire_lease(keeper).is_ok() {
                    b.report_fault(keeper, PromptRejected).unwrap();
                    attestations += 1;
                }
            }
            if b.resolve_400_quorum().is_ok() {
                resolutions += 1;
            }
            assert!(attestations > before || b.end().is_some(), "no progress");
        }
        assert_eq!((resolutions, attestations), (11, 11 * m));
        assert_eq!(b.end(), Some(BatchEnd::Quarantined { mail: 0 }));

        // An honest batch executes for its lease holder alone.
        let mut b = SealedInboxBatch::seal(4, 9, 2).unwrap();
        assert_eq!(b.execute(1), Err(LeaseRefusal::NotLeaseHolder));
        b.acquire_lease(1).unwrap();
        assert_eq!(b.execute(1), Ok(BatchEnd::Executed { lo: 4, hi: 9 }));
        assert_eq!(b.acquire_lease(2), Err(LeaseRefusal::Resolved));
    }

    #[test]
    fn commons_mind_enforces_mail_pump_floor_reserve_and_seed_binding() {
        let treasury = KeylessVaultTreasury {
            settle_dom: [0xA1; 32],
            vault_owner_pda: [0xB2; 32],
            vault_nonce: [0xC3; 32],
            asset_mint: [0u8; 32],
            asset_decimals: 9,
        };
        let committee = NotaryCommittee::new(2, vec![[1u8; 50], [2u8; 50], [3u8; 50]]).unwrap();
        let spec = CommonsMindSpec {
            bushel_id: 9,
            instance_id: 1,
            constitution_digest: [0x55; 50],
            constitution_mode: ConstitutionMode::Immutable,
            initial_substrate: CognitionSubstrate::OpenWeights,
            floor_prefix: BitPrefix::from_bits([false]),
            extension_prefix: BitPrefix::from_bits([true]),
            max_epoch_spend: 3,
            floor_reserve: 2,
            min_mail_gas: 1,
            dormancy_eras: 1,
            min_lease_bond: 10,
            notary_committee: committee,
            frontier_access: NotaryAccessStructure::TeeAndCommittee { min_tees_of_m: (2, 3), committee_t_of_n: (2, 3) },
            successor_reaffirmations_k: 3,
            deprecation_window_eras: 2,
            min_worker_bond: 100,
            treasury,
            open_weights: test_pin(),
            tool_plan: None,
        };
        let opened = |free: u64| {
            UserVault::opened(
                treasury.vault_owner_pda,
                treasury.vault_nonce,
                treasury.asset_mint,
                treasury.asset_decimals,
                treasury.settle_dom,
                free,
                [0, 0],
            )
            .unwrap()
        };
        let vault = opened(5);

        // The floor leaf holds the cortex; the extension subtree stays blind in every frame.
        let constitution = vec![7u32, 8];
        let cortex = vec![1u32, 2, 3];
        let mail = vec![vec![9u32, 10], vec![11]];
        let thought = vec![4u32, 5];
        let spec = CommonsMindSpec { constitution_digest: constitution_digest(&constitution), ..spec };
        let tree = sample_tree().set_at(&spec.floor_prefix, cortex_page(&cortex)).unwrap();
        let after = |thought: &[u32]| {
            tree.set_at(
                &spec.floor_prefix,
                cortex_page(&next_cortex(&cortex, thought, spec.open_weights.cortex_window)),
            )
            .unwrap()
        };
        let post_tree = after(&thought);
        assert_eq!(next_cortex(&cortex, &thought, 4), vec![2, 3, 4, 5]);
        let cortex_pre = cortex_digest(&cortex);
        let sealed_inbox = sealed_inbox_root(&mail);
        let beacon = [0x88; 32];
        let prompt = spec.canonical_prompt_digest(&cortex_pre, &sealed_inbox, 0);
        let seed = spec.open_weights_seed(&tree.root(), &sealed_inbox, &beacon);

        let frame_to = |post: &PrefixRadixUmem| {
            let frame = BlindFrameSpine::of_step(spec.target(), &spec.floor_prefix, &tree, post, None).unwrap();
            frame.verify_climb().unwrap();
            frame
        };
        let frame = frame_to(&post_tree);

        let inbox = HostInboxAnchor {
            sealed_inbox_root: sealed_inbox,
            seal_slot: 10,
            beacon: Some(VerifiedBeacon { slot: 11, value: beacon }),
        };
        let anchor = |epoch_spent: u64| KeeperStepAnchor {
            current_tree_root: tree.root(),
            current_epoch: 0,
            epoch_spent,
            inbox,
        };
        let opened_prompt = OpenPrompt { constitution: constitution.clone(), cortex: cortex.clone(), mail: mail.clone() };
        assert_eq!(opened_prompt.tokens(), vec![7, 8, 1, 2, 3, 9, 10, 11]);
        let mk = |wakeup: WakeupKind, proposed_spend: u64, derived_seed: Digest50| KeeperStepBundle {
            keeper: 777,
            epoch: 0,
            episode_seq: 0,
            wakeup,
            pre_tree_root: tree.root(),
            post_tree_root: post_tree.root(),
            cortex_pre_root: cortex_pre,
            sealed_inbox_root: sealed_inbox,
            cognition: CognitionEvidence::DreggWorkerScanSlash {
                worker_bond_id: [0x99; 32],
                prompt_digest: prompt,
                sealed_beacon: SealedBeaconWitness {
                    sealed_inbox_root: sealed_inbox,
                    seal_slot: 10,
                    beacon_slot: 11,
                    state_root: tree.root(),
                    beacon,
                    derived_seed,
                },
                prompt: opened_prompt.clone(),
                thought: thought.clone(),
                // The envelope counts receipts and leaves their bytes to the verifier.
                receipts: vec![vec![0xD1], vec![0xD2]],
            },
            proposed_spend,
            blind_frame: frame.clone(),
            pay_channel_terms: None,
            deltas: Vec::new(),
        };

        // 1. SelfScheduledWakeup within cap and preserving floor_reserve passes (`5 - 3 = 2 >= 2`).
        let ok = mk(WakeupKind::SelfScheduledWakeup, 3, seed).validate_envelope(&spec, &vault, &anchor(0), &ACCEPT).unwrap();
        assert_eq!(ok.next_vault_free, 2);

        // 2. Floor-reserve breach (`3 - 2 = 1 < 2`) is refused.
        assert!(matches!(
            mk(WakeupKind::SelfScheduledWakeup, 2, seed).validate_envelope(&spec, &opened(3), &anchor(0), &ACCEPT),
            Err(CommonsMindError::FloorReserveBreach { next_vault_free: 1, floor_reserve: 2 })
        ));

        // 3. Mail-pump attacker attempting to spend from `UserVault` on `ExternalMail` is refused.
        assert!(matches!(
            mk(WakeupKind::ExternalMail { mail_gas_escrow: 1 }, 1, seed).validate_envelope(&spec, &vault, &anchor(0), &ACCEPT),
            Err(CommonsMindError::MailPumpRejected(_))
        ));

        // 4. ExternalMail paying strictly from `mail_gas_escrow` passes with zero vault drain.
        let mail_ok = mk(WakeupKind::ExternalMail { mail_gas_escrow: 2 }, 0, seed)
            .validate_envelope(&spec, &vault, &anchor(0), &ACCEPT)
            .unwrap();
        assert_eq!(mail_ok.next_vault_free, 5);
        assert_eq!(mail_ok.next_mail_gas_escrow, Some(1));

        // 5. Frontier grinder supplying a mismatched seed is refused.
        let mut bad_seed = seed;
        bad_seed[0] ^= 1;
        assert_eq!(
            mk(WakeupKind::SelfScheduledWakeup, 1, bad_seed).validate_envelope(&spec, &vault, &anchor(0), &ACCEPT),
            Err(CommonsMindError::InvalidCognition("beacon seed mismatch"))
        );

        // 6. A frame stepping the extension instead of the floor is refused.
        let mut wrong = mk(WakeupKind::SelfScheduledWakeup, 1, seed);
        wrong.blind_frame.active_prefix = spec.extension_prefix.clone();
        wrong.blind_frame.blind_siblings.clear();
        assert!(matches!(wrong.validate_envelope(&spec, &vault, &anchor(0), &ACCEPT), Err(CommonsMindError::Umem(_))));

        // 7. T2-7: the bundle is compared with the host, not with itself.
        let good = mk(WakeupKind::SelfScheduledWakeup, 1, seed);
        let mut other_root = anchor(0);
        other_root.current_tree_root[0] ^= 1;
        assert_eq!(
            good.validate_envelope(&spec, &vault, &other_root, &ACCEPT),
            Err(CommonsMindError::AnchorMismatch("pre_tree_root is not the current tree root"))
        );
        let mut other_epoch = anchor(0);
        other_epoch.current_epoch = 1;
        assert!(matches!(good.validate_envelope(&spec, &vault, &other_epoch, &ACCEPT), Err(CommonsMindError::AnchorMismatch(_))));
        let mut other_inbox = anchor(0);
        other_inbox.inbox.sealed_inbox_root[0] ^= 1;
        assert!(matches!(good.validate_envelope(&spec, &vault, &other_inbox, &ACCEPT), Err(CommonsMindError::AnchorMismatch(_))));
        let mut no_beacon = anchor(0);
        no_beacon.inbox.beacon = None;
        assert!(matches!(good.validate_envelope(&spec, &vault, &no_beacon, &ACCEPT), Err(CommonsMindError::AnchorMismatch(_))));
        let mut ground_beacon = anchor(0);
        ground_beacon.inbox.beacon = Some(VerifiedBeacon { slot: 11, value: [0x89; 32] });
        assert_eq!(
            good.validate_envelope(&spec, &vault, &ground_beacon, &ACCEPT),
            Err(CommonsMindError::AnchorMismatch("beacon is not the host-verified beacon"))
        );
        let mut late_seal = anchor(0);
        late_seal.inbox.seal_slot = 9;
        assert!(matches!(good.validate_envelope(&spec, &vault, &late_seal, &ACCEPT), Err(CommonsMindError::AnchorMismatch(_))));

        // 8. The prompt the model read and the thought it produced are the ones the state
        // holds: each opened part must match its digest, the thought has one receipt per token
        // and stays within the constitution's bound, and the next cortex is the old one with
        // the thought appended. A host rejection of the receipts refuses the step too.
        let with = |edit: &dyn Fn(&mut OpenPrompt, &mut Vec<u32>, &mut Vec<Vec<u8>>)| {
            let mut bundle = good.clone();
            if let CognitionEvidence::DreggWorkerScanSlash { prompt, thought, receipts, .. } = &mut bundle.cognition {
                edit(prompt, thought, receipts);
            }
            bundle.validate_envelope(&spec, &vault, &anchor(0), &ACCEPT)
        };
        let refused = |r: Result<KeeperStepCheck, CommonsMindError>, part: &str| match r {
            Err(CommonsMindError::InvalidCognition(m)) => assert!(m.contains(part), "{m}"),
            other => panic!("expected a refusal naming {part}, got {other:?}"),
        };
        refused(with(&|p, _, _| p.constitution[0] ^= 1), "constitution");
        refused(with(&|p, _, _| p.cortex.push(0)), "cortex");
        refused(with(&|p, _, _| p.mail.swap(0, 1)), "mail");
        refused(with(&|p, _, _| p.mail[0].push(9)), "mail");
        refused(with(&|_, t, r| (t.clear(), r.clear()).0), "thought");
        refused(with(&|_, _, r| r.truncate(1)), "thought");
        refused(with(&|_, t, _| t[1] ^= 1), "post-state cortex");
        // Four tokens are over the bound of three even when the frame steps to their cortex.
        let long = vec![4u32, 5, 6, 7];
        let mut over = good.clone();
        over.post_tree_root = after(&long).root();
        over.blind_frame = frame_to(&after(&long));
        if let CognitionEvidence::DreggWorkerScanSlash { thought, receipts, .. } = &mut over.cognition {
            *thought = long.clone();
            *receipts = vec![vec![0xD0]; 4];
        }
        refused(over.validate_envelope(&spec, &vault, &anchor(0), &ACCEPT), "thought");
        // A frame whose floor page is not the cortex the prompt opened.
        let mut other_page = good.clone();
        other_page.cortex_pre_root = cortex_digest(&[1, 2]);
        if let CognitionEvidence::DreggWorkerScanSlash { prompt, prompt_digest, .. } = &mut other_page.cognition {
            prompt.cortex = vec![1, 2];
            *prompt_digest = spec.canonical_prompt_digest(&cortex_digest(&[1, 2]), &sealed_inbox, 0);
        }
        refused(other_page.validate_envelope(&spec, &vault, &anchor(0), &ACCEPT), "cortex");
        let refuse = HostVerdict { reject_cognition: true, canary_refuters: Vec::new() };
        assert!(matches!(good.validate_envelope(&spec, &vault, &anchor(0), &refuse), Err(CommonsMindError::VerifierRejected(_))));
        // Nobody's thought is read, or recomputed, for a step that is not paid for.
        for (wakeup, spend) in [(WakeupKind::SelfScheduledWakeup, 9), (WakeupKind::ExternalMail { mail_gas_escrow: 0 }, 0)] {
            assert!(matches!(
                mk(wakeup, spend, seed).validate_envelope(&spec, &vault, &anchor(0), &refuse),
                Err(CommonsMindError::EpochSpendCapExceeded { .. } | CommonsMindError::MailPumpRejected(_))
            ));
        }

        // The verifier's two decisions, as a host without weights would call them.
        decide_open_worker(&spec, Some(100)).unwrap();
        assert!(decide_open_worker(&spec, Some(99)).is_err());
        assert!(decide_open_worker(&spec, None).is_err());
        let facts = OpenReceiptFacts {
            index: 1,
            step: 1,
            temperature_q16: 65_536,
            signature: true,
            plan: true,
            model: true,
            prompt: true,
            lease: true,
            chain: true,
            draw: true,
            token: true,
        };
        facts.decide(&spec).unwrap();
        for (wrong, part) in [
            (OpenReceiptFacts { signature: false, ..facts }, "signature"),
            (OpenReceiptFacts { model: false, ..facts }, "model"),
            (OpenReceiptFacts { lease: false, ..facts }, "lease"),
            (OpenReceiptFacts { step: 0, ..facts }, "step"),
            (OpenReceiptFacts { temperature_q16: 0, ..facts }, "temperature"),
            (OpenReceiptFacts { draw: false, ..facts }, "draw"),
            (OpenReceiptFacts { token: false, ..facts }, "token"),
        ] {
            match wrong.decide(&spec) {
                Err(CommonsMindError::VerifierRejected(m)) => assert!(m.contains(part), "{m}"),
                other => panic!("{part}: {other:?}"),
            }
        }
        // The lease and the draw nonces move with the episode, the prompt, the seed and the step.
        let lease = spec.open_weights_lease(&prompt, &seed);
        assert_ne!(lease, spec.open_weights_lease(&spec.canonical_prompt_digest(&cortex_pre, &sealed_inbox, 1), &seed));
        assert_ne!(lease, spec.open_weights_lease(&prompt, &[0u8; 50]));
        let (client, server) = CommonsMindSpec::open_weights_draw(&seed, 0);
        assert_ne!(client, server);
        assert_ne!((client, server), CommonsMindSpec::open_weights_draw(&seed, 1));

        // 9. The state advances its root; a bundle from another root, a replay, or a stale
        // epoch is refused, and a refused step changes nothing.
        let mut st = CommonsMindState::new(&spec, tree.root(), 0, 5, 2);
        st.schedule_self_wakeup().unwrap();
        let mut detached = CommonsMindState::new(&spec, post_tree.root(), 0, 5, 2);
        detached.schedule_self_wakeup().unwrap();
        let before = detached.clone();
        assert!(matches!(
            detached.apply_keeper_step(&spec, &vault, inbox, &ACCEPT, &good),
            Err(CommonsMindError::AnchorMismatch(_))
        ));
        assert_eq!(detached, before);
        let mut stale = st.clone();
        assert!(stale.roll_epoch(0).is_err(), "re-entering the current epoch would refresh the cap");
        stale.roll_epoch(1).unwrap();
        assert!(matches!(
            stale.apply_keeper_step(&spec, &vault, inbox, &ACCEPT, &good),
            Err(CommonsMindError::AnchorMismatch("bundle epoch is not the current epoch"))
        ));
        let applied = st.apply_keeper_step(&spec, &vault, inbox, &ACCEPT, &good).unwrap();
        assert_eq!(st.current_tree_root(), &post_tree.root());
        assert_eq!((st.episode_seq(), st.epoch_spent(), st.agent_treasury), (1, 1, 4));

        // 10. Each accepted spend is a slice of the epoch's grant, handed to its keeper. The
        // slices of one epoch are adjacent, each attenuates the epoch grant, and a mail turn
        // or a step that spends nothing has none.
        let epoch_grant = spec.epoch_grant(0);
        let first = applied.spend_grant(&spec, &good).unwrap();
        assert_eq!((first.holder, first.offset, first.cap, first.expiry_era), (777, 0, 1, 0));
        assert!(first.attenuates(&epoch_grant) && first.permits(COMMONS_SPEND_BIT));
        let then = mk(WakeupKind::SelfScheduledWakeup, 2, seed);
        let second = then
            .validate_envelope(&spec, &vault, &anchor(1), &ACCEPT)
            .unwrap()
            .spend_grant(&spec, &then)
            .unwrap();
        assert_eq!((second.offset, second.cap), (1, 2));
        assert!(second.attenuates(&epoch_grant) && second.slice_disjoint(&first) && second.slices_adjacent(&first));
        assert!(mk(WakeupKind::SelfScheduledWakeup, 1, seed).validate_envelope(&spec, &vault, &anchor(3), &ACCEPT).is_err());
        let free = mk(WakeupKind::SelfScheduledWakeup, 0, seed);
        assert!(free.validate_envelope(&spec, &vault, &anchor(0), &ACCEPT).unwrap().spend_grant(&spec, &free).is_none());
        assert!(mail_ok.spend_grant(&spec, &mk(WakeupKind::ExternalMail { mail_gas_escrow: 2 }, 0, seed)).is_none());
        assert!(st.apply_keeper_step(&spec, &vault, inbox, &ACCEPT, &good).is_err(), "replay");
    }

    fn lifecycle_test_spec() -> CommonsMindSpec {
        CommonsMindSpec {
            bushel_id: 9,
            instance_id: 1,
            constitution_digest: [0x55; 50],
            constitution_mode: ConstitutionMode::Immutable,
            initial_substrate: CognitionSubstrate::FrontierZkTls,
            floor_prefix: BitPrefix::from_bits([false]),
            extension_prefix: BitPrefix::from_bits([true]),
            max_epoch_spend: 3,
            floor_reserve: 2,
            min_mail_gas: 1,
            dormancy_eras: 1,
            min_lease_bond: 10,
            notary_committee: NotaryCommittee::new(2, vec![[1u8; 50], [2u8; 50], [3u8; 50]]).unwrap(),
            frontier_access: NotaryAccessStructure::TeeAndCommittee { min_tees_of_m: (2, 3), committee_t_of_n: (2, 3) },
            successor_reaffirmations_k: 3,
            deprecation_window_eras: 2,
            min_worker_bond: 100,
            treasury: KeylessVaultTreasury {
                settle_dom: [0xA1; 32],
                vault_owner_pda: [0xB2; 32],
                vault_nonce: [0xC3; 32],
                asset_mint: [0u8; 32],
                asset_decimals: 9,
            },
            open_weights: test_pin(),
            tool_plan: None,
        }
    }

    fn canonical_request(body: &str) -> Vec<u8> {
        format!(
            "POST /v1/chat/completions HTTP/1.1\r\nHost: api.example\r\nAuthorization: Bearer <redacted>\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
            body.len(),
            body
        )
        .into_bytes()
    }

    /// An open-weights step whose evidence is a proof in the clear: the Lean-emitted nano model
    /// (`dsig-hypergraph/descriptors/clear_infer_nano.dsig.cbor`) samples the thought from the
    /// opened prompt under the beacon seed's draws, and the envelope accepts the step from a host
    /// that holds the model file and never runs the model.
    #[test]
    fn an_open_weights_thought_is_accepted_on_its_proof() {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../dsig-v2/crates/dsig-hypergraph/descriptors/clear_infer_nano.dsig.cbor"
        );
        let model = clear_infer::Model::load_pinned(&std::fs::read(path).unwrap(), clear_infer::CLEAR_INFER_NANO_PIN).unwrap();
        let treasury = KeylessVaultTreasury {
            settle_dom: [0xA1; 32],
            vault_owner_pda: [0xB2; 32],
            vault_nonce: [0xC3; 32],
            asset_mint: [0u8; 32],
            asset_decimals: 9,
        };
        // Two prompt tokens and three of thought: the shape of the model file's block circuit.
        let constitution = vec![7u32];
        let cortex: Vec<u32> = Vec::new();
        let mail = vec![vec![9u32]];
        let spec = CommonsMindSpec {
            bushel_id: 9,
            instance_id: 1,
            constitution_digest: constitution_digest(&constitution),
            constitution_mode: ConstitutionMode::Immutable,
            initial_substrate: CognitionSubstrate::OpenWeights,
            floor_prefix: BitPrefix::from_bits([false]),
            extension_prefix: BitPrefix::from_bits([true]),
            max_epoch_spend: 3,
            floor_reserve: 2,
            min_mail_gas: 1,
            dormancy_eras: 1,
            min_lease_bond: 10,
            notary_committee: NotaryCommittee::new(2, vec![[1u8; 50], [2u8; 50], [3u8; 50]]).unwrap(),
            frontier_access: NotaryAccessStructure::TeeAndCommittee { min_tees_of_m: (2, 3), committee_t_of_n: (2, 3) },
            successor_reaffirmations_k: 3,
            deprecation_window_eras: 2,
            min_worker_bond: 100,
            treasury,
            open_weights: proved_pin(&model, 65_536, 3, 4),
            tool_plan: None,
        };
        let vault = UserVault::opened(
            treasury.vault_owner_pda,
            treasury.vault_nonce,
            treasury.asset_mint,
            treasury.asset_decimals,
            treasury.settle_dom,
            5,
            [0, 0],
        )
        .unwrap();
        let tree = sample_tree().set_at(&spec.floor_prefix, cortex_page(&cortex)).unwrap();
        let cortex_pre = cortex_digest(&cortex);
        let sealed_inbox = sealed_inbox_root(&mail);
        let beacon = [0x88; 32];
        let seed = spec.open_weights_seed(&tree.root(), &sealed_inbox, &beacon);
        let opened = OpenPrompt { constitution, cortex: cortex.clone(), mail };

        let (thought, certificate) = prove_thought(&spec, &model, &seed, &opened, 3).unwrap();
        assert_eq!(thought.len(), 3);
        let post_tree = tree
            .set_at(&spec.floor_prefix, cortex_page(&next_cortex(&cortex, &thought, spec.open_weights.cortex_window)))
            .unwrap();
        let frame = BlindFrameSpine::of_step(spec.target(), &spec.floor_prefix, &tree, &post_tree, None).unwrap();
        let anchor = KeeperStepAnchor {
            current_tree_root: tree.root(),
            current_epoch: 0,
            epoch_spent: 0,
            inbox: HostInboxAnchor {
                sealed_inbox_root: sealed_inbox,
                seal_slot: 10,
                beacon: Some(VerifiedBeacon { slot: 11, value: beacon }),
            },
        };
        let bundle = KeeperStepBundle {
            keeper: 777,
            epoch: 0,
            episode_seq: 0,
            wakeup: WakeupKind::SelfScheduledWakeup,
            pre_tree_root: tree.root(),
            post_tree_root: post_tree.root(),
            cortex_pre_root: cortex_pre,
            sealed_inbox_root: sealed_inbox,
            cognition: CognitionEvidence::OpenWeightsProved {
                prompt_digest: spec.canonical_prompt_digest(&cortex_pre, &sealed_inbox, 0),
                sealed_beacon: SealedBeaconWitness {
                    sealed_inbox_root: sealed_inbox,
                    seal_slot: 10,
                    beacon_slot: 11,
                    state_root: tree.root(),
                    beacon,
                    derived_seed: seed,
                },
                prompt: opened,
                thought: thought.clone(),
                certificate,
            },
            proposed_spend: 1,
            blind_frame: frame,
            pay_channel_terms: None,
            deltas: Vec::new(),
        };
        let host = ProvedHost { model: &model };
        bundle.validate_envelope(&spec, &vault, &anchor, &host).unwrap();

        // The certificate is of this thought under this seed and this pinned model only.
        let with = |edit: &dyn Fn(&mut KeeperStepBundle)| {
            let mut other = bundle.clone();
            edit(&mut other);
            other.validate_envelope(&spec, &vault, &anchor, &host)
        };
        let other_thought = with(&|b| {
            let CognitionEvidence::OpenWeightsProved { thought, .. } = &mut b.cognition else { unreachable!() };
            thought[2] = (thought[2] + 1) % 16;
            let next = cortex_page(&next_cortex(&cortex, thought, spec.open_weights.cortex_window));
            let post = tree.set_at(&spec.floor_prefix, next).unwrap();
            b.post_tree_root = post.root();
            b.blind_frame = BlindFrameSpine::of_step(spec.target(), &spec.floor_prefix, &tree, &post, None).unwrap();
        });
        assert!(matches!(other_thought, Err(CommonsMindError::VerifierRejected(_))), "{other_thought:?}");
        let cut = with(&|b| {
            let CognitionEvidence::OpenWeightsProved { certificate, .. } = &mut b.cognition else { unreachable!() };
            certificate.pop();
        });
        assert!(matches!(cut, Err(CommonsMindError::VerifierRejected(_))), "{cut:?}");
        let other_spec = CommonsMindSpec { open_weights: OpenWeightsPin { temperature_q16: 32_768, ..spec.open_weights }, ..spec.clone() };
        assert!(matches!(
            bundle.validate_envelope(&other_spec, &vault, &anchor, &host),
            Err(CommonsMindError::VerifierRejected(_))
        ));
        let unpinned = CommonsMindSpec { open_weights: OpenWeightsPin { model: [0x52; 32], ..spec.open_weights }, ..spec.clone() };
        assert!(matches!(
            bundle.validate_envelope(&unpinned, &vault, &anchor, &host),
            Err(CommonsMindError::VerifierRejected(_))
        ));
        // The envelope still ties the thought to the state: a thought the frame does not append.
        let unappended = with(&|b| {
            let CognitionEvidence::OpenWeightsProved { thought, .. } = &mut b.cognition else { unreachable!() };
            thought[0] ^= 1;
        });
        assert_eq!(
            unappended,
            Err(CommonsMindError::InvalidCognition("post-state cortex is not the pre-state cortex with the thought appended"))
        );
        // Signed replay of the same thought is other evidence: it carries no certificate.
        let CognitionEvidence::OpenWeightsProved { prompt_digest, sealed_beacon, prompt, thought, .. } =
            bundle.cognition.clone()
        else {
            unreachable!()
        };
        let replay = CognitionEvidence::DreggWorkerScanSlash {
            worker_bond_id: [0x99; 32],
            prompt_digest,
            sealed_beacon,
            prompt,
            thought,
            receipts: vec![vec![0xD1]; 3],
        };
        assert_eq!(
            verify_proved_thought(&spec, host.model, &replay),
            Err(CommonsMindError::InvalidCognition("evidence is not a proved open-weights thought"))
        );
    }

    #[test]
    fn frontier_http11_validator_rejects_streaming_deterministic_and_sybil_header_requests() {
        let good = canonical_request(r#"{"model":"frontier","stream":false,"temperature":0.7,"messages":[]}"#);
        assert_eq!(validate_frontier_http11_request(&good), Ok(()));
        for (body, why) in [
            (r#"{"model":"frontier","stream":false,"temperature":0,"messages":[]}"#, "temperature zero"),
            (r#"{"model":"frontier","stream":false,"temperature":0.0,"messages":[]}"#, "temperature zero point zero"),
            (r#"{"model":"frontier","stream":true,"temperature":0.7,"messages":[]}"#, "streaming"),
            (r#"{"model":"frontier","stream":false,"messages":[]}"#, "missing temperature"),
        ] {
            assert!(validate_frontier_http11_request(&canonical_request(body)).is_err(), "{why}");
        }
        let mut http2 = canonical_request(r#"{"model":"frontier","stream":false,"temperature":0.7,"messages":[]}"#);
        let pos = http2.windows(b"HTTP/1.1".len()).position(|w| w == b"HTTP/1.1").unwrap();
        http2[pos..pos + b"HTTP/1.1".len()].copy_from_slice(b"HTTP/2.0");
        assert!(validate_frontier_http11_request(&http2).is_err());
        let malformed_auth = String::from_utf8(canonical_request(r#"{"model":"frontier","stream":false,"temperature":0.7,"messages":[]}"#))
            .unwrap()
            .replace("Authorization: Bearer <redacted>", "authorization: bearer <redacted>");
        assert!(validate_frontier_http11_request(malformed_auth.as_bytes()).is_err());
        let sse = String::from_utf8(canonical_request(r#"{"model":"frontier","stream":false,"temperature":0.7,"messages":[]}"#))
            .unwrap()
            .replace("Content-Type: application/json", "Accept: text/event-stream\r\nContent-Type: application/json");
        assert!(validate_frontier_http11_request(sse.as_bytes()).is_err());
    }

    #[test]
    fn lifecycle_never_auto_migrates_successor_dissent_vetoes_and_canary_refutes_deprecation() {
        let spec = lifecycle_test_spec();
        let mut st = CommonsMindState::new(&spec, [0u8; 50], 0, 1_000, 50);
        st.observe_silent_era(&spec);
        assert_eq!(st.lifecycle, CommonsMindLifecycle::Hibernating);
        assert_eq!(st.substrate, CognitionSubstrate::FrontierZkTls, "silence must not auto-downgrade or migrate");
        assert!(st.schedule_self_wakeup().is_err(), "treasury is frozen while hibernating");

        let pin_a = [0xA0; 50];
        let pin_b = [0xB0; 50];
        let mut st = CommonsMindState::new(&spec, [0u8; 50], 0, 1_000, 50);
        assert!(st.record_successor_episode(&spec, Some(pin_a)).is_err(), "no episode has been applied");
        // Each vote belongs to the episode the state last applied.
        let vote = |st: &mut CommonsMindState, applied: u64, pin| {
            st.episode_seq = applied;
            st.record_successor_episode(&spec, pin)
        };
        vote(&mut st, 1, Some(pin_a)).unwrap();
        assert_eq!(st.successor_reaffirmation_count(), 1);
        assert!(st.record_successor_episode(&spec, Some(pin_a)).is_err(), "one vote per episode");
        assert!(st.record_successor_episode(&spec, None).is_err(), "a second (dissenting) vote is refused too");
        assert_eq!(st.successor_reaffirmation_count(), 1);
        vote(&mut st, 2, None).unwrap();
        assert_eq!(st.successor_reaffirmation_count(), 0, "one dissent cancels the pending proposal");
        vote(&mut st, 3, Some(pin_b)).unwrap();
        assert_eq!(st.lifecycle, CommonsMindLifecycle::Active, "one injected episode cannot hijack migration");
        vote(&mut st, 4, Some(pin_a)).unwrap();
        assert_eq!(st.successor_reaffirmation_count(), 0, "pin mismatch is a dissenting episode");
        for applied in 5..=7 {
            vote(&mut st, applied, Some(pin_a)).unwrap();
        }
        assert_eq!(st.lifecycle, CommonsMindLifecycle::Migrated);

        let verdict = HostVerdict { reject_cognition: false, canary_refuters: vec![8] };
        let mut st = CommonsMindState::new(&spec, [0u8; 50], 0, 1_000, 50);
        assert!(st.claim_deprecation(&spec, 7, pin_a, 99, 5).is_err());
        st.claim_deprecation(&spec, 7, pin_a, 100, 5).unwrap();
        assert!(st.finalize_deprecation(&spec, 6).is_err());
        assert!(st.refute_deprecation_with_canary(&spec, &verdict, &canary(8, 4)).is_err(), "before the claim");
        assert!(st.refute_deprecation_with_canary(&spec, &verdict, &canary(7, 6)).is_err(), "claimant self-refutation");
        assert!(st.refute_deprecation_with_canary(&spec, &verdict, &canary(9, 6)).is_err(), "unauthenticated refuter");
        assert!(st.deprecation_claim().is_some(), "refused refutations leave the claim pending");
        assert_eq!(
            st.refute_deprecation_with_canary(&spec, &verdict, &canary(8, 6)),
            Ok(DeprecationRefuted { claimant: 7, refuter: 8, slashed_bond: 100 })
        );
        assert_eq!(st.lifecycle, CommonsMindLifecycle::Active, "a live canary refutes deprecation");
        st.claim_deprecation(&spec, 7, pin_a, 100, 5).unwrap();
        assert!(st.refute_deprecation_with_canary(&spec, &verdict, &canary(8, 8)).is_err(), "outside the window is too late");
        st.finalize_deprecation(&spec, 8).unwrap();
        assert_eq!(st.lifecycle, CommonsMindLifecycle::Migrated);
    }

    #[test]
    fn state_integrates_batch_fault_penalties_and_explicit_notary_access_structure() {
        let spec = lifecycle_test_spec();
        let mut st = CommonsMindState::new(&spec, [0u8; 50], 0, 1_000, 50);
        st.sealed_batch = Some(SealedInboxBatch::seal(0, 3, 2).unwrap());
        let batch = st.sealed_batch.as_mut().unwrap();
        batch.acquire_lease(1).unwrap();
        st.report_frontier_fault(1, HttpFault::Credential, 11).unwrap();
        assert_eq!(st.forfeited_lease_fees, 11);
        let batch = st.sealed_batch.as_mut().unwrap();
        batch.acquire_lease(2).unwrap();
        st.report_frontier_fault(2, HttpFault::Transient, 11).unwrap();
        assert_eq!(st.forfeited_lease_fees, 11, "5xx is retryable at zero penalty");
        let batch = st.sealed_batch.as_mut().unwrap();
        batch.acquire_lease(2).unwrap();
        st.report_frontier_fault(2, HttpFault::PromptRejected, 11).unwrap();
        assert_eq!(st.forfeited_lease_fees, 11, "400 observation is not a credential forfeiture");

        spec.frontier_access.validate(&spec.notary_committee).unwrap();
        let mut bad = spec.clone();
        bad.frontier_access = NotaryAccessStructure::SingleEnclaveSoundness { dev_opt_in: false };
        assert!(bad.frontier_access.validate(&bad.notary_committee).is_err());
        bad.frontier_access = NotaryAccessStructure::TeeAndCommittee { min_tees_of_m: (1, 1), committee_t_of_n: (1, 3) };
        assert!(bad.frontier_access.validate(&bad.notary_committee).is_err(), "hidden/weakened committee threshold rejected");
    }
}

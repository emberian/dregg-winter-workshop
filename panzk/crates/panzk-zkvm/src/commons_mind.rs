//! `CommonsMind`: an operatorless public agent living in a [`PrefixRadixUmem`] region.
//!
//! Mirrors `PanZk.Bushel.CommonsMindModel` (dual-substrate `CommonsMind`: 2-phase sealed-inbox +
//! beacon open-weights `DreggWorker` `ScanSlash` AND ticketed `(t, N)` threshold
//! deferred-decryption `panzk-zktls::threshold_notary` frontier APIs, anti-mail-pump escrow,
//! floor-reserve protection on `S_floor * S_ext`, and `Immutable | SelfTimelocked` upgrades).
//!
//! This module is an application of [`crate::prefix_umem`]: it pins a floor prefix and an
//! extension prefix of the agent's tree and checks a keeper's step against them, the keyless
//! `UserVault` and the cognition evidence. The tree, its PCM and its blind frames know nothing of
//! it.
//!
//! [`PrefixRadixUmem`]: crate::prefix_umem::PrefixRadixUmem

use dregg_tab::Digest32;
use dregg_tab::vault::{ChannelTerms, PayChannel, UserVault};
use dreggference_wire::pq_receipt::PqAttestation;
use dreggference_wire::receipt::{WorkerStreamReceiptBody, sha256};
use panzk_zktls::threshold_notary::{ExchangeWire, NotaryCommittee, ThresholdSessionAttestation};

use crate::bushel_host::{
    AssetDelta, BushelId, Digest50, InstanceId, PrincipalId, Target, digest50, words_bytes,
};
use crate::prefix_umem::{BitPrefix, BlindFrameSpine, PrefixUmemError};
use crate::zkml_oracle::VerifiedBonsaiLayerReceipt;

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

/// First-class cognition substrates of `CommonsMind` (`PanZk.Bushel.CommonsMindModel.CognitionSubstrate`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CognitionSubstrate {
    /// Frontier API behind a ticketed `(t, N)` threshold deferred-decryption notary (`panzk-zktls`).
    FrontierZkTls,
    /// Open-weights `DreggWorker` (`ScanSlash`) under 2-phase sealed-inbox + public beacon seed.
    OpenWeights,
}

/// Constitutional upgrade policy pinned at genesis (`PanZk.Bushel.CommonsMindModel.ConstitutionMode`).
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
}

impl CommonsMindSpec {
    pub fn target(&self) -> Target {
        (self.bushel_id, self.instance_id)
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
    /// Open-weights `DreggWorker` optimistic `ScanSlash` receipt under 2-phase sealed inbox + beacon.
    DreggWorkerScanSlash {
        body: Box<WorkerStreamReceiptBody>,
        attestation: Box<PqAttestation>,
        worker_bond_id: Digest32,
        prompt_digest: Digest50,
        sealed_beacon: SealedBeaconWitness,
    },
    /// Frontier API `(t, N)` threshold deferred-decryption notary lease (`panzk-zktls::threshold_notary`).
    ThresholdDeferredNotary(Box<TicketedNotaryLease>),
    /// Verifiable `zkML` Bonsai (`Optic + Shout`) layer receipt bound to the suspended boundary.
    ZkMlBonsai {
        prompt_digest: Digest50,
        receipt: Box<VerifiedBonsaiLayerReceipt>,
    },
}

impl CognitionEvidence {
    pub fn prompt_digest(&self) -> &Digest50 {
        match self {
            Self::DreggWorkerScanSlash { prompt_digest, .. }
            | Self::ZkMlBonsai { prompt_digest, .. } => prompt_digest,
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

impl KeeperStepBundle {
    /// Pure, fail-closed envelope validation against `spec`, the keyless `UserVault`, the state and
    /// host values in `anchor`, and the host's cognition `verifier`. Enforces:
    /// 1. `spec` spatial layout and keyless `UserVault` match;
    /// 2. `blind_frame` structure, target, active prefix (`spec.floor_prefix`), and pre/post root
    ///    alignment; `pre_tree_root` is the state's current root and `epoch` the current epoch;
    /// 3. `canonical_prompt` binding over the host's sealed inbox root, plus substrate-specific
    ///    anti-grinding checks:
    ///    - `DreggWorkerScanSlash`: seal slot and beacon equal the host's, the beacon follows the
    ///      seal, the exact `open_weights_seed`, and a non-placeholder attestation under the
    ///      receipt's pinned `ML-DSA-44` key;
    ///    - `ThresholdDeferredNotary`: matching `(episode_seq, lease_holder)`, `lease_bond >= min_lease_bond`,
    ///      the canonical HTTP/1.1 request, and `ThresholdSessionAttestation::verify(&spec.notary_committee, &wire)`;
    ///    - every substrate, `ZkMlBonsai` included: `verifier.verify_cognition` accepts the evidence;
    /// 4. Anti-mail-pump rule: `ExternalMail` cannot draw from `UserVault` (`proposed_spend == 0`)
    ///    and deducts `min_mail_gas` from `mail_gas_escrow`;
    /// 5. `SelfScheduledWakeup`: enforces `CLOSURE` Theorem 2 `epoch_spent + proposed_spend <= max_epoch_spend`,
    ///    `proposed_spend <= vault.free_balance`, and `vault.free_balance - proposed_spend >= floor_reserve`.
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

        let canonical_prompt = spec.canonical_prompt_digest(
            &self.cortex_pre_root,
            &self.sealed_inbox_root,
            self.episode_seq,
        );
        if self.cognition.prompt_digest() != &canonical_prompt {
            return Err(CommonsMindError::InvalidCognition("prompt digest mismatch"));
        }

        match &self.cognition {
            CognitionEvidence::DreggWorkerScanSlash { body, attestation, sealed_beacon, .. } => {
                let beacon = anchor.inbox.beacon.ok_or(CommonsMindError::AnchorMismatch(
                    "open-weights step without a host-verified beacon",
                ))?;
                if sealed_beacon.sealed_inbox_root != self.sealed_inbox_root {
                    return Err(CommonsMindError::InvalidCognition("sealed inbox mismatch"));
                }
                if sealed_beacon.seal_slot != anchor.inbox.seal_slot {
                    return Err(CommonsMindError::AnchorMismatch("inbox seal slot is not the host's"));
                }
                if sealed_beacon.beacon_slot != beacon.slot || sealed_beacon.beacon != beacon.value {
                    return Err(CommonsMindError::AnchorMismatch("beacon is not the host-verified beacon"));
                }
                if beacon.slot <= anchor.inbox.seal_slot {
                    return Err(CommonsMindError::InvalidCognition("beacon revealed before or at inbox seal"));
                }
                if **attestation == PqAttestation::UNSIGNED {
                    return Err(CommonsMindError::InvalidCognition("unsigned DreggWorker receipt attestation"));
                }
                if attestation.pk_hash(sha256) != body.mldsa44_pk_hash {
                    return Err(CommonsMindError::InvalidCognition(
                        "attestation key is not the receipt's pinned ML-DSA-44 key",
                    ));
                }
                if sealed_beacon.state_root != self.pre_tree_root {
                    return Err(CommonsMindError::InvalidCognition("pre-beacon state root mismatch"));
                }
                let expected_seed = spec.open_weights_seed(
                    &sealed_beacon.state_root,
                    &sealed_beacon.sealed_inbox_root,
                    &sealed_beacon.beacon,
                );
                if sealed_beacon.derived_seed != expected_seed {
                    return Err(CommonsMindError::InvalidCognition("beacon seed mismatch"));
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
            // The receipt is checked against the host's caveat, layer and graph by `verifier`.
            CognitionEvidence::ZkMlBonsai { .. } => {}
        }
        verifier.verify_cognition(spec, &canonical_prompt, &self.cognition)?;

        let (next_epoch_spent, next_vault_free, next_mail_gas_escrow) = match self.wakeup {
            WakeupKind::ExternalMail { mail_gas_escrow } => {
                if self.proposed_spend > 0 {
                    return Err(CommonsMindError::MailPumpRejected(
                        "external mail cannot draw from UserVault treasury",
                    ));
                }
                let rem = mail_gas_escrow
                    .checked_sub(spec.min_mail_gas)
                    .ok_or(CommonsMindError::MailPumpRejected("insufficient escrowed mail gas"))?;
                (epoch_spent, vault.free_balance, Some(rem))
            }
            WakeupKind::SelfScheduledWakeup => {
                let cap_exceeded = CommonsMindError::EpochSpendCapExceeded {
                    epoch_spent,
                    proposed: self.proposed_spend,
                    max_epoch_spend: spec.max_epoch_spend,
                };
                let next_ep = epoch_spent.checked_add(self.proposed_spend).ok_or(cap_exceeded.clone())?;
                if next_ep > spec.max_epoch_spend {
                    return Err(cap_exceeded);
                }
                if self.proposed_spend > vault.free_balance {
                    return Err(CommonsMindError::InsufficientVaultFree {
                        proposed: self.proposed_spend,
                        vault_free: vault.free_balance,
                    });
                }
                let next_free = vault.free_balance - self.proposed_spend;
                if next_free < spec.floor_reserve {
                    return Err(CommonsMindError::FloorReserveBreach {
                        next_vault_free: next_free,
                        floor_reserve: spec.floor_reserve,
                    });
                }
                (next_ep, next_free, None)
            }
        };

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
            WakeupKind::ExternalMail { mail_gas_escrow } => {
                if mail_gas_escrow != self.mail_gas_escrow {
                    return Err(CommonsMindError::MailPumpRejected("bundle escrow does not match state escrow"));
                }
                Some(check.next_mail_gas_escrow.ok_or(CommonsMindError::MailPumpRejected(
                    "external mail step without an escrow remainder",
                ))?)
            }
            WakeupKind::SelfScheduledWakeup => {
                if !self.self_wakeup_pending {
                    return Err(CommonsMindError::InvalidLifecycle("self wakeup was not scheduled by a prior episode"));
                }
                None
            }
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
/// - `DreggWorkerScanSlash`: the `ML-DSA-44` attestation verifies over the receipt body in the
///   host's deployment domain, the receipt answers `canonical_prompt`, and `worker_bond_id` is a
///   live bond of at least `spec.min_worker_bond`;
/// - `ThresholdDeferredNotary`: `lease_bond_posted` is actually escrowed for this lease;
/// - `ZkMlBonsai`: the receipt verifies against the host's caveat, layer and nonlinear graph
///   (`zkml_oracle::verify_bonsai_layer_receipt`) and is bound to `canonical_prompt`.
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prefix_umem::{BlindSiblingOpening, PrefixRadixUmem, UmemRegionSlot};
    use dsig_twist::{UmemBoundary as TwistUmemBoundary, UmemRoot};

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

        let tree = sample_tree();
        let boundary = TwistUmemBoundary {
            init_root: UmemRoot::D32([0x11; 32]),
            final_root: UmemRoot::D32([0x44; 32]),
        };
        let post_tree = tree.apply_rw_twist_step(&spec.floor_prefix, 10, &boundary).unwrap();
        let cortex_pre = [0x66; 50];
        let sealed_inbox = [0x77; 50];
        let beacon = [0x88; 32];
        let prompt = spec.canonical_prompt_digest(&cortex_pre, &sealed_inbox, 0);
        let seed = spec.open_weights_seed(&tree.root(), &sealed_inbox, &beacon);

        let frame = BlindFrameSpine {
            target: spec.target(),
            active_prefix: spec.floor_prefix.clone(),
            pre_tree_root: tree.root(),
            post_tree_root: post_tree.root(),
            pre_active_slot: UmemRegionSlot::from_twist_root(10, boundary.init_root),
            post_active_slot: UmemRegionSlot::from_twist_root(10, boundary.final_root),
            active_twist_boundary: Some(boundary),
            blind_siblings: vec![BlindSiblingOpening {
                sibling_prefix: spec.extension_prefix.clone(),
                sibling_root: tree.get_at(&spec.extension_prefix).unwrap().root(),
            }],
            spine_block: None,
        };
        frame.verify_climb().unwrap();

        let mut signed = PqAttestation::UNSIGNED;
        signed.pk[0] = 7;
        signed.signature[0] = 9;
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
                body: Box::new(WorkerStreamReceiptBody {
                    channel: [0u8; 32],
                    worker_ed448_pk: [0u8; 57],
                    model_id: 1,
                    matrix_idx: 0,
                    m_rows: 1,
                    seq: 0,
                    issued_slot: 0,
                    query_root: [0u8; 32],
                    ksk_root: [0u8; 32],
                    y_root: [0u8; 32],
                    b_star_root: [0u8; 32],
                    fee: 0,
                    mldsa44_pk_hash: signed.pk_hash(sha256),
                }),
                attestation: Box::new(signed),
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

        // 8. Unsigned placeholders, a key other than the pinned one, and a host rejection fail.
        let mut unsigned = good.clone();
        if let CognitionEvidence::DreggWorkerScanSlash { attestation, .. } = &mut unsigned.cognition {
            **attestation = PqAttestation::UNSIGNED;
        }
        assert_eq!(
            unsigned.validate_envelope(&spec, &vault, &anchor(0), &ACCEPT),
            Err(CommonsMindError::InvalidCognition("unsigned DreggWorker receipt attestation"))
        );
        let mut rekeyed = good.clone();
        if let CognitionEvidence::DreggWorkerScanSlash { attestation, .. } = &mut rekeyed.cognition {
            attestation.pk[1] = 1;
        }
        assert!(matches!(rekeyed.validate_envelope(&spec, &vault, &anchor(0), &ACCEPT), Err(CommonsMindError::InvalidCognition(_))));
        let refuse = HostVerdict { reject_cognition: true, canary_refuters: Vec::new() };
        assert!(matches!(good.validate_envelope(&spec, &vault, &anchor(0), &refuse), Err(CommonsMindError::VerifierRejected(_))));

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
        st.apply_keeper_step(&spec, &vault, inbox, &ACCEPT, &good).unwrap();
        assert_eq!(st.current_tree_root(), &post_tree.root());
        assert_eq!((st.episode_seq(), st.epoch_spent(), st.agent_treasury), (1, 1, 4));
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

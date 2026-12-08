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
use dreggference_wire::receipt::WorkerStreamReceiptBody;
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
    /// External verifier (cognition, spine, or treasury) rejected the step.
    VerifierRejected(String),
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
            Self::VerifierRejected(msg) => write!(f, "verifier rejected step: {msg}"),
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
        Ok(())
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

    /// Deterministic open-weights beacon seed `H(id, epoch, cortex, sealed_inbox, beacon)`.
    pub fn open_weights_seed(
        &self,
        epoch: u64,
        cortex_pre_root: &Digest50,
        sealed_inbox_root: &Digest50,
        beacon: &Digest32,
    ) -> Digest50 {
        digest50(
            b"bushel.commons_mind.open_seed.v1",
            &[
                &words_bytes(&[self.bushel_id, self.instance_id, epoch]),
                &self.constitution_digest,
                cortex_pre_root,
                sealed_inbox_root,
                beacon,
            ],
        )
    }
}

/// 2-phase sealed-inbox + public beacon commitment defeating open-weights frontier grinding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SealedBeaconWitness {
    pub sealed_inbox_root: Digest50,
    pub beacon: Digest32,
    pub derived_seed: Digest50,
}

/// Ticketed `(t, N)` threshold deferred-decryption notary lease defeating frontier peek-and-discard.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TicketedNotaryLease {
    pub episode_seq: u64,
    pub lease_holder: PrincipalId,
    pub lease_bond_posted: u64,
    /// `temperature: 0` pinned inside the attested canonical request JSON.
    pub temp_zero_pinned: bool,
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
    /// Pure, fail-closed envelope validation against `spec`, the keyless `UserVault`, and current
    /// `epoch_spent`. Enforces:
    /// 1. `spec` spatial layout and keyless `UserVault` match;
    /// 2. `blind_frame` structure, target, active prefix (`spec.floor_prefix`), and pre/post root
    ///    alignment;
    /// 3. `canonical_prompt` binding + substrate-specific anti-grinding checks:
    ///    - `DreggWorkerScanSlash`: `sealed_beacon.sealed_inbox_root` + exact `open_weights_seed`;
    ///    - `ThresholdDeferredNotary`: matching `(episode_seq, lease_holder)`, `lease_bond >= min_lease_bond`,
    ///      `temp_zero_pinned == true`, and full `ThresholdSessionAttestation::verify(&spec.notary_committee, &wire)`;
    /// 4. Anti-mail-pump rule: `ExternalMail` cannot draw from `UserVault` (`proposed_spend == 0`)
    ///    and deducts `min_mail_gas` from `mail_gas_escrow`;
    /// 5. `SelfScheduledWakeup`: enforces `CLOSURE` Theorem 2 `epoch_spent + proposed_spend <= max_epoch_spend`,
    ///    `proposed_spend <= vault.free_balance`, and `vault.free_balance - proposed_spend >= floor_reserve`.
    pub fn validate_envelope(
        &self,
        spec: &CommonsMindSpec,
        vault: &UserVault,
        epoch_spent: u64,
    ) -> Result<KeeperStepCheck, CommonsMindError> {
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

        let canonical_prompt = spec.canonical_prompt_digest(
            &self.cortex_pre_root,
            &self.sealed_inbox_root,
            self.episode_seq,
        );
        if self.cognition.prompt_digest() != &canonical_prompt {
            return Err(CommonsMindError::InvalidCognition("prompt digest mismatch"));
        }

        match &self.cognition {
            CognitionEvidence::DreggWorkerScanSlash { sealed_beacon, .. } => {
                if sealed_beacon.sealed_inbox_root != self.sealed_inbox_root {
                    return Err(CommonsMindError::InvalidCognition("sealed inbox mismatch"));
                }
                let expected_seed = spec.open_weights_seed(
                    self.epoch,
                    &self.cortex_pre_root,
                    &self.sealed_inbox_root,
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
                if !lease.temp_zero_pinned {
                    return Err(CommonsMindError::InvalidCognition("temperature=0 not pinned"));
                }
                lease
                    .attestation
                    .verify(&spec.notary_committee, &lease.wire)
                    .map_err(|e| CommonsMindError::VerifierRejected(format!("{e:?}")))?;
            }
            CognitionEvidence::ZkMlBonsai { .. } => {}
        }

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

pub trait CommonsMindCognitionVerifier {
    fn verify_cognition(
        &self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        evidence: &CognitionEvidence,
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
        let seed = spec.open_weights_seed(0, &cortex_pre, &sealed_inbox, &beacon);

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
                    mldsa44_pk_hash: [0u8; 32],
                }),
                attestation: Box::new(PqAttestation::UNSIGNED),
                worker_bond_id: [0x99; 32],
                prompt_digest: prompt,
                sealed_beacon: SealedBeaconWitness { sealed_inbox_root: sealed_inbox, beacon, derived_seed },
            },
            proposed_spend,
            blind_frame: frame.clone(),
            pay_channel_terms: None,
            deltas: Vec::new(),
        };

        // 1. SelfScheduledWakeup within cap and preserving floor_reserve passes (`5 - 3 = 2 >= 2`).
        let ok = mk(WakeupKind::SelfScheduledWakeup, 3, seed).validate_envelope(&spec, &vault, 0).unwrap();
        assert_eq!(ok.next_vault_free, 2);

        // 2. Floor-reserve breach (`3 - 2 = 1 < 2`) is refused.
        assert!(matches!(
            mk(WakeupKind::SelfScheduledWakeup, 2, seed).validate_envelope(&spec, &opened(3), 0),
            Err(CommonsMindError::FloorReserveBreach { next_vault_free: 1, floor_reserve: 2 })
        ));

        // 3. Mail-pump attacker attempting to spend from `UserVault` on `ExternalMail` is refused.
        assert!(matches!(
            mk(WakeupKind::ExternalMail { mail_gas_escrow: 1 }, 1, seed).validate_envelope(&spec, &vault, 0),
            Err(CommonsMindError::MailPumpRejected(_))
        ));

        // 4. ExternalMail paying strictly from `mail_gas_escrow` passes with zero vault drain.
        let mail_ok = mk(WakeupKind::ExternalMail { mail_gas_escrow: 2 }, 0, seed)
            .validate_envelope(&spec, &vault, 0)
            .unwrap();
        assert_eq!(mail_ok.next_vault_free, 5);
        assert_eq!(mail_ok.next_mail_gas_escrow, Some(1));

        // 5. Frontier grinder supplying a mismatched seed is refused.
        let mut bad_seed = seed;
        bad_seed[0] ^= 1;
        assert_eq!(
            mk(WakeupKind::SelfScheduledWakeup, 1, bad_seed).validate_envelope(&spec, &vault, 0),
            Err(CommonsMindError::InvalidCognition("beacon seed mismatch"))
        );

        // 6. A frame stepping the extension instead of the floor is refused.
        let mut wrong = mk(WakeupKind::SelfScheduledWakeup, 1, seed);
        wrong.blind_frame.active_prefix = spec.extension_prefix.clone();
        wrong.blind_frame.blind_siblings.clear();
        assert!(matches!(wrong.validate_envelope(&spec, &vault, 0), Err(CommonsMindError::Umem(_))));
    }
}

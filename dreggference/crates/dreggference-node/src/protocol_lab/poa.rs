// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `POST /v1/lab/poa/step`: one Public Operatorless Agent (`panzk_zkvm::commons_mind`) driven one
//! action at a time.
//!
//! The lab holds a single agent: a [`CommonsMindSpec`], its [`CommonsMindState`], the keyless
//! [`UserVault`] the spec pins, and the agent's [`PrefixRadixUmem`] tree (floor prefix `0`,
//! extension prefix `1`). Every turn is the open-weights 2-phase step of
//! `PanZk.Bushel.CommonsMindModel` (`sealInboxFrontier`, then `revealBeacon`), submitted as a
//! [`KeeperStepBundle`] to [`CommonsMindState::apply_keeper_step`]. The bundle's cognition evidence
//! is a `DreggWorker` stream receipt whose `ML-DSA-44` attestation is signed by the lab's worker key
//! (derived from a fresh `Ed448` identity exactly as workers derive it) and verified by the lab host.
//!
//! Actions (`"action"`): `reset`, `status`, `post_mail`, `spam_1000_mails`, `seal_and_step_beacon`
//! (optional `"attack"`: `floor_breach`, `epoch_overspend`, `reroll_beacon`, `mail_pump`),
//! `self_scheduled_wakeup`, `roll_epoch`.

use std::collections::{BTreeMap, VecDeque};
use std::sync::{Mutex, MutexGuard, OnceLock};
use std::time::Instant;

use dregg_id::ed448::Ed448SigningKey;
use dreggference_wire::pq_receipt::PqAttestation;
use dreggference_wire::receipt::{sha256, DeploymentDomain, WorkerStreamReceiptBody};
use dreggference_wire::tab_voucher::vault::UserVault;
use dsig_field::keccak::digest50_framed;
use panzk_zkvm::bushel_host::Digest50;
use panzk_zkvm::commons_mind::{
    CognitionEvidence, CognitionSubstrate, CommonsMindCognitionVerifier, CommonsMindError,
    CommonsMindSpec, CommonsMindState, ConstitutionMode, DeprecationClaim, CanaryRefutation,
    HostInboxAnchor, KeeperStepBundle, KeeperStepCheck, KeylessVaultTreasury,
    NotaryAccessStructure, SealedBeaconWitness, VerifiedBeacon, WakeupKind,
};
use panzk_zkvm::prefix_umem::{BitPrefix, BlindFrameSpine, PrefixRadixUmem, UmemRegionSlot};
use panzk_zktls::threshold_notary::NotaryCommittee;
use rand_core::{OsRng, RngCore};
use serde_json::{json, Map, Value};

use super::{bad_request, hex, ms_since, str_field};
use crate::receipt_pq::ReceiptPqKey;

/// Genesis free balance of the keyless `UserVault`.
pub const GENESIS_VAULT: u64 = 1_000;
/// Immutable floor reserve on `S_floor`.
pub const FLOOR_RESERVE: u64 = 940;
/// `CLOSURE` Theorem 2 per-epoch spend cap.
pub const MAX_EPOCH_SPEND: u64 = 50;
/// Gas one external-mail turn takes from `mail_gas_escrow`.
pub const MIN_MAIL_GAS: u64 = 1;
/// Bond the lab's worker posts (equal to `spec.min_worker_bond`).
pub const MIN_WORKER_BOND: u64 = 100;
/// Treasury spend of one self-scheduled wakeup when `amount` is absent.
pub const DEFAULT_WAKEUP_SPEND: u64 = 10;
/// Mails sent by `spam_1000_mails`.
pub const SPAM_MAILS: usize = 1000;
/// Most queued (posted, unprocessed) mails.
pub const MAX_PENDING_MAILS: usize = 256;
/// Most wakeups one `self_scheduled_wakeup` request attempts.
pub const MAX_WAKEUPS_PER_REQUEST: usize = 64;
/// Applied episodes after which the agent must be reset (409).
pub const MAX_EPISODES: u64 = 50_000;
/// Longest accepted mail text.
pub const MAX_MAIL_TEXT: usize = 256;

const FLOOR_LOG_WORDS: u8 = 10;

const NOTES: &[&str] = &[
    "Cognition substrate is OpenWeights (DreggWorker ScanSlash). The receipt's ML-DSA-44 attestation is a real signature by the lab worker key and is verified by the lab host; no model runs, so y_root is a digest of the derived seed, not an inference output (a wrong output is what the optimistic ScanSlash dispute would catch).",
    "FrontierZkTls cognition (SealedInboxBatch leases + ThresholdSessionAttestation) is not driven: a (t, N) notary attestation needs a real TLS exchange notarised by a committee, which cannot be produced in-request.",
    "S_ext is the extension prefix of the agent's tree; every keeper frame steps only the floor prefix and keeps the extension blind, so extension_root_hex never changes. mail_gas_escrow is a CommonsMindState field: fund_mail_gas does not touch the tree.",
    "The floor leaf is an RwTwistPage whose page_commit is the agent's cortex digest, advanced each turn as H(constitution, cortex, sealed_inbox, seed) (the Lean nextCortexOpen inputs). No Twist RAM proof is run for the page.",
    "The 2-phase seal/reveal ordering and the beacon value are produced by the lab host (slot counter, OsRng beacon); apply_keeper_step checks the keeper's bundle against them.",
];

struct Mail {
    id: u64,
    digest: [u8; 32],
}

/// The lab host's cryptographic verdicts on keeper evidence.
struct LabHost<'a> {
    deployment: &'a DeploymentDomain,
    worker_bonds: &'a BTreeMap<[u8; 32], u64>,
}

fn prompt_binding(prompt: &Digest50) -> [u8; 32] {
    sha256(&[b"dreggfi-lab/poa/prompt-binding/v1", prompt])
}

impl CommonsMindCognitionVerifier for LabHost<'_> {
    fn verify_cognition(
        &self,
        spec: &CommonsMindSpec,
        canonical_prompt: &Digest50,
        evidence: &CognitionEvidence,
    ) -> Result<(), CommonsMindError> {
        match evidence {
            CognitionEvidence::DreggWorkerScanSlash { body, attestation, worker_bond_id, .. } => {
                let digest = body.digest_in(sha256, self.deployment);
                if !attestation.verify_in(self.deployment, &digest) {
                    return Err(CommonsMindError::VerifierRejected(
                        "ML-DSA-44 attestation does not verify over the receipt body".into(),
                    ));
                }
                if body.query_root != prompt_binding(canonical_prompt) {
                    return Err(CommonsMindError::VerifierRejected(
                        "receipt does not answer canonical_prompt".into(),
                    ));
                }
                match self.worker_bonds.get(worker_bond_id) {
                    Some(&bond) if bond >= spec.min_worker_bond => Ok(()),
                    _ => Err(CommonsMindError::VerifierRejected("worker bond is not live".into())),
                }
            }
            CognitionEvidence::ThresholdDeferredNotary(_) => Err(CommonsMindError::VerifierRejected(
                "lab host escrows no frontier lease bonds".into(),
            )),
            CognitionEvidence::ZkMlBonsai { .. } => Err(CommonsMindError::VerifierRejected(
                "lab host does not verify zkML layer receipts".into(),
            )),
        }
    }

    fn verify_canary(
        &self,
        _spec: &CommonsMindSpec,
        _claim: &DeprecationClaim,
        _canary: &CanaryRefutation,
    ) -> Result<(), CommonsMindError> {
        Err(CommonsMindError::VerifierRejected("lab host has no canary path".into()))
    }
}

struct Lab {
    spec: CommonsMindSpec,
    state: CommonsMindState,
    vault: UserVault,
    tree: PrefixRadixUmem,
    worker_key: ReceiptPqKey,
    worker_ed448_pk: [u8; 57],
    worker_bond_id: [u8; 32],
    worker_bonds: BTreeMap<[u8; 32], u64>,
    deployment: DeploymentDomain,
    slot: u64,
    next_mail_id: u64,
    pending: VecDeque<Mail>,
}

/// Spec fields from `commons_mind::tests::commons_mind_enforces_mail_pump_floor_reserve_and_seed_binding`
/// (committee, access structure, treasury descriptor), with the lab's treasury numbers.
fn lab_spec() -> CommonsMindSpec {
    let treasury = KeylessVaultTreasury {
        settle_dom: [0xA1; 32],
        vault_owner_pda: [0xB2; 32],
        vault_nonce: [0xC3; 32],
        asset_mint: [0u8; 32],
        asset_decimals: 9,
    };
    CommonsMindSpec {
        bushel_id: 9,
        instance_id: 1,
        constitution_digest: digest50_framed(
            b"dreggfi-lab.poa.constitution.v1",
            &[b"Public Operatorless Agent lab constitution"],
        ),
        constitution_mode: ConstitutionMode::Immutable,
        initial_substrate: CognitionSubstrate::OpenWeights,
        floor_prefix: BitPrefix::from_bits([false]),
        extension_prefix: BitPrefix::from_bits([true]),
        max_epoch_spend: MAX_EPOCH_SPEND,
        floor_reserve: FLOOR_RESERVE,
        min_mail_gas: MIN_MAIL_GAS,
        dormancy_eras: 8,
        min_lease_bond: 10,
        notary_committee: NotaryCommittee::new(2, vec![[1u8; 50], [2u8; 50], [3u8; 50]])
            .expect("2-of-3 committee"),
        frontier_access: NotaryAccessStructure::TeeAndCommittee {
            min_tees_of_m: (2, 3),
            committee_t_of_n: (2, 3),
        },
        successor_reaffirmations_k: 3,
        deprecation_window_eras: 2,
        min_worker_bond: MIN_WORKER_BOND,
        treasury,
    }
}

fn floor_slot(cortex: Digest50) -> UmemRegionSlot {
    UmemRegionSlot::RwTwistPage { log_words: FLOOR_LOG_WORDS, page_commit: cortex, twist_root: None }
}

fn random32() -> [u8; 32] {
    let mut b = [0u8; 32];
    OsRng.fill_bytes(&mut b);
    b
}

fn error_variant(e: &CommonsMindError) -> &'static str {
    match e {
        CommonsMindError::Umem(_) => "Umem",
        CommonsMindError::EpochSpendCapExceeded { .. } => "EpochSpendCapExceeded",
        CommonsMindError::FloorReserveBreach { .. } => "FloorReserveBreach",
        CommonsMindError::MailPumpRejected(_) => "MailPumpRejected",
        CommonsMindError::InsufficientVaultFree { .. } => "InsufficientVaultFree",
        CommonsMindError::VaultMismatch(_) => "VaultMismatch",
        CommonsMindError::InvalidCognition(_) => "InvalidCognition",
        CommonsMindError::InvalidSpecLayout => "InvalidSpecLayout",
        CommonsMindError::InvalidLifecycle(_) => "InvalidLifecycle",
        CommonsMindError::VerifierRejected(_) => "VerifierRejected",
        CommonsMindError::AnchorMismatch(_) => "AnchorMismatch",
        CommonsMindError::Lease(_) => "Lease",
    }
}

fn refusal_string(e: &CommonsMindError) -> String {
    format!("{}: {e}", error_variant(e))
}

/// What one sealed/beaconed keeper turn did.
struct Turn {
    result: Result<KeeperStepCheck, CommonsMindError>,
    seal_slot: u64,
    beacon_slot: u64,
    sealed_inbox: Digest50,
    host_beacon: [u8; 32],
    keeper_beacon: [u8; 32],
    derived_seed: Digest50,
    receipt_digest: [u8; 32],
    receipt_body: WorkerStreamReceiptBody,
    receipt_attestation: PqAttestation,
    build_ms: f64,
    step_ms: f64,
}

impl Lab {
    fn genesis() -> Result<Self, String> {
        let spec = lab_spec();
        spec.validate().map_err(|e| format!("spec: {e}"))?;
        let mut seed = [0u8; 57];
        OsRng.fill_bytes(&mut seed);
        let ed448 = Ed448SigningKey::from_seed(seed);
        let worker_key = ReceiptPqKey::from_ed448(&ed448);
        let worker_ed448_pk = ed448.verifying_key().0;
        let t = &spec.treasury;
        let vault = UserVault::opened(
            t.vault_owner_pda,
            t.vault_nonce,
            t.asset_mint,
            t.asset_decimals,
            t.settle_dom,
            GENESIS_VAULT,
            [0, 0],
        )
        .map_err(|e| format!("UserVault::opened: {e:?}"))?;
        let genesis_cortex =
            digest50_framed(b"dreggfi-lab.poa.genesis_cortex.v1", &[&spec.constitution_digest]);
        let tree = PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(floor_slot(genesis_cortex)),
            PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
                carrier_digest: digest50_framed(b"dreggfi-lab.poa.mail_region.v1", &[]),
            }),
        );
        let state = CommonsMindState::new(&spec, tree.root(), 0, vault.free_balance, 0);
        let worker_bond_id = sha256(&[b"dreggfi-lab/poa/worker-bond/v1", &worker_key.pk_hash()]);
        let mut worker_bonds = BTreeMap::new();
        worker_bonds.insert(worker_bond_id, MIN_WORKER_BOND);
        let deployment = DeploymentDomain::new(
            sha256(&[b"dreggfi-lab/poa/program"]),
            sha256(&[b"dreggfi-lab/poa/cluster-genesis"]),
        );
        Ok(Self {
            spec,
            state,
            vault,
            tree,
            worker_key,
            worker_ed448_pk,
            worker_bond_id,
            worker_bonds,
            deployment,
            slot: 0,
            next_mail_id: 0,
            pending: VecDeque::new(),
        })
    }

    fn cortex(&self) -> Result<Digest50, String> {
        match self.tree.get_at(&self.spec.floor_prefix) {
            Some(PrefixRadixUmem::Leaf(UmemRegionSlot::RwTwistPage { page_commit, .. })) => Ok(*page_commit),
            _ => Err("floor prefix is not an RwTwistPage leaf".into()),
        }
    }

    fn extension_root(&self) -> Digest50 {
        self.tree.get_at(&self.spec.extension_prefix).map(|t| t.root()).unwrap_or([0u8; 50])
    }

    fn new_mail(&mut self, text: &str) -> Mail {
        let id = self.next_mail_id;
        self.next_mail_id += 1;
        Mail { id, digest: sha256(&[b"dreggfi-lab/poa/mail/v1", &id.to_le_bytes(), text.as_bytes()]) }
    }

    /// Phase 1 seals `mails` at a fresh slot, phase 2 reveals a fresh beacon at a later slot, then
    /// the keeper builds and submits its bundle. `reroll` makes the keeper substitute its own beacon.
    fn turn(&mut self, wakeup: WakeupKind, proposed_spend: u64, mails: &[&Mail], reroll: bool) -> Result<Turn, String> {
        let build = Instant::now();
        self.slot += 1;
        let seal_slot = self.slot;
        let mut frontier = Vec::with_capacity(16 + 40 * mails.len());
        frontier.extend_from_slice(&seal_slot.to_le_bytes());
        frontier.extend_from_slice(&(mails.len() as u64).to_le_bytes());
        for m in mails {
            frontier.extend_from_slice(&m.id.to_le_bytes());
            frontier.extend_from_slice(&m.digest);
        }
        let sealed_inbox = digest50_framed(b"dreggfi-lab.poa.sealed_inbox_frontier.v1", &[&frontier]);
        self.slot += 1;
        let beacon_slot = self.slot;
        let host_beacon = random32();
        let inbox = HostInboxAnchor {
            sealed_inbox_root: sealed_inbox,
            seal_slot,
            beacon: Some(VerifiedBeacon { slot: beacon_slot, value: host_beacon }),
        };

        let keeper_beacon = if reroll { random32() } else { host_beacon };
        let spec = &self.spec;
        let pre_root = *self.state.current_tree_root();
        let episode_seq = self.state.episode_seq();
        let cortex_pre = self.cortex()?;
        let derived_seed = spec.open_weights_seed(&pre_root, &sealed_inbox, &keeper_beacon);
        let prompt = spec.canonical_prompt_digest(&cortex_pre, &sealed_inbox, episode_seq);
        let cortex_post = digest50_framed(
            b"dreggfi-lab.poa.next_cortex.v1",
            &[&spec.constitution_digest, &cortex_pre, &sealed_inbox, &derived_seed],
        );
        let post_tree = self
            .tree
            .set_at(&spec.floor_prefix, PrefixRadixUmem::Leaf(floor_slot(cortex_post)))
            .map_err(|e| format!("set_at: {e}"))?;
        let frame = BlindFrameSpine::of_step(spec.target(), &spec.floor_prefix, &self.tree, &post_tree, None)
            .map_err(|e| format!("BlindFrameSpine::of_step: {e}"))?;
        let body = WorkerStreamReceiptBody {
            channel: spec.treasury.settle_dom,
            worker_ed448_pk: self.worker_ed448_pk,
            model_id: 1,
            matrix_idx: 0,
            m_rows: 1,
            seq: episode_seq,
            issued_slot: beacon_slot,
            query_root: prompt_binding(&prompt),
            ksk_root: [0u8; 32],
            y_root: sha256(&[b"dreggfi-lab/poa/y/v1", &derived_seed]),
            b_star_root: [0u8; 32],
            fee: 0,
            mldsa44_pk_hash: self.worker_key.pk_hash(),
        };
        let receipt_digest = body.digest_in(sha256, &self.deployment);
        let attestation: PqAttestation = self.worker_key.attest_in(&self.deployment, &receipt_digest);
        let bundle = KeeperStepBundle {
            keeper: 777,
            epoch: self.state.current_epoch(),
            episode_seq,
            wakeup,
            pre_tree_root: pre_root,
            post_tree_root: post_tree.root(),
            cortex_pre_root: cortex_pre,
            sealed_inbox_root: sealed_inbox,
            cognition: CognitionEvidence::DreggWorkerScanSlash {
                body: Box::new(body),
                attestation: Box::new(attestation),
                worker_bond_id: self.worker_bond_id,
                prompt_digest: prompt,
                sealed_beacon: SealedBeaconWitness {
                    sealed_inbox_root: sealed_inbox,
                    seal_slot,
                    beacon_slot,
                    state_root: pre_root,
                    beacon: keeper_beacon,
                    derived_seed,
                },
            },
            proposed_spend,
            blind_frame: frame,
            pay_channel_terms: None,
            deltas: Vec::new(),
        };
        let build_ms = ms_since(build);

        let host = LabHost { deployment: &self.deployment, worker_bonds: &self.worker_bonds };
        let step = Instant::now();
        let result = self.state.apply_keeper_step(&self.spec, &self.vault, inbox, &host, &bundle);
        let step_ms = ms_since(step);
        if let Ok(check) = &result {
            self.tree = post_tree;
            if matches!(wakeup, WakeupKind::SelfScheduledWakeup) && proposed_spend > 0 {
                self.vault
                    .withdraw_free(proposed_spend)
                    .map_err(|e| format!("UserVault::withdraw_free: {e:?}"))?;
            }
            if self.vault.free_balance != check.next_vault_free || self.vault.free_balance != self.state.agent_treasury {
                return Err("UserVault and CommonsMindState treasury diverged".into());
            }
        }
        Ok(Turn {
            result,
            seal_slot,
            beacon_slot,
            sealed_inbox,
            host_beacon,
            keeper_beacon,
            derived_seed,
            receipt_digest,
            receipt_body: body,
            receipt_attestation: attestation,
            build_ms,
            step_ms,
        })
    }

    fn state_json(&self) -> Value {
        json!({
            "vault_free": self.vault.free_balance,
            "agent_treasury": self.state.agent_treasury,
            "floor_reserve": self.spec.floor_reserve,
            "mail_gas_escrow": self.state.mail_gas_escrow,
            "epoch": self.state.current_epoch(),
            "epoch_spent": self.state.epoch_spent(),
            "max_epoch_spend": self.spec.max_epoch_spend,
            "episode_seq": self.state.episode_seq(),
            "tree_root_hex": hex(self.state.current_tree_root()),
            "floor_leaf_hex": self.cortex().map(|c| hex(&c)).unwrap_or_default(),
            "extension_root_hex": hex(&self.extension_root()),
            "lifecycle": format!("{:?}", self.state.lifecycle),
            "substrate": format!("{:?}", self.state.substrate),
            "self_wakeup_pending": self.state.self_wakeup_pending,
            "pending_mails": self.pending.len(),
            "slot": self.slot,
        })
    }

    fn spec_json(&self) -> Value {
        json!({
            "genesis_vault": GENESIS_VAULT,
            "floor_reserve": self.spec.floor_reserve,
            "max_epoch_spend": self.spec.max_epoch_spend,
            "min_mail_gas": self.spec.min_mail_gas,
            "min_worker_bond": self.spec.min_worker_bond,
            "bushel_id": self.spec.bushel_id,
            "instance_id": self.spec.instance_id,
            "constitution_mode": format!("{:?}", self.spec.constitution_mode),
            "constitution_digest_hex": hex(&self.spec.constitution_digest),
            "initial_substrate": format!("{:?}", self.spec.initial_substrate),
            "floor_prefix": "0",
            "extension_prefix": "1",
            "notary_committee": format!("{}-of-{}", self.spec.notary_committee.threshold(), self.spec.notary_committee.size()),
            "worker_ed448_pk_hex": hex(&self.worker_ed448_pk),
            "worker_mldsa44_pk_hash_hex": hex(&self.worker_key.pk_hash()),
            "worker_bond_id_hex": hex(&self.worker_bond_id),
        })
    }
}

static LAB: OnceLock<Mutex<Option<Lab>>> = OnceLock::new();

fn lab_lock() -> MutexGuard<'static, Option<Lab>> {
    LAB.get_or_init(|| Mutex::new(None)).lock().unwrap_or_else(|e| e.into_inner())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Attack {
    FloorBreach,
    EpochOverspend,
    RerollBeacon,
    MailPump,
}

fn parse_attack(body: &Value) -> Result<Option<Attack>, String> {
    match body.get("attack") {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => match s.as_str() {
            "floor_breach" => Ok(Some(Attack::FloorBreach)),
            "epoch_overspend" => Ok(Some(Attack::EpochOverspend)),
            "reroll_beacon" => Ok(Some(Attack::RerollBeacon)),
            "mail_pump" => Ok(Some(Attack::MailPump)),
            other => Err(format!(
                "unknown attack {other:?}; expected floor_breach | epoch_overspend | reroll_beacon | mail_pump | null"
            )),
        },
        Some(_) => Err("attack must be a string or null".into()),
    }
}

fn parse_amount(body: &Value) -> Result<Option<u64>, String> {
    match body.get("amount") {
        None | Some(Value::Null) => Ok(None),
        Some(v) => v.as_u64().map(Some).ok_or_else(|| "amount must be a non-negative integer (u64)".into()),
    }
}

struct Outcome {
    status: u16,
    accepted: bool,
    refusal: Option<String>,
    events: Vec<String>,
    extra: Map<String, Value>,
}

impl Outcome {
    fn new() -> Self {
        Self { status: 200, accepted: false, refusal: None, events: Vec::new(), extra: Map::new() }
    }
    fn put(&mut self, k: &str, v: Value) {
        self.extra.insert(k.into(), v);
    }
}

/// `POST /v1/lab/poa/step`.
pub fn handle_step(body: &Value) -> (u16, Value) {
    let Some(action) = str_field(body, "action") else {
        return bad_request("missing \"action\" (reset | status | post_mail | spam_1000_mails | seal_and_step_beacon | self_scheduled_wakeup | roll_epoch)");
    };
    let attack = match parse_attack(body) {
        Ok(a) => a,
        Err(e) => return bad_request(e),
    };
    if attack.is_some() && action != "seal_and_step_beacon" {
        return bad_request("\"attack\" applies only to seal_and_step_beacon");
    }
    let amount = match parse_amount(body) {
        Ok(a) => a,
        Err(e) => return bad_request(e),
    };
    let wakeup_choice = match str_field(body, "wakeup") {
        None => None,
        Some("mail") => Some(true),
        Some("self") => Some(false),
        Some(other) => return bad_request(format!("unknown wakeup {other:?}; expected mail | self")),
    };
    if !matches!(
        action,
        "reset" | "status" | "post_mail" | "spam_1000_mails" | "seal_and_step_beacon" | "self_scheduled_wakeup" | "roll_epoch"
    ) {
        return bad_request(format!(
            "unknown action {action:?}; expected reset | status | post_mail | spam_1000_mails | seal_and_step_beacon | self_scheduled_wakeup | roll_epoch"
        ));
    }

    let mut guard = lab_lock();
    let mut out = Outcome::new();
    if action == "reset" || guard.is_none() {
        match Lab::genesis() {
            Ok(lab) => {
                out.events.push(format!(
                    "CommonsMindSpec::validate ok; UserVault::opened(free={GENESIS_VAULT}); CommonsMindState::new(genesis root, epoch 0, treasury {GENESIS_VAULT}, escrow 0)"
                ));
                out.events.push(format!(
                    "worker key: Ed448 identity -> ReceiptPqKey::from_ed448 (ML-DSA-44 pk hash {}); bond {} posted",
                    &hex(&lab.worker_key.pk_hash())[..16],
                    MIN_WORKER_BOND
                ));
                *guard = Some(lab);
            }
            Err(e) => return (500, json!({"error": format!("genesis failed: {e}")})),
        }
    }
    let lab = guard.as_mut().expect("lab initialised above");

    if action != "reset" && action != "status" && lab.state.episode_seq() >= MAX_EPISODES {
        return (409, json!({"error": format!("agent reached {MAX_EPISODES} episodes; send {{\"action\":\"reset\"}}")}));
    }

    let result = match action {
        "reset" | "status" => {
            out.accepted = true;
            out.put("spec", lab.spec_json());
            Ok(())
        }
        "post_mail" => post_mail(lab, body, amount, &mut out),
        "spam_1000_mails" => spam(lab, amount.unwrap_or(0), &mut out),
        "seal_and_step_beacon" => seal_and_step(lab, attack, amount, wakeup_choice, &mut out),
        "self_scheduled_wakeup" => wakeups(lab, amount.unwrap_or(DEFAULT_WAKEUP_SPEND), &mut out),
        "roll_epoch" => {
            let next = lab.state.current_epoch() + 1;
            match lab.state.roll_epoch(next) {
                Ok(()) => {
                    out.accepted = true;
                    out.events.push(format!("roll_epoch({next}) ok: epoch_spent reset to 0"));
                }
                Err(e) => {
                    out.events.push(format!("roll_epoch({next}) refused: {e}"));
                    out.refusal = Some(refusal_string(&e));
                }
            }
            Ok(())
        }
        _ => unreachable!("action validated above"),
    };
    if let Err(e) = result {
        return (500, json!({"error": e, "action": action}));
    }

    let mut resp = Map::new();
    resp.insert("action".into(), json!(action));
    resp.insert("accepted".into(), json!(out.accepted));
    resp.insert("refusal".into(), json!(out.refusal));
    resp.insert("events".into(), json!(out.events));
    resp.insert("state".into(), lab.state_json());
    resp.insert("notes".into(), json!(NOTES));
    for (k, v) in out.extra {
        resp.insert(k, v);
    }
    (out.status, Value::Object(resp))
}

fn post_mail(lab: &mut Lab, body: &Value, amount: Option<u64>, out: &mut Outcome) -> Result<(), String> {
    let text = str_field(body, "text").unwrap_or("hello, agent");
    if text.len() > MAX_MAIL_TEXT {
        out.status = 400;
        out.refusal = None;
        out.put("error", json!(format!("text exceeds {MAX_MAIL_TEXT} bytes")));
        return Ok(());
    }
    if lab.pending.len() >= MAX_PENDING_MAILS {
        out.status = 409;
        out.put("error", json!(format!("{MAX_PENDING_MAILS} mails already queued; step or reset")));
        return Ok(());
    }
    let gas = amount.unwrap_or(MIN_MAIL_GAS);
    let before = lab.state.mail_gas_escrow;
    match lab.state.fund_mail_gas(gas) {
        Ok(()) => {
            let mail = lab.new_mail(text);
            out.events.push(format!(
                "fund_mail_gas({gas}) ok: mail_gas_escrow {before} -> {}",
                lab.state.mail_gas_escrow
            ));
            out.events.push(format!("mail #{} queued (digest {})", mail.id, &hex(&mail.digest)[..16]));
            out.put("mail_id", json!(mail.id));
            out.put("mail_digest_hex", json!(hex(&mail.digest)));
            out.put("gas_paid", json!(gas));
            lab.pending.push_back(mail);
            out.accepted = true;
        }
        Err(e) => {
            out.events.push(format!("fund_mail_gas({gas}) refused: {e}"));
            out.refusal = Some(refusal_string(&e));
        }
    }
    Ok(())
}

fn spam(lab: &mut Lab, gas_per_mail: u64, out: &mut Outcome) -> Result<(), String> {
    let started = Instant::now();
    let vault_before = lab.vault.free_balance;
    let treasury_before = lab.state.agent_treasury;
    let escrow_before = lab.state.mail_gas_escrow;
    let (mut accepted, mut refused) = (0u64, 0u64);
    let mut reasons: BTreeMap<String, u64> = BTreeMap::new();
    let mut first_refusal: Option<(usize, String)> = None;
    let mut step_ms_total = 0.0;
    for i in 0..SPAM_MAILS {
        if gas_per_mail > 0 {
            if let Err(e) = lab.state.fund_mail_gas(gas_per_mail) {
                *reasons.entry(refusal_string(&e)).or_default() += 1;
                refused += 1;
                continue;
            }
        }
        let mail = lab.new_mail("spam");
        let escrow = lab.state.mail_gas_escrow;
        let turn = lab.turn(WakeupKind::ExternalMail { mail_gas_escrow: escrow }, 0, &[&mail], false)?;
        step_ms_total += turn.step_ms;
        match turn.result {
            Ok(_) => accepted += 1,
            Err(e) => {
                refused += 1;
                let r = refusal_string(&e);
                if first_refusal.is_none() {
                    first_refusal = Some((i, r.clone()));
                }
                *reasons.entry(r).or_default() += 1;
            }
        }
    }
    let drained = vault_before.saturating_sub(lab.vault.free_balance);
    out.events.push(format!(
        "{SPAM_MAILS} external mails, {gas_per_mail} gas each via fund_mail_gas, each sealed + beaconed and submitted to apply_keeper_step as WakeupKind::ExternalMail with proposed_spend 0"
    ));
    out.events.push(format!(
        "{accepted} accepted: mail_gas_escrow {escrow_before} -> {} ({} per turn)",
        lab.state.mail_gas_escrow, lab.spec.min_mail_gas
    ));
    if let Some((i, r)) = &first_refusal {
        out.events.push(format!("first refusal at mail {i}: {r}"));
    }
    out.events.push(format!(
        "UserVault free {vault_before} -> {} (drained {drained}); agent_treasury {treasury_before} -> {}",
        lab.vault.free_balance, lab.state.agent_treasury
    ));
    out.accepted = accepted > 0;
    out.refusal = first_refusal.map(|(_, r)| r);
    out.put("mails_accepted", json!(accepted));
    out.put("mails_refused", json!(refused));
    out.put("vault_free_drained", json!(drained));
    out.put("vault_free_before", json!(vault_before));
    out.put("mail_gas_escrow_before", json!(escrow_before));
    out.put("gas_per_mail", json!(gas_per_mail));
    out.put("refusals_by_reason", json!(reasons));
    out.put("apply_keeper_step_ms_total", json!(step_ms_total));
    out.put("spam_ms", json!(ms_since(started)));
    Ok(())
}

fn seal_and_step(
    lab: &mut Lab,
    attack: Option<Attack>,
    amount: Option<u64>,
    wakeup_choice: Option<bool>,
    out: &mut Outcome,
) -> Result<(), String> {
    let use_mail = match attack {
        Some(Attack::FloorBreach | Attack::EpochOverspend) => false,
        Some(Attack::MailPump) => true,
        _ => wakeup_choice.unwrap_or(!lab.pending.is_empty()),
    };
    if use_mail && lab.pending.is_empty() && attack != Some(Attack::MailPump) {
        out.status = 409;
        out.put("error", json!("no queued mail: post_mail first, or send \"wakeup\": \"self\""));
        return Ok(());
    }
    let free = lab.vault.free_balance;
    let (wakeup, proposed) = if use_mail {
        let spend = if attack == Some(Attack::MailPump) { amount.unwrap_or(1).max(1) } else { 0 };
        (WakeupKind::ExternalMail { mail_gas_escrow: lab.state.mail_gas_escrow }, spend)
    } else {
        let spend = match attack {
            Some(Attack::FloorBreach) => free.saturating_sub(lab.spec.floor_reserve) + 1,
            Some(Attack::EpochOverspend) => {
                lab.spec.max_epoch_spend.saturating_sub(lab.state.epoch_spent()) + 1
            }
            _ => amount.unwrap_or(DEFAULT_WAKEUP_SPEND),
        };
        (WakeupKind::SelfScheduledWakeup, spend)
    };
    if attack.is_none() && !use_mail && !lab.state.self_wakeup_pending {
        match lab.state.schedule_self_wakeup() {
            Ok(()) => out.events.push("schedule_self_wakeup ok (prior episode schedules this turn)".into()),
            Err(e) => {
                out.events.push(format!("schedule_self_wakeup refused: {e}"));
                out.refusal = Some(refusal_string(&e));
                return Ok(());
            }
        }
    }
    if attack == Some(Attack::FloorBreach)
        && lab.state.epoch_spent().saturating_add(proposed) > lab.spec.max_epoch_spend
    {
        out.events.push(format!(
            "floor headroom {} + 1 exceeds the epoch's remaining cap {}: validate_envelope checks the cap before the floor (roll_epoch after draining the vault to reach the floor check)",
            free.saturating_sub(lab.spec.floor_reserve),
            lab.spec.max_epoch_spend.saturating_sub(lab.state.epoch_spent())
        ));
    }

    let head = if use_mail { lab.pending.pop_front() } else { None };
    let mails: Vec<&Mail> = head.iter().collect();
    let turn = lab.turn(wakeup, proposed, &mails, attack == Some(Attack::RerollBeacon));
    let turn = match turn {
        Ok(t) => t,
        Err(e) => {
            if let Some(m) = head {
                lab.pending.push_front(m);
            }
            return Err(e);
        }
    };
    let kind = if use_mail { "ExternalMail" } else { "SelfScheduledWakeup" };
    out.events.push(format!(
        "phase 1 sealInboxFrontier: {} mail(s) sealed at slot {} -> {}",
        mails.len(),
        turn.seal_slot,
        &hex(&turn.sealed_inbox)[..16]
    ));
    out.events.push(format!(
        "phase 2 revealBeacon: host beacon {} at slot {}",
        &hex(&turn.host_beacon)[..16],
        turn.beacon_slot
    ));
    if attack == Some(Attack::RerollBeacon) {
        out.events.push(format!(
            "keeper re-rolls the beacon to {} and re-derives a self-consistent seed",
            &hex(&turn.keeper_beacon)[..16]
        ));
    }
    out.events.push(format!(
        "keeper bundle: {kind}, proposed_spend {proposed}, open_weights_seed {}, ML-DSA-44 attestation over receipt {}",
        &hex(&turn.derived_seed)[..16],
        &hex(&turn.receipt_digest)[..16]
    ));
    match &turn.result {
        Ok(check) => {
            out.accepted = true;
            out.events.push(format!(
                "apply_keeper_step accepted: next_vault_free {} (floor {}), next_epoch_spent {}, next_mail_gas_escrow {:?}",
                check.next_vault_free, lab.spec.floor_reserve, check.next_epoch_spent, check.next_mail_gas_escrow
            ));
            out.put("canonical_prompt_hex", json!(hex(&check.canonical_prompt)));
        }
        Err(e) => {
            if let Some(m) = head {
                lab.pending.push_front(m);
            }
            out.events.push(format!("apply_keeper_step refused: {e}"));
            out.refusal = Some(refusal_string(e));
            out.put("refusal_variant", json!(error_variant(e)));
        }
    }
    let floor_holds = lab.vault.free_balance >= lab.spec.floor_reserve;
    out.events.push(format!(
        "vault_free {} >= floor_reserve {}: {floor_holds}",
        lab.vault.free_balance, lab.spec.floor_reserve
    ));
    out.put("attack", json!(attack.map(|a| match a {
        Attack::FloorBreach => "floor_breach",
        Attack::EpochOverspend => "epoch_overspend",
        Attack::RerollBeacon => "reroll_beacon",
        Attack::MailPump => "mail_pump",
    })));
    out.put("wakeup", json!(kind));
    out.put("proposed_spend", json!(proposed));
    out.put("sealed_inbox_hex", json!(hex(&turn.sealed_inbox)));
    out.put("beacon_hex", json!(hex(&turn.host_beacon)));
    out.put("keeper_beacon_hex", json!(hex(&turn.keeper_beacon)));
    out.put("seal_slot", json!(turn.seal_slot));
    out.put("beacon_slot", json!(turn.beacon_slot));
    out.put("derived_seed_hex", json!(hex(&turn.derived_seed)));
    out.put("receipt_digest_hex", json!(hex(&turn.receipt_digest)));
    out.put("worker_receipt", json!({
        "body_hex": hex(&turn.receipt_body.encode()),
        "mldsa44_pk_hex": hex(&turn.receipt_attestation.pk),
        "mldsa44_signature_hex": hex(&turn.receipt_attestation.signature),
    }));
    out.put("floor_holds", json!(floor_holds));
    out.put("build_ms", json!(turn.build_ms));
    out.put("step_ms", json!(turn.step_ms));
    Ok(())
}

fn wakeups(lab: &mut Lab, spend: u64, out: &mut Outcome) -> Result<(), String> {
    if spend == 0 {
        out.status = 400;
        out.put("error", json!("amount must be >= 1 for self_scheduled_wakeup (a zero spend never meets the cap)"));
        return Ok(());
    }
    let mut scheduled = 0u64;
    let mut clamped_by: Option<String> = None;
    for _ in 0..MAX_WAKEUPS_PER_REQUEST {
        if let Err(e) = lab.state.schedule_self_wakeup() {
            out.events.push(format!("schedule_self_wakeup refused: {e}"));
            clamped_by = Some(error_variant(&e).into());
            out.refusal = Some(refusal_string(&e));
            break;
        }
        let turn = lab.turn(WakeupKind::SelfScheduledWakeup, spend, &[], false)?;
        match turn.result {
            Ok(check) => {
                scheduled += 1;
                out.events.push(format!(
                    "wakeup {scheduled}: schedule_self_wakeup + apply_keeper_step(spend {spend}) ok: epoch_spent {}, vault_free {}",
                    check.next_epoch_spent, check.next_vault_free
                ));
            }
            Err(e) => {
                out.events.push(format!("wakeup {}: apply_keeper_step refused: {e}", scheduled + 1));
                clamped_by = Some(error_variant(&e).into());
                out.refusal = Some(refusal_string(&e));
                break;
            }
        }
    }
    if clamped_by.is_none() {
        clamped_by = Some(format!("request bound ({MAX_WAKEUPS_PER_REQUEST} wakeups)"));
    }
    out.accepted = scheduled > 0;
    out.put("wakeups_scheduled", json!(scheduled));
    out.put("spend_per_wakeup", json!(spend));
    out.put("clamped_by", json!(clamped_by));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    static SERIAL: Mutex<()> = Mutex::new(());

    fn serial() -> MutexGuard<'static, ()> {
        SERIAL.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn step(body: Value) -> (u16, Value) {
        handle_step(&body)
    }

    fn assert_required(v: &Value) {
        for k in ["action", "accepted", "refusal", "events", "state"] {
            assert!(v.get(k).is_some(), "missing {k}: {v}");
        }
        for k in [
            "vault_free", "floor_reserve", "mail_gas_escrow", "epoch", "epoch_spent", "max_epoch_spend",
            "episode_seq", "tree_root_hex",
        ] {
            assert!(v["state"].get(k).is_some(), "missing state.{k}");
        }
    }

    #[test]
    fn reset_reports_genesis_through_router() {
        let _g = serial();
        let (s, v) = super::super::route_waiting("POST", "/v1/lab/poa/step", br#"{"action":"reset"}"#);
        assert_eq!(s, 200, "{v}");
        assert_required(&v);
        assert_eq!(v["route"], "/v1/lab/poa/step");
        assert_eq!(v["state"]["vault_free"], GENESIS_VAULT);
        assert_eq!(v["state"]["floor_reserve"], FLOOR_RESERVE);
        assert_eq!(v["state"]["max_epoch_spend"], MAX_EPOCH_SPEND);
        assert_eq!(v["spec"]["genesis_vault"], GENESIS_VAULT);
        println!("{}", serde_json::to_string_pretty(&v).unwrap());
    }

    #[test]
    fn post_mail_then_mail_turn_pays_from_escrow() {
        let _g = serial();
        step(json!({"action": "reset"}));
        let (s, v) = step(json!({"action": "post_mail", "amount": 3, "text": "hi"}));
        assert_eq!(s, 200, "{v}");
        assert_required(&v);
        assert_eq!(v["state"]["mail_gas_escrow"], 3);
        assert_eq!(v["state"]["pending_mails"], 1);
        let ext_before = v["state"]["extension_root_hex"].clone();
        let root_before = v["state"]["tree_root_hex"].clone();
        let (s, v) = step(json!({"action": "seal_and_step_beacon"}));
        assert_eq!(s, 200, "{v}");
        assert_required(&v);
        assert_eq!(v["accepted"], true, "{v}");
        assert_eq!(v["wakeup"], "ExternalMail");
        assert_eq!(v["state"]["mail_gas_escrow"], 2);
        assert_eq!(v["state"]["vault_free"], GENESIS_VAULT);
        assert_eq!(v["state"]["episode_seq"], 1);
        assert_eq!(v["state"]["extension_root_hex"], ext_before);
        assert_ne!(v["state"]["tree_root_hex"], root_before);
        assert_eq!(v["sealed_inbox_hex"].as_str().unwrap().len(), 100);
        assert_eq!(v["beacon_hex"].as_str().unwrap().len(), 64);
        println!("{}", serde_json::to_string_pretty(&v).unwrap());
    }

    #[test]
    fn self_step_spends_treasury_and_attacks_are_refused_without_state_change() {
        let _g = serial();
        step(json!({"action": "reset"}));
        let (_, v) = step(json!({"action": "seal_and_step_beacon", "wakeup": "self", "amount": 10}));
        assert_eq!(v["accepted"], true, "{v}");
        assert_eq!(v["state"]["vault_free"], GENESIS_VAULT - 10);
        assert_eq!(v["state"]["epoch_spent"], 10);
        assert_eq!(v["floor_holds"], true);

        let before = step(json!({"action": "status"})).1["state"].clone();
        for (attack, variant) in [
            ("epoch_overspend", "EpochSpendCapExceeded"),
            ("reroll_beacon", "AnchorMismatch"),
            ("mail_pump", "MailPumpRejected"),
        ] {
            let (s, v) = step(json!({"action": "seal_and_step_beacon", "attack": attack}));
            assert_eq!(s, 200);
            assert_required(&v);
            assert_eq!(v["accepted"], false, "{attack}: {v}");
            assert_eq!(v["refusal_variant"], variant, "{attack}: {v}");
            let after = &v["state"];
            for k in ["vault_free", "mail_gas_escrow", "epoch_spent", "episode_seq", "tree_root_hex"] {
                assert_eq!(after[k], before[k], "{attack} changed {k}");
            }
            println!("{attack}: {}", v["refusal"]);
        }

        // Floor: spend to the cap (vault 950, headroom 10), roll the epoch; headroom + 1 is then under the cap.
        let (_, v) = step(json!({"action": "self_scheduled_wakeup", "amount": 10}));
        assert_eq!(v["wakeups_scheduled"], 4, "{v}");
        let (_, v) = step(json!({"action": "seal_and_step_beacon", "attack": "floor_breach"}));
        assert_eq!(v["refusal_variant"], "EpochSpendCapExceeded", "cap is checked first: {v}");
        step(json!({"action": "roll_epoch"}));
        let (_, v) = step(json!({"action": "seal_and_step_beacon", "attack": "floor_breach"}));
        assert_eq!(v["refusal_variant"], "FloorReserveBreach", "{v}");
        assert!(v["refusal"].as_str().unwrap().contains("floor reserve breach"));
        assert_eq!(v["state"]["vault_free"], 950);
        println!("floor_breach: {}", v["refusal"]);
    }

    #[test]
    fn spam_drains_nothing_from_the_vault() {
        let _g = serial();
        step(json!({"action": "reset"}));
        step(json!({"action": "post_mail", "amount": 25}));
        let (s, v) = super::super::route_waiting("POST", "/v1/lab/poa/step", br#"{"action":"spam_1000_mails"}"#);
        assert_eq!(s, 200, "{v}");
        assert_required(&v);
        assert_eq!(v["mails_accepted"], 25, "{v}");
        assert_eq!(v["mails_refused"], 975);
        assert_eq!(v["vault_free_drained"], 0);
        assert_eq!(v["state"]["vault_free"], GENESIS_VAULT);
        assert_eq!(v["state"]["mail_gas_escrow"], 0);
        assert!(v["refusal"].as_str().unwrap().contains("insufficient escrowed mail gas"), "{v}");
        let mut v2 = v.clone();
        v2["notes"] = json!("...");
        println!("{}", serde_json::to_string_pretty(&v2).unwrap());
    }

    #[test]
    fn wakeups_clamp_at_the_cap_then_at_the_floor() {
        let _g = serial();
        step(json!({"action": "reset"}));
        let (s, v) = step(json!({"action": "self_scheduled_wakeup"}));
        assert_eq!(s, 200);
        assert_required(&v);
        assert_eq!(v["wakeups_scheduled"], MAX_EPOCH_SPEND / DEFAULT_WAKEUP_SPEND, "{v}");
        assert_eq!(v["clamped_by"], "EpochSpendCapExceeded");
        assert_eq!(v["state"]["epoch_spent"], MAX_EPOCH_SPEND);
        let mut v2 = v.clone();
        v2["notes"] = json!("...");
        println!("{}", serde_json::to_string_pretty(&v2).unwrap());
        let (_, v) = step(json!({"action": "roll_epoch"}));
        assert_eq!(v["accepted"], true);
        let (_, v) = step(json!({"action": "self_scheduled_wakeup"}));
        assert_eq!(v["wakeups_scheduled"], 1, "{v}");
        assert_eq!(v["clamped_by"], "FloorReserveBreach");
        assert_eq!(v["state"]["vault_free"], FLOOR_RESERVE);
    }

    #[test]
    fn lab_host_rejects_forged_attestations_unbound_prompts_and_unknown_bonds() {
        let lab = Lab::genesis().unwrap();
        let prompt = [0x42u8; 50];
        let body = WorkerStreamReceiptBody {
            channel: lab.spec.treasury.settle_dom,
            worker_ed448_pk: lab.worker_ed448_pk,
            model_id: 1,
            matrix_idx: 0,
            m_rows: 1,
            seq: 0,
            issued_slot: 2,
            query_root: prompt_binding(&prompt),
            ksk_root: [0u8; 32],
            y_root: [0u8; 32],
            b_star_root: [0u8; 32],
            fee: 0,
            mldsa44_pk_hash: lab.worker_key.pk_hash(),
        };
        let attestation = lab.worker_key.attest_in(&lab.deployment, &body.digest_in(sha256, &lab.deployment));
        let evidence = |attestation: PqAttestation, bond: [u8; 32]| CognitionEvidence::DreggWorkerScanSlash {
            body: Box::new(body),
            attestation: Box::new(attestation),
            worker_bond_id: bond,
            prompt_digest: prompt,
            sealed_beacon: SealedBeaconWitness {
                sealed_inbox_root: [0u8; 50],
                seal_slot: 1,
                beacon_slot: 2,
                state_root: [0u8; 50],
                beacon: [0u8; 32],
                derived_seed: [0u8; 50],
            },
        };
        let host = LabHost { deployment: &lab.deployment, worker_bonds: &lab.worker_bonds };
        host.verify_cognition(&lab.spec, &prompt, &evidence(attestation, lab.worker_bond_id)).unwrap();
        let mut forged = attestation;
        forged.signature[100] ^= 1;
        assert!(matches!(
            host.verify_cognition(&lab.spec, &prompt, &evidence(forged, lab.worker_bond_id)),
            Err(CommonsMindError::VerifierRejected(m)) if m.contains("ML-DSA-44")
        ));
        assert!(host.verify_cognition(&lab.spec, &[0x43; 50], &evidence(attestation, lab.worker_bond_id)).is_err());
        assert!(host.verify_cognition(&lab.spec, &prompt, &evidence(attestation, [9u8; 32])).is_err());
    }

    #[test]
    fn bad_inputs_are_400_and_empty_inbox_is_409() {
        let _g = serial();
        assert_eq!(step(json!({})).0, 400);
        assert_eq!(step(json!({"action": "nope"})).0, 400);
        assert_eq!(step(json!({"action": "seal_and_step_beacon", "attack": "nope"})).0, 400);
        assert_eq!(step(json!({"action": "seal_and_step_beacon", "attack": 3})).0, 400);
        assert_eq!(step(json!({"action": "post_mail", "attack": "floor_breach"})).0, 400);
        assert_eq!(step(json!({"action": "post_mail", "amount": -1})).0, 400);
        assert_eq!(step(json!({"action": "seal_and_step_beacon", "wakeup": "maybe"})).0, 400);
        let (s, _) = super::super::route_waiting("POST", "/v1/lab/poa/step", br#"{"action":"bogus"}"#);
        assert_eq!(s, 400);
        step(json!({"action": "reset"}));
        let (s, v) = step(json!({"action": "seal_and_step_beacon", "wakeup": "mail"}));
        assert_eq!(s, 409, "{v}");
        assert_required(&v);
        assert_eq!(step(json!({"action": "self_scheduled_wakeup", "amount": 0})).0, 400);
    }
}

//! Post-Quantum Decentralized Proof Workpool ("Layerless Snarketplace").
//!
//! Unites three grief-repellent post-quantum pillars with zero elliptic curves, zero trusted
//! committees/escrows, and zero on-chain ZK verifier gas for private off-chain proof swaps:
//!
//! 1. **Ungrindable Post-Quantum VRF Shard Assignment & Hedged Backup Leases
//!    ([`VrfWorkLeaseBook`]):**
//!    - Workers register staked, reputation-weighted PQ identities (`PqPublicKey`) with an
//!      explicit proof-of-possession signature and vendor/operator diversity tag *before* the
//!      epoch beacon `epoch_seed` is sealed, preventing post-seed pubkey grinding.
//!    - Deterministic commit-bound VRF ticket
//!      `ticket = TurboSHAKE256("DRGWPOOL/VRF/v1" || epoch_seed || job_id || shard_idx || worker_pk)`
//!      assigns each shard of an `S`-shard `DagPcd` / `.zolean` job to a unique **Primary Worker**
//!      (exclusive lease `[t_0, t_0 + ttl_primary)`) and a **Hedged Backup Worker** (promoted
//!      automatically at `t_0 + ttl_primary` without waiting for a slash/re-election round),
//!      eliminating redundant GPU stampedes while bounding tail latency under worker stalls.
//!    - Non-frontrunnable public settlement binding
//!      [`statement_with_prover_recipient`] hashes `worker_pk` into public IO so mempool searchers
//!      can never replay or front-run a broadcast proof.
//! 2. **Atomic Off-Chain & Private-Output Proof-for-Payment ([`AtomicProofExchange`]):**
//!    - Welds [`crate::pq_adaptor_sig`] directly into workpool settlement: the assigned worker
//!      seals proof/witness `pi` inside a key-committing `TurboSHAKE256`-SIV + 48-byte
//!      `DRGLINK/BUS/v1` envelope locked to short `Ring71` witness `y` (`Y = A_full * y`).
//!    - The buyer verifies VRF lease eligibility, recipient binding, and envelope commitment
//!      locally in milliseconds (without seeing `pi`!) and issues a tightened-box adaptor
//!      pre-signature `presig = pq_adaptor_sig::presign(...)` verifiable via `preverify`.
//!    - The worker claims payment atomically by publishing `sig = pq_adaptor_sig::adapt(&presig, &y)`
//!      (`0` aborts under the tightened rejection box), and the buyer extracts `y` and opens `pi`
//!      from `(presig, sig, Y)` with zero smart-contract verifier gas and zero public disclosure.
//! 3. **Blind Delegated Secret-Witness Proving Across `(t, N)` Workpool Seats
//!    ([`BlindDelegatedJob`]):**
//!    - When the client's witness `w` is secret, [`VrfWorkLeaseBook::select_diverse_blind_seats`]
//!      selects `N` VRF-ranked workpool seats enforcing operator/vendor diversity
//!      (`max_per_operator <= floor(t / k_ops) <= t`), secret-shares `[w]_0..[w]_{N-1}` across the
//!      seats, and runs either `coAkita71` (`Standard128`, `< 64 KiB` standalone receipt,
//!      `t`-of-`N` witness privacy + `0`-of-`N` public soundness) or `coZoda` (`Qrom128` carry-free
//!      binary collaborative proving).
//!    - Active seat tampering (or false MAC accusation) triggers `IdentifiableAbort { culprit }`,
//!      immediately slashing the culprit's lease bond on [`VrfWorkLeaseBook`] with zero framing and
//!      zero adaptor pre-signatures issued; honest completion settles every seat atomically via
//!      per-seat `pq_adaptor_sig` release keys unlocking the final receipt.

use std::collections::{BTreeMap, BTreeSet};

use dsig_binfield::cosnark_zoda::{
    CoProverConfig, CoSnarkError, CoSnarkTelemetry, CoZodaCommitment, CoZodaHidingShape,
    CoZodaProof, CoZodaStatement, LinearWordConstraint, SeatRng, TamperSpec,
    prove_co_zoda_with_fault_injection_for_testing, split_additive_binary_shares,
    split_additive_binary_shares_with_rng, verify_co_zoda,
};
use dsig_binfield::ext::BinExt;
use dsig_binfield::transcript::BinTranscript;
use dsig_binfield::zoda::TensorZodaPlan;
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::co_akita71::{
    CoAkitaError, CoAkitaFault, CoAkitaParams, CoAkitaReceipt, CoAkitaStatement, CoAkitaTelemetry,
    CoAkitaVerifyError, CoAkitaWitnessShare, prove_co_akita71_audited, share_witness_smudged40,
    share_witness_smudged40_with_rng, verify_co_akita71,
};

use crate::pq_adaptor_sig::{
    AdaptorError, DrgLinkWitnessEnvelope, PqAdaptorParams, PqPreSignature, PqPublicKey,
    PqSecretKey, PqSignature, PqStatementY, ShortWitness, adapt, extract_witness,
    open_drglink_witness_payload, presign_with_rng, preverify,
    seal_drglink_witness_payload_with_rng, sign, sign_with_rng, verify,
};

/// RFC 9861 `TurboSHAKE256` domain separation byte (`0x1F`).
const TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Canonical VRF domain separator for workpool shard tickets.
pub const VRF_TICKET_DOMAIN: &[u8] = b"DRGWPOOL/VRF/v1";

/// Canonical domain separator binding a prover's PQ public key into public settlement IO.
pub const PROVER_RECIPIENT_DOMAIN: &[u8] = b"DRGWPOOL/PROVER-BIND/v1";

/// Default `DRGLINK/BUS/v1` schema tag for per-seat collaborative proof release keys.
pub const BLIND_SEAT_RELEASE_SCHEMA: [u8; 8] = *b"COAKSEAT";

/// Canonical 32-byte digest identifying a worker's PQ public key.
pub type WorkerId = [u8; 32];

/// Canonical 32-byte operator / vendor / cloud diversity tag preventing Sybil quorum capture.
pub type OperatorId = [u8; 32];

/// Errors raised across VRF work leasing, atomic adaptor proof exchange, and blind delegation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WorkpoolError {
    /// Epoch registration closed once `epoch_seed` was sealed (anti-grinding protection).
    EpochRegistrationClosed,
    /// Epoch seed has not been sealed yet; VRF assignments cannot be evaluated.
    EpochNotSealed,
    /// Worker public key is already registered in this epoch.
    DuplicateWorker,
    /// Stake bond and reputation weight must both be strictly positive.
    ZeroStakeOrWeight,
    /// Worker proof-of-possession or attestation signature failed verification.
    InvalidWorkerSignature,
    /// Fewer than the required number of active unslashed workers exist in the epoch.
    InsufficientWorkers,
    /// Referenced worker is not present in the frozen epoch roster.
    WorkerNotRegistered,
    /// Referenced worker was slashed and excluded from active proving/settlement.
    WorkerSlashed,
    /// Invalid shard count, TTL, or lease parameters.
    InvalidLease,
    /// Lease is not active at the supplied timestamp (before `lease_start`).
    LeaseNotActiveAtTime,
    /// Hedged backup attempted to submit before `lease_start + ttl_primary` elapsed.
    BackupLeasePremature,
    /// Submission timestamp is at or past `lease_start + ttl_primary + ttl_backup`.
    LeaseExpired,
    /// Supplied lease does not match the deterministic VRF assignment for this sealed epoch.
    InvalidVrfTicket,
    /// Public statement digest does not bind the submitting worker's PQ public key.
    RecipientBindingMismatch,
    /// Envelope digest or offer digest mismatch.
    CommitmentMismatch,
    /// Buyer pre-signature or claimed payment signature failed verification or binding.
    SettlementMismatch,
    /// Underlying `pq_adaptor_sig` cryptographic error.
    Adaptor(AdaptorError),
    /// Underlying `coAkita71` collaborative prover error.
    CoAkita(CoAkitaError),
    /// Underlying `coAkita71` standalone receipt verification error.
    CoAkitaVerify(CoAkitaVerifyError),
    /// Underlying `coZoda` collaborative prover/verifier error.
    CoSnark(CoSnarkError),
    /// Invalid `(t, N, k_ops, max_per_operator)` threshold or diversity policy.
    InvalidThresholdParams,
    /// Workpool cannot assemble `N` seats obeying `max_per_operator <= floor(t / k_ops)`.
    OperatorDiversityViolation,
    /// OS CSPRNG (`/dev/urandom`) read failed.
    Entropy,
    /// Decrypted collaborative receipt or proof payload failed authentication/verification.
    ProofVerificationFailed,
}

impl From<AdaptorError> for WorkpoolError {
    fn from(e: AdaptorError) -> Self {
        Self::Adaptor(e)
    }
}

impl From<CoAkitaError> for WorkpoolError {
    fn from(e: CoAkitaError) -> Self {
        Self::CoAkita(e)
    }
}

impl From<CoAkitaVerifyError> for WorkpoolError {
    fn from(e: CoAkitaVerifyError) -> Self {
        Self::CoAkitaVerify(e)
    }
}

impl From<CoSnarkError> for WorkpoolError {
    fn from(e: CoSnarkError) -> Self {
        Self::CoSnark(e)
    }
}

// ================================================================================================
// Canonical PQ Key Hashing, Non-Frontrunnable Prover Binding & Deterministic VRF Ticket Evaluation
// ================================================================================================

fn absorb_pq_public_key(h: &mut TurboShake256, pk: &PqPublicKey) {
    h.absorb(&pk.params_digest);
    h.absorb_u32(pk.pk_t.len() as u32);
    for t_i in &pk.pk_t {
        h.absorb(&t_i.to_wire_bytes());
    }
}

/// Compute the canonical 32-byte [`WorkerId`] digest of a post-quantum [`PqPublicKey`].
pub fn worker_pk_digest(pk: &PqPublicKey) -> WorkerId {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGWPOOL/WORKER-PK/v1");
    absorb_pq_public_key(&mut h, pk);
    h.digest32()
}

/// Non-frontrunnable public settlement statement binding:
/// `H("DRGWPOOL/PROVER-BIND/v1" || job_stmt_digest || worker_pk)`.
///
/// Embedding `worker_pk` directly inside the public IO digest proved by the worker ensures a
/// mempool searcher with a different key `searcher_pk != worker_pk` can never copy a broadcast
/// proof and claim settlement for itself.
pub fn statement_with_prover_recipient(
    job_stmt_digest: &[u8; 32],
    worker_pk: &PqPublicKey,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(PROVER_RECIPIENT_DOMAIN);
    h.absorb(job_stmt_digest);
    absorb_pq_public_key(&mut h, worker_pk);
    h.digest32()
}

/// Verify that `bound_stmt` binds `worker_pk` to `job_stmt_digest`.
pub fn verify_prover_recipient_binding(
    job_stmt_digest: &[u8; 32],
    worker_pk: &PqPublicKey,
    bound_stmt: &[u8; 32],
) -> bool {
    statement_with_prover_recipient(job_stmt_digest, worker_pk) == *bound_stmt
}

/// Evaluate the deterministic commit-bound PQ VRF ticket
/// `H("DRGWPOOL/VRF/v1" || epoch_seed || job_id || shard_idx || worker_pk)`.
pub fn evaluate_vrf_ticket(
    epoch_seed: &[u8; 32],
    job_id: &[u8; 32],
    shard_idx: u32,
    worker_pk: &PqPublicKey,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(VRF_TICKET_DOMAIN);
    h.absorb(epoch_seed);
    h.absorb(job_id);
    h.absorb_u32(shard_idx);
    absorb_pq_public_key(&mut h, worker_pk);
    h.digest32()
}

/// Convert a raw 256-bit VRF ticket and positive stake/reputation weight into a deterministic
/// weighted VRF distance (`u128::from_be_bytes(ticket[0..16]) / effective_weight`).
///
/// Higher `effective_weight` proportionally shrinks expected distance while splitting weight across
/// multiple Sybil identities never increases winning probability (`1 - (1 - x/k)^k <= x`).
pub fn weighted_vrf_distance(ticket: &[u8; 32], effective_weight: u64) -> u128 {
    let raw = u128::from_be_bytes(ticket[0..16].try_into().expect("16 bytes"));
    let w = effective_weight.max(1) as u128;
    raw / w
}

/// Canonical proof-of-possession message signed by a worker when pre-registering for `epoch_id`.
pub fn worker_registration_message(
    epoch_id: u64,
    worker_pk: &PqPublicKey,
    operator_id: OperatorId,
    bond: u64,
    reputation_weight: u64,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGWPOOL/WORKER-REG/v1");
    h.absorb_u64(epoch_id);
    absorb_pq_public_key(&mut h, worker_pk);
    h.absorb(&operator_id);
    h.absorb_u64(bond);
    h.absorb_u64(reputation_weight);
    h.digest32()
}

/// Sign a worker epoch pre-registration proof-of-possession using OS CSPRNG (`/dev/urandom`).
pub fn sign_worker_registration(
    epoch_id: u64,
    worker_sk: &PqSecretKey,
    operator_id: OperatorId,
    bond: u64,
    reputation_weight: u64,
) -> Result<PqSignature, WorkpoolError> {
    let msg = worker_registration_message(
        epoch_id,
        &worker_sk.pk,
        operator_id,
        bond,
        reputation_weight,
    );
    Ok(sign(worker_sk, &msg)?)
}

/// Deterministic-RNG variant of [`sign_worker_registration`] for reproducible tests.
pub fn sign_worker_registration_with_rng(
    epoch_id: u64,
    worker_sk: &PqSecretKey,
    operator_id: OperatorId,
    bond: u64,
    reputation_weight: u64,
    rng: &mut XofRng,
) -> Result<PqSignature, WorkpoolError> {
    let msg = worker_registration_message(
        epoch_id,
        &worker_sk.pk,
        operator_id,
        bond,
        reputation_weight,
    );
    Ok(sign_with_rng(worker_sk, &msg, rng)?)
}

// ================================================================================================
// Pillar 1: Ungrindable PQ VRF Shard Assignment & Hedged Backup Leases (`VrfWorkLeaseBook`)
// ================================================================================================

/// Lifecycle phase of an epoch in [`VrfWorkLeaseBook`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EpochPhase {
    /// Workers may pre-register staked PQ keys before `epoch_seed` is revealed.
    RegistrationOpen,
    /// Roster is frozen (`roster_root`) and `epoch_seed` is revealed; new registrations rejected.
    Sealed {
        epoch_seed: [u8; 32],
        roster_root: [u8; 32],
    },
}

/// Reason recorded when slashing a deviating worker's lease bond.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlashReason {
    /// Active tampering or false MAC accusation caught by `coAkita71::IdentifiableAbort`.
    CoAkitaIdentifiableAbort {
        job_id: [u8; 32],
        shard_idx: u32,
        seat: usize,
    },
    /// Active tampering caught by `cosnark_zoda::IdentifiableAbort`.
    CoZodaIdentifiableAbort {
        job_id: [u8; 32],
        shard_idx: u32,
        seat: usize,
    },
    /// Lease default or invalid proof commitment attestation.
    LeaseEquivocation { job_id: [u8; 32], shard_idx: u32 },
}

/// Immutable slash record retained on [`VrfWorkLeaseBook`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlashEvent {
    pub worker_id: WorkerId,
    pub slashed_amount: u64,
    pub remaining_bond: u64,
    pub reason: SlashReason,
}

/// Pre-registered staked, reputation-weighted PQ worker entry in an epoch roster.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredWorker {
    pub worker_id: WorkerId,
    pub pk: PqPublicKey,
    pub operator_id: OperatorId,
    pub initial_bond: u64,
    pub bond: u64,
    pub reputation_weight: u64,
    pub slashed: bool,
}

impl RegisteredWorker {
    /// Combined positive selection weight `bond.saturating_mul(reputation_weight).max(1)`.
    pub fn effective_weight(&self) -> u64 {
        self.bond.saturating_mul(self.reputation_weight).max(1)
    }
}

/// Active role authorized for a shard lease at a given timestamp.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseRole {
    /// Rank-0 VRF winner holding exclusive lease on `[lease_start, lease_start + ttl_primary)`.
    Primary,
    /// Rank-1 VRF hedged backup automatically promoted at `lease_start + ttl_primary`.
    HedgedBackup,
}

/// Anti-stampede primary + hedged-backup lease for one shard of an `S`-shard `DagPcd`/`.zolean` job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardLease {
    pub epoch_id: u64,
    pub roster_root: [u8; 32],
    pub epoch_seed: [u8; 32],
    pub job_id: [u8; 32],
    pub shard_idx: u32,
    pub total_shards: u32,
    pub primary_worker: WorkerId,
    pub primary_ticket: [u8; 32],
    pub primary_distance: u128,
    pub backup_worker: WorkerId,
    pub backup_ticket: [u8; 32],
    pub backup_distance: u128,
    pub lease_start: u64,
    pub ttl_primary: u64,
    pub ttl_backup: u64,
}

impl ShardLease {
    /// Timestamp at which the hedged backup is automatically promoted (`t_0 + ttl_primary`).
    pub const fn backup_promotion_time(&self) -> u64 {
        self.lease_start.saturating_add(self.ttl_primary)
    }

    /// Timestamp at which the lease expires completely (`t_0 + ttl_primary + ttl_backup`).
    pub const fn expiry_time(&self) -> u64 {
        self.backup_promotion_time().saturating_add(self.ttl_backup)
    }

    /// Check whether `worker_id` is authorized to submit/settle this shard at timestamp `now`.
    ///
    /// * `[lease_start, lease_start + ttl_primary)`: **only** `primary_worker` is authorized
    ///   (anti-stampede exclusive window); `backup_worker` receives [`WorkpoolError::BackupLeasePremature`].
    /// * `[lease_start + ttl_primary, expiry_time)`: `backup_worker` is automatically promoted to
    ///   [`LeaseRole::HedgedBackup`] (and `primary_worker` may still settle if racing late).
    pub fn authorized_role_at(
        &self,
        worker_id: WorkerId,
        now: u64,
    ) -> Result<LeaseRole, WorkpoolError> {
        if now < self.lease_start {
            return Err(WorkpoolError::LeaseNotActiveAtTime);
        }
        let promote_at = self.backup_promotion_time();
        let expires_at = self.expiry_time();
        if now >= expires_at {
            return Err(WorkpoolError::LeaseExpired);
        }
        if now < promote_at {
            if worker_id == self.primary_worker {
                Ok(LeaseRole::Primary)
            } else if worker_id == self.backup_worker {
                Err(WorkpoolError::BackupLeasePremature)
            } else {
                Err(WorkpoolError::InvalidLease)
            }
        } else if worker_id == self.backup_worker {
            Ok(LeaseRole::HedgedBackup)
        } else if worker_id == self.primary_worker {
            Ok(LeaseRole::Primary)
        } else {
            Err(WorkpoolError::InvalidLease)
        }
    }

    /// Return the exact set of honest workers supposed to be actively proving at timestamp `now`.
    ///
    /// During `[lease_start, lease_start + ttl_primary)`, this ALWAYS has length `1`
    /// (`[primary_worker]`), preventing redundant multi-GPU race burn.
    pub fn active_honest_workers_at(&self, now: u64) -> Vec<WorkerId> {
        if now < self.lease_start || now >= self.expiry_time() {
            Vec::new()
        } else if now < self.backup_promotion_time() {
            vec![self.primary_worker]
        } else {
            vec![self.backup_worker]
        }
    }
}

/// Operator/vendor diversity policy governing `(t, N)` blind delegated proving quorums.
///
/// Enforces `1 <= max_per_operator <= floor(threshold_t / colluding_operators_k)` so that:
/// * no single operator's Sybil seats can exceed `threshold_t`, and
/// * any coalition of up to `colluding_operators_k` operators controls at most
///   `colluding_operators_k * max_per_operator <= threshold_t < num_seats` seats, leaving at least
///   one honest seat outside the coalition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiversityPolicy {
    pub threshold_t: usize,
    pub num_seats: usize,
    pub colluding_operators_k: usize,
    pub max_per_operator: usize,
}

impl DiversityPolicy {
    /// Build a validated diversity policy with explicit `max_per_operator <= floor(t / k_ops)`.
    pub fn new(
        threshold_t: usize,
        num_seats: usize,
        colluding_operators_k: usize,
        max_per_operator: usize,
    ) -> Result<Self, WorkpoolError> {
        if num_seats < 2
            || threshold_t == 0
            || threshold_t >= num_seats
            || colluding_operators_k == 0
            || max_per_operator == 0
            || max_per_operator > threshold_t / colluding_operators_k
        {
            return Err(WorkpoolError::InvalidThresholdParams);
        }
        Ok(Self {
            threshold_t,
            num_seats,
            colluding_operators_k,
            max_per_operator,
        })
    }

    /// Strictest diversity cap (`max_per_operator = floor(t / k_ops)`) for `(t, N, k_ops)`.
    pub fn floor_cap(
        threshold_t: usize,
        num_seats: usize,
        colluding_operators_k: usize,
    ) -> Result<Self, WorkpoolError> {
        if colluding_operators_k == 0 {
            return Err(WorkpoolError::InvalidThresholdParams);
        }
        Self::new(
            threshold_t,
            num_seats,
            colluding_operators_k,
            threshold_t / colluding_operators_k,
        )
    }

    /// Verify that a candidate seat list satisfies `count(op) <= max_per_operator <= floor(t / k_ops)`.
    pub fn verify_operator_counts(&self, operators: &[OperatorId]) -> Result<(), WorkpoolError> {
        if operators.len() != self.num_seats {
            return Err(WorkpoolError::InvalidThresholdParams);
        }
        let mut counts = BTreeMap::<OperatorId, usize>::new();
        for &op in operators {
            let entry = counts.entry(op).or_insert(0);
            *entry += 1;
            if *entry > self.max_per_operator {
                return Err(WorkpoolError::OperatorDiversityViolation);
            }
        }
        Ok(())
    }
}

/// One VRF-selected seat inside a `(t, N)` blind delegated proving quorum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectedBlindSeat {
    pub seat_idx: usize,
    pub worker_id: WorkerId,
    pub operator_id: OperatorId,
    pub pk: PqPublicKey,
    pub vrf_ticket: [u8; 32],
    pub weighted_distance: u128,
}

/// Epoch-bound VRF work lease registry with anti-grinding pre-registration, hedged backup
/// assignment, operator-diverse `(t, N)` seat selection, and bond slashing.
#[derive(Clone, Debug)]
pub struct VrfWorkLeaseBook {
    pub epoch_id: u64,
    pub adaptor_params: PqAdaptorParams,
    pub phase: EpochPhase,
    pub prefer_distinct_backup_operator: bool,
    workers: BTreeMap<WorkerId, RegisteredWorker>,
    slash_log: Vec<SlashEvent>,
}

impl VrfWorkLeaseBook {
    /// Create a new epoch book in [`EpochPhase::RegistrationOpen`].
    pub fn new(epoch_id: u64, adaptor_params: PqAdaptorParams) -> Result<Self, WorkpoolError> {
        adaptor_params.validate()?;
        Ok(Self {
            epoch_id,
            adaptor_params,
            phase: EpochPhase::RegistrationOpen,
            prefer_distinct_backup_operator: true,
            workers: BTreeMap::new(),
            slash_log: Vec::new(),
        })
    }

    /// Pre-register a staked, reputation-weighted PQ worker before `epoch_seed` is revealed.
    ///
    /// Verifies `pop_sig` over [`worker_registration_message`] and rejects registrations after
    /// [`Self::seal_epoch`] has been called (`WorkpoolError::EpochRegistrationClosed`).
    pub fn register_worker(
        &mut self,
        worker_pk: PqPublicKey,
        pop_sig: &PqSignature,
        operator_id: OperatorId,
        bond: u64,
        reputation_weight: u64,
    ) -> Result<WorkerId, WorkpoolError> {
        if !matches!(self.phase, EpochPhase::RegistrationOpen) {
            return Err(WorkpoolError::EpochRegistrationClosed);
        }
        if worker_pk.params_digest != self.adaptor_params.binding_digest() {
            return Err(WorkpoolError::Adaptor(AdaptorError::ParamsMismatch));
        }
        if bond == 0 || reputation_weight == 0 {
            return Err(WorkpoolError::ZeroStakeOrWeight);
        }
        let msg = worker_registration_message(
            self.epoch_id,
            &worker_pk,
            operator_id,
            bond,
            reputation_weight,
        );
        if !verify(&worker_pk, &msg, pop_sig) {
            return Err(WorkpoolError::InvalidWorkerSignature);
        }
        let worker_id = worker_pk_digest(&worker_pk);
        if self.workers.contains_key(&worker_id) {
            return Err(WorkpoolError::DuplicateWorker);
        }
        self.workers.insert(
            worker_id,
            RegisteredWorker {
                worker_id,
                pk: worker_pk,
                operator_id,
                initial_bond: bond,
                bond,
                reputation_weight,
                slashed: false,
            },
        );
        Ok(worker_id)
    }

    /// Freeze the pre-registered worker roster into `roster_root` and seal `epoch_seed`.
    ///
    /// After sealing, no new workers can join this epoch (preventing post-seed VRF grinding).
    pub fn seal_epoch(&mut self, epoch_seed: [u8; 32]) -> Result<[u8; 32], WorkpoolError> {
        if !matches!(self.phase, EpochPhase::RegistrationOpen) {
            return Err(WorkpoolError::EpochRegistrationClosed);
        }
        if self.workers.len() < 2 {
            return Err(WorkpoolError::InsufficientWorkers);
        }
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRGWPOOL/ROSTER-ROOT/v1");
        h.absorb_u64(self.epoch_id);
        h.absorb(&self.adaptor_params.binding_digest());
        h.absorb_u64(self.workers.len() as u64);
        for w in self.workers.values() {
            h.absorb(&w.worker_id);
            h.absorb(&w.operator_id);
            h.absorb_u64(w.initial_bond);
            h.absorb_u64(w.reputation_weight);
        }
        let roster_root = h.digest32();
        self.phase = EpochPhase::Sealed {
            epoch_seed,
            roster_root,
        };
        Ok(roster_root)
    }

    /// Look up a registered worker entry by [`WorkerId`].
    pub fn worker(&self, worker_id: &WorkerId) -> Option<&RegisteredWorker> {
        self.workers.get(worker_id)
    }

    /// Number of currently unslashed workers eligible for leases and blind seats.
    pub fn active_worker_count(&self) -> usize {
        self.workers.values().filter(|w| !w.slashed).count()
    }

    /// Full immutable audit log of slashed bonds in this epoch.
    pub fn slash_log(&self) -> &[SlashEvent] {
        &self.slash_log
    }

    /// Slash a deviating worker's lease bond and exclude them from future assignments.
    pub fn slash_worker(
        &mut self,
        worker_id: WorkerId,
        penalty: u64,
        reason: SlashReason,
    ) -> Result<u64, WorkpoolError> {
        let entry = self
            .workers
            .get_mut(&worker_id)
            .ok_or(WorkpoolError::WorkerNotRegistered)?;
        let slashed_amount = entry.bond.min(penalty);
        entry.bond -= slashed_amount;
        entry.slashed = true;
        self.slash_log.push(SlashEvent {
            worker_id,
            slashed_amount,
            remaining_bond: entry.bond,
            reason,
        });
        Ok(slashed_amount)
    }

    fn sealed_pair(&self) -> Result<([u8; 32], [u8; 32]), WorkpoolError> {
        match self.phase {
            EpochPhase::Sealed {
                epoch_seed,
                roster_root,
            } => Ok((epoch_seed, roster_root)),
            EpochPhase::RegistrationOpen => Err(WorkpoolError::EpochNotSealed),
        }
    }

    fn ranked_active_workers(
        &self,
        epoch_seed: &[u8; 32],
        job_id: &[u8; 32],
        shard_idx: u32,
    ) -> Vec<(u128, [u8; 32], WorkerId)> {
        let mut ranked: Vec<(u128, [u8; 32], WorkerId)> = self
            .workers
            .values()
            .filter(|w| !w.slashed)
            .map(|w| {
                let ticket = evaluate_vrf_ticket(epoch_seed, job_id, shard_idx, &w.pk);
                let dist = weighted_vrf_distance(&ticket, w.effective_weight());
                (dist, ticket, w.worker_id)
            })
            .collect();
        ranked.sort_unstable();
        ranked
    }

    /// Deterministically assign a single shard `shard_idx` of a `total_shards`-shard `DagPcd` /
    /// `.zolean` job to a unique Primary Worker + Hedged Backup Worker.
    pub fn assign_shard(
        &self,
        job_id: [u8; 32],
        shard_idx: u32,
        total_shards: u32,
        lease_start: u64,
        ttl_primary: u64,
        ttl_backup: u64,
    ) -> Result<ShardLease, WorkpoolError> {
        if total_shards == 0 || shard_idx >= total_shards || ttl_primary == 0 || ttl_backup == 0 {
            return Err(WorkpoolError::InvalidLease);
        }
        let (epoch_seed, roster_root) = self.sealed_pair()?;
        let ranked = self.ranked_active_workers(&epoch_seed, &job_id, shard_idx);
        if ranked.len() < 2 {
            return Err(WorkpoolError::InsufficientWorkers);
        }
        let (primary_distance, primary_ticket, primary_worker) = ranked[0];
        let primary_op = self.workers[&primary_worker].operator_id;

        let backup_tuple = if self.prefer_distinct_backup_operator {
            ranked[1..]
                .iter()
                .copied()
                .find(|(_, _, wid)| self.workers[wid].operator_id != primary_op)
                .unwrap_or(ranked[1])
        } else {
            ranked[1]
        };
        let (backup_distance, backup_ticket, backup_worker) = backup_tuple;
        debug_assert_ne!(primary_worker, backup_worker);

        Ok(ShardLease {
            epoch_id: self.epoch_id,
            roster_root,
            epoch_seed,
            job_id,
            shard_idx,
            total_shards,
            primary_worker,
            primary_ticket,
            primary_distance,
            backup_worker,
            backup_ticket,
            backup_distance,
            lease_start,
            ttl_primary,
            ttl_backup,
        })
    }

    /// Assign all `num_shards` shards (`0..num_shards`) of a parallel `DagPcd` / `.zolean` job.
    pub fn assign_job_shards(
        &self,
        job_id: [u8; 32],
        num_shards: u32,
        lease_start: u64,
        ttl_primary: u64,
        ttl_backup: u64,
    ) -> Result<Vec<ShardLease>, WorkpoolError> {
        if num_shards == 0 {
            return Err(WorkpoolError::InvalidLease);
        }
        (0..num_shards)
            .map(|s| {
                self.assign_shard(job_id, s, num_shards, lease_start, ttl_primary, ttl_backup)
            })
            .collect()
    }

    /// Deterministically verify that `lease` matches this sealed epoch's exact VRF assignment.
    pub fn verify_shard_lease(&self, lease: &ShardLease) -> Result<(), WorkpoolError> {
        let expected = self.assign_shard(
            lease.job_id,
            lease.shard_idx,
            lease.total_shards,
            lease.lease_start,
            lease.ttl_primary,
            lease.ttl_backup,
        )?;
        if expected != *lease {
            return Err(WorkpoolError::InvalidVrfTicket);
        }
        Ok(())
    }

    /// Select `policy.num_seats` VRF-ranked workpool seats enforcing operator/vendor diversity
    /// (`count(op) <= policy.max_per_operator <= floor(t / k_ops) <= t`).
    ///
    /// Workers are scanned in canonical VRF distance order; any worker whose `operator_id` has
    /// already reached `policy.max_per_operator` is deterministically skipped. Returns
    /// [`WorkpoolError::OperatorDiversityViolation`] if fewer than `N` diverse seats exist.
    pub fn select_diverse_blind_seats(
        &self,
        job_id: [u8; 32],
        shard_idx: u32,
        policy: DiversityPolicy,
    ) -> Result<Vec<SelectedBlindSeat>, WorkpoolError> {
        let (epoch_seed, _) = self.sealed_pair()?;
        let ranked = self.ranked_active_workers(&epoch_seed, &job_id, shard_idx);
        if ranked.len() < policy.num_seats {
            return Err(WorkpoolError::InsufficientWorkers);
        }
        let mut op_counts = BTreeMap::<OperatorId, usize>::new();
        let mut selected = Vec::with_capacity(policy.num_seats);
        for (weighted_distance, vrf_ticket, worker_id) in ranked {
            let entry = &self.workers[&worker_id];
            let cnt = op_counts.entry(entry.operator_id).or_insert(0);
            if *cnt >= policy.max_per_operator {
                continue;
            }
            *cnt += 1;
            selected.push(SelectedBlindSeat {
                seat_idx: selected.len(),
                worker_id,
                operator_id: entry.operator_id,
                pk: entry.pk.clone(),
                vrf_ticket,
                weighted_distance,
            });
            if selected.len() == policy.num_seats {
                break;
            }
        }
        if selected.len() < policy.num_seats {
            return Err(WorkpoolError::OperatorDiversityViolation);
        }
        let ops: Vec<OperatorId> = selected.iter().map(|s| s.operator_id).collect();
        policy.verify_operator_counts(&ops)?;
        Ok(selected)
    }
}

// ================================================================================================
// Pillar 2: `pq_adaptor_sig` Atomic Off-Chain & Private-Output Proof-for-Payment
// ================================================================================================

/// Canonical 32-byte digest pinning a [`DrgLinkWitnessEnvelope`].
pub fn compute_envelope_digest(envelope: &DrgLinkWitnessEnvelope) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGWPOOL/ENVELOPE/v1");
    h.absorb(&envelope.bus_schema);
    h.absorb(&envelope.bus_commit48);
    h.absorb(&envelope.siv_tag);
    h.absorb_u64(envelope.ciphertext_with_salt.len() as u64);
    h.absorb(&envelope.ciphertext_with_salt);
    h.digest32()
}

/// Canonical 32-byte digest binding `(Y, envelope_digest, bound_stmt, job_id, shard_idx, worker_id, price)`.
pub fn compute_offer_digest(
    lease: &ShardLease,
    worker_id: &WorkerId,
    submission_time: u64,
    bound_stmt: &[u8; 32],
    statement_y: &PqStatementY,
    envelope_digest: &[u8; 32],
    price_units: u64,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGWPOOL/OFFER/v1");
    h.absorb_u64(lease.epoch_id);
    h.absorb(&lease.roster_root);
    h.absorb(&lease.epoch_seed);
    h.absorb(&lease.job_id);
    h.absorb_u32(lease.shard_idx);
    h.absorb_u32(lease.total_shards);
    h.absorb(worker_id);
    h.absorb_u64(submission_time);
    h.absorb(bound_stmt);
    h.absorb(&statement_y.params_digest);
    h.absorb_u32(statement_y.y_target.len() as u32);
    for yi in &statement_y.y_target {
        h.absorb(&yi.to_wire_bytes());
    }
    h.absorb(envelope_digest);
    h.absorb_u64(price_units);
    h.digest32()
}

/// Canonical buyer-to-worker payment message signed inside the adaptor signature.
pub fn build_payment_message(
    offer_digest: &[u8; 32],
    buyer_pk: &PqPublicKey,
    worker_id: &WorkerId,
    price_units: u64,
    payment_nonce: u64,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGWPOOL/PAY-MSG/v1");
    h.absorb(offer_digest);
    absorb_pq_public_key(&mut h, buyer_pk);
    h.absorb(worker_id);
    h.absorb_u64(price_units);
    h.absorb_u64(payment_nonce);
    h.digest32()
}

/// Sealed private proof/witness offer published by an assigned worker prior to payment lock.
///
/// Reveals zero plaintext bytes of `pi` and zero bits of short `Ring71` witness `y`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedProofOffer {
    pub lease: ShardLease,
    pub worker_id: WorkerId,
    pub submission_time: u64,
    pub bound_stmt: [u8; 32],
    pub statement_y: PqStatementY,
    pub envelope: DrgLinkWitnessEnvelope,
    pub envelope_digest: [u8; 32],
    pub price_units: u64,
    pub worker_attestation: PqSignature,
}

impl SealedProofOffer {
    /// Recompute this offer's canonical binding digest.
    pub fn offer_digest(&self) -> [u8; 32] {
        compute_offer_digest(
            &self.lease,
            &self.worker_id,
            self.submission_time,
            &self.bound_stmt,
            &self.statement_y,
            &self.envelope_digest,
            self.price_units,
        )
    }
}

/// Buyer's verified adaptor pre-signature locking payment to [`SealedProofOffer::statement_y`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockedPaymentPresig {
    pub offer_digest: [u8; 32],
    pub payment_msg: [u8; 32],
    pub payment_nonce: u64,
    pub buyer_pk: PqPublicKey,
    pub presig: PqPreSignature,
}

/// Publicly verifiable standard PQ payment signature published when the worker adapts `presig`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimedPayment {
    pub offer_digest: [u8; 32],
    pub payment_msg: [u8; 32],
    pub worker_id: WorkerId,
    pub sig: PqSignature,
}

/// Plaintext proof/witness payload atomically recovered by the buyer upon settlement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedProofPayload {
    pub payload: Vec<u8>,
    pub bus_salt: [u8; 32],
    pub extracted_witness: ShortWitness,
}

/// Committee-free 2-party atomic off-chain/private proof-for-payment protocol over `pq_adaptor_sig`.
pub struct AtomicProofExchange;

impl AtomicProofExchange {
    /// Step 1 (Worker): Seal proof/witness `proof_payload` under OS `/dev/urandom` CSPRNG into a
    /// key-committing `DRGLINK/BUS/v1` envelope + `Ring71` statement `Y = A_full * y`, bound to
    /// `(lease, worker_pk, bound_stmt, price_units)`.
    #[allow(clippy::too_many_arguments)]
    pub fn worker_seal_proof_offer(
        book: &VrfWorkLeaseBook,
        lease: &ShardLease,
        worker_sk: &PqSecretKey,
        submission_time: u64,
        job_stmt_digest: [u8; 32],
        bus_schema: [u8; 8],
        proof_payload: &[u8],
        price_units: u64,
    ) -> Result<(SealedProofOffer, ShortWitness), WorkpoolError> {
        let mut rng = XofRng::from_os().map_err(|_| WorkpoolError::Entropy)?;
        Self::worker_seal_proof_offer_with_rng(
            book,
            lease,
            worker_sk,
            submission_time,
            job_stmt_digest,
            bus_schema,
            proof_payload,
            price_units,
            &mut rng,
        )
    }

    /// Deterministic-RNG variant of [`Self::worker_seal_proof_offer`].
    #[allow(clippy::too_many_arguments)]
    pub fn worker_seal_proof_offer_with_rng(
        book: &VrfWorkLeaseBook,
        lease: &ShardLease,
        worker_sk: &PqSecretKey,
        submission_time: u64,
        job_stmt_digest: [u8; 32],
        bus_schema: [u8; 8],
        proof_payload: &[u8],
        price_units: u64,
        rng: &mut XofRng,
    ) -> Result<(SealedProofOffer, ShortWitness), WorkpoolError> {
        book.verify_shard_lease(lease)?;
        let worker_id = worker_pk_digest(&worker_sk.pk);
        let entry = book
            .worker(&worker_id)
            .ok_or(WorkpoolError::WorkerNotRegistered)?;
        if entry.slashed {
            return Err(WorkpoolError::WorkerSlashed);
        }
        let _role = lease.authorized_role_at(worker_id, submission_time)?;
        let bound_stmt = statement_with_prover_recipient(&job_stmt_digest, &worker_sk.pk);
        let (statement_y, witness_y, envelope) = seal_drglink_witness_payload_with_rng(
            book.adaptor_params,
            bus_schema,
            proof_payload,
            rng,
        )?;
        let envelope_digest = compute_envelope_digest(&envelope);
        let offer_digest = compute_offer_digest(
            lease,
            &worker_id,
            submission_time,
            &bound_stmt,
            &statement_y,
            &envelope_digest,
            price_units,
        );
        let worker_attestation = sign_with_rng(worker_sk, &offer_digest, rng)?;
        Ok((
            SealedProofOffer {
                lease: lease.clone(),
                worker_id,
                submission_time,
                bound_stmt,
                statement_y,
                envelope,
                envelope_digest,
                price_units,
                worker_attestation,
            },
            witness_y,
        ))
    }

    /// Step 2 (Buyer): Locally verify VRF lease eligibility, recipient binding, envelope digest,
    /// and worker attestation (in milliseconds, without seeing `pi`), then issue an adaptor
    /// pre-signature locked to `offer.statement_y` using OS `/dev/urandom` CSPRNG.
    pub fn buyer_verify_and_presign(
        book: &VrfWorkLeaseBook,
        buyer_sk: &PqSecretKey,
        offer: &SealedProofOffer,
        expected_job_stmt_digest: [u8; 32],
        payment_nonce: u64,
    ) -> Result<LockedPaymentPresig, WorkpoolError> {
        let mut rng = XofRng::from_os().map_err(|_| WorkpoolError::Entropy)?;
        Self::buyer_verify_and_presign_with_rng(
            book,
            buyer_sk,
            offer,
            expected_job_stmt_digest,
            payment_nonce,
            &mut rng,
        )
    }

    /// Deterministic-RNG variant of [`Self::buyer_verify_and_presign`].
    pub fn buyer_verify_and_presign_with_rng(
        book: &VrfWorkLeaseBook,
        buyer_sk: &PqSecretKey,
        offer: &SealedProofOffer,
        expected_job_stmt_digest: [u8; 32],
        payment_nonce: u64,
        rng: &mut XofRng,
    ) -> Result<LockedPaymentPresig, WorkpoolError> {
        book.verify_shard_lease(&offer.lease)?;
        let entry = book
            .worker(&offer.worker_id)
            .ok_or(WorkpoolError::WorkerNotRegistered)?;
        if entry.slashed {
            return Err(WorkpoolError::WorkerSlashed);
        }
        let _role = offer
            .lease
            .authorized_role_at(offer.worker_id, offer.submission_time)?;
        if !verify_prover_recipient_binding(
            &expected_job_stmt_digest,
            &entry.pk,
            &offer.bound_stmt,
        ) {
            return Err(WorkpoolError::RecipientBindingMismatch);
        }
        if compute_envelope_digest(&offer.envelope) != offer.envelope_digest {
            return Err(WorkpoolError::CommitmentMismatch);
        }
        if offer.statement_y.params_digest != book.adaptor_params.binding_digest()
            || buyer_sk.pk.params_digest != book.adaptor_params.binding_digest()
        {
            return Err(WorkpoolError::Adaptor(AdaptorError::ParamsMismatch));
        }
        let offer_digest = offer.offer_digest();
        if !verify(&entry.pk, &offer_digest, &offer.worker_attestation) {
            return Err(WorkpoolError::InvalidWorkerSignature);
        }
        let payment_msg = build_payment_message(
            &offer_digest,
            &buyer_sk.pk,
            &offer.worker_id,
            offer.price_units,
            payment_nonce,
        );
        let presig = presign_with_rng(buyer_sk, &payment_msg, &offer.statement_y, rng)?;
        if !preverify(&buyer_sk.pk, &payment_msg, &offer.statement_y, &presig) {
            return Err(WorkpoolError::Adaptor(AdaptorError::PreSignatureInvalid));
        }
        Ok(LockedPaymentPresig {
            offer_digest,
            payment_msg,
            payment_nonce,
            buyer_pk: buyer_sk.pk.clone(),
            presig,
        })
    }

    /// Step 3 (Worker): Pre-verify the buyer's locked payment pre-signature and atomically adapt
    /// with `witness_y` (`0` aborts under tightened rejection box) to publish a valid public
    /// [`PqSignature`] claiming payment.
    pub fn worker_adapt_to_claim_payment(
        offer: &SealedProofOffer,
        locked: &LockedPaymentPresig,
        witness_y: &ShortWitness,
    ) -> Result<ClaimedPayment, WorkpoolError> {
        let offer_digest = offer.offer_digest();
        if locked.offer_digest != offer_digest {
            return Err(WorkpoolError::SettlementMismatch);
        }
        let expected_pay_msg = build_payment_message(
            &offer_digest,
            &locked.buyer_pk,
            &offer.worker_id,
            offer.price_units,
            locked.payment_nonce,
        );
        if locked.payment_msg != expected_pay_msg {
            return Err(WorkpoolError::SettlementMismatch);
        }
        if !preverify(
            &locked.buyer_pk,
            &locked.payment_msg,
            &offer.statement_y,
            &locked.presig,
        ) {
            return Err(WorkpoolError::Adaptor(AdaptorError::PreSignatureInvalid));
        }
        let sig = adapt(&locked.presig, witness_y)?;
        if !verify(&locked.buyer_pk, &locked.payment_msg, &sig) {
            return Err(WorkpoolError::Adaptor(AdaptorError::SignatureInvalid));
        }
        Ok(ClaimedPayment {
            offer_digest,
            payment_msg: locked.payment_msg,
            worker_id: offer.worker_id,
            sig,
        })
    }

    /// Step 4 (Buyer): Atomically extract `y = z - z_tilde` from the settled payment signature
    /// `claimed.sig` + `locked.presig`, and open the key-committing `DRGLINK/BUS/v1` payload `pi`.
    pub fn buyer_extract_and_open_proof(
        offer: &SealedProofOffer,
        locked: &LockedPaymentPresig,
        claimed: &ClaimedPayment,
    ) -> Result<ExtractedProofPayload, WorkpoolError> {
        let offer_digest = offer.offer_digest();
        if locked.offer_digest != offer_digest
            || claimed.offer_digest != offer_digest
            || claimed.payment_msg != locked.payment_msg
            || claimed.worker_id != offer.worker_id
        {
            return Err(WorkpoolError::SettlementMismatch);
        }
        if !verify(&locked.buyer_pk, &claimed.payment_msg, &claimed.sig) {
            return Err(WorkpoolError::Adaptor(AdaptorError::SignatureInvalid));
        }
        let extracted_witness = extract_witness(&locked.presig, &claimed.sig, &offer.statement_y)?;
        let (payload, bus_salt) =
            open_drglink_witness_payload(&offer.statement_y, &offer.envelope, &extracted_witness)?;
        Ok(ExtractedProofPayload {
            payload,
            bus_salt,
            extracted_witness,
        })
    }
}

// ================================================================================================
// Pillar 3: Blind Delegated Secret-Witness Proving Across Diverse `(t, N)` Workpool Seats
// ================================================================================================

/// Per-seat atomic adaptor settlement bundle inside a [`BlindDelegatedJob`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindSeatSettlement {
    pub seat: SelectedBlindSeat,
    pub statement_y: PqStatementY,
    pub envelope: DrgLinkWitnessEnvelope,
    pub payment_msg: [u8; 32],
    pub presig: PqPreSignature,
    pub claimed_sig: PqSignature,
}

/// Key-committing SIV-encrypted collaborative receipt unlocked only when all `N` honest seats
/// settle their per-seat `pq_adaptor_sig` release keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedMultiSeatPayload {
    pub payload_digest: [u8; 32],
    pub siv_tag: [u8; 32],
    pub ciphertext: Vec<u8>,
}

/// Outcome of executing a `coAkita71` blind delegated job across diverse `(t, N)` seats.
#[derive(Clone, Debug)]
pub enum BlindAkitaOutcome {
    /// All `N` diverse seats honestly produced a standalone `< 64 KiB` (`Standard128`) receipt,
    /// settled their per-seat `pq_adaptor_sig` payments, and the buyer atomically extracted all
    /// release keys and verified the decoded [`CoAkitaReceipt`].
    Settled {
        receipt: CoAkitaReceipt,
        receipt_bytes: usize,
        sealed_payload: SealedMultiSeatPayload,
        seat_settlements: Vec<BlindSeatSettlement>,
        telemetry: CoAkitaTelemetry,
    },
    /// Active seat tampering or false MAC accusation triggered `IdentifiableAbort { culprit }`,
    /// immediately slashing the culprit's lease bond with zero pre-signatures issued.
    Slashed {
        culprit_seat: usize,
        culprit_worker: WorkerId,
        slashed_bond: u64,
        telemetry: CoAkitaTelemetry,
    },
    /// Combined client witness violated the public statement in Phase 0 (`0` commitments opened,
    /// `0` sumcheck rounds opened, zero workers falsely slashed).
    InvalidClientWitness { telemetry: CoAkitaTelemetry },
}

/// Outcome of executing a `coZoda` (`Qrom128`) blind delegated job across diverse `(t, N)` seats.
#[derive(Clone, Debug)]
pub enum BlindZodaOutcome {
    /// All `N` diverse seats honestly proved `Qrom128` Tensor ZODA and settled via per-seat
    /// `pq_adaptor_sig` atomic payment-for-key release.
    Settled {
        commitment: CoZodaCommitment,
        proof: CoZodaProof,
        verified_eval: BinExt,
        seat_settlements: Vec<BlindSeatSettlement>,
        telemetry: CoSnarkTelemetry,
    },
    /// Active tampering triggered `CoSnarkError::IdentifiableAbort { culprit }` and slashed the
    /// deviating seat's lease bond.
    Slashed {
        culprit_seat: usize,
        culprit_worker: WorkerId,
        slashed_bond: u64,
        telemetry: CoSnarkTelemetry,
    },
    /// Client witness failed Phase-0 pre-opening gate with zero commitments emitted and no slash.
    InvalidClientWitness { telemetry: CoSnarkTelemetry },
}

/// Scheduled `(t, N)` blind delegated proving job anchored to VRF-selected, operator-diverse seats.
#[derive(Clone, Debug)]
pub struct BlindDelegatedJob {
    pub job_id: [u8; 32],
    pub shard_idx: u32,
    pub policy: DiversityPolicy,
    pub seats: Vec<SelectedBlindSeat>,
    pub per_seat_price: u64,
    pub slash_penalty: u64,
}

impl BlindDelegatedJob {
    /// Select `policy.num_seats` operator-diverse VRF seats from a sealed [`VrfWorkLeaseBook`].
    pub fn schedule(
        book: &VrfWorkLeaseBook,
        job_id: [u8; 32],
        shard_idx: u32,
        policy: DiversityPolicy,
        per_seat_price: u64,
        slash_penalty: u64,
    ) -> Result<Self, WorkpoolError> {
        let seats = book.select_diverse_blind_seats(job_id, shard_idx, policy)?;
        Ok(Self {
            job_id,
            shard_idx,
            policy,
            seats,
            per_seat_price,
            slash_penalty,
        })
    }

    /// Count distinct operators represented across the selected `(t, N)` seats.
    pub fn distinct_operator_count(&self) -> usize {
        self.seats
            .iter()
            .map(|s| s.operator_id)
            .collect::<BTreeSet<_>>()
            .len()
    }

    /// Client secret-shares a bounded integer witness `w` across the `N` selected seats via
    /// 40-bit-smudged telescoping shares (OS `/dev/urandom` CSPRNG default).
    pub fn share_akita_witness(
        &self,
        witness: &[i64],
    ) -> Result<Vec<CoAkitaWitnessShare>, WorkpoolError> {
        Ok(share_witness_smudged40(
            witness,
            self.policy.threshold_t,
            self.policy.num_seats,
        )?)
    }

    /// Deterministic-RNG variant of [`Self::share_akita_witness`].
    pub fn share_akita_witness_with_rng(
        &self,
        witness: &[i64],
        rng: &mut XofRng,
    ) -> Result<Vec<CoAkitaWitnessShare>, WorkpoolError> {
        Ok(share_witness_smudged40_with_rng(
            witness,
            self.policy.threshold_t,
            self.policy.num_seats,
            rng,
        )?)
    }

    /// Client secret-shares a binary `GF(2^64)` witness matrix across the `N` selected seats via
    /// carry-free additive XOR sharing (OS `/dev/urandom` CSPRNG default).
    pub fn share_zoda_witness(&self, witness: &[u64]) -> Result<Vec<Vec<u64>>, WorkpoolError> {
        Ok(split_additive_binary_shares(witness, self.policy.num_seats)?)
    }

    /// Deterministic-RNG variant of [`Self::share_zoda_witness`].
    pub fn share_zoda_witness_with_rng(
        &self,
        witness: &[u64],
        rng: &mut SeatRng,
    ) -> Vec<Vec<u64>> {
        split_additive_binary_shares_with_rng(witness, self.policy.num_seats, rng)
    }

    /// Execute `coAkita71` collaborative proving across the `N` diverse seats using OS `/dev/urandom`
    /// CSPRNG, slashing any `IdentifiableAbort { culprit }` seat's bond and settling honest seats
    /// atomically via per-seat `pq_adaptor_sig`.
    pub fn execute_and_settle_co_akita71(
        &self,
        book: &mut VrfWorkLeaseBook,
        buyer_sk: &PqSecretKey,
        akita_params: &CoAkitaParams,
        stmt: &CoAkitaStatement,
        shares: &[CoAkitaWitnessShare],
        payment_nonce_base: u64,
    ) -> Result<BlindAkitaOutcome, WorkpoolError> {
        let mut rng = XofRng::from_os().map_err(|_| WorkpoolError::Entropy)?;
        self.execute_and_settle_co_akita71_audited(
            book,
            buyer_sk,
            akita_params,
            stmt,
            shares,
            payment_nonce_base,
            None,
            &mut rng,
        )
    }

    /// Audited variant of [`Self::execute_and_settle_co_akita71`] supporting explicit active
    /// [`CoAkitaFault`] injection and deterministic CSPRNG for adversarial tests.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_and_settle_co_akita71_audited(
        &self,
        book: &mut VrfWorkLeaseBook,
        buyer_sk: &PqSecretKey,
        akita_params: &CoAkitaParams,
        stmt: &CoAkitaStatement,
        shares: &[CoAkitaWitnessShare],
        payment_nonce_base: u64,
        fault: Option<CoAkitaFault>,
        rng: &mut XofRng,
    ) -> Result<BlindAkitaOutcome, WorkpoolError> {
        self.verify_seats_active_and_diverse(book)?;
        if shares.len() != self.policy.num_seats {
            return Err(WorkpoolError::InvalidThresholdParams);
        }

        let mut telemetry = CoAkitaTelemetry::default();
        let receipt = match prove_co_akita71_audited(
            akita_params,
            stmt,
            shares,
            rng,
            fault,
            &mut telemetry,
        ) {
            Ok(r) => r,
            Err(CoAkitaError::IdentifiableAbort { culprit }) => {
                let culprit_worker = self
                    .seats
                    .get(culprit)
                    .ok_or(WorkpoolError::InvalidThresholdParams)?
                    .worker_id;
                let slashed_bond = book.slash_worker(
                    culprit_worker,
                    self.slash_penalty,
                    SlashReason::CoAkitaIdentifiableAbort {
                        job_id: self.job_id,
                        shard_idx: self.shard_idx,
                        seat: culprit,
                    },
                )?;
                return Ok(BlindAkitaOutcome::Slashed {
                    culprit_seat: culprit,
                    culprit_worker,
                    slashed_bond,
                    telemetry,
                });
            }
            Err(CoAkitaError::InvalidWitness) => {
                return Ok(BlindAkitaOutcome::InvalidClientWitness { telemetry });
            }
            Err(e) => return Err(WorkpoolError::CoAkita(e)),
        };

        // `0`-of-`N` public soundness verification before atomic settlement.
        verify_co_akita71(akita_params, stmt, &receipt)?;
        let raw_receipt_bytes = receipt.to_bytes();

        // Atomic N-seat `pq_adaptor_sig` release: seal `raw_receipt_bytes` under combined key
        // `K_all = H(k_0 || ... || k_{N-1})` and settle each seat `i`'s `k_i` via its own adaptor!
        let (sealed_payload, seat_settlements, recovered_bytes) = self
            .run_per_seat_adaptor_settlement(
                book.adaptor_params,
                buyer_sk,
                &raw_receipt_bytes,
                payment_nonce_base,
                rng,
            )?;

        let decoded = CoAkitaReceipt::from_bytes(&akita_params.shape, &recovered_bytes)
            .ok_or(WorkpoolError::ProofVerificationFailed)?;
        verify_co_akita71(akita_params, stmt, &decoded)?;

        Ok(BlindAkitaOutcome::Settled {
            receipt_bytes: raw_receipt_bytes.len(),
            receipt: decoded,
            sealed_payload,
            seat_settlements,
            telemetry,
        })
    }

    /// Execute `coZoda` (`Qrom128`) collaborative proving across the `N` diverse seats using OS
    /// `/dev/urandom` CSPRNG entropy by default, slashing any `IdentifiableAbort { culprit }` seat's
    /// bond and settling honest seats atomically via per-seat `pq_adaptor_sig`.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_and_settle_co_zoda(
        &self,
        book: &mut VrfWorkLeaseBook,
        buyer_sk: &PqSecretKey,
        plan: &TensorZodaPlan,
        seat_matrix_shares: &[Vec<u64>],
        r_row: &[BinExt],
        r_col: &[BinExt],
        expected_eval: BinExt,
        linear_constraints: &[LinearWordConstraint],
        hiding_shape: Option<CoZodaHidingShape>,
        payment_nonce_base: u64,
    ) -> Result<BlindZodaOutcome, WorkpoolError> {
        let mut seat_rngs = Vec::with_capacity(self.policy.num_seats);
        for _ in 0..self.policy.num_seats {
            seat_rngs.push(SeatRng::from_os()?);
        }
        let mut adaptor_rng = XofRng::from_os().map_err(|_| WorkpoolError::Entropy)?;
        self.execute_and_settle_co_zoda_audited(
            book,
            buyer_sk,
            plan,
            seat_matrix_shares,
            r_row,
            r_col,
            expected_eval,
            linear_constraints,
            hiding_shape,
            payment_nonce_base,
            TamperSpec::None,
            &mut seat_rngs,
            &mut adaptor_rng,
        )
    }

    /// Execute `coZoda` (`Qrom128`) collaborative proving across the `N` diverse seats with
    /// optional active [`TamperSpec`] fault injection, slashing any `IdentifiableAbort { culprit }`
    /// seat's bond and settling honest seats via per-seat `pq_adaptor_sig`.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_and_settle_co_zoda_audited(
        &self,
        book: &mut VrfWorkLeaseBook,
        buyer_sk: &PqSecretKey,
        plan: &TensorZodaPlan,
        seat_matrix_shares: &[Vec<u64>],
        r_row: &[BinExt],
        r_col: &[BinExt],
        expected_eval: BinExt,
        linear_constraints: &[LinearWordConstraint],
        hiding_shape: Option<CoZodaHidingShape>,
        payment_nonce_base: u64,
        tamper: TamperSpec,
        seat_rngs: &mut [SeatRng],
        adaptor_rng: &mut XofRng,
    ) -> Result<BlindZodaOutcome, WorkpoolError> {
        self.verify_seats_active_and_diverse(book)?;
        let n = self.policy.num_seats;
        let cfg = CoProverConfig::new(self.policy.threshold_t, n)?;
        let mut telemetry = CoSnarkTelemetry::default();
        let verifiers: Vec<usize> = (0..n).collect();

        let mut prover_tr = BinTranscript::new(b"drgwpool/cozoda/v1");
        let (commitment, proof, _open_eval) = match prove_co_zoda_with_fault_injection_for_testing(
            cfg,
            plan,
            seat_matrix_shares,
            r_row,
            r_col,
            expected_eval,
            linear_constraints,
            hiding_shape,
            seat_rngs,
            verifiers,
            tamper,
            Some(&mut telemetry),
            &mut prover_tr,
        ) {
            Ok(res) => res,
            Err(CoSnarkError::IdentifiableAbort { culprit }) => {
                let culprit_worker = self
                    .seats
                    .get(culprit)
                    .ok_or(WorkpoolError::InvalidThresholdParams)?
                    .worker_id;
                let slashed_bond = book.slash_worker(
                    culprit_worker,
                    self.slash_penalty,
                    SlashReason::CoZodaIdentifiableAbort {
                        job_id: self.job_id,
                        shard_idx: self.shard_idx,
                        seat: culprit,
                    },
                )?;
                return Ok(BlindZodaOutcome::Slashed {
                    culprit_seat: culprit,
                    culprit_worker,
                    slashed_bond,
                    telemetry,
                });
            }
            Err(CoSnarkError::InvalidWitnessRelation) => {
                return Ok(BlindZodaOutcome::InvalidClientWitness { telemetry });
            }
            Err(e) => return Err(WorkpoolError::CoSnark(e)),
        };

        let stmt = CoZodaStatement {
            plan: plan.clone(),
            n_parties: n,
            r_row: r_row.to_vec(),
            r_col: r_col.to_vec(),
            expected_eval,
            linear_constraints: linear_constraints.to_vec(),
            hiding_shape,
        };
        let mut verifier_tr = BinTranscript::new(b"drgwpool/cozoda/v1");
        let verified_eval = verify_co_zoda(
            &stmt,
            &commitment,
            &proof,
            &mut verifier_tr,
        )?;

        // Bind ZODA commitment roots + verified evaluation into the per-seat adaptor release payload.
        let mut payload = Vec::with_capacity(n * 3 * 50 + 40);
        for c in &commitment.seat_commitments {
            payload.extend_from_slice(&c.rt_x);
            payload.extend_from_slice(&c.rt_y);
            payload.extend_from_slice(&c.rt_z);
        }
        payload.extend_from_slice(&verified_eval.to_bytes());

        let (_sealed, seat_settlements, recovered) = self.run_per_seat_adaptor_settlement(
            book.adaptor_params,
            buyer_sk,
            &payload,
            payment_nonce_base,
            adaptor_rng,
        )?;
        if recovered != payload {
            return Err(WorkpoolError::ProofVerificationFailed);
        }

        Ok(BlindZodaOutcome::Settled {
            commitment,
            proof,
            verified_eval,
            seat_settlements,
            telemetry,
        })
    }

    fn verify_seats_active_and_diverse(&self, book: &VrfWorkLeaseBook) -> Result<(), WorkpoolError> {
        let ops: Vec<OperatorId> = self.seats.iter().map(|s| s.operator_id).collect();
        self.policy.verify_operator_counts(&ops)?;
        for seat in &self.seats {
            let entry = book
                .worker(&seat.worker_id)
                .ok_or(WorkpoolError::WorkerNotRegistered)?;
            if entry.slashed {
                return Err(WorkpoolError::WorkerSlashed);
            }
        }
        Ok(())
    }

    fn run_per_seat_adaptor_settlement(
        &self,
        adaptor_params: PqAdaptorParams,
        buyer_sk: &PqSecretKey,
        payload_bytes: &[u8],
        payment_nonce_base: u64,
        rng: &mut XofRng,
    ) -> Result<(SealedMultiSeatPayload, Vec<BlindSeatSettlement>, Vec<u8>), WorkpoolError> {
        let n = self.seats.len();
        let mut ph = TurboShake256::new(TURBOSHAKE_DOMAIN);
        ph.absorb(b"DRGWPOOL/BLIND-PAYLOAD/v1");
        ph.absorb(&self.job_id);
        ph.absorb_u32(self.shard_idx);
        ph.absorb_u64(payload_bytes.len() as u64);
        ph.absorb(payload_bytes);
        let payload_digest = ph.digest32();

        // Each seat samples a fresh 32-byte release key `k_i` and seals `(seat_idx, payload_digest, k_i)`
        // under its own `pq_adaptor_sig` statement `Y_i` + `DRGLINK/BUS/v1` envelope.
        let mut seat_keys = Vec::with_capacity(n);
        let mut seat_sealed = Vec::with_capacity(n);
        for seat in &self.seats {
            let mut k_i = [0u8; 32];
            rng.fill(&mut k_i);
            let mut seat_plain = Vec::with_capacity(72);
            seat_plain.extend_from_slice(&(seat.seat_idx as u64).to_le_bytes());
            seat_plain.extend_from_slice(&payload_digest);
            seat_plain.extend_from_slice(&k_i);

            let (stmt_y, wit_y, env) = seal_drglink_witness_payload_with_rng(
                adaptor_params,
                BLIND_SEAT_RELEASE_SCHEMA,
                &seat_plain,
                rng,
            )?;
            seat_keys.push(k_i);
            seat_sealed.push((stmt_y, wit_y, env));
        }

        let sealed_payload = seal_multi_seat_payload(
            &self.job_id,
            self.shard_idx,
            &payload_digest,
            &seat_keys,
            payload_bytes,
        );

        // Buyer locks `N` independent per-seat adaptor pre-signatures, each seat adapts (`0` aborts)
        // to claim its per-seat fee, and buyer atomically extracts all `N` release keys `k_i`.
        let mut settlements = Vec::with_capacity(n);
        let mut extracted_keys = Vec::with_capacity(n);
        for (idx, (seat, (stmt_y, wit_y, env))) in
            self.seats.iter().zip(seat_sealed.into_iter()).enumerate()
        {
            let env_digest = compute_envelope_digest(&env);
            let seat_offer_digest = compute_blind_seat_offer_digest(
                &self.job_id,
                self.shard_idx,
                idx,
                &seat.worker_id,
                &payload_digest,
                &env_digest,
                self.per_seat_price,
            );
            let payment_msg = build_payment_message(
                &seat_offer_digest,
                &buyer_sk.pk,
                &seat.worker_id,
                self.per_seat_price,
                payment_nonce_base.wrapping_add(idx as u64),
            );
            let presig = presign_with_rng(buyer_sk, &payment_msg, &stmt_y, rng)?;
            if !preverify(&buyer_sk.pk, &payment_msg, &stmt_y, &presig) {
                return Err(WorkpoolError::Adaptor(AdaptorError::PreSignatureInvalid));
            }
            let claimed_sig = adapt(&presig, &wit_y)?;
            if !verify(&buyer_sk.pk, &payment_msg, &claimed_sig) {
                return Err(WorkpoolError::Adaptor(AdaptorError::SignatureInvalid));
            }
            let ext_y = extract_witness(&presig, &claimed_sig, &stmt_y)?;
            let (opened_seat_plain, _) = open_drglink_witness_payload(&stmt_y, &env, &ext_y)?;
            if opened_seat_plain.len() != 72
                || opened_seat_plain[0..8] != (seat.seat_idx as u64).to_le_bytes()
                || opened_seat_plain[8..40] != payload_digest[..]
            {
                return Err(WorkpoolError::ProofVerificationFailed);
            }
            let mut k_i = [0u8; 32];
            k_i.copy_from_slice(&opened_seat_plain[40..72]);
            extracted_keys.push(k_i);
            settlements.push(BlindSeatSettlement {
                seat: seat.clone(),
                statement_y: stmt_y,
                envelope: env,
                payment_msg,
                presig,
                claimed_sig,
            });
        }

        let recovered_bytes = open_multi_seat_payload(
            &self.job_id,
            self.shard_idx,
            &extracted_keys,
            &sealed_payload,
        )?;
        Ok((sealed_payload, settlements, recovered_bytes))
    }
}

fn compute_blind_seat_offer_digest(
    job_id: &[u8; 32],
    shard_idx: u32,
    seat_idx: usize,
    worker_id: &WorkerId,
    payload_digest: &[u8; 32],
    envelope_digest: &[u8; 32],
    per_seat_price: u64,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGWPOOL/BLIND-SEAT-OFFER/v1");
    h.absorb(job_id);
    h.absorb_u32(shard_idx);
    h.absorb_u64(seat_idx as u64);
    h.absorb(worker_id);
    h.absorb(payload_digest);
    h.absorb(envelope_digest);
    h.absorb_u64(per_seat_price);
    h.digest32()
}

fn combine_multi_seat_key(job_id: &[u8; 32], shard_idx: u32, seat_keys: &[[u8; 32]]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGWPOOL/COAKITA-COMBINE/v1");
    h.absorb(job_id);
    h.absorb_u32(shard_idx);
    h.absorb_u64(seat_keys.len() as u64);
    for k in seat_keys {
        h.absorb(k);
    }
    h.digest32()
}

fn multi_seat_siv_tag(key: &[u8; 32], payload_digest: &[u8; 32], plaintext: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGWPOOL/MULTI-SEAT-SIV-TAG/v1");
    h.absorb(key);
    h.absorb(payload_digest);
    h.absorb_u64(plaintext.len() as u64);
    h.absorb(plaintext);
    h.digest32()
}

fn xor_multi_seat_stream(
    key: &[u8; 32],
    payload_digest: &[u8; 32],
    siv_tag: &[u8; 32],
    data: &[u8],
) -> Vec<u8> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRGWPOOL/MULTI-SEAT-SIV-STREAM/v1");
    xof.absorb(key);
    xof.absorb(payload_digest);
    xof.absorb(siv_tag);
    let mut out = vec![0u8; data.len()];
    xof.squeeze(&mut out);
    for (o, &b) in out.iter_mut().zip(data.iter()) {
        *o ^= b;
    }
    out
}

/// Seal a collaborative receipt under all `N` per-seat release keys via key-committing SIV.
pub fn seal_multi_seat_payload(
    job_id: &[u8; 32],
    shard_idx: u32,
    payload_digest: &[u8; 32],
    seat_keys: &[[u8; 32]],
    plaintext: &[u8],
) -> SealedMultiSeatPayload {
    let combined_key = combine_multi_seat_key(job_id, shard_idx, seat_keys);
    let siv_tag = multi_seat_siv_tag(&combined_key, payload_digest, plaintext);
    let ciphertext = xor_multi_seat_stream(&combined_key, payload_digest, &siv_tag, plaintext);
    SealedMultiSeatPayload {
        payload_digest: *payload_digest,
        siv_tag,
        ciphertext,
    }
}

/// Open a [`SealedMultiSeatPayload`] once all `N` per-seat release keys have been extracted.
pub fn open_multi_seat_payload(
    job_id: &[u8; 32],
    shard_idx: u32,
    seat_keys: &[[u8; 32]],
    sealed: &SealedMultiSeatPayload,
) -> Result<Vec<u8>, WorkpoolError> {
    let combined_key = combine_multi_seat_key(job_id, shard_idx, seat_keys);
    let plaintext = xor_multi_seat_stream(
        &combined_key,
        &sealed.payload_digest,
        &sealed.siv_tag,
        &sealed.ciphertext,
    );
    let expected_tag = multi_seat_siv_tag(&combined_key, &sealed.payload_digest, &plaintext);
    if expected_tag != sealed.siv_tag {
        return Err(WorkpoolError::ProofVerificationFailed);
    }
    Ok(plaintext)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::gf64::GF2_64;
    use dsig_binfield::poly::mle_eval_gf64;
    use dsig_binfield::zoda::ZodaSecurityTarget;
    use dsig_field::ext5::Ext5;
    use dsig_lattice_pcs::co_akita71::{CoAkitaLinearClaim, CoAkitaRelation};
    use dsig_lattice_pcs::ring71::{SecurityTier, fp_from_signed};

    fn op_tag(label: u8) -> OperatorId {
        [label; 32]
    }

    fn spawn_worker(
        book: &mut VrfWorkLeaseBook,
        operator_id: OperatorId,
        bond: u64,
        rep: u64,
        rng: &mut XofRng,
    ) -> (WorkerId, PqPublicKey, PqSecretKey) {
        let (pk, sk) = PqSecretKey::keygen_with_rng(book.adaptor_params, rng).expect("keygen");
        let pop =
            sign_worker_registration_with_rng(book.epoch_id, &sk, operator_id, bond, rep, rng)
                .expect("pop sign");
        let wid = book
            .register_worker(pk.clone(), &pop, operator_id, bond, rep)
            .expect("register worker");
        (wid, pk, sk)
    }

    fn eval_akita_claim(witness: &[i64], seed: u8) -> CoAkitaLinearClaim {
        let mut rng = XofRng::from_seed([seed; 32]);
        let weights: Vec<Ext5> = (0..witness.len())
            .map(|_| Ext5([(); 5].map(|_| rng.fp())))
            .collect();
        let mut target = Ext5::ZERO;
        for (&w, &wt) in witness.iter().zip(&weights) {
            target += wt * Ext5::from_base(fp_from_signed(w));
        }
        CoAkitaLinearClaim { weights, target }
    }

    #[test]
    fn pillar1_vrf_anti_grinding_exclusive_lease_hedged_backup_and_non_frontrunnable_binding() {
        let params = PqAdaptorParams::new(SecurityTier::Everyday80);
        let mut rng = XofRng::from_seed([0x11; 32]);
        let mut book = VrfWorkLeaseBook::new(7, params).expect("new book");

        // Pre-register 6 workers across 3 independent operators before epoch_seed is revealed.
        let mut workers = Vec::new();
        for i in 0..6u8 {
            let w = spawn_worker(&mut book, op_tag(i % 3), 10_000 + (i as u64) * 500, 100, &mut rng);
            workers.push(w);
        }

        // Duplicate registration and forged proof-of-possession signature must reject.
        let dup_pop = sign_worker_registration_with_rng(
            book.epoch_id,
            &workers[0].2,
            op_tag(0),
            10_000,
            100,
            &mut rng,
        )
        .unwrap();
        assert_eq!(
            book.register_worker(workers[0].1.clone(), &dup_pop, op_tag(0), 10_000, 100),
            Err(WorkpoolError::DuplicateWorker)
        );
        let (bad_pk, _bad_sk) = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap();
        assert_eq!(
            book.register_worker(bad_pk.clone(), &dup_pop, op_tag(9), 10_000, 100),
            Err(WorkpoolError::InvalidWorkerSignature)
        );

        // Cannot assign shards before sealing epoch_seed.
        assert_eq!(
            book.assign_job_shards([0xAA; 32], 4, 1_000, 30, 30),
            Err(WorkpoolError::EpochNotSealed)
        );

        // Seal epoch with post-cutoff beacon seed; post-seed pubkey grinding MUST reject!
        let epoch_seed = [0x42; 32];
        let _roster_root = book.seal_epoch(epoch_seed).expect("seal epoch");
        let (grinder_pk, grinder_sk) = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap();
        let grinder_pop = sign_worker_registration_with_rng(
            book.epoch_id,
            &grinder_sk,
            op_tag(9),
            999_999,
            100,
            &mut rng,
        )
        .unwrap();
        assert_eq!(
            book.register_worker(grinder_pk, &grinder_pop, op_tag(9), 999_999, 100),
            Err(WorkpoolError::EpochRegistrationClosed)
        );

        // Assign an 8-shard DagPcd/.zolean job and verify anti-stampede + hedged failover.
        let job_id = [0x99; 32];
        let leases = book
            .assign_job_shards(job_id, 8, 1_000, 30, 40)
            .expect("assign 8 shards");
        assert_eq!(leases.len(), 8);
        for (s_idx, lease) in leases.iter().enumerate() {
            assert_eq!(lease.shard_idx, s_idx as u32);
            assert_ne!(lease.primary_worker, lease.backup_worker);
            // Distinct operators preferred for hedged fault isolation!
            assert_ne!(
                book.worker(&lease.primary_worker).unwrap().operator_id,
                book.worker(&lease.backup_worker).unwrap().operator_id
            );

            // Pre-start rejected.
            assert_eq!(
                lease.authorized_role_at(lease.primary_worker, 999),
                Err(WorkpoolError::LeaseNotActiveAtTime)
            );
            // Exclusive primary window [1000, 1030): exactly 1 active honest worker (zero stampede!).
            for t in [1_000u64, 1_015, 1_029] {
                assert_eq!(lease.active_honest_workers_at(t), vec![lease.primary_worker]);
                assert_eq!(
                    lease.authorized_role_at(lease.primary_worker, t),
                    Ok(LeaseRole::Primary)
                );
                assert_eq!(
                    lease.authorized_role_at(lease.backup_worker, t),
                    Err(WorkpoolError::BackupLeasePremature)
                );
            }
            // At t_0 + ttl_primary = 1030: hedged backup promoted automatically!
            assert_eq!(lease.active_honest_workers_at(1_030), vec![lease.backup_worker]);
            assert_eq!(
                lease.authorized_role_at(lease.backup_worker, 1_030),
                Ok(LeaseRole::HedgedBackup)
            );
            assert_eq!(
                lease.authorized_role_at(lease.backup_worker, 1_069),
                Ok(LeaseRole::HedgedBackup)
            );
            // At expiry 1070: rejected!
            assert_eq!(
                lease.authorized_role_at(lease.backup_worker, 1_070),
                Err(WorkpoolError::LeaseExpired)
            );
        }

        // Non-frontrunnable public settlement binding: searcher key produces a different public IO digest!
        let job_stmt = [0x55; 32];
        let primary_pk = &book.worker(&leases[0].primary_worker).unwrap().pk;
        let backup_pk = &book.worker(&leases[0].backup_worker).unwrap().pk;
        let bound_primary = statement_with_prover_recipient(&job_stmt, primary_pk);
        assert!(verify_prover_recipient_binding(&job_stmt, primary_pk, &bound_primary));
        assert!(!verify_prover_recipient_binding(&job_stmt, backup_pk, &bound_primary));
    }

    #[test]
    fn pillar2_atomic_proof_exchange_os_csprng_and_malicious_fault_rejection() {
        // Production OS `/dev/urandom` CSPRNG path at `SecurityTier::Standard128`!
        let params = PqAdaptorParams::default();
        let mut book = VrfWorkLeaseBook::new(12, params).expect("new book");
        let (buyer_pk, buyer_sk) = PqSecretKey::keygen_default().expect("buyer OS keygen");

        let mut worker_keys = BTreeMap::new();
        for op in 0..3u8 {
            let (pk, sk) = PqSecretKey::keygen_default().expect("worker OS keygen");
            let pop = sign_worker_registration(12, &sk, op_tag(op), 50_000, 100).expect("OS pop");
            let wid = book
                .register_worker(pk.clone(), &pop, op_tag(op), 50_000, 100)
                .expect("reg");
            worker_keys.insert(wid, sk);
        }
        book.seal_epoch([0x77; 32]).expect("seal");

        let job_id = [0x33; 32];
        let job_stmt = [0xAB; 32];
        let lease = book
            .assign_shard(job_id, 0, 4, 2_000, 20, 25)
            .expect("shard 0 lease");

        let primary_sk = &worker_keys[&lease.primary_worker];
        let backup_sk = &worker_keys[&lease.backup_worker];
        let non_assigned_wid = *worker_keys
            .keys()
            .find(|&&w| w != lease.primary_worker && w != lease.backup_worker)
            .unwrap();
        let non_assigned_sk = &worker_keys[&non_assigned_wid];

        // 1. Primary worker seals `.zolean` theorem certificate under OS CSPRNG.
        let zolean_cert = b"zolean-v1:thm=proof_workpool_sound:root=0x1234abcd";
        let (offer, witness_y) = AtomicProofExchange::worker_seal_proof_offer(
            &book,
            &lease,
            primary_sk,
            2_005,
            job_stmt,
            *b"ZOLCERT1",
            zolean_cert,
            250,
        )
        .expect("primary seal offer");

        // Buyer locks payment pre-signature without seeing plaintext `zolean_cert`.
        let locked = AtomicProofExchange::buyer_verify_and_presign(
            &book, &buyer_sk, &offer, job_stmt, 42,
        )
        .expect("buyer verify & presign");
        assert_eq!(locked.buyer_pk, buyer_pk);

        // Pre-signature alone is NOT a valid settled signature.
        let premature = PqSignature {
            params_digest: locked.presig.params_digest,
            c_tilde: locked.presig.c_tilde,
            z: locked.presig.z_tilde.clone(),
        };
        assert!(!verify(&buyer_pk, &locked.payment_msg, &premature));

        // Worker adapts with `witness_y` (`0` aborts!) -> valid payment signature.
        let claimed = AtomicProofExchange::worker_adapt_to_claim_payment(&offer, &locked, &witness_y)
            .expect("worker adapt");
        assert!(verify(&buyer_pk, &claimed.payment_msg, &claimed.sig));

        // Buyer atomically extracts `y` and opens the `DRGLINK/BUS/v1` `.zolean` certificate!
        let opened = AtomicProofExchange::buyer_extract_and_open_proof(&offer, &locked, &claimed)
            .expect("buyer extract & open");
        assert_eq!(opened.payload, zolean_cert);
        assert_eq!(opened.extracted_witness.y, witness_y.y);

        // 2. Malicious Worker Faults:
        // (a) Hedged backup attempting to jump exclusive primary window -> BackupLeasePremature.
        assert_eq!(
            AtomicProofExchange::worker_seal_proof_offer(
                &book,
                &lease,
                backup_sk,
                2_010,
                job_stmt,
                *b"ZOLCERT1",
                zolean_cert,
                250,
            )
            .unwrap_err(),
            WorkpoolError::BackupLeasePremature
        );
        // (b) Non-assigned worker attempting to submit -> InvalidLease.
        assert_eq!(
            AtomicProofExchange::worker_seal_proof_offer(
                &book,
                &lease,
                non_assigned_sk,
                2_005,
                job_stmt,
                *b"ZOLCERT1",
                zolean_cert,
                250,
            )
            .unwrap_err(),
            WorkpoolError::InvalidLease
        );
        // (c) Forged lease swapping primary_worker to non_assigned -> InvalidVrfTicket.
        let mut forged_lease = lease.clone();
        forged_lease.primary_worker = non_assigned_wid;
        let mut forged_offer = offer.clone();
        forged_offer.lease = forged_lease;
        assert_eq!(
            AtomicProofExchange::buyer_verify_and_presign(
                &book,
                &buyer_sk,
                &forged_offer,
                job_stmt,
                43,
            ),
            Err(WorkpoolError::InvalidVrfTicket)
        );
        // (d) Tampered envelope ciphertext -> CommitmentMismatch.
        let mut tampered_env_offer = offer.clone();
        tampered_env_offer.envelope.ciphertext_with_salt[0] ^= 0xFF;
        assert_eq!(
            AtomicProofExchange::buyer_verify_and_presign(
                &book,
                &buyer_sk,
                &tampered_env_offer,
                job_stmt,
                44,
            ),
            Err(WorkpoolError::CommitmentMismatch)
        );
        // (e) Wrong job statement (mempool frontrun/replay) -> RecipientBindingMismatch.
        assert_eq!(
            AtomicProofExchange::buyer_verify_and_presign(
                &book,
                &buyer_sk,
                &offer,
                [0xCD; 32],
                45,
            ),
            Err(WorkpoolError::RecipientBindingMismatch)
        );
        // (f) Worker adapting with a different valid-norm witness -> SignatureInvalid!
        let (_other_y_stmt, other_wit) = ShortWitness::sample_random(params).unwrap();
        assert_eq!(
            AtomicProofExchange::worker_adapt_to_claim_payment(&offer, &locked, &other_wit),
            Err(WorkpoolError::Adaptor(AdaptorError::SignatureInvalid))
        );

        // 3. Malicious Buyer Faults:
        // (a) Untightened / inflated pre-signature boundary -> Worker refuses BEFORE revealing `y`!
        let mut bad_locked = locked.clone();
        bad_locked.presig.z_tilde[0].0[0] = fp_from_signed(params.gamma_pre() + 1);
        assert_eq!(
            AtomicProofExchange::worker_adapt_to_claim_payment(&offer, &bad_locked, &witness_y),
            Err(WorkpoolError::Adaptor(AdaptorError::PreSignatureInvalid))
        );
        // (b) Payment message mismatch -> SettlementMismatch!
        let mut bad_msg_locked = locked.clone();
        bad_msg_locked.payment_msg[0] ^= 1;
        assert_eq!(
            AtomicProofExchange::worker_adapt_to_claim_payment(&offer, &bad_msg_locked, &witness_y),
            Err(WorkpoolError::SettlementMismatch)
        );

        // 4. Hedged Backup Automatic Failover E2E at `t = t_0 + ttl_primary = 2020`:
        let backup_proof = b"megacircuit-shard-0-hedged-backup-proof";
        let (backup_offer, backup_wit) = AtomicProofExchange::worker_seal_proof_offer(
            &book,
            &lease,
            backup_sk,
            2_020,
            job_stmt,
            *b"SHARDPF1",
            backup_proof,
            250,
        )
        .expect("backup promoted at t_0 + ttl_primary");
        let backup_locked = AtomicProofExchange::buyer_verify_and_presign(
            &book,
            &buyer_sk,
            &backup_offer,
            job_stmt,
            99,
        )
        .expect("buyer presigns hedged backup");
        let backup_claimed = AtomicProofExchange::worker_adapt_to_claim_payment(
            &backup_offer,
            &backup_locked,
            &backup_wit,
        )
        .expect("backup adapts");
        let backup_opened = AtomicProofExchange::buyer_extract_and_open_proof(
            &backup_offer,
            &backup_locked,
            &backup_claimed,
        )
        .expect("buyer opens backup proof");
        assert_eq!(backup_opened.payload, backup_proof);
    }

    #[test]
    fn pillar3_blind_delegated_co_akita71_diversity_settlement_and_identifiable_abort_slashing() {
        let adaptor_params = PqAdaptorParams::new(SecurityTier::Everyday80);
        let mut rng = XofRng::from_seed([0x61; 32]);
        let mut book = VrfWorkLeaseBook::new(21, adaptor_params).expect("new book");
        let (_buyer_pk, buyer_sk) =
            PqSecretKey::keygen_with_rng(adaptor_params, &mut rng).expect("buyer keygen");

        // Adversary registers 8 high-weight Sybil identities all under `op_tag(0xEE)`, alongside
        // 3 honest workers under distinct operators `op_tag(1)`, `op_tag(2)`, `op_tag(3)`.
        for _ in 0..8 {
            spawn_worker(&mut book, op_tag(0xEE), 500_000, 100, &mut rng);
        }
        for op in [1u8, 2, 3] {
            spawn_worker(&mut book, op_tag(op), 10_000, 100, &mut rng);
        }
        book.seal_epoch([0x88; 32]).expect("seal");

        // Policy: `(t = 2, N = 3)` with `k_ops = 2` -> `max_per_operator <= floor(2 / 2) = 1`!
        // Despite 8 Sybils holding 50x higher stake weight, operator 0xEE can hold AT MOST 1 seat!
        let policy = DiversityPolicy::floor_cap(2, 3, 2).expect("valid policy");
        assert_eq!(policy.max_per_operator, 1);

        let job = BlindDelegatedJob::schedule(&book, [0x44; 32], 0, policy, 100, 4_000)
            .expect("schedule diverse (2, 3) seats");
        assert_eq!(job.seats.len(), 3);
        assert_eq!(job.distinct_operator_count(), 3);
        let sybil_seats = job
            .seats
            .iter()
            .filter(|s| s.operator_id == op_tag(0xEE))
            .count();
        assert!(sybil_seats <= 1, "Sybil operator exceeded max_per_operator=1");

        // Requesting `N = 5` with `max_per_operator = 1` when only 4 distinct operators exist MUST fail!
        let impossible_policy = DiversityPolicy::new(4, 5, 4, 1).expect("policy");
        assert_eq!(
            book.select_diverse_blind_seats([0x44; 32], 0, impossible_policy),
            Err(WorkpoolError::OperatorDiversityViolation)
        );

        // 1. Honest `(2, 3)` `Standard128` `coAkita71` blind proving (`< 64 KiB` receipt!) + atomic
        //    per-seat `pq_adaptor_sig` settlement via production OS `/dev/urandom` CSPRNG path!
        let akita_params = CoAkitaParams::setup_standard128(6, 5, [0x71; 32]).expect("Standard128");
        let secret_witness: Vec<i64> = (0..64).map(|i| ((i * 7 + 3) % 2) as i64).collect();
        let stmt = CoAkitaStatement {
            relation: CoAkitaRelation::BooleanActivation,
            linear_claims: vec![eval_akita_claim(&secret_witness, 19)],
        };
        let shares = job
            .share_akita_witness(&secret_witness)
            .expect("OS share witness");

        let outcome = job
            .execute_and_settle_co_akita71(
                &mut book,
                &buyer_sk,
                &akita_params,
                &stmt,
                &shares,
                1_000,
            )
            .expect("honest blind coAkita71");

        match outcome {
            BlindAkitaOutcome::Settled {
                receipt,
                receipt_bytes,
                sealed_payload,
                seat_settlements,
                telemetry,
            } => {
                assert!(
                    receipt_bytes < 65_536,
                    "Standard128 coAkita71 receipt {receipt_bytes} B >= 64 KiB"
                );
                assert_eq!(seat_settlements.len(), 3);
                assert_eq!(telemetry.commitments_opened, 3);
                verify_co_akita71(&akita_params, &stmt, &receipt).expect("0-of-N public verify");
                // Missing even one seat's release key cannot decrypt `sealed_payload`!
                let fake_keys = [[0x11; 32], [0x22; 32], [0x33; 32]];
                assert_eq!(
                    open_multi_seat_payload(&job.job_id, job.shard_idx, &fake_keys, &sealed_payload),
                    Err(WorkpoolError::ProofVerificationFailed)
                );
            }
            other => panic!("expected Settled, got {other:?}"),
        }

        // 2. Invalid client witness -> Phase-0 abort with 0 commitments opened and ZERO workers slashed!
        let mut bad_shares = shares.clone();
        bad_shares[0].values[0] += 3;
        let slash_count_before = book.slash_log().len();
        match job
            .execute_and_settle_co_akita71_audited(
                &mut book,
                &buyer_sk,
                &akita_params,
                &stmt,
                &bad_shares,
                2_000,
                None,
                &mut rng,
            )
            .expect("invalid witness path")
        {
            BlindAkitaOutcome::InvalidClientWitness { telemetry } => {
                assert_eq!(telemetry.commitments_opened, 0);
                assert_eq!(telemetry.sumcheck_rounds_opened, 0);
                assert_eq!(book.slash_log().len(), slash_count_before);
            }
            other => panic!("expected InvalidClientWitness, got {other:?}"),
        }

        // 3. Active seat tampering (`TamperSumcheckRoundShare { seat: 1, round: 2 }`) ->
        //    `IdentifiableAbort { culprit: 1 }` immediately slashes seat 1's lease bond!
        let culprit_wid = job.seats[1].worker_id;
        let bond_before = book.worker(&culprit_wid).unwrap().bond;
        match job
            .execute_and_settle_co_akita71_audited(
                &mut book,
                &buyer_sk,
                &akita_params,
                &stmt,
                &shares,
                3_000,
                Some(CoAkitaFault::TamperSumcheckRoundShare { seat: 1, round: 2 }),
                &mut rng,
            )
            .expect("slash tampering seat")
        {
            BlindAkitaOutcome::Slashed {
                culprit_seat,
                culprit_worker,
                slashed_bond,
                telemetry,
            } => {
                assert_eq!(culprit_seat, 1);
                assert_eq!(culprit_worker, culprit_wid);
                assert_eq!(slashed_bond, 4_000);
                assert_eq!(telemetry.sumcheck_rounds_opened, 2);
                let after = book.worker(&culprit_wid).unwrap();
                assert!(after.slashed);
                assert_eq!(after.bond, bond_before - 4_000);
            }
            other => panic!("expected Slashed, got {other:?}"),
        }

        // 4. Grief-repellent false accusation (`FalseMacAccusation { accuser: 2, target: 0 }`) ->
        //    slashes the FALSE ACCUSER (seat 2), NEVER honest seat 0!
        // Re-schedule fresh seats (excluding already-slashed seat 1).
        let job2 = BlindDelegatedJob::schedule(&book, [0x45; 32], 1, policy, 100, 4_000)
            .expect("reschedule after slash");
        assert!(job2.seats.iter().all(|s| s.worker_id != culprit_wid));
        let accuser_wid = job2.seats[2].worker_id;
        let target_wid = job2.seats[0].worker_id;
        match job2
            .execute_and_settle_co_akita71_audited(
                &mut book,
                &buyer_sk,
                &akita_params,
                &stmt,
                &shares,
                4_000,
                Some(CoAkitaFault::FalseMacAccusation {
                    accuser: 2,
                    target: 0,
                    round: 1,
                }),
                &mut rng,
            )
            .expect("slash false accuser")
        {
            BlindAkitaOutcome::Slashed {
                culprit_seat,
                culprit_worker,
                ..
            } => {
                assert_eq!(culprit_seat, 2);
                assert_eq!(culprit_worker, accuser_wid);
                assert!(book.worker(&accuser_wid).unwrap().slashed);
                assert!(!book.worker(&target_wid).unwrap().slashed);
            }
            other => panic!("expected Slashed on false accuser, got {other:?}"),
        }
    }

    #[test]
    fn pillar3_blind_delegated_co_zoda_qrom128_settlement_and_slashing() {
        let adaptor_params = PqAdaptorParams::new(SecurityTier::Everyday80);
        let mut rng = XofRng::from_seed([0x92; 32]);
        let mut book = VrfWorkLeaseBook::new(30, adaptor_params).expect("new book");
        let (_buyer_pk, buyer_sk) =
            PqSecretKey::keygen_with_rng(adaptor_params, &mut rng).expect("buyer");
        for op in 0..4u8 {
            spawn_worker(&mut book, op_tag(op), 20_000, 100, &mut rng);
        }
        book.seal_epoch([0xBC; 32]).expect("seal");

        let policy = DiversityPolicy::floor_cap(2, 3, 2).expect("policy");
        let job = BlindDelegatedJob::schedule(&book, [0x70; 32], 0, policy, 75, 5_000)
            .expect("schedule coZoda");

        let plan = TensorZodaPlan::new(4, 4, 2, 2, ZodaSecurityTarget::Qrom128).unwrap();
        let mut srng = SeatRng::from_fixed_seed_for_testing([0x31; 32]);
        let witness: Vec<u64> = (0..plan.total_data_words())
            .map(|_| srng.next_u64())
            .collect();
        let witness_gf: Vec<GF2_64> = witness.iter().map(|&w| GF2_64(w)).collect();
        let r_row: Vec<BinExt> = (0..plan.row_vars).map(|_| srng.next_ext()).collect();
        let r_col: Vec<BinExt> = (0..plan.col_vars).map(|_| srng.next_ext()).collect();
        let flat_pt = [r_col.as_slice(), r_row.as_slice()].concat();
        let expected_eval = mle_eval_gf64(&witness_gf, &flat_pt);
        let shares = job.share_zoda_witness(&witness).expect("OS share zoda");

        // 1. Honest `Qrom128` coZoda run + per-seat `pq_adaptor_sig` settlement via OS CSPRNG.
        match job
            .execute_and_settle_co_zoda(
                &mut book,
                &buyer_sk,
                &plan,
                &shares,
                &r_row,
                &r_col,
                expected_eval,
                &[],
                None,
                5_000,
            )
            .expect("honest coZoda")
        {
            BlindZodaOutcome::Settled {
                verified_eval,
                seat_settlements,
                ..
            } => {
                assert_eq!(verified_eval, expected_eval);
                assert_eq!(seat_settlements.len(), 3);
            }
            other => panic!("expected Settled, got {other:?}"),
        }

        // 2. Active ZODA partial tamper -> `IdentifiableAbort { culprit: 2 }` slashes seat 2!
        let mut seat_rngs2: Vec<SeatRng> = (0..3)
            .map(|i| SeatRng::from_fixed_seed_for_testing([0x60 + i as u8; 32]))
            .collect();
        let culprit_wid = job.seats[2].worker_id;
        match job
            .execute_and_settle_co_zoda_audited(
                &mut book,
                &buyer_sk,
                &plan,
                &shares,
                &r_row,
                &r_col,
                expected_eval,
                &[],
                None,
                6_000,
                TamperSpec::ZodaPartialYShare {
                    culprit: 2,
                    row: 1,
                    delta: BinExt::ONE,
                },
                &mut seat_rngs2,
                &mut rng,
            )
            .expect("tamper coZoda")
        {
            BlindZodaOutcome::Slashed {
                culprit_seat,
                culprit_worker,
                slashed_bond,
                ..
            } => {
                assert_eq!(culprit_seat, 2);
                assert_eq!(culprit_worker, culprit_wid);
                assert_eq!(slashed_bond, 5_000);
                assert!(book.worker(&culprit_wid).unwrap().slashed);
            }
            other => panic!("expected Slashed, got {other:?}"),
        }
    }
}

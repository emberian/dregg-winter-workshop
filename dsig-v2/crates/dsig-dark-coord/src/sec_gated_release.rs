//! 100% Post-Quantum, Dealer-Free `(t, N)` Condition & Theorem-Gated Release (`SecGatedRelease`)
//! over Fixed-Degree Module-LWE (`Ring71 = Z_{p61}[X] / Phi_71(X)`).
//!
//! # Cryptographic Architecture
//!
//! 1. **Post-Quantum Module-Rank Scaling (`Ring71`, `d = 70`, `q = p61 = 2^61 - 2^54 + 1`):**
//!    Fixes the cyclotomic ring degree at `DEG71 = 70` and scales concrete security strictly via
//!    module rank `k` (`CompactEveryday` `k = 4`, `Standard128` `k = 8`), staying wholly outside
//!    high-degree low-rank cyclotomic regimes while retaining zero-divisor-free field structure
//!    `R_q = GF(p61^70)`.
//!
//! 2. **100% Linear Dealer-Free `(t, N)` DKG + `SEC` Everywhere-Short Ramp/Threshold Sharing:**
//!    - Each seat `i in 0..N` samples short Module-LWE secret `(S_i, E_i) in R^{k x m_s}^2` from
//!      operating-system CSPRNG entropy (`XofRng::from_os()`, `/dev/urandom`) and broadcasts
//!      `B_i = A * S_i + E_i` (`mpk = sum_i B_i`), requiring **zero nonlinear NTRU/GPV trapdoor
//!      inversion** and **zero trusted dealer**.
//!    - Seats deal bounded-norm integer shares across the public `SEC` sharing matrix
//!      `G = [g | G_hat] in Z^{N x k_sec}` (supporting both exact general `(t, N)` cleared
//!      Vandermonde sharing and lossless-expander ramp sharing `arXiv:2611.30063`) with public
//!      linear MLWE row commitments `C_{i, r} = A * R_{S, r}^{(i)} + R_{E, r}^{(i)}`.
//!    - Each seat `j` verifies all incoming DKG shares linearly + norm-bound and aggregates **one**
//!      short secret share `(S^{(j)}, E^{(j)})` paired with **one** public abort key
//!      `abort_key_j = A * S^{(j)} + E^{(j)}`.
//!
//! 3. **Offline Non-Interactive Encryption to Arbitrary Future Predicates (`GateCondition`):**
//!    - Canonical domain-separated identity digest
//!      `id = TurboSHAKE256("DRG/GATE/v1" || kind_tag || canonical_fields)` covering:
//!      * [`GateCondition::TheoremVerified`] (`"zolean-verified"` environment & goal hashes),
//!      * [`GateCondition::AttestedWebFact`] (notary quorum root & predicate digest),
//!      * [`GateCondition::TemporalEpoch`] (unbiasable sequential beacon scope & epoch).
//!    - Maps `id` via a Reed-Solomon cover-free selector `phi(id) in {0, 1}^{m_s}` of fixed weight
//!      `w_phi = p_cf` (`m_s = p_cf^2`), isolating at least one unqueried Module-LWE column on
//!      every unreleased condition across bounded multi-condition releases.
//!    - Wraps arbitrary-length payloads under key-committing `TurboSHAKE256`-SIV authenticated
//!      encryption bound to the Dual-Regev Module-LWE syndrome `[U | v]`.
//!
//! 4. **`O(1)`-in-Payloads 1-Round Identifiable-Abort Decryption-Key Release:**
//!    - Once `t` active seats verify a [`GatePredicateWitness`] for `condition`, each active seat
//!      `i` broadcasts **one** local centered-perturbation masked partial extraction share
//!      `z^{(i)} = (S^{(i)} * phi(id), E^{(i)} * phi(id) + p_E^{(i)})` sampled around public
//!      center `0` (zero Klein/FFT Gaussian trapdoor side-channels).
//!    - Any observer verifies linear consistency `||A * z_S^{(i)} + z_E^{(i)} - abort_key_i * phi(id)||_inf <= beta_pert`
//!      and short norm bounds with **zero NIZKs**, deterministically pinpointing any corrupted
//!      share as [`GateReleaseError::IdentifiableAbort`] `{ culprit: i }`.
//!    - The aggregated slot key `sk_id` unlocks **all `M` sealed payloads** for `condition` in
//!      `O(1)` quorum work, and every accepted `sk_id` is unconditionally guaranteed to decrypt
//!      all honest ciphertexts cleanly (`worst_case_accepted_noise < floor(p61 / 4)`).

use core::fmt;
use std::sync::{Arc, Mutex};

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::ring71::{
    DEG71, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, centered_fp, fp_from_signed,
};
use num_integer::Integer;

use crate::lwe_estimator::{
    assert_lwe_security_tier, uniform_lwe_sigma, zeroize_bytes, zeroize_rings,
};
use crate::pq_adaptor_sig::{
    PqAdaptorParams, PqPublicKey, PqSecretKey, PqSignature, sign_with_rng as pq_sign_with_rng,
    verify as pq_verify,
};
use crate::pq_vdf::{PqVdfCheckpointProof, verify_parallel_with_limit};

/// Custom deterministic verifier hook consulted by honest seats before releasing partial shares.
pub type GatePredicateVerifierFn =
    Arc<dyn Fn(&GateCondition, &GatePredicateWitness) -> bool + Send + Sync>;

/// Default upper bound on `TemporalEpoch` VDF steps verified by a committee seat (`M4` CPU cap).
pub const DEFAULT_MAX_TEMPORAL_VDF_STEPS: u64 = 1 << 20;

/// RFC 9861 `TurboSHAKE256` domain byte (`0x1F`).
const TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Number of `Ring71` elements carrying a 256-bit symmetric key (`4 * 70 = 280 >= 256` bits).
pub const KEY_CARRIER_RINGS: usize = 4;

/// Half-modulus encoding step `floor(p61 / 2)` for 1-bit-per-coefficient payload key carriers.
pub const HALF_MODULUS: u64 = P / 2;

/// Quarter-modulus decoding decision radius `floor(p61 / 4)`.
pub const QUARTER_MODULUS: u64 = P / 4;

/// `Ring71` power-basis worst-case multiplication expansion factor `2 * DEG71 = 140`
/// (`||a * b||_inf <= 2 * ||a||_1 * ||b||_inf <= 140 * ||a||_inf * ||b||_inf`).
const RING71_INF_EXPANSION: u128 = (2 * DEG71) as u128;

/// Concrete Module-LWE security and `< 2^-128`-collision-resistant selector profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecGatedProfile {
    /// Rank `k = 43` over `Ring71` (`3010` integer secret dimensions, `beta = 500`, `132.5b`
    /// quantum Core-SVP), `m_s = 256` columns, selector weight `w_phi = 32` (`C(256, 32) > 2^135`).
    Standard128,
    /// Rank `k = 31` over `Ring71` (`2170` integer secret dimensions, `beta = 316`, `83.7b`
    /// quantum Core-SVP), `m_s = 256` columns, selector weight `w_phi = 32` (`C(256, 32) > 2^135`).
    CompactEveryday,
}

impl SecGatedProfile {
    /// Corresponding lattice [`SecurityTier`].
    pub const fn security_tier(self) -> SecurityTier {
        match self {
            Self::Standard128 => SecurityTier::Standard128,
            Self::CompactEveryday => SecurityTier::Everyday80,
        }
    }

    /// Module rank `k` over `Ring71`.
    pub const fn module_rank(self) -> usize {
        match self {
            Self::Standard128 => 43,
            Self::CompactEveryday => 31,
        }
    }

    /// Fixed Hamming weight `w_phi = 32` of each condition's selector support in `0..m_s`.
    pub const fn selector_weight(self) -> usize {
        32
    }

    /// Legacy alias returning [`Self::selector_weight`].
    pub const fn cover_free_prime(self) -> usize {
        self.selector_weight()
    }

    /// Number of columns `m_s = 256` in each seat's Module-LWE secret and abort key
    /// (`binom(256, 32) > 2^135.4 > 2^128` distinct condition supports).
    pub const fn selector_columns(self) -> usize {
        256
    }

    /// Short noise bound `eta` for per-seat DKG secrets and encryption coins (`beta >= 500` / `316`).
    pub const fn short_eta(self) -> i64 {
        4
    }

    /// Per-seat `SEC` randomness infinity-norm bound `beta_r`.
    pub const fn sec_randomness_bound(self) -> i64 {
        5
    }
}

/// Threshold / ramp access-structure policy for `SEC` everywhere-short sharing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecAccessPolicy {
    /// Exact `(t, N)` threshold access structure (`1 <= threshold <= num_seats <= 10`):
    /// every subset of `>= threshold` seats deterministically reconstructs with exact integer
    /// cleared-Vandermonde coefficients, while `< threshold` seats have zero algebraic share span.
    ExactThreshold { threshold: usize, num_seats: usize },
    /// Sparse signed bipartite lossless-expander ramp access structure (`arXiv:2611.30063`):
    /// `G = [1_N | G_hat]` with `G_hat in {-1, 0, 1}^{N x privacy_threshold}` of row weight
    /// `<= left_degree`, `clearing_delta = 1`, privacy up to `privacy_threshold`, and exact
    /// unimodular integer reconstruction on certified sets of size `>= recon_threshold`.
    LosslessExpanderRamp {
        privacy_threshold: usize,
        recon_threshold: usize,
        num_seats: usize,
        left_degree: usize,
    },
}

impl SecAccessPolicy {
    pub const fn num_seats(self) -> usize {
        match self {
            Self::ExactThreshold { num_seats, .. } => num_seats,
            Self::LosslessExpanderRamp { num_seats, .. } => num_seats,
        }
    }

    pub const fn min_active_seats(self) -> usize {
        match self {
            Self::ExactThreshold { threshold, .. } => threshold,
            Self::LosslessExpanderRamp { recon_threshold, .. } => recon_threshold,
        }
    }

    pub const fn privacy_threshold(self) -> usize {
        match self {
            Self::ExactThreshold { threshold, .. } => threshold.saturating_sub(1),
            Self::LosslessExpanderRamp { privacy_threshold, .. } => privacy_threshold,
        }
    }
}

/// Errors produced during DKG, predicate verification, partial share checking, or decryption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GateReleaseError {
    /// Invalid `(t, N)` / ramp parameters, BKZ Core-SVP failure, or noise budget exceeds `floor(p61 / 4)`.
    InvalidParameters,
    /// Operating-system CSPRNG (`/dev/urandom`) read failed.
    Entropy,
    /// Malformed or insufficient active seat set (`|act| < t`, out-of-range, or uncertified).
    InsufficientOrInvalidQuorum,
    /// A seat broadcast an inconsistent or out-of-norm DKG share, commitment, or PoP signature.
    InvalidDkgContribution { culprit: usize },
    /// Gating predicate certificate/witness failed cryptographic trust-anchor or VDF verification.
    PredicateUnsatisfied,
    /// Distinct `gate_id` collided on selector support or exhausted cover-free column isolation.
    SelectorCollision,
    /// Partial share failed per-seat post-quantum signature authentication (anti-framing guard:
    /// an unauthenticated message cannot blame `claimed_seat` as an `IdentifiableAbort` culprit).
    UnauthenticatedPartialShare { claimed_seat: usize },
    /// Authenticated seat signature verified, and linear `abort_key_i` or norm check pinpointed `culprit`.
    IdentifiableAbort { culprit: usize },
    /// Decryption failed key-committing AEAD tag check (wrong condition key or tampered payload).
    DecryptionFailed,
}

/// Future epistemic, computational, or temporal predicate to which payloads can be encrypted
/// completely offline and non-interactively.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GateCondition {
    /// Theorem-gated release (`"zolean-verified"`): unlocks once a certificate proving
    /// `goal_expr_hash` under `env_root` is signed by the encryptor-pinned `.zolean` kernel key
    /// (`required_vk_or_cert_anchor == vk_anchor_digest(&kernel_pk)`) or matches the encryptor-pinned
    /// certificate anchor digest.
    TheoremVerified {
        env_root: [u8; 32],
        goal_expr_hash: [u8; 32],
        required_vk_or_cert_anchor: [u8; 32],
    },
    /// External world-fact gate: unlocks once an attested notary quorum (`notary_quorum_root`)
    /// certifies `predicate_digest` under encryptor-pinned `required_notary_anchor`.
    AttestedWebFact {
        notary_quorum_root: [u8; 32],
        predicate_digest: [u8; 32],
        required_notary_anchor: [u8; 32],
    },
    /// Sequential wall-clock / unbiasable beacon epoch gate (`"temporal-epoch"`): unlocks once the
    /// `TurboSHAKE12` VDF finalizes `(beacon_scope, epoch)` within `params.max_temporal_vdf_steps`.
    TemporalEpoch {
        beacon_scope: [u8; 32],
        epoch: u64,
    },
}

impl GateCondition {
    /// Kind tag byte (`0x01` temporal, `0x02` `.zolean` theorem, `0x03` attested web fact).
    pub const fn kind_tag(&self) -> u8 {
        match self {
            Self::TemporalEpoch { .. } => 0x01,
            Self::TheoremVerified { .. } => 0x02,
            Self::AttestedWebFact { .. } => 0x03,
        }
    }

    /// Canonical 32-byte predicate identity `id = TurboSHAKE256("DRG/GATE/v2" || kind_tag || ...)`.
    pub fn gate_id(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/GATE/v2");
        h.absorb(&[self.kind_tag()]);
        match self {
            Self::TheoremVerified {
                env_root,
                goal_expr_hash,
                required_vk_or_cert_anchor,
            } => {
                h.absorb(b"zolean-verified");
                h.absorb(env_root);
                h.absorb(goal_expr_hash);
                h.absorb(required_vk_or_cert_anchor);
            }
            Self::AttestedWebFact {
                notary_quorum_root,
                predicate_digest,
                required_notary_anchor,
            } => {
                h.absorb(b"attested-web-fact");
                h.absorb(notary_quorum_root);
                h.absorb(predicate_digest);
                h.absorb(required_notary_anchor);
            }
            Self::TemporalEpoch { beacon_scope, epoch } => {
                h.absorb(b"temporal-epoch");
                h.absorb(beacon_scope);
                h.absorb_u64(*epoch);
            }
        }
        h.digest32()
    }
}

/// Publicly verifiable certificate proving that a [`GateCondition`] has been satisfied, verified
/// against the encryptor-chosen trust anchor in [`GateCondition`] and [`SecGatedParams`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GatePredicateWitness {
    /// `.zolean` kernel proof transcript verified against `condition.required_vk_or_cert_anchor`
    /// (either via post-quantum kernel signature `(kernel_pk, kernel_sig)` or exact anchor hash).
    TheoremCertificate {
        proof_transcript: Vec<u8>,
        kernel_attestation: Option<(PqPublicKey, PqSignature)>,
    },
    /// Attested notary quorum payload verified against `condition.required_notary_anchor`
    /// (either via post-quantum notary signature `(notary_pk, notary_sig)` or exact anchor hash).
    WebFactAttestation {
        attestation_payload: Vec<u8>,
        notary_attestation: Option<(PqPublicKey, PqSignature)>,
    },
    /// Verifiable `TurboSHAKE12` sequential VDF checkpoint tree proof reaching `epoch` steps on
    /// `beacon_scope`.
    TemporalVdfProof {
        vdf_proof: PqVdfCheckpointProof,
    },
}

impl GatePredicateWitness {
    /// Canonical 32-byte trust-anchor digest of a post-quantum kernel or notary verification key.
    pub fn vk_anchor_digest(pk: &PqPublicKey) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/GATE/VK-ANCHOR/v1");
        h.absorb(&pk.params_digest);
        h.absorb_u32(pk.pk_t.len() as u32);
        for t_i in &pk.pk_t {
            h.absorb(&t_i.to_wire_bytes());
        }
        h.digest32()
    }

    /// Compute canonical theorem certificate digest for `(env_root, goal_expr_hash, proof_transcript)`.
    pub fn theorem_cert_digest(
        env_root: &[u8; 32],
        goal_expr_hash: &[u8; 32],
        proof_transcript: &[u8],
    ) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/ZOLEAN/CERT/v1");
        h.absorb(env_root);
        h.absorb(goal_expr_hash);
        h.absorb_u64(proof_transcript.len() as u64);
        h.absorb(proof_transcript);
        h.digest32()
    }

    /// Compute canonical web-fact attestation digest for `(notary_quorum_root, predicate_digest, attestation_payload)`.
    pub fn web_attestation_digest(
        notary_quorum_root: &[u8; 32],
        predicate_digest: &[u8; 32],
        attestation_payload: &[u8],
    ) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/WEBFACT/CERT/v1");
        h.absorb(notary_quorum_root);
        h.absorb(predicate_digest);
        h.absorb_u64(attestation_payload.len() as u64);
        h.absorb(attestation_payload);
        h.digest32()
    }

    /// Deterministically verify that `self` satisfies `condition` under `params` (checking both
    /// any registered `params.predicate_verifier` callback and the encryptor-pinned anchor / VDF cap).
    pub fn verify_for(&self, params: &SecGatedParams, condition: &GateCondition) -> bool {
        if let Some(verifier) = &params.predicate_verifier
            && !verifier(condition, self)
        {
            return false;
        }
        match (condition, self) {
            (
                GateCondition::TheoremVerified {
                    env_root,
                    goal_expr_hash,
                    required_vk_or_cert_anchor,
                },
                Self::TheoremCertificate {
                    proof_transcript,
                    kernel_attestation,
                },
            ) => {
                if proof_transcript.is_empty() {
                    return false;
                }
                let digest = Self::theorem_cert_digest(env_root, goal_expr_hash, proof_transcript);
                match kernel_attestation {
                    Some((pk, sig)) => {
                        Self::vk_anchor_digest(pk) == *required_vk_or_cert_anchor
                            && pq_verify(pk, &digest, sig)
                    }
                    None => digest == *required_vk_or_cert_anchor,
                }
            }
            (
                GateCondition::AttestedWebFact {
                    notary_quorum_root,
                    predicate_digest,
                    required_notary_anchor,
                },
                Self::WebFactAttestation {
                    attestation_payload,
                    notary_attestation,
                },
            ) => {
                if attestation_payload.is_empty() {
                    return false;
                }
                let digest = Self::web_attestation_digest(
                    notary_quorum_root,
                    predicate_digest,
                    attestation_payload,
                );
                match notary_attestation {
                    Some((pk, sig)) => {
                        Self::vk_anchor_digest(pk) == *required_notary_anchor
                            && pq_verify(pk, &digest, sig)
                    }
                    None => digest == *required_notary_anchor,
                }
            }
            (
                GateCondition::TemporalEpoch { beacon_scope, epoch },
                Self::TemporalVdfProof { vdf_proof },
            ) => {
                *epoch > 0
                    && *epoch <= params.max_temporal_vdf_steps
                    && vdf_proof.input == *beacon_scope
                    && vdf_proof.total_steps == *epoch
                    && verify_parallel_with_limit(
                        vdf_proof,
                        b"DRG/GATE/TEMPORAL-VDF/v1",
                        params.max_temporal_vdf_steps,
                    )
                    .is_ok()
            }
            _ => false,
        }
    }
}

/// Public integer `SEC` sharing matrix `G = [g | G_hat] in Z^{N x k_sec}` with clearing scalar
/// `clearing_delta >= 1` and exact norm bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecSharingMatrix {
    pub policy: SecAccessPolicy,
    pub rows: usize,
    pub cols: usize,
    /// Row-major integer entries `G[row * cols + col]`.
    pub entries: Vec<i64>,
    /// Public integer target `clearing_delta >= 1` such that certified reconstruction weights
    /// satisfy `lambda^T * G_act = (clearing_delta, 0, ..., 0)`.
    pub clearing_delta: i64,
    /// Worst-case `sum_{c=1}^{cols-1} |G[j, c]|` across all seats `j`.
    pub max_row_tail_l1: u64,
    /// Worst-case `||lambda_act||_inf` across certified active sets.
    pub max_lambda_inf: u64,
    /// Worst-case `||lambda_act||_1` across certified active sets.
    pub max_lambda_l1: u64,
}

impl SecSharingMatrix {
    pub fn build(policy: SecAccessPolicy, crs_seed: &[u8; 32]) -> Result<Self, GateReleaseError> {
        match policy {
            SecAccessPolicy::ExactThreshold { threshold, num_seats } => {
                if threshold == 0 || threshold > num_seats || num_seats > 10 {
                    return Err(GateReleaseError::InvalidParameters);
                }
                let cols = threshold;
                let mut entries = vec![0i64; num_seats * cols];
                let mut max_row_tail_l1 = 0u64;
                for j in 0..num_seats {
                    let x = centered_eval_point(j);
                    entries[j * cols] = 1;
                    let mut xp = 1i64;
                    let mut tail_l1 = 0u64;
                    for c in 1..cols {
                        xp = xp
                            .checked_mul(x)
                            .ok_or(GateReleaseError::InvalidParameters)?;
                        entries[j * cols + c] = xp;
                        tail_l1 = tail_l1
                            .checked_add(xp.unsigned_abs())
                            .ok_or(GateReleaseError::InvalidParameters)?;
                    }
                    max_row_tail_l1 = max_row_tail_l1.max(tail_l1);
                }
                // With centered points `x_j in {1, -1, 2, -2, ...}`, maximum span `|x_v - x_u|`
                // is `<= num_seats` (e.g. `|1 - (-1)| = 2` for `N = 2`), so `num_seats!` clears
                // every Lagrange denominator across all `1 <= threshold <= num_seats <= 10`.
                let clearing_delta = factorial_i64(num_seats);
                // Compute exact worst-case `||lambda||_inf` and `||lambda||_1` over all `t`-subsets
                // (`binom(N, t) <= 252` for `N <= 10`).
                let (max_lambda_inf, max_lambda_l1) =
                    exact_max_vandermonde_weights(num_seats, threshold, clearing_delta)?;
                Ok(Self {
                    policy,
                    rows: num_seats,
                    cols,
                    entries,
                    clearing_delta,
                    max_row_tail_l1,
                    max_lambda_inf,
                    max_lambda_l1,
                })
            }
            SecAccessPolicy::LosslessExpanderRamp {
                privacy_threshold,
                recon_threshold,
                num_seats,
                left_degree,
            } => build_certified_expander_ramp(
                policy,
                privacy_threshold,
                recon_threshold,
                num_seats,
                left_degree,
                crs_seed,
            ),
        }
    }

    #[inline]
    pub fn get(&self, row: usize, col: usize) -> i64 {
        self.entries[row * self.cols + col]
    }

    /// Compute deterministic integer reconstruction weights `lambda` aligned with sorted deduplicated
    /// `active_seats` satisfying `lambda^T * G_act = (clearing_delta, 0, ..., 0)` and norm bounds.
    pub fn reconstruction_weights(
        &self,
        active_seats: &[usize],
    ) -> Result<Vec<i64>, GateReleaseError> {
        if active_seats.len() < self.policy.min_active_seats() {
            return Err(GateReleaseError::InsufficientOrInvalidQuorum);
        }
        for w in active_seats.windows(2) {
            if w[0] >= w[1] {
                return Err(GateReleaseError::InsufficientOrInvalidQuorum);
            }
        }
        if active_seats.iter().any(|&s| s >= self.rows) {
            return Err(GateReleaseError::InsufficientOrInvalidQuorum);
        }

        let lambdas = match self.policy {
            SecAccessPolicy::ExactThreshold { threshold, .. } => {
                let mut out = vec![0i64; active_seats.len()];
                let chosen = &active_seats[..threshold];
                let weights = lagrange_cleared_weights(chosen, self.clearing_delta)?;
                out[..threshold].copy_from_slice(&weights);
                out
            }
            SecAccessPolicy::LosslessExpanderRamp { recon_threshold, .. } => {
                let mut out = vec![0i64; active_seats.len()];
                let chosen = &active_seats[..recon_threshold];
                let weights = solve_integer_sec_reconstruction(self, chosen)?;
                out[..recon_threshold].copy_from_slice(&weights);
                out
            }
        };

        if !self.verify_reconstruction_weights(active_seats, &lambdas) {
            return Err(GateReleaseError::InsufficientOrInvalidQuorum);
        }
        Ok(lambdas)
    }

    /// Exact public integer check (`arXiv:2611.30063` Section 2.4 Item 3):
    /// `lambda^T * G_act == (clearing_delta, 0, ..., 0)` and `||lambda||_inf <= max_lambda_inf`,
    /// `||lambda||_1 <= max_lambda_l1`.
    pub fn verify_reconstruction_weights(&self, active_seats: &[usize], lambdas: &[i64]) -> bool {
        if active_seats.len() != lambdas.len()
            || active_seats.len() < self.policy.min_active_seats()
        {
            return false;
        }
        for w in active_seats.windows(2) {
            if w[0] >= w[1] {
                return false;
            }
        }
        if active_seats.iter().any(|&s| s >= self.rows) {
            return false;
        }
        let mut l1 = 0u64;
        for &lam in lambdas {
            let a = lam.unsigned_abs();
            if a > self.max_lambda_inf {
                return false;
            }
            l1 = match l1.checked_add(a) {
                Some(v) => v,
                None => return false,
            };
        }
        if l1 > self.max_lambda_l1 {
            return false;
        }
        for col in 0..self.cols {
            let mut acc = 0i128;
            for (&seat, &lam) in active_seats.iter().zip(lambdas.iter()) {
                acc += (lam as i128) * (self.get(seat, col) as i128);
            }
            let expected = if col == 0 { self.clearing_delta as i128 } else { 0 };
            if acc != expected {
                return false;
            }
        }
        true
    }
}

/// Complete validated public parameters for `SecGatedRelease`, including public CRS matrix `A`,
/// certified `SEC` sharing matrix `G`, BKZ Core-SVP verification, and decryption noise bounds.
#[derive(Clone)]
pub struct SecGatedParams {
    pub profile: SecGatedProfile,
    pub crs_seed: [u8; 32],
    /// Public `k x k` CRS matrix `A` in NTT domain for fast matrix-vector products, plus power basis.
    pub a_coeff: Vec<Ring71Coeff>,
    pub a_ntt: Vec<Ring71Ntt>,
    /// Precomputed transpose `A^T` in NTT domain for Dual-Regev offline encryption.
    pub a_t_ntt: Vec<Ring71Ntt>,
    pub sharing: SecSharingMatrix,
    /// Maximum infinity norm of a single seat's DKG share `(Share_{i -> j}, Err_{i -> j})`.
    pub max_single_deal_norm: u64,
    /// Maximum infinity norm of a seat's aggregated `SEC` secret share `(S^{(j)}, E^{(j)})`.
    pub max_agg_share_norm: u64,
    /// Local centered perturbation bound `beta_pert` for 1-round partial share masking.
    pub beta_pert: u64,
    /// Partial verification norm bound `B_{z, S}` on `||z_S^{(j)}||_inf`.
    pub max_partial_z_s_norm: u64,
    /// Partial verification norm bound `B_{z, E}` on `||z_E^{(j)}||_inf`.
    pub max_partial_z_e_norm: u64,
    /// Certified worst-case decryption error infinity norm across any accepted partial shares
    /// (guaranteed strictly `< QUARTER_MODULUS`).
    pub worst_case_accepted_noise: u128,
    /// Maximum `TemporalEpoch` VDF steps a seat will evaluate during verification (`M4` CPU bound).
    pub max_temporal_vdf_steps: u64,
    /// Optional cryptographic / kernel predicate verifier callback enforced inside `verify_for`.
    pub predicate_verifier: Option<GatePredicateVerifierFn>,
}

impl fmt::Debug for SecGatedParams {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecGatedParams")
            .field("profile", &self.profile)
            .field("crs_seed", &self.crs_seed)
            .field("sharing", &self.sharing)
            .field("max_single_deal_norm", &self.max_single_deal_norm)
            .field("max_agg_share_norm", &self.max_agg_share_norm)
            .field("beta_pert", &self.beta_pert)
            .field("max_partial_z_s_norm", &self.max_partial_z_s_norm)
            .field("max_partial_z_e_norm", &self.max_partial_z_e_norm)
            .field("worst_case_accepted_noise", &self.worst_case_accepted_noise)
            .field("max_temporal_vdf_steps", &self.max_temporal_vdf_steps)
            .field("has_predicate_verifier", &self.predicate_verifier.is_some())
            .finish()
    }
}

impl SecGatedParams {
    /// Construct and validate parameters from a 32-byte public CRS seed.
    pub fn setup(
        profile: SecGatedProfile,
        policy: SecAccessPolicy,
        crs_seed: [u8; 32],
    ) -> Result<Self, GateReleaseError> {
        let k = profile.module_rank();
        let eta_i64 = profile.short_eta();
        let beta_r_i64 = profile.sec_randomness_bound();
        if eta_i64 <= 0 || beta_r_i64 <= 0 {
            return Err(GateReleaseError::InvalidParameters);
        }
        // Primal-uSVP BKZ Core-SVP gate on both DKG / abort keys (`70*k` samples) and Dual-Regev
        // offline ciphertexts (`70*(k + 1)` samples per key-carrier column).
        let min_beta = match profile.security_tier() {
            SecurityTier::Standard128 => 490usize,
            SecurityTier::Everyday80 => 310usize,
        };
        let beta_lwe = assert_lwe_security_tier(
            k * DEG71,
            (k + 1) * DEG71,
            P as u128,
            uniform_lwe_sigma(eta_i64.min(beta_r_i64)),
            profile.security_tier(),
        )
        .map_err(|_| GateReleaseError::InvalidParameters)?;
        if beta_lwe < min_beta {
            return Err(GateReleaseError::InvalidParameters);
        }

        let sharing = SecSharingMatrix::build(policy, &crs_seed)?;
        let n = policy.num_seats() as u64;
        let eta = eta_i64 as u64;
        let beta_r = beta_r_i64 as u64;
        let w_phi = profile.selector_weight() as u64;

        let max_single_deal_norm = eta
            .checked_add(
                sharing
                    .max_row_tail_l1
                    .checked_mul(beta_r)
                    .ok_or(GateReleaseError::InvalidParameters)?,
            )
            .ok_or(GateReleaseError::InvalidParameters)?;
        let max_agg_share_norm = n
            .checked_mul(max_single_deal_norm)
            .ok_or(GateReleaseError::InvalidParameters)?;

        let max_partial_z_s_norm = w_phi
            .checked_mul(max_agg_share_norm)
            .ok_or(GateReleaseError::InvalidParameters)?;
        // Flood `E^{(j)} * phi(id)` with at least `16x` centered perturbation width.
        let beta_pert = (max_partial_z_s_norm.max(256))
            .checked_mul(16)
            .ok_or(GateReleaseError::InvalidParameters)?;
        let max_partial_z_e_norm = max_partial_z_s_norm
            .checked_add(beta_pert)
            .ok_or(GateReleaseError::InvalidParameters)?;

        let lam_l1 = sharing.max_lambda_l1 as u128;
        let e_sk_bound = lam_l1
            .checked_mul((beta_pert as u128) + (max_partial_z_e_norm as u128))
            .ok_or(GateReleaseError::InvalidParameters)?;
        let sk_bound = lam_l1
            .checked_mul(max_partial_z_s_norm as u128)
            .ok_or(GateReleaseError::InvalidParameters)?;
        let worst_case_accepted_noise = ((k as u128) * RING71_INF_EXPANSION * (eta as u128))
            .checked_mul(e_sk_bound.checked_add(sk_bound).ok_or(GateReleaseError::InvalidParameters)?)
            .and_then(|v| v.checked_add(eta as u128))
            .ok_or(GateReleaseError::InvalidParameters)?;

        if worst_case_accepted_noise >= (QUARTER_MODULUS as u128) {
            return Err(GateReleaseError::InvalidParameters);
        }

        let a_coeff = expand_crs_matrix(&crs_seed, k);
        let a_ntt: Vec<Ring71Ntt> = a_coeff.iter().map(Ring71Coeff::to_ntt).collect();
        let mut a_t_ntt = vec![Ring71Coeff::ZERO.to_ntt(); k * k];
        for r in 0..k {
            for c in 0..k {
                a_t_ntt[r * k + c] = a_ntt[c * k + r];
            }
        }

        Ok(Self {
            profile,
            crs_seed,
            a_coeff,
            a_ntt,
            a_t_ntt,
            sharing,
            max_single_deal_norm,
            max_agg_share_norm,
            beta_pert,
            max_partial_z_s_norm,
            max_partial_z_e_norm,
            worst_case_accepted_noise,
            max_temporal_vdf_steps: DEFAULT_MAX_TEMPORAL_VDF_STEPS,
            predicate_verifier: None,
        })
    }

    /// Attach a custom deterministic kernel / notary predicate verifier callback.
    pub fn with_predicate_verifier(mut self, verifier: GatePredicateVerifierFn) -> Self {
        self.predicate_verifier = Some(verifier);
        self
    }

    /// Override the maximum `TemporalEpoch` VDF step limit enforced by `verify_for`.
    pub fn with_max_temporal_vdf_steps(mut self, max_steps: u64) -> Self {
        self.max_temporal_vdf_steps = max_steps;
        self
    }

    /// Construct parameters sampling `crs_seed` from `/dev/urandom`.
    pub fn setup_os(
        profile: SecGatedProfile,
        policy: SecAccessPolicy,
    ) -> Result<Self, GateReleaseError> {
        let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
        let mut seed = [0u8; 32];
        rng.fill(&mut seed);
        Self::setup(profile, policy, seed)
    }

    /// Deterministically map a 32-byte `gate_id` to a `< 2^-128`-collision-resistant sorted
    /// `w_phi`-element subset of `0..m_s` (`binom(256, 32) > 2^135.4`) via unbiased domain-separated
    /// Fisher–Yates sampling.
    pub fn cover_free_support(&self, gate_id: &[u8; 32]) -> Vec<usize> {
        let m_s = self.profile.selector_columns();
        let w_phi = self.profile.selector_weight();
        let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
        xof.absorb(b"DRG/GATE/PHI/v2");
        xof.absorb(&self.crs_seed);
        xof.absorb(gate_id);
        let mut pool: Vec<usize> = (0..m_s).collect();
        for i in 0..w_phi {
            let span = (m_s - i) as u64;
            let limit = u64::MAX - (u64::MAX % span);
            let offset = loop {
                let v = xof.squeeze_u64();
                if v < limit {
                    break (v % span) as usize;
                }
            };
            pool.swap(i, i + offset);
        }
        let mut supp = pool[..w_phi].to_vec();
        supp.sort_unstable();
        supp
    }
}

/// Broadcast DKG contribution from seat `seat_idx`: `B_i = A * S_i + E_i`, `SEC` row commitments,
/// and per-seat post-quantum share-authentication key (`M2` anti-framing).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatDkgBroadcast {
    pub seat_idx: usize,
    /// `k x m_s` row-major Module-LWE public matrix `B_i`.
    pub b_i: Vec<Ring71Coeff>,
    /// `(cols - 1)` matrices, each `k x m_s` row-major, committing the `SEC` randomness rows.
    pub row_commitments: Vec<Vec<Ring71Coeff>>,
    /// Per-seat post-quantum public key authenticating `PartialExtractionShare` broadcasts.
    pub auth_pk: PqPublicKey,
    /// Proof-of-possession signature over `(crs_seed, seat_idx, auth_pk)`.
    pub auth_pop_sig: PqSignature,
}

/// Private bounded-norm DKG share sent from `from_seat` to `to_seat` (redacted in `Debug` and
/// zeroized on `Drop`).
#[derive(Clone)]
pub struct SeatDkgPrivatePackage {
    pub from_seat: usize,
    pub to_seat: usize,
    /// `k x m_s` short secret share `g_{to} * S_{from} + sum_{r>0} G_{to, r} * R_{S, r}^{(from)}`.
    pub s_share: Vec<Ring71Coeff>,
    /// `k x m_s` short error share `g_{to} * E_{from} + sum_{r>0} G_{to, r} * R_{E, r}^{(from)}`.
    pub e_share: Vec<Ring71Coeff>,
    /// Self-delivered per-seat signing key (`Some` iff `from_seat == to_seat`).
    auth_sk: Option<PqSecretKey>,
}

impl fmt::Debug for SeatDkgPrivatePackage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SeatDkgPrivatePackage")
            .field("from_seat", &self.from_seat)
            .field("to_seat", &self.to_seat)
            .field("s_share", &"<redacted>")
            .field("e_share", &"<redacted>")
            .finish()
    }
}

impl Drop for SeatDkgPrivatePackage {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s_share);
        zeroize_rings(&mut self.e_share);
    }
}

/// Aggregated long-term secret share held by seat `seat_idx` after dealer-free `(t, N)` DKG
/// (secrets redacted in `Debug` and zeroized on `Drop`; tracks released selector supports `H1`).
pub struct SeatSecretShare {
    pub seat_idx: usize,
    /// Aggregated `k x m_s` short share `S^{(j)}`.
    pub s_j: Vec<Ring71Coeff>,
    /// Aggregated `k x m_s` short share `E^{(j)}`.
    pub e_j: Vec<Ring71Coeff>,
    /// Per-seat post-quantum signing key authenticating outgoing partial release shares (`M2`).
    auth_sk: PqSecretKey,
    /// Stateful registry of `(gate_id, support)` released by this seat (`H1` collision & isolation guard).
    released_gates: Mutex<Vec<([u8; 32], Vec<usize>)>>,
}

impl Clone for SeatSecretShare {
    fn clone(&self) -> Self {
        let snap = self.released_gates.lock().map(|g| g.clone()).unwrap_or_default();
        Self {
            seat_idx: self.seat_idx,
            s_j: self.s_j.clone(),
            e_j: self.e_j.clone(),
            auth_sk: self.auth_sk.clone(),
            released_gates: Mutex::new(snap),
        }
    }
}

impl fmt::Debug for SeatSecretShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SeatSecretShare")
            .field("seat_idx", &self.seat_idx)
            .field("s_j", &"<redacted>")
            .field("e_j", &"<redacted>")
            .field("auth_sk", &"<redacted>")
            .finish()
    }
}

impl Drop for SeatSecretShare {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s_j);
        zeroize_rings(&mut self.e_j);
    }
}

impl SeatSecretShare {
    fn check_and_record_support(
        &self,
        gate_id: &[u8; 32],
        supp: &[usize],
    ) -> Result<(), GateReleaseError> {
        let mut guard = self
            .released_gates
            .lock()
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        if guard.iter().any(|(id, _)| id == gate_id) {
            return Ok(());
        }
        if guard.iter().any(|(_, prev_supp)| prev_supp.as_slice() == supp) {
            return Err(GateReleaseError::SelectorCollision);
        }
        if !guard.is_empty()
            && supp
                .iter()
                .all(|col| guard.iter().any(|(_, prev)| prev.binary_search(col).is_ok()))
        {
            return Err(GateReleaseError::SelectorCollision);
        }
        guard.push((*gate_id, supp.to_vec()));
        Ok(())
    }

    /// Re-sign an explicit `(gate_id, z_s, z_e)` tuple under this seat's `auth_sk` (used to test
    /// authenticated Byzantine seat deviations vs unauthenticated third-party framing).
    pub fn sign_partial_payload_with_rng(
        &self,
        params: &SecGatedParams,
        gate_id: [u8; 32],
        z_s: Vec<Ring71Coeff>,
        z_e: Vec<Ring71Coeff>,
        rng: &mut XofRng,
    ) -> Result<PartialExtractionShare, GateReleaseError> {
        let msg = partial_share_auth_digest(&params.crs_seed, self.seat_idx, &gate_id, &z_s, &z_e);
        let auth_sig = pq_sign_with_rng(&self.auth_sk, &msg, rng)
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(PartialExtractionShare {
            seat_idx: self.seat_idx,
            gate_id,
            z_s,
            z_e,
            auth_sig,
        })
    }
}

/// Master public key `mpk = sum_i B_i`, per-seat public abort keys `abort_key_j`, and per-seat
/// post-quantum share verification keys `seat_auth_pks`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MasterPublicKey {
    /// `k x m_s` master Module-LWE matrix `B = sum_{i=0}^{N-1} B_i = A * S + E`.
    pub b_master: Vec<Ring71Coeff>,
    /// Per-seat public abort key `abort_key_j = A * S^{(j)} + E^{(j)}` (`N` matrices of `k x m_s`).
    pub abort_keys: Vec<Vec<Ring71Coeff>>,
    /// Per-seat post-quantum signature verification keys (`N` keys, verified by PoP during DKG).
    pub seat_auth_pks: Vec<PqPublicKey>,
}

impl MasterPublicKey {
    /// Project `B * phi(id) in R_q^k` for a 32-byte `gate_id`.
    pub fn condition_syndrome(&self, params: &SecGatedParams, gate_id: &[u8; 32]) -> Vec<Ring71Coeff> {
        let k = params.profile.module_rank();
        let m_s = params.profile.selector_columns();
        let supp = params.cover_free_support(gate_id);
        project_columns(&self.b_master, k, m_s, &supp)
    }

    /// Project `abort_key_j * phi(id) in R_q^k` for seat `seat_idx` and `gate_id`.
    pub fn seat_abort_syndrome(
        &self,
        params: &SecGatedParams,
        seat_idx: usize,
        gate_id: &[u8; 32],
    ) -> Vec<Ring71Coeff> {
        let k = params.profile.module_rank();
        let m_s = params.profile.selector_columns();
        let supp = params.cover_free_support(gate_id);
        project_columns(&self.abort_keys[seat_idx], k, m_s, &supp)
    }
}

/// Offline-encrypted condition-gated envelope binding Dual-Regev syndrome `[U | v]` and
/// key-committing `TurboSHAKE256`-SIV payload ciphertext.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GatedCiphertext {
    /// Canonical 32-byte predicate digest `id` to which this payload is sealed.
    pub gate_id: [u8; 32],
    /// `k x 4` Dual-Regev header `U = A^T * R_c + E_u`.
    pub u_matrix: Vec<Ring71Coeff>,
    /// `4` key-carrier ring elements `v = (Delta * b_id)^T * R_c + e_v + floor(q/2) * encode(K)`.
    pub v_carriers: [Ring71Coeff; KEY_CARRIER_RINGS],
    /// 32-byte key-committing SIV authentication tag binding `(gate_id, U, v, payload)`.
    pub siv_tag: [u8; 32],
    /// Stream-encrypted payload bytes (`len == plaintext.len()`).
    pub encrypted_payload: Vec<u8>,
}

/// 1-round local centered-perturbation masked partial extraction share broadcast by an active seat,
/// authenticated by the seat's post-quantum signing key `auth_sig` (`M2` zero-framing).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialExtractionShare {
    pub seat_idx: usize,
    pub gate_id: [u8; 32],
    /// `z_S^{(i)} = S^{(i)} * phi(id) in R^k`.
    pub z_s: Vec<Ring71Coeff>,
    /// `z_E^{(i)} = E^{(i)} * phi(id) + p_E^{(i)} in R^k` (perturbation-masked error share).
    pub z_e: Vec<Ring71Coeff>,
    /// Post-quantum signature authenticating `(crs_seed, seat_idx, gate_id, z_s, z_e)`.
    pub auth_sig: PqSignature,
}

/// Compact aggregated `O(1)` condition decryption key `sk_id` unlocking arbitrarily many sealed
/// ciphertexts encrypted to `gate_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionDecryptionKey {
    pub gate_id: [u8; 32],
    /// `sk_id = sum_{j in act} lambda_{act, j} * z_S^{(j)} in R^k` (`k` `Ring71` elements).
    pub sk_vec: Vec<Ring71Coeff>,
}

/// Seat `seat_idx` executes its local step of the 1-round linear dealer-free `(t, N)` DKG using
/// OS CSPRNG (`/dev/urandom`).
pub fn dkg_deal_seat_os(
    params: &SecGatedParams,
    seat_idx: usize,
) -> Result<(SeatDkgBroadcast, Vec<SeatDkgPrivatePackage>), GateReleaseError> {
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    dkg_deal_seat_with_rng(params, seat_idx, &mut rng)
}

/// Deterministic-RNG entrypoint for `dkg_deal_seat_os` (used internally and for reproducible KATs).
pub fn dkg_deal_seat_with_rng(
    params: &SecGatedParams,
    seat_idx: usize,
    rng: &mut XofRng,
) -> Result<(SeatDkgBroadcast, Vec<SeatDkgPrivatePackage>), GateReleaseError> {
    let n = params.sharing.rows;
    let cols = params.sharing.cols;
    if seat_idx >= n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let k = params.profile.module_rank();
    let m_s = params.profile.selector_columns();
    let eta = params.profile.short_eta();
    let beta_r = params.profile.sec_randomness_bound();

    let mut s_i = sample_bounded_matrix(rng, k, m_s, eta);
    let mut e_i = sample_bounded_matrix(rng, k, m_s, eta);
    let b_i = mul_a_matrix_plus_e(&params.a_ntt, k, m_s, &s_i, &e_i);

    let mut r_s_rows = Vec::with_capacity(cols - 1);
    let mut r_e_rows = Vec::with_capacity(cols - 1);
    let mut row_commitments = Vec::with_capacity(cols - 1);
    for _ in 1..cols {
        let rs = sample_bounded_matrix(rng, k, m_s, beta_r);
        let re = sample_bounded_matrix(rng, k, m_s, beta_r);
        let comm = mul_a_matrix_plus_e(&params.a_ntt, k, m_s, &rs, &re);
        r_s_rows.push(rs);
        r_e_rows.push(re);
        row_commitments.push(comm);
    }

    let auth_params = PqAdaptorParams::with_crs_seed(params.profile.security_tier(), params.crs_seed);
    let (auth_pk, auth_sk) = PqSecretKey::keygen_with_rng(auth_params, rng)
        .map_err(|_| GateReleaseError::InvalidParameters)?;
    let pop_msg = dkg_auth_pop_digest(&params.crs_seed, seat_idx, &auth_pk);
    let auth_pop_sig =
        pq_sign_with_rng(&auth_sk, &pop_msg, rng).map_err(|_| GateReleaseError::InvalidParameters)?;

    let mut packages = Vec::with_capacity(n);
    for to_seat in 0..n {
        let g0 = params.sharing.get(to_seat, 0);
        let mut s_share = scale_matrix(&s_i, g0);
        let mut e_share = scale_matrix(&e_i, g0);
        for r in 1..cols {
            let g_jr = params.sharing.get(to_seat, r);
            if g_jr != 0 {
                add_scaled_matrix_in_place(&mut s_share, &r_s_rows[r - 1], g_jr);
                add_scaled_matrix_in_place(&mut e_share, &r_e_rows[r - 1], g_jr);
            }
        }
        packages.push(SeatDkgPrivatePackage {
            from_seat: seat_idx,
            to_seat,
            s_share,
            e_share,
            auth_sk: if to_seat == seat_idx {
                Some(auth_sk.clone())
            } else {
                None
            },
        });
    }
    zeroize_rings(&mut s_i);
    zeroize_rings(&mut e_i);
    for rs in &mut r_s_rows {
        zeroize_rings(rs);
    }
    for re in &mut r_e_rows {
        zeroize_rings(re);
    }

    Ok((
        SeatDkgBroadcast {
            seat_idx,
            b_i,
            row_commitments,
            auth_pk,
            auth_pop_sig,
        },
        packages,
    ))
}

/// Publicly derive [`MasterPublicKey`] (`mpk = sum_i B_i` and per-seat `abort_key_j`) from the `N`
/// DKG broadcasts.
pub fn dkg_derive_master_public_key(
    params: &SecGatedParams,
    broadcasts: &[SeatDkgBroadcast],
) -> Result<MasterPublicKey, GateReleaseError> {
    let n = params.sharing.rows;
    let cols = params.sharing.cols;
    let k = params.profile.module_rank();
    let m_s = params.profile.selector_columns();
    let mat_len = k * m_s;

    if broadcasts.len() != n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let mut seat_auth_pks = Vec::with_capacity(n);
    for (idx, b) in broadcasts.iter().enumerate() {
        let pop_msg = dkg_auth_pop_digest(&params.crs_seed, idx, &b.auth_pk);
        if b.seat_idx != idx
            || b.b_i.len() != mat_len
            || b.row_commitments.len() != cols - 1
            || b.row_commitments.iter().any(|c| c.len() != mat_len)
            || !pq_verify(&b.auth_pk, &pop_msg, &b.auth_pop_sig)
        {
            return Err(GateReleaseError::InvalidDkgContribution { culprit: idx });
        }
        seat_auth_pks.push(b.auth_pk.clone());
    }

    let mut b_master = vec![Ring71Coeff::ZERO; mat_len];
    for b in broadcasts {
        add_matrix_in_place(&mut b_master, &b.b_i);
    }

    let mut abort_keys = Vec::with_capacity(n);
    for j in 0..n {
        let mut ak_j = vec![Ring71Coeff::ZERO; mat_len];
        for b in broadcasts {
            let g0 = params.sharing.get(j, 0);
            add_scaled_matrix_in_place(&mut ak_j, &b.b_i, g0);
            for r in 1..cols {
                let g_jr = params.sharing.get(j, r);
                if g_jr != 0 {
                    add_scaled_matrix_in_place(&mut ak_j, &b.row_commitments[r - 1], g_jr);
                }
            }
        }
        abort_keys.push(ak_j);
    }

    Ok(MasterPublicKey {
        b_master,
        abort_keys,
        seat_auth_pks,
    })
}

/// Verify all `N` incoming DKG private packages for `seat_idx` against the public broadcasts +
/// exact norm bounds,pinpointing any dishonest dealer, and return the seat's single aggregated
/// `SEC` share.
pub fn dkg_finalize_seat(
    params: &SecGatedParams,
    seat_idx: usize,
    broadcasts: &[SeatDkgBroadcast],
    incoming: &[SeatDkgPrivatePackage],
) -> Result<SeatSecretShare, GateReleaseError> {
    let n = params.sharing.rows;
    let cols = params.sharing.cols;
    let k = params.profile.module_rank();
    let m_s = params.profile.selector_columns();
    let mat_len = k * m_s;

    if seat_idx >= n || broadcasts.len() != n || incoming.len() != n {
        return Err(GateReleaseError::InvalidParameters);
    }

    let mut s_j = vec![Ring71Coeff::ZERO; mat_len];
    let mut e_j = vec![Ring71Coeff::ZERO; mat_len];

    for (from_idx, pkg) in incoming.iter().enumerate() {
        if pkg.from_seat != from_idx
            || pkg.to_seat != seat_idx
            || pkg.s_share.len() != mat_len
            || pkg.e_share.len() != mat_len
        {
            return Err(GateReleaseError::InvalidDkgContribution { culprit: from_idx });
        }
        if matrix_norm_inf(&pkg.s_share) > params.max_single_deal_norm
            || matrix_norm_inf(&pkg.e_share) > params.max_single_deal_norm
        {
            return Err(GateReleaseError::InvalidDkgContribution { culprit: from_idx });
        }

        let b = &broadcasts[from_idx];
        let pop_msg = dkg_auth_pop_digest(&params.crs_seed, from_idx, &b.auth_pk);
        if b.seat_idx != from_idx
            || b.row_commitments.len() != cols - 1
            || !pq_verify(&b.auth_pk, &pop_msg, &b.auth_pop_sig)
        {
            return Err(GateReleaseError::InvalidDkgContribution { culprit: from_idx });
        }

        let lhs = mul_a_matrix_plus_e(&params.a_ntt, k, m_s, &pkg.s_share, &pkg.e_share);
        let mut rhs = scale_matrix(&b.b_i, params.sharing.get(seat_idx, 0));
        for r in 1..cols {
            let g_jr = params.sharing.get(seat_idx, r);
            if g_jr != 0 {
                add_scaled_matrix_in_place(&mut rhs, &b.row_commitments[r - 1], g_jr);
            }
        }
        if lhs != rhs {
            return Err(GateReleaseError::InvalidDkgContribution { culprit: from_idx });
        }

        add_matrix_in_place(&mut s_j, &pkg.s_share);
        add_matrix_in_place(&mut e_j, &pkg.e_share);
    }

    let Some(auth_sk) = incoming[seat_idx].auth_sk.clone() else {
        return Err(GateReleaseError::InvalidDkgContribution { culprit: seat_idx });
    };
    if auth_sk.pk != broadcasts[seat_idx].auth_pk {
        return Err(GateReleaseError::InvalidDkgContribution { culprit: seat_idx });
    }

    Ok(SeatSecretShare {
        seat_idx,
        s_j,
        e_j,
        auth_sk,
        released_gates: Mutex::new(Vec::new()),
    })
}

/// Convenience helper executing the full dealer-free `N`-seat linear DKG ceremony in memory using
/// independent OS CSPRNG streams (`/dev/urandom`) per seat.
pub fn run_dealer_free_dkg_os(
    params: &SecGatedParams,
) -> Result<(MasterPublicKey, Vec<SeatSecretShare>), GateReleaseError> {
    let n = params.sharing.rows;
    let mut broadcasts = Vec::with_capacity(n);
    let mut all_pkgs = Vec::with_capacity(n);
    for i in 0..n {
        let (b_i, pkgs_i) = dkg_deal_seat_os(params, i)?;
        broadcasts.push(b_i);
        all_pkgs.push(pkgs_i);
    }
    let mpk = dkg_derive_master_public_key(params, &broadcasts)?;
    let mut shares = Vec::with_capacity(n);
    for j in 0..n {
        let incoming_j: Vec<SeatDkgPrivatePackage> =
            (0..n).map(|i| all_pkgs[i][j].clone()).collect();
        shares.push(dkg_finalize_seat(params, j, &broadcasts, &incoming_j)?);
    }
    Ok((mpk, shares))
}

/// Offline non-interactive encryption of `payload` to an arbitrary future [`GateCondition`] using
/// OS CSPRNG (`/dev/urandom`).
pub fn encrypt_offline_os(
    params: &SecGatedParams,
    mpk: &MasterPublicKey,
    condition: &GateCondition,
    payload: &[u8],
) -> Result<GatedCiphertext, GateReleaseError> {
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    Ok(encrypt_offline_with_rng(params, mpk, condition, payload, &mut rng))
}

/// Deterministic-RNG entrypoint for [`encrypt_offline_os`].
pub fn encrypt_offline_with_rng(
    params: &SecGatedParams,
    mpk: &MasterPublicKey,
    condition: &GateCondition,
    payload: &[u8],
    rng: &mut XofRng,
) -> GatedCiphertext {
    let gate_id = condition.gate_id();
    let k = params.profile.module_rank();
    let eta = params.profile.short_eta();

    let mut sym_key = [0u8; 32];
    rng.fill(&mut sym_key);

    // `b_id = B * phi(id) in R_q^k`, scaled by public `clearing_delta`.
    let b_id = mpk.condition_syndrome(params, &gate_id);
    let delta_b_id_ntt: Vec<Ring71Ntt> = scale_matrix(&b_id, params.sharing.clearing_delta)
        .iter()
        .map(Ring71Coeff::to_ntt)
        .collect();

    // Sample short Dual-Regev coins `R_c in R^{k x 4}`, `E_u in R^{k x 4}`, `e_v in R^4`.
    let mut r_c = sample_bounded_matrix(rng, k, KEY_CARRIER_RINGS, eta);
    let mut e_u = sample_bounded_matrix(rng, k, KEY_CARRIER_RINGS, eta);
    let mut e_v = sample_bounded_matrix(rng, 1, KEY_CARRIER_RINGS, eta);

    // `U = A^T * R_c + E_u in R_q^{k x 4}`.
    let u_matrix = mul_a_matrix_plus_e(&params.a_t_ntt, k, KEY_CARRIER_RINGS, &r_c, &e_u);

    // `v_col = sum_{row=0}^{k-1} (Delta * b_id[row]) * R_c[row, col] + e_v[col] + floor(q/2) * key_bits`.
    let mut encoded_key = encode_key_256(&sym_key);
    let v_carriers: [Ring71Coeff; KEY_CARRIER_RINGS] = core::array::from_fn(|col| {
        let mut acc = Ring71Acc::ZERO;
        for row in 0..k {
            let r_ntt = r_c[row * KEY_CARRIER_RINGS + col].to_ntt();
            acc.add_assign(&delta_b_id_ntt[row].mul(&r_ntt));
        }
        acc.reduce().add(&e_v[col]).add(&encoded_key[col])
    });
    zeroize_rings(&mut r_c);
    zeroize_rings(&mut e_u);
    zeroize_rings(&mut e_v);
    zeroize_rings(&mut encoded_key);

    let header_digest = hash_ciphertext_header(&gate_id, &u_matrix, &v_carriers);
    let encrypted_payload = xor_keystream(&sym_key, &header_digest, payload);
    let siv_tag = compute_siv_tag(&sym_key, &header_digest, payload);
    zeroize_bytes(&mut sym_key);

    GatedCiphertext {
        gate_id,
        u_matrix,
        v_carriers,
        siv_tag,
        encrypted_payload,
    }
}

/// Seat `share.seat_idx` verifies `witness` for `condition`, enforces selector collision / column
/// isolation safety (`H1`), and emits **1** authenticated partial extraction share `z^{(i)}`.
pub fn extract_partial_gated_os(
    params: &SecGatedParams,
    share: &SeatSecretShare,
    condition: &GateCondition,
    witness: &GatePredicateWitness,
) -> Result<PartialExtractionShare, GateReleaseError> {
    if !witness.verify_for(params, condition) {
        return Err(GateReleaseError::PredicateUnsatisfied);
    }
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    extract_partial_checked_with_rng(params, share, &condition.gate_id(), &mut rng)
}

/// Alias matching concise call-sites: verifies `witness` against `condition` and generates seat's
/// 1-round authenticated centered-perturbation masked partial extraction share from OS CSPRNG.
pub fn release_partial_share_os(
    params: &SecGatedParams,
    share: &SeatSecretShare,
    condition: &GateCondition,
    witness: &GatePredicateWitness,
) -> Result<PartialExtractionShare, GateReleaseError> {
    extract_partial_gated_os(params, share, condition, witness)
}

/// Internal / KAT helper producing an authenticated partial share after selector collision check.
pub(crate) fn extract_partial_checked_with_rng(
    params: &SecGatedParams,
    share: &SeatSecretShare,
    gate_id: &[u8; 32],
    rng: &mut XofRng,
) -> Result<PartialExtractionShare, GateReleaseError> {
    let k = params.profile.module_rank();
    let m_s = params.profile.selector_columns();
    let supp = params.cover_free_support(gate_id);
    share.check_and_record_support(gate_id, &supp)?;

    let z_s = project_columns(&share.s_j, k, m_s, &supp);
    let e_proj = project_columns(&share.e_j, k, m_s, &supp);
    let p_e = sample_bounded_matrix(rng, k, 1, params.beta_pert as i64);
    let z_e: Vec<Ring71Coeff> = e_proj.iter().zip(p_e.iter()).map(|(e, p)| e.add(p)).collect();

    share.sign_partial_payload_with_rng(params, *gate_id, z_s, z_e, rng)
}

/// Non-interactive authenticated identifiable-abort check of a single seat's partial extraction share:
/// verifies the seat's post-quantum signature FIRST (`M2` zero-framing: forged shares return
/// [`GateReleaseError::UnauthenticatedPartialShare`] instead of blaming an honest seat) and then
/// verifies norm bounds and `abort_key_i` linear consistency (**zero NIZKs**).
pub fn verify_partial_share(
    params: &SecGatedParams,
    mpk: &MasterPublicKey,
    gate_id: &[u8; 32],
    partial: &PartialExtractionShare,
) -> Result<(), GateReleaseError> {
    let k = params.profile.module_rank();
    let culprit = partial.seat_idx;
    if culprit >= params.sharing.rows
        || mpk.seat_auth_pks.len() != params.sharing.rows
        || mpk.abort_keys.len() != params.sharing.rows
    {
        return Err(GateReleaseError::InsufficientOrInvalidQuorum);
    }
    let auth_msg = partial_share_auth_digest(
        &params.crs_seed,
        culprit,
        &partial.gate_id,
        &partial.z_s,
        &partial.z_e,
    );
    if !pq_verify(&mpk.seat_auth_pks[culprit], &auth_msg, &partial.auth_sig) {
        return Err(GateReleaseError::UnauthenticatedPartialShare {
            claimed_seat: culprit,
        });
    }
    if partial.gate_id != *gate_id || partial.z_s.len() != k || partial.z_e.len() != k {
        return Err(GateReleaseError::IdentifiableAbort { culprit });
    }

    if matrix_norm_inf(&partial.z_s) > params.max_partial_z_s_norm
        || matrix_norm_inf(&partial.z_e) > params.max_partial_z_e_norm
    {
        return Err(GateReleaseError::IdentifiableAbort { culprit });
    }

    // Linear consistency check: `||A * z_S^{(i)} + z_E^{(i)} - abort_key_i * phi(id)||_inf <= beta_pert`.
    let lhs = mul_a_matrix_plus_e(&params.a_ntt, k, 1, &partial.z_s, &partial.z_e);
    let ak_proj = mpk.seat_abort_syndrome(params, culprit, gate_id);
    for row in 0..k {
        let residual = lhs[row].sub(&ak_proj[row]);
        if residual.norm_inf() > params.beta_pert {
            return Err(GateReleaseError::IdentifiableAbort { culprit });
        }
    }
    Ok(())
}

/// Aggregate `>= t` partial extraction shares into **one** compact `O(1)` [`ConditionDecryptionKey`],
/// checking every active seat's partial share in canonical seat order and returning
/// [`GateReleaseError::IdentifiableAbort`] `{ culprit }` on the first corrupted share.
pub fn aggregate_condition_key(
    params: &SecGatedParams,
    mpk: &MasterPublicKey,
    condition: &GateCondition,
    partials: &[PartialExtractionShare],
) -> Result<ConditionDecryptionKey, GateReleaseError> {
    if partials.len() < params.sharing.policy.min_active_seats() {
        return Err(GateReleaseError::InsufficientOrInvalidQuorum);
    }

    // Sort active partials canonically by `seat_idx` and reject duplicate or out-of-range seats.
    let mut ordered: Vec<&PartialExtractionShare> = partials.iter().collect();
    ordered.sort_by_key(|p| p.seat_idx);
    let active_seats: Vec<usize> = ordered.iter().map(|p| p.seat_idx).collect();
    let lambdas = params.sharing.reconstruction_weights(&active_seats)?;

    let gate_id = condition.gate_id();
    for p in &ordered {
        verify_partial_share(params, mpk, &gate_id, p)?;
    }

    let k = params.profile.module_rank();
    let mut sk_vec = vec![Ring71Coeff::ZERO; k];
    for (p, &lam) in ordered.iter().zip(lambdas.iter()) {
        if lam != 0 {
            add_scaled_matrix_in_place(&mut sk_vec, &p.z_s, lam);
        }
    }

    Ok(ConditionDecryptionKey { gate_id, sk_vec })
}

/// Locally decrypt any [`GatedCiphertext`] sealed to `sk_id.gate_id` in `O(1)` time.
pub fn decrypt_with_condition_key(
    params: &SecGatedParams,
    sk_id: &ConditionDecryptionKey,
    ct: &GatedCiphertext,
) -> Result<Vec<u8>, GateReleaseError> {
    let k = params.profile.module_rank();
    if sk_id.gate_id != ct.gate_id
        || sk_id.sk_vec.len() != k
        || ct.u_matrix.len() != k * KEY_CARRIER_RINGS
    {
        return Err(GateReleaseError::DecryptionFailed);
    }

    let sk_ntt: Vec<Ring71Ntt> = sk_id.sk_vec.iter().map(Ring71Coeff::to_ntt).collect();
    let mut noisy_carriers: [Ring71Coeff; KEY_CARRIER_RINGS] = [Ring71Coeff::ZERO; KEY_CARRIER_RINGS];
    for col in 0..KEY_CARRIER_RINGS {
        let mut inner = Ring71Acc::ZERO;
        for row in 0..k {
            let u_ntt = ct.u_matrix[row * KEY_CARRIER_RINGS + col].to_ntt();
            inner.add_assign(&sk_ntt[row].mul(&u_ntt));
        }
        noisy_carriers[col] = ct.v_carriers[col].sub(&inner.reduce());
    }

    let mut sym_key = decode_key_256(&noisy_carriers);
    let header_digest = hash_ciphertext_header(&ct.gate_id, &ct.u_matrix, &ct.v_carriers);
    let mut plaintext = xor_keystream(&sym_key, &header_digest, &ct.encrypted_payload);
    let expected_tag = compute_siv_tag(&sym_key, &header_digest, &plaintext);
    zeroize_bytes(&mut sym_key);
    // Constant-time tag comparison.
    let mut diff = 0u8;
    for (a, b) in expected_tag.iter().zip(ct.siv_tag.iter()) {
        diff |= a ^ b;
    }
    if diff != 0 {
        zeroize_bytes(&mut plaintext);
        return Err(GateReleaseError::DecryptionFailed);
    }
    Ok(plaintext)
}

/// Batch-decrypt all `M` sealed ciphertexts for `condition` using the single `O(1)` quorum-released
/// [`ConditionDecryptionKey`].
pub fn decrypt_batch_with_condition_key(
    params: &SecGatedParams,
    sk_id: &ConditionDecryptionKey,
    ciphertexts: &[GatedCiphertext],
) -> Result<Vec<Vec<u8>>, GateReleaseError> {
    ciphertexts
        .iter()
        .map(|ct| decrypt_with_condition_key(params, sk_id, ct))
        .collect()
}

// ===============================================================================================
// Internal Algebraic, Sampling & Integer Lattice Helpers
// ===============================================================================================

/// Centered distinct non-zero evaluation points `{1, -1, 2, -2, 3, -3, ...}` reducing Vandermonde
/// share powers `|x_j|^{t-1}` by up to `2^{t-1}`.
const fn centered_eval_point(seat_idx: usize) -> i64 {
    let mag = (seat_idx / 2 + 1) as i64;
    if seat_idx % 2 == 0 { mag } else { -mag }
}

const fn factorial_i64(n: usize) -> i64 {
    let mut acc = 1i64;
    let mut i = 2usize;
    while i <= n {
        acc *= i as i64;
        i += 1;
    }
    acc
}

/// Compute cleared integer Lagrange interpolation weights at `X = 0` for `chosen` seats:
/// `lambda_u = clearing_delta * prod_{v != u} x_v / (x_v - x_u)`.
fn lagrange_cleared_weights(chosen: &[usize], clearing_delta: i64) -> Result<Vec<i64>, GateReleaseError> {
    let t = chosen.len();
    let xs: Vec<i128> = chosen.iter().map(|&j| centered_eval_point(j) as i128).collect();
    let mut out = Vec::with_capacity(t);
    for u in 0..t {
        let mut num = clearing_delta as i128;
        let mut den = 1i128;
        for v in 0..t {
            if v != u {
                num = num
                    .checked_mul(xs[v])
                    .ok_or(GateReleaseError::InvalidParameters)?;
                den = den
                    .checked_mul(xs[v] - xs[u])
                    .ok_or(GateReleaseError::InvalidParameters)?;
            }
        }
        if den == 0 || num % den != 0 {
            return Err(GateReleaseError::InvalidParameters);
        }
        let val = i64::try_from(num / den).map_err(|_| GateReleaseError::InvalidParameters)?;
        out.push(val);
    }
    Ok(out)
}

fn exact_max_vandermonde_weights(
    num_seats: usize,
    threshold: usize,
    clearing_delta: i64,
) -> Result<(u64, u64), GateReleaseError> {
    let mut max_inf = 0u64;
    let mut max_l1 = 0u64;
    let mut subset: Vec<usize> = (0..threshold).collect();
    loop {
        let weights = lagrange_cleared_weights(&subset, clearing_delta)?;
        let mut l1 = 0u64;
        for &w in &weights {
            let a = w.unsigned_abs();
            max_inf = max_inf.max(a);
            l1 = l1.checked_add(a).ok_or(GateReleaseError::InvalidParameters)?;
        }
        max_l1 = max_l1.max(l1);

        // Advance `subset` to next `threshold`-combination of `0..num_seats`.
        let mut pos = threshold;
        while pos > 0 && subset[pos - 1] == num_seats - threshold + (pos - 1) {
            pos -= 1;
        }
        if pos == 0 {
            break;
        }
        subset[pos - 1] += 1;
        for j in pos..threshold {
            subset[j] = subset[j - 1] + 1;
        }
    }
    Ok((max_inf, max_l1))
}

fn binom_capped(n: usize, k: usize) -> usize {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut acc = 1usize;
    for i in 0..k {
        acc = acc.saturating_mul(n - i) / (i + 1);
    }
    acc
}

fn next_combination(subset: &mut [usize], n: usize) -> bool {
    let k = subset.len();
    let mut pos = k;
    while pos > 0 && subset[pos - 1] == n - k + (pos - 1) {
        pos -= 1;
    }
    if pos == 0 {
        return false;
    }
    subset[pos - 1] += 1;
    for j in pos..k {
        subset[j] = subset[j - 1] + 1;
    }
    true
}

/// Exact integer column-HNF rank test (`rank_Q(mat) == rows`) for `rows x cols` matrix `mat`.
fn matrix_has_full_row_rank(mat: &[Vec<i128>]) -> bool {
    let rows = mat.len();
    if rows == 0 {
        return true;
    }
    let cols = mat[0].len();
    if cols < rows {
        return false;
    }
    let mut a = mat.to_vec();
    let mut piv_col = 0usize;
    for r in 0..rows {
        if piv_col >= cols {
            return false;
        }
        loop {
            let mut best: Option<(usize, i128)> = None;
            for c in piv_col..cols {
                let v = a[r][c].abs();
                if v > 0 && best.is_none_or(|(_, b)| v < b) {
                    best = Some((c, v));
                }
            }
            let Some((bc, _)) = best else {
                break;
            };
            if bc != piv_col {
                for row in &mut a {
                    row.swap(piv_col, bc);
                }
            }
            if a[r][piv_col] < 0 {
                for row in &mut a {
                    row[piv_col] = -row[piv_col];
                }
            }
            let piv = a[r][piv_col];
            let mut any_other = false;
            for c in (piv_col + 1)..cols {
                if a[r][c] != 0 {
                    any_other = true;
                    let q = a[r][c].div_euclid(piv);
                    for row in 0..rows {
                        let sub = match q.checked_mul(a[row][piv_col]) {
                            Some(v) => v,
                            None => return false,
                        };
                        a[row][c] = match a[row][c].checked_sub(sub) {
                            Some(v) => v,
                            None => return false,
                        };
                    }
                }
            }
            if !any_other {
                break;
            }
        }
        if a[r][piv_col] == 0 {
            return false;
        }
        piv_col += 1;
    }
    true
}

/// Place `G_hat` rows `1..cols` FIRST and secret column `0` (`g = 1_N`) LAST so forward-substitution
/// has `y[0..m-1] == 0` and a single minimal integer clearing scalar `piv_last = H[m-1, m-1] > 0`
/// with Babai-reduced `base_lam` satisfying `G_act^T * base_lam = (piv_last, 0, ..., 0)^T`.
fn hnf_minimal_sec_kernel(
    entries: &[i64],
    cols: usize,
    active_seats: &[usize],
) -> Option<(i128, Vec<i128>)> {
    let m = cols;
    let s = active_seats.len();
    if s < m || m == 0 {
        return None;
    }
    let mut a = vec![vec![0i128; s]; m];
    for r in 0..(m - 1) {
        for (c, &seat) in active_seats.iter().enumerate() {
            a[r][c] = entries[seat * cols + (r + 1)] as i128;
        }
    }
    for (c, &seat) in active_seats.iter().enumerate() {
        a[m - 1][c] = entries[seat * cols] as i128;
    }
    let mut u = vec![vec![0i128; s]; s];
    for (i, row) in u.iter_mut().enumerate() {
        row[i] = 1;
    }

    for r in 0..m {
        loop {
            let mut best: Option<(usize, i128)> = None;
            for c in r..s {
                let val = a[r][c].abs();
                if val > 0 && best.is_none_or(|(_, b)| val < b) {
                    best = Some((c, val));
                }
            }
            let (best_c, _) = best?;
            if best_c != r {
                for row in &mut a {
                    row.swap(r, best_c);
                }
                for row in &mut u {
                    row.swap(r, best_c);
                }
            }
            if a[r][r] < 0 {
                for row in &mut a {
                    row[r] = -row[r];
                }
                for row in &mut u {
                    row[r] = -row[r];
                }
            }
            let piv = a[r][r];
            let mut any_other = false;
            for c in (r + 1)..s {
                if a[r][c] != 0 {
                    any_other = true;
                    let q = a[r][c].div_euclid(piv);
                    for row in 0..m {
                        a[row][c] = a[row][c].checked_sub(q.checked_mul(a[row][r])?)?;
                    }
                    for row in 0..s {
                        u[row][c] = u[row][c].checked_sub(q.checked_mul(u[row][r])?)?;
                    }
                }
            }
            if !any_other {
                break;
            }
        }
        if a[r][r] <= 0 {
            return None;
        }
    }

    let piv_last = a[m - 1][m - 1];
    let mut lam: Vec<i128> = (0..s).map(|row| u[row][m - 1]).collect();
    for kc in m..s {
        let mut dot = 0i128;
        let mut norm_sq = 0i128;
        for row in 0..s {
            dot = dot.checked_add(lam[row].checked_mul(u[row][kc])?)?;
            norm_sq = norm_sq.checked_add(u[row][kc].checked_mul(u[row][kc])?)?;
        }
        if norm_sq > 0 {
            let q = (2i128.checked_mul(dot)?.checked_add(norm_sq)?).div_euclid(2 * norm_sq);
            if q != 0 {
                for row in 0..s {
                    lam[row] = lam[row].checked_sub(q.checked_mul(u[row][kc])?)?;
                }
            }
        }
    }
    Some((piv_last, lam))
}

/// Deterministic certified builder for `SecAccessPolicy::LosslessExpanderRamp` (`H2`):
/// exhaustively verifies (1) `rank_Q(G_hat|_U) == privacy_threshold` across **every** coalition `U`
/// of size `privacy_threshold` (so `1_U in col_span_Q(G_hat|_U)` and zero `< recon`-unauthorized
/// coalitions of size `<= privacy_threshold` can reconstruct) and (2) exact integer reconstruction
/// across **every** active set of size `recon_threshold`, recording the exact certified
/// `clearing_delta`, `max_lambda_inf`, and `max_lambda_l1`.
fn build_certified_expander_ramp(
    policy: SecAccessPolicy,
    privacy_threshold: usize,
    recon_threshold: usize,
    num_seats: usize,
    left_degree: usize,
    crs_seed: &[u8; 32],
) -> Result<SecSharingMatrix, GateReleaseError> {
    if privacy_threshold == 0
        || recon_threshold <= privacy_threshold
        || recon_threshold > num_seats
        || num_seats > 16
        || left_degree == 0
        || left_degree > privacy_threshold
    {
        return Err(GateReleaseError::InvalidParameters);
    }
    if binom_capped(num_seats, privacy_threshold) + binom_capped(num_seats, recon_threshold)
        > 25_000
    {
        return Err(GateReleaseError::InvalidParameters);
    }
    // Use `m_hat = (privacy_threshold + 1).min(recon_threshold - 1).max(privacy_threshold)` right
    // vertices so column degrees stay balanced above `num_seats - recon_threshold` and no
    // `privacy_threshold`-coalition suffers an all-zero column by pigeonhole.
    let m_hat = (privacy_threshold + 1)
        .min(recon_threshold - 1)
        .max(privacy_threshold);
    let cols = m_hat + 1;

    // Enumerate all `binom(m_hat, left_degree)` supports and sort greedily by balanced column usage.
    let mut all_supports = Vec::new();
    let mut cur_supp: Vec<usize> = (0..left_degree).collect();
    loop {
        all_supports.push(cur_supp.clone());
        if !next_combination(&mut cur_supp, m_hat) {
            break;
        }
    }
    let mut balanced_supports = Vec::with_capacity(all_supports.len());
    let mut col_counts = vec![0usize; m_hat];
    let mut used = vec![false; all_supports.len()];
    for _ in 0..all_supports.len() {
        let mut best_idx = 0usize;
        let mut best_score = usize::MAX;
        for (idx, s) in all_supports.iter().enumerate() {
            if !used[idx] {
                let score: usize = s.iter().map(|&c| col_counts[c] * 16 + c).sum();
                if score < best_score {
                    best_score = score;
                    best_idx = idx;
                }
            }
        }
        used[best_idx] = true;
        for &c in &all_supports[best_idx] {
            col_counts[c] += 1;
        }
        balanced_supports.push(all_supports[best_idx].clone());
    }

    const COEFF_POOL: [i64; 4] = [-2, -1, 1, 2];
    for trial in 0..256u32 {
        let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
        xof.absorb(b"DRG/SEC-EXPANDER/v2");
        xof.absorb(crs_seed);
        xof.absorb_u32(num_seats as u32);
        xof.absorb_u32(privacy_threshold as u32);
        xof.absorb_u32(recon_threshold as u32);
        xof.absorb_u32(left_degree as u32);
        xof.absorb_u32(trial);

        let mut entries = vec![0i64; num_seats * cols];
        let mut max_row_tail_l1 = 0u64;
        for j in 0..num_seats {
            entries[j * cols] = 1;
            let supp = &balanced_supports[j % balanced_supports.len()];
            let mut row_l1 = 0u64;
            for &c in supp {
                let val = COEFF_POOL[(xof.squeeze_u64() as usize) % COEFF_POOL.len()];
                entries[j * cols + 1 + c] = val;
                row_l1 += val.unsigned_abs();
            }
            max_row_tail_l1 = max_row_tail_l1.max(row_l1);
        }

        // 1. Exhaustively certify privacy across EVERY coalition of size `privacy_threshold`:
        //    `rank_Q(G_hat|_U) == privacy_threshold` => `1_U in col_span_Q(G_hat|_U)`.
        let mut coal: Vec<usize> = (0..privacy_threshold).collect();
        let mut priv_ok = true;
        loop {
            // `G_hat|_U` is `privacy_threshold x m_hat`.
            let g_hat_u: Vec<Vec<i128>> = coal
                .iter()
                .map(|&seat| {
                    (1..cols)
                        .map(|c| entries[seat * cols + c] as i128)
                        .collect()
                })
                .collect();
            if !matrix_has_full_row_rank(&g_hat_u) {
                priv_ok = false;
                break;
            }
            if !next_combination(&mut coal, num_seats) {
                break;
            }
        }
        if !priv_ok {
            continue;
        }

        // 2. Exhaustively certify integer reconstruction across EVERY active set of size `recon_threshold`.
        let mut act: Vec<usize> = (0..recon_threshold).collect();
        let mut rec_ok = true;
        let mut lcm_delta = 1i128;
        let mut per_act_sols = Vec::with_capacity(binom_capped(num_seats, recon_threshold));
        loop {
            let Some((piv_d, base_lam)) = hnf_minimal_sec_kernel(&entries, cols, &act) else {
                rec_ok = false;
                break;
            };
            let g = lcm_delta.gcd(&piv_d);
            let Some(next_lcm) = (lcm_delta / g).checked_mul(piv_d) else {
                rec_ok = false;
                break;
            };
            if next_lcm > 25_000_000 {
                rec_ok = false;
                break;
            }
            lcm_delta = next_lcm;
            per_act_sols.push((piv_d, base_lam));
            if !next_combination(&mut act, num_seats) {
                break;
            }
        }
        if !rec_ok {
            continue;
        }
        let Ok(clearing_delta) = i64::try_from(lcm_delta) else {
            continue;
        };
        let mut max_lambda_inf = 0u64;
        let mut max_lambda_l1 = 0u64;
        let mut scale_ok = true;
        for (piv_d, base_lam) in &per_act_sols {
            let mult = lcm_delta / *piv_d;
            let mut l1 = 0u64;
            for &v in base_lam {
                let Some(scaled) = v.checked_mul(mult) else {
                    scale_ok = false;
                    break;
                };
                if i64::try_from(scaled).is_err() {
                    scale_ok = false;
                    break;
                }
                let a = scaled.unsigned_abs() as u64;
                max_lambda_inf = max_lambda_inf.max(a);
                l1 = l1.saturating_add(a);
            }
            if !scale_ok {
                break;
            }
            max_lambda_l1 = max_lambda_l1.max(l1);
        }
        if scale_ok && max_lambda_l1 <= 50_000_000 {
            return Ok(SecSharingMatrix {
                policy,
                rows: num_seats,
                cols,
                entries,
                clearing_delta,
                max_row_tail_l1,
                max_lambda_inf,
                max_lambda_l1,
            });
        }
    }
    Err(GateReleaseError::InvalidParameters)
}

/// Unimodular column Hermite Normal Form (HNF) integer linear solver for `SEC` expander ramp
/// reconstruction: finds `lambda in Z^{|act|}` such that `G_act^T * lambda = (clearing_delta, 0, ..., 0)^T`.
fn solve_integer_sec_reconstruction(
    sharing: &SecSharingMatrix,
    active_seats: &[usize],
) -> Result<Vec<i64>, GateReleaseError> {
    let (piv_d, base_lam) = hnf_minimal_sec_kernel(&sharing.entries, sharing.cols, active_seats)
        .ok_or(GateReleaseError::InsufficientOrInvalidQuorum)?;
    let cd = sharing.clearing_delta as i128;
    if piv_d <= 0 || cd % piv_d != 0 {
        return Err(GateReleaseError::InsufficientOrInvalidQuorum);
    }
    let mult = cd / piv_d;
    base_lam
        .into_iter()
        .map(|v| {
            v.checked_mul(mult)
                .and_then(|x| i64::try_from(x).ok())
                .ok_or(GateReleaseError::InsufficientOrInvalidQuorum)
        })
        .collect()
}

fn expand_crs_matrix(crs_seed: &[u8; 32], k: usize) -> Vec<Ring71Coeff> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/SEC-GATE/CRS-A/v1");
    xof.absorb(crs_seed);
    xof.absorb_u32(k as u32);
    (0..(k * k))
        .map(|_| Ring71Coeff(core::array::from_fn(|_| xof.squeeze_fp())))
        .collect()
}

/// Sample `rows * cols` `Ring71Coeff` elements with every coefficient sampled symmetrically from
/// `[-bound, bound]` (`bound >= 0`) via unbiased rejection sampling.
fn sample_bounded_matrix(rng: &mut XofRng, rows: usize, cols: usize, bound: i64) -> Vec<Ring71Coeff> {
    debug_assert!(bound >= 0);
    let span = (2 * (bound as u64)) + 1;
    let limit = u64::MAX - (u64::MAX % span);
    (0..(rows * cols))
        .map(|_| {
            let coeffs: [Fp; DEG71] = core::array::from_fn(|_| {
                let r = loop {
                    let v = rng.next_u64();
                    if v < limit {
                        break v % span;
                    }
                };
                let signed = (r as i64) - bound;
                fp_from_signed(signed)
            });
            Ring71Coeff(coeffs)
        })
        .collect()
}

/// Compute `M * X + E` for `M in R_q^{k x k}` (given in NTT form), `X in R_q^{k x cols}`,
/// `E in R_q^{k x cols}`.
fn mul_a_matrix_plus_e(
    m_ntt: &[Ring71Ntt],
    k: usize,
    cols: usize,
    x: &[Ring71Coeff],
    e: &[Ring71Coeff],
) -> Vec<Ring71Coeff> {
    let x_ntt: Vec<Ring71Ntt> = x.iter().map(Ring71Coeff::to_ntt).collect();
    if k * cols >= 64 {
        let rows: Vec<Vec<Ring71Coeff>> = dsig_field::par::map_range(k, 1, |r| {
            let mut row_out = vec![Ring71Coeff::ZERO; cols];
            for c in 0..cols {
                let mut acc = Ring71Acc::ZERO;
                for mid in 0..k {
                    acc.add_assign(&m_ntt[r * k + mid].mul(&x_ntt[mid * cols + c]));
                }
                row_out[c] = acc.reduce().add(&e[r * cols + c]);
            }
            row_out
        });
        let mut out = Vec::with_capacity(k * cols);
        for row_out in rows {
            out.extend_from_slice(&row_out);
        }
        out
    } else {
        let mut out = vec![Ring71Coeff::ZERO; k * cols];
        for r in 0..k {
            for c in 0..cols {
                let mut acc = Ring71Acc::ZERO;
                for mid in 0..k {
                    acc.add_assign(&m_ntt[r * k + mid].mul(&x_ntt[mid * cols + c]));
                }
                out[r * cols + c] = acc.reduce().add(&e[r * cols + c]);
            }
        }
        out
    }
}

fn dkg_auth_pop_digest(crs_seed: &[u8; 32], seat_idx: usize, auth_pk: &PqPublicKey) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-AUTH-POP/v1");
    h.absorb(crs_seed);
    h.absorb_u64(seat_idx as u64);
    h.absorb(&GatePredicateWitness::vk_anchor_digest(auth_pk));
    h.digest32()
}

fn partial_share_auth_digest(
    crs_seed: &[u8; 32],
    seat_idx: usize,
    gate_id: &[u8; 32],
    z_s: &[Ring71Coeff],
    z_e: &[Ring71Coeff],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/PARTIAL-AUTH/v1");
    h.absorb(crs_seed);
    h.absorb_u64(seat_idx as u64);
    h.absorb(gate_id);
    h.absorb_u32(z_s.len() as u32);
    for r in z_s {
        h.absorb(&r.to_wire_bytes());
    }
    h.absorb_u32(z_e.len() as u32);
    for r in z_e {
        h.absorb(&r.to_wire_bytes());
    }
    h.digest32()
}

fn scale_ring(elem: &Ring71Coeff, scalar: i64) -> Ring71Coeff {
    if scalar == 0 {
        return Ring71Coeff::ZERO;
    }
    if scalar == 1 {
        return *elem;
    }
    let s_fp = fp_from_signed(scalar);
    Ring71Coeff(elem.0.map(|c| c * s_fp))
}

fn scale_matrix(mat: &[Ring71Coeff], scalar: i64) -> Vec<Ring71Coeff> {
    mat.iter().map(|e| scale_ring(e, scalar)).collect()
}

fn add_matrix_in_place(dst: &mut [Ring71Coeff], src: &[Ring71Coeff]) {
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        *d = d.add(s);
    }
}

fn add_scaled_matrix_in_place(dst: &mut [Ring71Coeff], src: &[Ring71Coeff], scalar: i64) {
    if scalar == 0 {
        return;
    }
    if scalar == 1 {
        add_matrix_in_place(dst, src);
        return;
    }
    let s_fp = fp_from_signed(scalar);
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        for i in 0..DEG71 {
            d.0[i] += s.0[i] * s_fp;
        }
    }
}

fn project_columns(
    mat: &[Ring71Coeff],
    rows: usize,
    cols: usize,
    support: &[usize],
) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; rows];
    for r in 0..rows {
        let mut sum = Ring71Coeff::ZERO;
        for &c in support {
            sum = sum.add(&mat[r * cols + c]);
        }
        out[r] = sum;
    }
    out
}

fn matrix_norm_inf(mat: &[Ring71Coeff]) -> u64 {
    mat.iter().map(Ring71Coeff::norm_inf).max().unwrap_or(0)
}

/// Encode 256-bit key `sym_key` across the first 256 coefficients of `4` `Ring71Coeff` elements as
/// `{0, floor(p61 / 2)}`.
fn encode_key_256(sym_key: &[u8; 32]) -> [Ring71Coeff; KEY_CARRIER_RINGS] {
    let mut out = [Ring71Coeff::ZERO; KEY_CARRIER_RINGS];
    let half = Fp::new(HALF_MODULUS);
    for bit_idx in 0..256usize {
        let bit = (sym_key[bit_idx / 8] >> (bit_idx % 8)) & 1;
        if bit == 1 {
            out[bit_idx / DEG71].0[bit_idx % DEG71] = half;
        }
    }
    out
}

/// Threshold-decode 256-bit key `sym_key` from `4` noisy `Ring71Coeff` carriers (`|centered(c)| > floor(p61 / 4)`).
fn decode_key_256(carriers: &[Ring71Coeff; KEY_CARRIER_RINGS]) -> [u8; 32] {
    let mut key = [0u8; 32];
    for bit_idx in 0..256usize {
        let coeff = carriers[bit_idx / DEG71].0[bit_idx % DEG71];
        let dist_zero = centered_fp(coeff).unsigned_abs();
        if dist_zero > QUARTER_MODULUS {
            key[bit_idx / 8] |= 1u8 << (bit_idx % 8);
        }
    }
    key
}

fn hash_ciphertext_header(
    gate_id: &[u8; 32],
    u_matrix: &[Ring71Coeff],
    v_carriers: &[Ring71Coeff; KEY_CARRIER_RINGS],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/CT-HDR/v1");
    h.absorb(gate_id);
    h.absorb_u32(u_matrix.len() as u32);
    for u in u_matrix {
        h.absorb(&u.to_wire_bytes());
    }
    for v in v_carriers {
        h.absorb(&v.to_wire_bytes());
    }
    h.digest32()
}

fn xor_keystream(sym_key: &[u8; 32], header_digest: &[u8; 32], data: &[u8]) -> Vec<u8> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/SEC-GATE/SIV-STREAM/v1");
    xof.absorb(sym_key);
    xof.absorb(header_digest);
    let mut out = vec![0u8; data.len()];
    xof.squeeze(&mut out);
    for (o, &b) in out.iter_mut().zip(data.iter()) {
        *o ^= b;
    }
    out
}

fn compute_siv_tag(sym_key: &[u8; 32], header_digest: &[u8; 32], plaintext: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/SIV-TAG/v1");
    h.absorb(sym_key);
    h.absorb(header_digest);
    h.absorb_u64(plaintext.len() as u64);
    h.absorb(plaintext);
    h.digest32()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pq_adaptor_sig::sign as pq_sign;
    use crate::pq_vdf::prove_streaming_checkpoints;

    fn sample_theorem_gate(tag: u8) -> (GateCondition, GatePredicateWitness) {
        let env_root = [tag; 32];
        let goal_expr_hash = [tag.wrapping_add(0x40); 32];
        let proof_transcript = vec![0xA5, tag, 0x5A, 0x01, 0x02, 0x03];
        let mut rng = XofRng::from_seed([tag.wrapping_add(0x17); 32]);
        let (kernel_pk, kernel_sk) = PqSecretKey::keygen_with_rng(
            PqAdaptorParams::new(SecurityTier::Everyday80),
            &mut rng,
        )
        .expect("kernel keygen");
        let required_vk_or_cert_anchor = GatePredicateWitness::vk_anchor_digest(&kernel_pk);
        let cert_digest =
            GatePredicateWitness::theorem_cert_digest(&env_root, &goal_expr_hash, &proof_transcript);
        let kernel_sig = pq_sign(&kernel_sk, &cert_digest).expect("kernel sign");
        (
            GateCondition::TheoremVerified {
                env_root,
                goal_expr_hash,
                required_vk_or_cert_anchor,
            },
            GatePredicateWitness::TheoremCertificate {
                proof_transcript,
                kernel_attestation: Some((kernel_pk, kernel_sig)),
            },
        )
    }

    #[test]
    fn dealer_free_dkg_and_gated_release_across_2of2_2of3_3of5_5of8() {
        for (t, n, active) in [
            (2usize, 2usize, vec![0usize, 1]),
            (2, 3, vec![0, 2]),
            (3, 5, vec![1, 3, 4]),
            (5, 8, vec![0, 2, 3, 5, 7]),
        ] {
            let params = SecGatedParams::setup_os(
                SecGatedProfile::CompactEveryday,
                SecAccessPolicy::ExactThreshold {
                    threshold: t,
                    num_seats: n,
                },
            )
            .expect("valid (t, N) params");
            assert!(params.worst_case_accepted_noise < QUARTER_MODULUS as u128);

            let (mpk, shares) = run_dealer_free_dkg_os(&params).expect("dealer-free DKG");
            let (cond, witness) = sample_theorem_gate((t * 10 + n) as u8);

            let payload = format!("zolean theorem gated capability for ({t}, {n}) quorum");
            let ct = encrypt_offline_os(&params, &mpk, &cond, payload.as_bytes())
                .expect("offline encryption");

            // Under-quorum (`t - 1` seats) must be rejected.
            let under_partials: Vec<PartialExtractionShare> = active[..t - 1]
                .iter()
                .map(|&idx| {
                    release_partial_share_os(&params, &shares[idx], &cond, &witness)
                        .expect("honest partial")
                })
                .collect();
            assert_eq!(
                aggregate_condition_key(&params, &mpk, &cond, &under_partials),
                Err(GateReleaseError::InsufficientOrInvalidQuorum)
            );

            // Exact `t`-quorum releases 1 compact key unlocking the payload.
            let partials: Vec<PartialExtractionShare> = active
                .iter()
                .map(|&idx| {
                    release_partial_share_os(&params, &shares[idx], &cond, &witness)
                        .expect("honest partial")
                })
                .collect();
            let sk_id =
                aggregate_condition_key(&params, &mpk, &cond, &partials).expect("key aggregation");
            let opened = decrypt_with_condition_key(&params, &sk_id, &ct).expect("decryption");
            assert_eq!(opened, payload.as_bytes());
        }
    }

    #[test]
    fn standard128_multi_payload_o1_batch_unlock_and_temporal_vdf_gate() {
        let params = SecGatedParams::setup_os(
            SecGatedProfile::Standard128,
            SecAccessPolicy::ExactThreshold {
                threshold: 2,
                num_seats: 3,
            },
        )
        .expect("Standard128 (2, 3) params");
        let (mpk, shares) = run_dealer_free_dkg_os(&params).expect("Standard128 DKG");

        // Gate on an unbiasable sequential TurboSHAKE12 VDF epoch!
        let beacon_scope = [0x33u8; 32];
        let epoch = 64u64;
        let cond = GateCondition::TemporalEpoch {
            beacon_scope,
            epoch,
        };

        // `M = 12` independent senders seal distinct payloads offline BEFORE the VDF finishes!
        let payloads: Vec<Vec<u8>> = (0..12usize)
            .map(|m| format!("offline sealed scientific pre-registration #{m}").into_bytes())
            .collect();
        let ciphertexts: Vec<GatedCiphertext> = payloads
            .iter()
            .map(|p| encrypt_offline_os(&params, &mpk, &cond, p).expect("offline seal"))
            .collect();

        // Sequential evaluator completes `epoch` steps and emits tree-segmented VDF proof.
        let vdf_proof = prove_streaming_checkpoints(
            beacon_scope,
            b"DRG/GATE/TEMPORAL-VDF/v1",
            epoch,
            4,
        )
        .expect("vdf proof");
        let witness = GatePredicateWitness::TemporalVdfProof { vdf_proof };

        // Quorum executes ONE `O(1)` 1-round release (2 partial shares total, independent of M=12!).
        let p0 = release_partial_share_os(&params, &shares[0], &cond, &witness).unwrap();
        let p2 = release_partial_share_os(&params, &shares[2], &cond, &witness).unwrap();
        let sk_id = aggregate_condition_key(&params, &mpk, &cond, &[p2, p0]).unwrap();

        // Single `sk_id` unlocks all `M = 12` ciphertexts locally!
        let unlocked = decrypt_batch_with_condition_key(&params, &sk_id, &ciphertexts).unwrap();
        assert_eq!(unlocked, payloads);
    }

    #[test]
    fn wrong_condition_semantic_security_and_predicate_refusal() {
        let params = SecGatedParams::setup_os(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold {
                threshold: 3,
                num_seats: 5,
            },
        )
        .unwrap();
        let (mpk, shares) = run_dealer_free_dkg_os(&params).unwrap();

        let (cond_a, witness_a) = sample_theorem_gate(0x11);
        let (cond_b, _witness_b) = sample_theorem_gate(0x22);
        let web_cond = GateCondition::AttestedWebFact {
            notary_quorum_root: [0x77; 32],
            predicate_digest: [0x88; 32],
            required_notary_anchor: [0x99; 32],
        };

        // C1 regression: empty `[]` and bogus `[0x00]` transcripts MUST be rejected!
        let bogus_zero_witness = GatePredicateWitness::TheoremCertificate {
            proof_transcript: vec![0x00],
            kernel_attestation: None,
        };
        let empty_witness = GatePredicateWitness::TheoremCertificate {
            proof_transcript: Vec::new(),
            kernel_attestation: None,
        };
        assert!(!bogus_zero_witness.verify_for(&params, &cond_a));
        assert!(!empty_witness.verify_for(&params, &cond_a));
        assert_eq!(
            release_partial_share_os(&params, &shares[0], &cond_a, &bogus_zero_witness),
            Err(GateReleaseError::PredicateUnsatisfied)
        );
        // Custom verifier callback rejection check.
        let strict_params =
            params.clone().with_predicate_verifier(Arc::new(|_, _| false));
        assert_eq!(
            release_partial_share_os(&strict_params, &shares[0], &cond_a, &witness_a),
            Err(GateReleaseError::PredicateUnsatisfied)
        );

        // Witness for theorem A cannot satisfy theorem B or web-fact condition.
        assert_eq!(
            release_partial_share_os(&params, &shares[0], &cond_b, &witness_a),
            Err(GateReleaseError::PredicateUnsatisfied)
        );
        assert_eq!(
            release_partial_share_os(&params, &shares[0], &web_cond, &witness_a),
            Err(GateReleaseError::PredicateUnsatisfied)
        );

        let ct_b =
            encrypt_offline_os(&params, &mpk, &cond_b, b"secret for theorem B only").unwrap();

        // Release valid key for condition A (`sk_A`).
        let partials_a: Vec<PartialExtractionShare> = [0usize, 1, 4]
            .iter()
            .map(|&i| release_partial_share_os(&params, &shares[i], &cond_a, &witness_a).unwrap())
            .collect();
        let sk_a = aggregate_condition_key(&params, &mpk, &cond_a, &partials_a).unwrap();

        // Direct decryption with `sk_A` fails, and even forging the `gate_id` tag onto `sk_A`'s
        // lattice vector fails key-committing AEAD recovery on `ct_B`!
        assert_eq!(
            decrypt_with_condition_key(&params, &sk_a, &ct_b),
            Err(GateReleaseError::DecryptionFailed)
        );
        let forged_sk = ConditionDecryptionKey {
            gate_id: cond_b.gate_id(),
            sk_vec: sk_a.sk_vec.clone(),
        };
        assert_eq!(
            decrypt_with_condition_key(&params, &forged_sk, &ct_b),
            Err(GateReleaseError::DecryptionFailed)
        );
    }

    #[test]
    fn malicious_seat_share_corruption_triggers_identifiable_abort_culprit() {
        let params = SecGatedParams::setup_os(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold {
                threshold: 3,
                num_seats: 5,
            },
        )
        .unwrap();
        let (mpk, shares) = run_dealer_free_dkg_os(&params).unwrap();
        let (cond, witness) = sample_theorem_gate(0x55);

        let p1 = release_partial_share_os(&params, &shares[1], &cond, &witness).unwrap();
        let p3_base = release_partial_share_os(&params, &shares[3], &cond, &witness).unwrap();
        let p4 = release_partial_share_os(&params, &shares[4], &cond, &witness).unwrap();

        // M2 anti-framing regression: unauthenticated third-party tampering of seat 3's share MUST
        // return `UnauthenticatedPartialShare { claimed_seat: 3 }` and NEVER frame honest seat 3!
        let mut p3_framed = p3_base.clone();
        p3_framed.z_s[0].0[0] += Fp::ONE;
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p4.clone(), p3_framed, p1.clone()]),
            Err(GateReleaseError::UnauthenticatedPartialShare { claimed_seat: 3 })
        );

        // Case 1: Malicious seat 3 signs a shifted `z_s[0] + 1` with its own `auth_sk` -> pinpoints `culprit: 3`!
        let mut rng = XofRng::from_seed([0x3A; 32]);
        let mut z_s_bad = p3_base.z_s.clone();
        z_s_bad[0].0[0] += Fp::ONE;
        let p3_corrupt = shares[3]
            .sign_partial_payload_with_rng(&params, cond.gate_id(), z_s_bad, p3_base.z_e.clone(), &mut rng)
            .unwrap();
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p4.clone(), p3_corrupt, p1.clone()]),
            Err(GateReleaseError::IdentifiableAbort { culprit: 3 })
        );

        // Case 2: Malicious seat 4 signs an inflated `z_e` beyond `max_partial_z_e_norm` -> pinpoints `culprit: 4`!
        let mut z_e_huge = p4.z_e.clone();
        z_e_huge[0].0[0] = fp_from_signed((params.max_partial_z_e_norm as i64) + 5);
        let p4_huge = shares[4]
            .sign_partial_payload_with_rng(&params, cond.gate_id(), p4.z_s.clone(), z_e_huge, &mut rng)
            .unwrap();
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p1, p3_base, p4_huge]),
            Err(GateReleaseError::IdentifiableAbort { culprit: 4 })
        );

        // M8 & H1 regression: Debug redacts secret shares, and distinct gate supports do not collide across 2048 gates.
        assert!(format!("{:?}", shares[0]).contains("<redacted>"));
        let mut seen_supports = std::collections::BTreeSet::new();
        for idx in 0..2048u32 {
            let mut gid = [0u8; 32];
            gid[..4].copy_from_slice(&idx.to_le_bytes());
            assert!(seen_supports.insert(params.cover_free_support(&gid)));
        }
    }

    #[test]
    fn sec_lossless_expander_ramp_sharing_end_to_end() {
        let params = SecGatedParams::setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::LosslessExpanderRamp {
                privacy_threshold: 3,
                recon_threshold: 6,
                num_seats: 10,
                left_degree: 2,
            },
            [0x42u8; 32],
        )
        .expect("expander ramp setup");
        // H2 regression: no unauthorized coalition of size `<= privacy_threshold` can certify reconstruction!
        assert_eq!(
            params.sharing.reconstruction_weights(&[0, 1, 2]),
            Err(GateReleaseError::InsufficientOrInvalidQuorum)
        );
        let (mpk, shares) = run_dealer_free_dkg_os(&params).expect("expander DKG");
        let (cond, witness) = sample_theorem_gate(0x99);
        let ct = encrypt_offline_os(&params, &mpk, &cond, b"SEC lossless-expander ramp unlock")
            .expect("encrypt");

        let active = [0usize, 1, 2, 4, 6, 8, 9];
        let partials: Vec<PartialExtractionShare> = active
            .iter()
            .map(|&i| release_partial_share_os(&params, &shares[i], &cond, &witness).unwrap())
            .collect();
        let sk_id = aggregate_condition_key(&params, &mpk, &cond, &partials)
            .expect("expander ramp integer HNF reconstruction");
        let pt = decrypt_with_condition_key(&params, &sk_id, &ct).expect("expander decrypt");
        assert_eq!(pt, b"SEC lossless-expander ramp unlock");
    }
}

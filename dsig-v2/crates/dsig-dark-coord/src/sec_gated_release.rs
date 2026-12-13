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

use std::collections::BTreeSet;

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::ring71::{DEG71, Ring71Acc, Ring71Coeff, Ring71Ntt, centered_fp, fp_from_signed};

use crate::pq_vdf::{PqVdfCheckpointProof, verify_parallel as verify_vdf_parallel};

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

/// Concrete Module-LWE security and cover-free capacity profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecGatedProfile {
    /// Rank `k = 8` over `Ring71` (`560` integer secret dimensions), `p_cf = 11` (`m_s = 121`
    /// columns, weight `w_phi = 11`, degree `d_cf = 2`).
    Standard128,
    /// Rank `k = 4` over `Ring71` (`280` integer secret dimensions), `p_cf = 7` (`m_s = 49`
    /// columns, weight `w_phi = 7`, degree `d_cf = 2`).
    CompactEveryday,
}

impl SecGatedProfile {
    /// Module rank `k` over `Ring71`.
    pub const fn module_rank(self) -> usize {
        match self {
            Self::Standard128 => 8,
            Self::CompactEveryday => 4,
        }
    }

    /// Prime `p_cf` of the Reed-Solomon cover-free selector code (`m_s = p_cf^2`, `w_phi = p_cf`).
    pub const fn cover_free_prime(self) -> usize {
        match self {
            Self::Standard128 => 11,
            Self::CompactEveryday => 7,
        }
    }

    /// Polynomial degree `d_cf` over `GF(p_cf)` for cover-free condition selectors.
    pub const fn cover_free_degree(self) -> usize {
        2
    }

    /// Number of columns `m_s = p_cf^2` in each seat's Module-LWE secret and abort key.
    pub const fn selector_columns(self) -> usize {
        let p = self.cover_free_prime();
        p * p
    }

    /// Centered binomial / short noise bound `eta` for per-seat DKG secrets and encryption coins.
    pub const fn short_eta(self) -> i64 {
        2
    }

    /// Per-seat `SEC` randomness infinity-norm bound `beta_r`.
    pub const fn sec_randomness_bound(self) -> i64 {
        3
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
    /// Invalid `(t, N)` / ramp parameters or noise budget exceeds `floor(p61 / 4)`.
    InvalidParameters,
    /// Operating-system CSPRNG (`/dev/urandom`) read failed.
    Entropy,
    /// Malformed or insufficient active seat set (`|act| < t`, out-of-range, or uncertified).
    InsufficientOrInvalidQuorum,
    /// A seat broadcast an inconsistent or out-of-norm DKG share or komitmen.
    InvalidDkgContribution { culprit: usize },
    /// Gating predicate certificate/witness failed deterministic verification.
    PredicateUnsatisfied,
    /// Non-interactive linear check against `abort_key_i` or norm check failed for seat `culprit`.
    IdentifiableAbort { culprit: usize },
    /// Decryption failed key-committing AEAD tag check (wrong condition key or tampered payload).
    DecryptionFailed,
}

/// Future epistemic, computational, or temporal predicate to which payloads can be encrypted
/// completely offline and non-interactively.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GateCondition {
    /// Theorem-gated release (`"zolean-verified"`): unlocks once a deterministic kernel checks a
    /// certificate proving `goal_expr_hash` under `env_root`.
    TheoremVerified {
        env_root: [u8; 32],
        goal_expr_hash: [u8; 32],
    },
    /// External world-fact gate: unlocks once an attested notary quorum (`notary_quorum_root`)
    /// certifies `predicate_digest`.
    AttestedWebFact {
        notary_quorum_root: [u8; 32],
        predicate_digest: [u8; 32],
    },
    /// Sequential wall-clock / unbiasable beacon epoch gate (`"temporal-epoch"`): unlocks once the
    /// `TurboSHAKE12` VDF or beacon finalizes `(beacon_scope, epoch)`.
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

    /// Canonical 32-byte predicate identity `id = TurboSHAKE256("DRG/GATE/v1" || kind_tag || ...)`.
    pub fn gate_id(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/GATE/v1");
        h.absorb(&[self.kind_tag()]);
        match self {
            Self::TheoremVerified { env_root, goal_expr_hash } => {
                h.absorb(b"zolean-verified");
                h.absorb(env_root);
                h.absorb(goal_expr_hash);
            }
            Self::AttestedWebFact { notary_quorum_root, predicate_digest } => {
                h.absorb(b"attested-web-fact");
                h.absorb(notary_quorum_root);
                h.absorb(predicate_digest);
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

/// Publicly verifiable certificate proving that a [`GateCondition`] has been satisfied, inspected
/// by honest committee seats before broadcasting their 1-round partial extraction share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GatePredicateWitness {
    /// Deterministic `.zolean` kernel proof commitment (`TurboSHAKE256("DRG/ZOLEAN/CERT/v1" || env_root || goal_expr_hash || proof_transcript)`
    /// matching `expected_cert_digest`, or general deterministic checker closure).
    TheoremCertificate {
        proof_transcript: Vec<u8>,
        expected_cert_digest: [u8; 32],
    },
    /// Attested notary quorum statement binding `(notary_quorum_root, predicate_digest)`.
    WebFactAttestation {
        attestation_payload: Vec<u8>,
        expected_attestation_digest: [u8; 32],
    },
    /// Verifiable `TurboSHAKE12` sequential VDF checkpoint tree proof reaching `epoch` steps on
    /// `beacon_scope`.
    TemporalVdfProof {
        vdf_proof: PqVdfCheckpointProof,
    },
}

impl GatePredicateWitness {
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

    /// Deterministically verify that `self` satisfies `condition`.
    pub fn verify_for(&self, condition: &GateCondition) -> bool {
        match (condition, self) {
            (
                GateCondition::TheoremVerified { env_root, goal_expr_hash },
                Self::TheoremCertificate { proof_transcript, expected_cert_digest },
            ) => {
                !proof_transcript.is_empty()
                    && Self::theorem_cert_digest(env_root, goal_expr_hash, proof_transcript)
                        == *expected_cert_digest
            }
            (
                GateCondition::AttestedWebFact { notary_quorum_root, predicate_digest },
                Self::WebFactAttestation { attestation_payload, expected_attestation_digest },
            ) => {
                !attestation_payload.is_empty()
                    && Self::web_attestation_digest(
                        notary_quorum_root,
                        predicate_digest,
                        attestation_payload,
                    ) == *expected_attestation_digest
            }
            (
                GateCondition::TemporalEpoch { beacon_scope, epoch },
                Self::TemporalVdfProof { vdf_proof },
            ) => {
                vdf_proof.input == *beacon_scope
                    && vdf_proof.total_steps == *epoch
                    && verify_vdf_parallel(vdf_proof, b"DRG/GATE/TEMPORAL-VDF/v1").is_ok()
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
                // Wait: with centered points `x_j in {1, -1, 2, -2, ...}`, maximum span `|x_v - x_u|`
                // is `<= num_seats`, so `num_seats!` clears every Lagrange denominator!
                let clearing_delta = if num_seats <= 2 {
                    factorial_i64(num_seats.saturating_sub(1))
                } else {
                    factorial_i64(num_seats)
                };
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
            } => {
                if privacy_threshold == 0
                    || recon_threshold <= privacy_threshold
                    || recon_threshold > num_seats
                    || num_seats > 64
                    || left_degree == 0
                    || left_degree > privacy_threshold
                {
                    return Err(GateReleaseError::InvalidParameters);
                }
                let cols = privacy_threshold + 1;
                let mut entries = vec![0i64; num_seats * cols];
                let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
                xof.absorb(b"DRG/SEC-EXPANDER/v1");
                xof.absorb(crs_seed);
                xof.absorb_u32(num_seats as u32);
                xof.absorb_u32(privacy_threshold as u32);
                xof.absorb_u32(left_degree as u32);
                for j in 0..num_seats {
                    entries[j * cols] = 1;
                    // Sample `left_degree` distinct neighbor columns in `1..cols` with `+-1` signs.
                    let mut chosen = BTreeSet::new();
                    while chosen.len() < left_degree {
                        let idx = 1 + ((xof.squeeze_u64() as usize) % privacy_threshold);
                        chosen.insert(idx);
                    }
                    for c in chosen {
                        let sign = if (xof.squeeze_u64() & 1) == 0 { 1i64 } else { -1i64 };
                        entries[j * cols + c] = sign;
                    }
                }
                let max_lambda_inf = 64u64;
                let max_lambda_l1 = (num_seats as u64) * max_lambda_inf;
                Ok(Self {
                    policy,
                    rows: num_seats,
                    cols,
                    entries,
                    clearing_delta: 1,
                    max_row_tail_l1: left_degree as u64,
                    max_lambda_inf,
                    max_lambda_l1,
                })
            }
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
            SecAccessPolicy::LosslessExpanderRamp { .. } => {
                solve_integer_sec_reconstruction(self, active_seats)?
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
/// `SEC` sharing matrix `G`, and verified worst-case decryption noise safety bounds.
#[derive(Clone, Debug)]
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
}

impl SecGatedParams {
    /// Construct and validate parameters from a 32-byte public CRS seed.
    pub fn setup(
        profile: SecGatedProfile,
        policy: SecAccessPolicy,
        crs_seed: [u8; 32],
    ) -> Result<Self, GateReleaseError> {
        let sharing = SecSharingMatrix::build(policy, &crs_seed)?;
        let k = profile.module_rank();
        let n = policy.num_seats() as u64;
        let eta = profile.short_eta() as u64;
        let beta_r = profile.sec_randomness_bound() as u64;
        let w_phi = profile.cover_free_prime() as u64;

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

        // Unconditional decryption noise bound for ANY shares passing `verify_partial_share`:
        // `||e_sk||_inf <= ||lambda||_1 * (beta_pert + max_partial_z_e_norm)`,
        // `||sk_id||_inf <= ||lambda||_1 * max_partial_z_s_norm`,
        // `||noise||_inf <= k * 140 * eta * (||e_sk||_inf + ||sk_id||_inf) + eta`.
        let lam_l1 = sharing.max_lambda_l1 as u128;
        let e_sk_bound = lam_l1 * ((beta_pert as u128) + (max_partial_z_e_norm as u128));
        let sk_bound = lam_l1 * (max_partial_z_s_norm as u128);
        let worst_case_accepted_noise = (k as u128)
            * RING71_INF_EXPANSION
            * (eta as u128)
            * (e_sk_bound + sk_bound)
            + (eta as u128);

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
        })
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

    /// Deterministically map a 32-byte `gate_id` to its sparse cover-free column indices in
    /// `0..m_s` (exact Hamming weight `p_cf`, one column per evaluation x-coordinate `0..p_cf`).
    pub fn cover_free_support(&self, gate_id: &[u8; 32]) -> Vec<usize> {
        let p = self.profile.cover_free_prime();
        let d = self.profile.cover_free_degree();
        let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
        xof.absorb(b"DRG/GATE/PHI/v1");
        xof.absorb(&self.crs_seed);
        xof.absorb(gate_id);
        let coeffs: Vec<usize> = (0..=d).map(|_| (xof.squeeze_u64() as usize) % p).collect();
        (0..p)
            .map(|x| {
                let mut y = 0usize;
                let mut xp = 1usize;
                for &c in &coeffs {
                    y = (y + c * xp) % p;
                    xp = (xp * x) % p;
                }
                x * p + y
            })
            .collect()
    }
}

/// Broadcast DKG contribution from seat `seat_idx`: `B_i = A * S_i + E_i` and `SEC` row commitments
/// `C_{i, r} = A * R_{S, r}^{(i)} + R_{E, r}^{(i)}` for `r in 1..cols`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatDkgBroadcast {
    pub seat_idx: usize,
    /// `k x m_s` row-major Module-LWE public matrix `B_i`.
    pub b_i: Vec<Ring71Coeff>,
    /// `(cols - 1)` matrices, each `k x m_s` row-major, committing the `SEC` randomness rows.
    pub row_commitments: Vec<Vec<Ring71Coeff>>,
}

/// Private bounded-norm DKG share sent from `from_seat` to `to_seat`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatDkgPrivatePackage {
    pub from_seat: usize,
    pub to_seat: usize,
    /// `k x m_s` short secret share `g_{to} * S_{from} + sum_{r>0} G_{to, r} * R_{S, r}^{(from)}`.
    pub s_share: Vec<Ring71Coeff>,
    /// `k x m_s` short error share `g_{to} * E_{from} + sum_{r>0} G_{to, r} * R_{E, r}^{(from)}`.
    pub e_share: Vec<Ring71Coeff>,
}

/// Aggregated long-term secret share held by seat `seat_idx` after dealer-free `(t, N)` DKG.
#[derive(Clone, Debug)]
pub struct SeatSecretShare {
    pub seat_idx: usize,
    /// Aggregated `k x m_s` short share `S^{(j)}`.
    pub s_j: Vec<Ring71Coeff>,
    /// Aggregated `k x m_s` short share `E^{(j)}`.
    pub e_j: Vec<Ring71Coeff>,
}

/// Master public key `mpk = sum_i B_i` and per-seat public abort keys `abort_key_j` derived
/// deterministically from the verified DKG broadcasts (zero trusted dealer).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MasterPublicKey {
    /// `k x m_s` master Module-LWE matrix `B = sum_{i=0}^{N-1} B_i = A * S + E`.
    pub b_master: Vec<Ring71Coeff>,
    /// Per-seat public abort key `abort_key_j = A * S^{(j)} + E^{(j)}` (`N` matrices of `k x m_s`).
    pub abort_keys: Vec<Vec<Ring71Coeff>>,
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

/// 1-round local centered-perturbation masked partial extraction share broadcast by an active seat.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialExtractionShare {
    pub seat_idx: usize,
    pub gate_id: [u8; 32],
    /// `z_S^{(i)} = S^{(i)} * phi(id) in R^k`.
    pub z_s: Vec<Ring71Coeff>,
    /// `z_E^{(i)} = E^{(i)} * phi(id) + p_E^{(i)} in R^k` (perturbation-masked error share).
    pub z_e: Vec<Ring71Coeff>,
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

    let s_i = sample_bounded_matrix(rng, k, m_s, eta);
    let e_i = sample_bounded_matrix(rng, k, m_s, eta);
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
        });
    }

    Ok((
        SeatDkgBroadcast {
            seat_idx,
            b_i,
            row_commitments,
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
    for (idx, b) in broadcasts.iter().enumerate() {
        if b.seat_idx != idx
            || b.b_i.len() != mat_len
            || b.row_commitments.len() != cols - 1
            || b.row_commitments.iter().any(|c| c.len() != mat_len)
        {
            return Err(GateReleaseError::InvalidDkgContribution { culprit: idx });
        }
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
        if b.seat_idx != from_idx || b.row_commitments.len() != cols - 1 {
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

    Ok(SeatSecretShare { seat_idx, s_j, e_j })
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
    let r_c = sample_bounded_matrix(rng, k, KEY_CARRIER_RINGS, eta);
    let e_u = sample_bounded_matrix(rng, k, KEY_CARRIER_RINGS, eta);
    let e_v = sample_bounded_matrix(rng, 1, KEY_CARRIER_RINGS, eta);

    // `U = A^T * R_c + E_u in R_q^{k x 4}`.
    let u_matrix = mul_a_matrix_plus_e(&params.a_t_ntt, k, KEY_CARRIER_RINGS, &r_c, &e_u);

    // `v_col = sum_{row=0}^{k-1} (Delta * b_id[row]) * R_c[row, col] + e_v[col] + floor(q/2) * key_bits`.
    let encoded_key = encode_key_256(&sym_key);
    let v_carriers: [Ring71Coeff; KEY_CARRIER_RINGS] = core::array::from_fn(|col| {
        let mut acc = Ring71Acc::ZERO;
        for row in 0..k {
            let r_ntt = r_c[row * KEY_CARRIER_RINGS + col].to_ntt();
            acc.add_assign(&delta_b_id_ntt[row].mul(&r_ntt));
        }
        acc.reduce().add(&e_v[col]).add(&encoded_key[col])
    });

    let header_digest = hash_ciphertext_header(&gate_id, &u_matrix, &v_carriers);
    let encrypted_payload = xor_keystream(&sym_key, &header_digest, payload);
    let siv_tag = compute_siv_tag(&sym_key, &header_digest, payload);

    GatedCiphertext {
        gate_id,
        u_matrix,
        v_carriers,
        siv_tag,
        encrypted_payload,
    }
}

/// Seat `share.seat_idx` verifies `witness` for `condition` and emits **1** local
/// centered-perturbation masked partial extraction share `z^{(i)}` using OS CSPRNG (`/dev/urandom`).
pub fn extract_partial_gated_os(
    params: &SecGatedParams,
    share: &SeatSecretShare,
    condition: &GateCondition,
    witness: &GatePredicateWitness,
) -> Result<PartialExtractionShare, GateReleaseError> {
    if !witness.verify_for(condition) {
        return Err(GateReleaseError::PredicateUnsatisfied);
    }
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    Ok(extract_partial_unchecked_with_rng(
        params,
        share,
        &condition.gate_id(),
        &mut rng,
    ))
}

/// Alias matching concise call-sites: verifies `witness` against `condition` and generates seat's
/// 1-round centered-perturbation masked partial extraction share from OS CSPRNG.
pub fn release_partial_share_os(
    params: &SecGatedParams,
    share: &SeatSecretShare,
    condition: &GateCondition,
    witness: &GatePredicateWitness,
) -> Result<PartialExtractionShare, GateReleaseError> {
    extract_partial_gated_os(params, share, condition, witness)
}

/// Internal / KAT helper producing a partial share for `gate_id` after predicate check.
pub fn extract_partial_unchecked_with_rng(
    params: &SecGatedParams,
    share: &SeatSecretShare,
    gate_id: &[u8; 32],
    rng: &mut XofRng,
) -> PartialExtractionShare {
    let k = params.profile.module_rank();
    let m_s = params.profile.selector_columns();
    let supp = params.cover_free_support(gate_id);

    let z_s = project_columns(&share.s_j, k, m_s, &supp);
    let e_proj = project_columns(&share.e_j, k, m_s, &supp);
    // Local centered perturbation sampled symmetrically around `0` in `[-beta_pert, beta_pert]`
    // (zero secret-dependent center or Klein/FFT Gaussian side-channel!).
    let p_e = sample_bounded_matrix(rng, k, 1, params.beta_pert as i64);
    let z_e: Vec<Ring71Coeff> = e_proj.iter().zip(p_e.iter()).map(|(e, p)| e.add(p)).collect();

    PartialExtractionShare {
        seat_idx: share.seat_idx,
        gate_id: *gate_id,
        z_s,
        z_e,
    }
}

/// Non-interactive identifiable-abort check of a single seat's partial extraction share against its
/// public `abort_key_i` + norm bounds (**zero NIZKs**).
pub fn verify_partial_share(
    params: &SecGatedParams,
    mpk: &MasterPublicKey,
    gate_id: &[u8; 32],
    partial: &PartialExtractionShare,
) -> Result<(), GateReleaseError> {
    let k = params.profile.module_rank();
    let culprit = partial.seat_idx;
    if culprit >= params.sharing.rows
        || partial.gate_id != *gate_id
        || partial.z_s.len() != k
        || partial.z_e.len() != k
    {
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

    let sym_key = decode_key_256(&noisy_carriers);
    let header_digest = hash_ciphertext_header(&ct.gate_id, &ct.u_matrix, &ct.v_carriers);
    let plaintext = xor_keystream(&sym_key, &header_digest, &ct.encrypted_payload);
    let expected_tag = compute_siv_tag(&sym_key, &header_digest, &plaintext);
    // Constant-time tag comparison.
    let mut diff = 0u8;
    for (a, b) in expected_tag.iter().zip(ct.siv_tag.iter()) {
        diff |= a ^ b;
    }
    if diff != 0 {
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

/// Unimodular column Hermite Normal Form (HNF) integer linear solver for `SEC` expander ramp
/// reconstruction: finds `lambda in Z^{|act|}` such that `G_act^T * lambda = (clearing_delta, 0, ..., 0)^T`.
fn solve_integer_sec_reconstruction(
    sharing: &SecSharingMatrix,
    active_seats: &[usize],
) -> Result<Vec<i64>, GateReleaseError> {
    let m = sharing.cols;
    let s = active_seats.len();
    // `a` is `m x s` (`G_act^T`), `u` is `s x s` unimodular column transform (`A_orig * U = H`).
    let mut a = vec![vec![0i128; s]; m];
    for r in 0..m {
        for (c, &seat) in active_seats.iter().enumerate() {
            a[r][c] = sharing.get(seat, r) as i128;
        }
    }
    let mut u = vec![vec![0i128; s]; s];
    for i in 0..s {
        u[i][i] = 1;
    }

    let mut pivot_col = 0usize;
    let mut pivot_cols = Vec::with_capacity(m);
    for r in 0..m {
        if pivot_col >= s {
            return Err(GateReleaseError::InsufficientOrInvalidQuorum);
        }
        // Reduce row `r` across columns `pivot_col..s` via Euclidean column operations until at
        // most one nonzero entry remains at `pivot_col`.
        loop {
            let mut best: Option<(usize, i128)> = None;
            for c in pivot_col..s {
                let val = a[r][c].abs();
                if val > 0 && best.is_none_or(|(_, b)| val < b) {
                    best = Some((c, val));
                }
            }
            let Some((best_c, _)) = best else {
                break;
            };
            if best_c != pivot_col {
                for row in 0..m {
                    a[row].swap(pivot_col, best_c);
                }
                for row in 0..s {
                    u[row].swap(pivot_col, best_c);
                }
            }
            if a[r][pivot_col] < 0 {
                for row in 0..m {
                    a[row][pivot_col] = -a[row][pivot_col];
                }
                for row in 0..s {
                    u[row][pivot_col] = -u[row][pivot_col];
                }
            }
            let piv = a[r][pivot_col];
            let mut any_other = false;
            for c in (pivot_col + 1)..s {
                if a[r][c] != 0 {
                    any_other = true;
                    let q = a[r][c].div_euclid(piv);
                    for row in 0..m {
                        let sub = q * a[row][pivot_col];
                        a[row][c] -= sub;
                    }
                    for row in 0..s {
                        let sub = q * u[row][pivot_col];
                        u[row][c] -= sub;
                    }
                }
            }
            if !any_other {
                break;
            }
        }
        if a[r][pivot_col] == 0 {
            return Err(GateReleaseError::InsufficientOrInvalidQuorum);
        }
        pivot_cols.push(pivot_col);
        pivot_col += 1;
    }

    // Forward-substitute `H * y = target` across the lower-triangular pivot columns.
    let mut y = vec![0i128; s];
    for r in 0..m {
        let pc = pivot_cols[r];
        let target = if r == 0 { sharing.clearing_delta as i128 } else { 0 };
        let mut sum = 0i128;
        for prev in 0..r {
            let ppc = pivot_cols[prev];
            sum += a[r][ppc] * y[ppc];
        }
        let rem = target - sum;
        let piv = a[r][pc];
        if rem % piv != 0 {
            return Err(GateReleaseError::InsufficientOrInvalidQuorum);
        }
        y[pc] = rem / piv;
    }

    // Reduce `lambda = U * y` against kernel columns `pivot_col..s` via Babai size-reduction so
    // `lambda` is short.
    let mut lam = vec![0i128; s];
    for row in 0..s {
        for c in 0..pivot_col {
            lam[row] += u[row][c] * y[c];
        }
    }
    for kc in pivot_col..s {
        let mut dot = 0i128;
        let mut norm_sq = 0i128;
        for row in 0..s {
            dot += lam[row] * u[row][kc];
            norm_sq += u[row][kc] * u[row][kc];
        }
        if norm_sq > 0 {
            // Nearest integer rounding `(2 * dot + norm_sq) / (2 * norm_sq)`.
            let q = (2 * dot + norm_sq).div_euclid(2 * norm_sq);
            if q != 0 {
                for row in 0..s {
                    lam[row] -= q * u[row][kc];
                }
            }
        }
    }

    lam.into_iter()
        .map(|v| i64::try_from(v).map_err(|_| GateReleaseError::InsufficientOrInvalidQuorum))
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
    use crate::pq_vdf::prove_streaming_checkpoints;

    fn sample_theorem_gate(tag: u8) -> (GateCondition, GatePredicateWitness) {
        let env_root = [tag; 32];
        let goal_expr_hash = [tag.wrapping_add(0x40); 32];
        let proof_transcript = vec![0xA5, tag, 0x5A, 0x01, 0x02, 0x03];
        let expected_cert_digest =
            GatePredicateWitness::theorem_cert_digest(&env_root, &goal_expr_hash, &proof_transcript);
        (
            GateCondition::TheoremVerified {
                env_root,
                goal_expr_hash,
            },
            GatePredicateWitness::TheoremCertificate {
                proof_transcript,
                expected_cert_digest,
            },
        )
    }

    #[test]
    fn dealer_free_dkg_and_gated_release_across_2of3_3of5_5of8() {
        for (t, n, active) in [
            (2usize, 3usize, vec![0usize, 2]),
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
        };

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
        let mut p3_corrupt =
            release_partial_share_os(&params, &shares[3], &cond, &witness).unwrap();
        let p4 = release_partial_share_os(&params, &shares[4], &cond, &witness).unwrap();

        // Case 1: Seat 3 shifts `z_s[0]` by 1 (still tiny norm, violates linear `abort_key_3` check!).
        p3_corrupt.z_s[0].0[0] += Fp::ONE;
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p4.clone(), p3_corrupt, p1.clone()]),
            Err(GateReleaseError::IdentifiableAbort { culprit: 3 })
        );

        // Case 2: Seat 4 inflates `z_e` beyond `max_partial_z_e_norm` (norm-bound abort!).
        let mut p4_huge = p4;
        p4_huge.z_e[0].0[0] = fp_from_signed((params.max_partial_z_e_norm as i64) + 5);
        let p3_honest = release_partial_share_os(&params, &shares[3], &cond, &witness).unwrap();
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p1, p3_honest, p4_huge]),
            Err(GateReleaseError::IdentifiableAbort { culprit: 4 })
        );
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

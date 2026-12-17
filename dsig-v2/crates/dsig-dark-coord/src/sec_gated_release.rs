//! 100% Post-Quantum, Dealer-Free `(t, N)` Condition & Theorem-Gated Release (`SecGatedRelease`)
//! over Fixed-Degree Module-LWE (`Ring71 = Z_{p61}[X] / Phi_71(X)`).
//!
//! # Cryptographic Architecture
//!
//! 1. **Post-Quantum Module-Rank Scaling (`Ring71`, `d = 70`, `q = p61 = 2^61 - 2^54 + 1`):**
//!    Fixes the cyclotomic ring degree at `DEG71 = 70` and scales concrete security strictly via
//!    module rank `k` (`CompactEveryday` `k = 31`, `Standard128` `k = 43`), staying wholly outside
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
//!      `id = TurboSHAKE256("DRG/GATE/v2" || kind_tag || canonical_fields)` covering:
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
use std::collections::BTreeSet;
use std::sync::{Arc, Mutex, OnceLock};

use dregg_authmesh::ConsumedDischarges;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_field::transcript::{Transcript, WordChannel};
use dsig_lattice_pcs::jl::ceil_sqrt;
use dsig_lattice_pcs::lnp_lite::{
    LnpLiteCrs, LnpLiteProof, LnpLiteShape, LnpSegment, LnpStatement, prove_lnp_lite,
    verify_lnp_lite,
};
use dsig_lattice_pcs::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, centered_fp,
    fp_from_signed, sample_uniform71,
};
use dsig_realcrypto::mlkem1024::{
    self, CT_BYTES as MLKEM1024_CT_BYTES, EK_BYTES as MLKEM1024_EK_BYTES, MlKem1024DecapsKey,
};
use num_integer::Integer;

use crate::authmesh_gate::{
    Admitted, AuthmeshClaim, AuthmeshGate, AuthmeshRefusal, CallAuthenticator, MLDSA44_PK_LEN,
    ReleaseRequest, claim_action, keyring_of,
};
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
    /// A seat broadcast an authenticated but inconsistent or out-of-norm DKG share or commitment.
    InvalidDkgContribution { culprit: usize },
    /// A DKG broadcast or private package failed signature authentication (third-party tampering
    /// or replay — neutral error that never blames an honest dealer as `InvalidDkgContribution`).
    UnauthenticatedDkgMessage { claimed_seat: usize },
    /// Gating predicate certificate/witness failed cryptographic trust-anchor or VDF verification.
    PredicateUnsatisfied,
    /// A claim on an `Authmesh` gate was not admitted by this seat.
    Authmesh(AuthmeshRefusal),
    /// Distinct `gate_id` collided on selector support or exhausted cover-free column isolation.
    SelectorCollision,
    /// `DRGWIBE1` ciphertext failed pre-extraction `Π_wf` (`LNP-Lite` shortness / non-sparse `U`)
    /// verification before any seat computed `<s_j, U_hat> + p_dec`.
    CiphertextWellFormednessFailed,
    /// Seat rejected a replayed same-`U`, replayed claim nullifier, or cross-CRS share query.
    ReplayOrDuplicateQuery,
    /// Partial share failed per-seat post-quantum signature authentication (anti-framing guard:
    /// an unauthenticated message cannot blame `claimed_seat` as an `IdentifiableAbort` culprit).
    UnauthenticatedPartialShare { claimed_seat: usize },
    /// Authenticated seat signature verified, and linear `abort_key_i` or norm check pinpointed `culprit`.
    IdentifiableAbort { culprit: usize },
    /// Decryption failed key-committing AEAD tag check (wrong condition key or tampered payload).
    DecryptionFailed,
}

/// Future epistemic, computational, identity, policy, or temporal predicate to which payloads can
/// be encrypted completely offline and non-interactively.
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
    /// Pre-onboarding GitHub identity gate: a `pqtlsn` receipt, under the encryptor's seat pins and
    /// roots, of `GET /user` on `api.github.com` whose JSON `login` is `handle_lc`
    /// ([`GatePredicateWitness::PqtlsnGithubReceipt`]).
    PqtlsnGithubHandle {
        handle_lc: String,
        /// The `pqtlsn` notary seats: SHA3-256 of each seat's ML-DSA-87 key, in seat order.
        seat_pins: Vec<[u8; 32]>,
        /// DER roots the server's certificate chain must validate to at the statement's time.
        trust_anchors: Vec<Vec<u8>>,
    },
    /// Pre-onboarding WebPKI HTTPS origin gate: a `pqtlsn` receipt, under the encryptor's seat pins
    /// and roots, of `GET <well_known_path>` on `domain_lc` whose JSON `eph_root` names the
    /// claimant's one-time root, so the domain's operator stated it
    /// ([`GatePredicateWitness::PqtlsnDnsReceipt`]).
    PqtlsnDnsOrigin {
        domain_lc: String,
        /// The origin-form path the page is served at (for example `/.well-known/dregg-gate.json`).
        well_known_path: String,
        seat_pins: Vec<[u8; 32]>,
        trust_anchors: Vec<Vec<u8>>,
    },
    /// Pre-onboarding DKIM / JMAP email identity gate bound to `selector_domain_root`.
    DkimEmail {
        email_lc: String,
        selector_domain_root: [u8; 32],
    },
    /// `Authmesh` policy gate (`PanZk.Bushel.AuthmeshPolicyGate`): unlocks for a claimant who
    /// presents a grant from the pinned root key and acts for that root, on an object the gate's
    /// scope covers, for every required operation, at a seat whose era is at most `max_era`
    /// ([`AuthmeshGate::check`]). A gate requires at least one operation
    /// (`AuthmeshPolicyGate.RequiresOps`); one that requires none would admit a context whatever
    /// its root, and is not a condition.
    AuthmeshPolicy(AuthmeshGate),
}

impl GateCondition {
    /// Kind tag byte (`0x01` temporal, `0x02` `.zolean` theorem, `0x03` attested web fact,
    /// `0x04` `pqtlsn` GitHub handle, `0x05` `pqtlsn` DNS origin, `0x06` DKIM email,
    /// `0x07` `Authmesh` policy).
    pub const fn kind_tag(&self) -> u8 {
        match self {
            Self::TemporalEpoch { .. } => 0x01,
            Self::TheoremVerified { .. } => 0x02,
            Self::AttestedWebFact { .. } => 0x03,
            Self::PqtlsnGithubHandle { .. } => 0x04,
            Self::PqtlsnDnsOrigin { .. } => 0x05,
            Self::DkimEmail { .. } => 0x06,
            Self::AuthmeshPolicy(_) => 0x07,
        }
    }

    /// Whether blinded Witness-KEM extraction MUST verify that the witness states the claimant's
    /// one-time `eph_root`, which the attestation over an identity receipt covers. A claim on an
    /// `Authmesh` gate states none: the claimant's own tag covers the `eph_root` and ciphertext
    /// the seat is asked about ([`ReleaseRequest::BlindedShare`]).
    pub const fn requires_eph_root_binding(&self) -> bool {
        matches!(
            self,
            Self::PqtlsnGithubHandle { .. } | Self::PqtlsnDnsOrigin { .. } | Self::DkimEmail { .. }
        )
    }

    /// Validate canonical syntax of every [`GateCondition`] identically across encryption and
    /// extraction (`M-12`: prevents encrypting to an uppercase or malformed identity that can never
    /// be released).
    pub fn validate(&self) -> Result<(), GateReleaseError> {
        match self {
            Self::TemporalEpoch { epoch, .. } => {
                if *epoch == 0 {
                    return Err(GateReleaseError::InvalidParameters);
                }
            }
            Self::PqtlsnGithubHandle { handle_lc, seat_pins, trust_anchors } => {
                if !is_canonical_github_handle(handle_lc) || !is_pinned_notary(seat_pins, trust_anchors) {
                    return Err(GateReleaseError::InvalidParameters);
                }
            }
            Self::PqtlsnDnsOrigin { domain_lc, well_known_path, seat_pins, trust_anchors } => {
                if !is_canonical_dns_domain(domain_lc)
                    || !is_canonical_origin_path(well_known_path)
                    || !is_pinned_notary(seat_pins, trust_anchors)
                {
                    return Err(GateReleaseError::InvalidParameters);
                }
            }
            Self::DkimEmail { email_lc, .. } => {
                if !is_canonical_email(email_lc) {
                    return Err(GateReleaseError::InvalidParameters);
                }
            }
            Self::AuthmeshPolicy(gate) => {
                if !gate.policy().requires_ops() {
                    return Err(GateReleaseError::InvalidParameters);
                }
            }
            Self::TheoremVerified { .. } | Self::AttestedWebFact { .. } => {}
        }
        Ok(())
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
            Self::PqtlsnGithubHandle { handle_lc, seat_pins, trust_anchors } => {
                h.absorb(b"DRG/WIBE/ID/v2/pqtlsn-github");
                let norm = handle_lc.to_ascii_lowercase();
                h.absorb_u64(norm.len() as u64);
                h.absorb(norm.as_bytes());
                absorb_pinned_notary(&mut h, seat_pins, trust_anchors);
            }
            Self::PqtlsnDnsOrigin { domain_lc, well_known_path, seat_pins, trust_anchors } => {
                h.absorb(b"DRG/WIBE/ID/v2/pqtlsn-dns");
                let norm = domain_lc.to_ascii_lowercase();
                h.absorb_u64(norm.len() as u64);
                h.absorb(norm.as_bytes());
                h.absorb_u64(well_known_path.len() as u64);
                h.absorb(well_known_path.as_bytes());
                absorb_pinned_notary(&mut h, seat_pins, trust_anchors);
            }
            Self::DkimEmail {
                email_lc,
                selector_domain_root,
            } => {
                h.absorb(b"DRG/WIBE/ID/v1/dkim-email");
                let norm = email_lc.to_ascii_lowercase();
                h.absorb_u64(norm.len() as u64);
                h.absorb(norm.as_bytes());
                h.absorb(selector_domain_root);
            }
            Self::AuthmeshPolicy(gate) => {
                h.absorb(b"DRG/WIBE/ID/v2/authmesh-policy");
                h.absorb(&gate.bytes());
            }
        }
        h.digest32()
    }
}

/// Publicly verifiable certificate proving that a [`GateCondition`] has been satisfied, verified
/// against the encryptor-chosen trust anchor in [`GateCondition`] and [`SecGatedParams`] /
/// [`WitnessKemParams`].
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
    /// A `pqtlsn-receipt/6` of the claimant's `GET /user` on `api.github.com`. The statement's
    /// `context` is the claimant's one-time `eph_root`, so the seats signed it.
    PqtlsnGithubReceipt {
        receipt: Vec<u8>,
        eph_root: [u8; 32],
    },
    /// A `pqtlsn-receipt/6` of `GET <well_known_path>` on the domain, whose JSON `eph_root` (64
    /// lowercase hex) is the claimant's one-time `eph_root`, as is the statement's `context`.
    PqtlsnDnsReceipt {
        receipt: Vec<u8>,
        eph_root: [u8; 32],
    },
    /// DKIM / JMAP email ownership receipt binding `email_lc` and the claimant's one-time `eph_root`.
    DkimEmailReceipt {
        email_lc: String,
        dkim_header_bytes: Vec<u8>,
        eph_root: [u8; 32],
        dkim_attestation: Option<(PqPublicKey, PqSignature)>,
    },
    /// A presented `Authmesh` grant: a chain of delegation links from the gate's root to the
    /// claimant, each tagged with `ML-DSA-44` by the holder before it, the discharges of its
    /// caveats, and the claimant's tag over what it asks the seat for
    /// ([`AuthmeshGate::signing_message`]).
    ///
    /// `keys` are the verifying keys of the principals whose tags the seat checks (the root,
    /// each holder on the chain, the verifier of each discharge), in any order. A key stands for
    /// the principal its bytes name, and the root's must be the one the gate pins. The witness
    /// states no era and no `eph_root`: the seat supplies both.
    AuthmeshPresentation {
        keys: Vec<[u8; MLDSA44_PK_LEN]>,
        claim: AuthmeshClaim<core::convert::Infallible>,
    },
}

fn is_canonical_lower_ascii_nonempty(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 253
        && s.bytes()
            .all(|b| b.is_ascii_graphic() && !b.is_ascii_uppercase())
}

fn is_canonical_github_handle(s: &str) -> bool {
    is_canonical_lower_ascii_nonempty(s)
        && s.len() <= 64
        && !s.starts_with('-')
        && !s.ends_with('-')
        && s.bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-' || b == b'_')
}

fn is_canonical_dns_domain(s: &str) -> bool {
    if !is_canonical_lower_ascii_nonempty(s) || s.starts_with('.') || s.ends_with('.') {
        return false;
    }
    let mut labels = 0usize;
    for label in s.split('.') {
        if label.is_empty()
            || label.len() > 63
            || label.starts_with('-')
            || label.ends_with('-')
            || !label
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        {
            return false;
        }
        labels += 1;
    }
    labels >= 2
}

fn is_canonical_email(s: &str) -> bool {
    if !is_canonical_lower_ascii_nonempty(s) {
        return false;
    }
    let Some((local, domain)) = s.split_once('@') else {
        return false;
    };
    !local.is_empty()
        && local.len() <= 64
        && !domain.contains('@')
        && local.bytes().all(|b| {
            b.is_ascii_lowercase()
                || b.is_ascii_digit()
                || matches!(b, b'.' | b'_' | b'-' | b'+')
        })
        && is_canonical_dns_domain(domain)
}

/// An origin-form path a gate's page is fetched at: `/` then visible ASCII, at most 256 bytes.
fn is_canonical_origin_path(s: &str) -> bool {
    s.starts_with('/') && s.len() <= 256 && s.bytes().all(|b| b.is_ascii_graphic())
}

/// A pinned `pqtlsn` notary: 1 to `MAX_SEATS` seat pins and at least one trust anchor.
fn is_pinned_notary(seat_pins: &[[u8; 32]], trust_anchors: &[Vec<u8>]) -> bool {
    !seat_pins.is_empty()
        && seat_pins.len() <= usize::from(panzk_zktls::pqtlsn_receipt::pqtlsn_wire::statement::MAX_SEATS)
        && !trust_anchors.is_empty()
        && trust_anchors.iter().all(|a| !a.is_empty())
}

fn absorb_pinned_notary(h: &mut TurboShake256, seat_pins: &[[u8; 32]], trust_anchors: &[Vec<u8>]) {
    h.absorb_u64(seat_pins.len() as u64);
    for pin in seat_pins {
        h.absorb(pin);
    }
    h.absorb_u64(trust_anchors.len() as u64);
    for anchor in trust_anchors {
        h.absorb_u64(anchor.len() as u64);
        h.absorb(anchor);
    }
}

/// Read a gate's `pqtlsn` receipt: it verifies under `seat_pins`, its chain validates to one of
/// `trust_anchors` at the statement's time, its server is `server`, its one request opens with the
/// public `request_line`, its statement's `context` (the 32 bytes the session signs for its
/// caller) is the claimant's `eph_root`, and its response is one HTTP/1.1 `200 OK` with a JSON
/// body. The response is read from the plaintext opened under the disclosed `SATS_0`; that
/// disclosure is temporary: the witnessed-call proof replaces it.
/// What names a `pqtlsn` receipt's session for replay: Keccak-256 of its signed message (the
/// statement and its preimage), which re-serializing the receipt or dropping a signature does not
/// change; the receipt's bytes when they do not parse (such a receipt never verifies).
fn receipt_session_digest(receipt: &[u8]) -> [u8; 32] {
    match panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt::from_bytes(receipt) {
        Ok(r) => panzk_zktls::pqtlsn_receipt::statement_digest(&r.signed_message),
        Err(_) => panzk_zktls::pqtlsn_receipt::statement_digest(receipt),
    }
}

fn read_gate_receipt(
    receipt: &[u8],
    seat_pins: &[[u8; 32]],
    trust_anchors: &[Vec<u8>],
    server: &str,
    request_line: &[u8],
    eph_root: &[u8; 32],
) -> Option<panzk_zktls::pqtlsn_https::NotarizedJsonCall> {
    let call = panzk_zktls::pqtlsn_https::NotarizedJsonCall::read(receipt, seat_pins, trust_anchors, request_line).ok()?;
    (call.verified.server_name.eq_ignore_ascii_case(server.as_bytes()) && call.verified.statement.core.context == *eph_root)
        .then_some(call)
}

impl GatePredicateWitness {
    /// Return the claimant's `eph_root` bound inside this witness, if any.
    pub const fn bound_eph_root(&self) -> Option<[u8; 32]> {
        match self {
            Self::PqtlsnGithubReceipt { eph_root, .. }
            | Self::PqtlsnDnsReceipt { eph_root, .. }
            | Self::DkimEmailReceipt { eph_root, .. } => Some(*eph_root),
            Self::TheoremCertificate { .. }
            | Self::WebFactAttestation { .. }
            | Self::TemporalVdfProof { .. }
            | Self::AuthmeshPresentation { .. } => None,
        }
    }

    /// Canonical 32-byte claim nullifier digest uniquely identifying this witness presentation
    /// (`H-03` per-seat witness/receipt replay prevention).
    pub fn claim_nullifier(&self, condition: &GateCondition, eph_root: &[u8; 32]) -> [u8; 32] {
        let mut h = claim_nullifier_hasher(&condition.gate_id(), eph_root);
        match self {
            Self::TheoremCertificate { proof_transcript, .. } => {
                h.absorb(&[0x01]);
                h.absorb_u64(proof_transcript.len() as u64);
                h.absorb(proof_transcript);
            }
            Self::WebFactAttestation { attestation_payload, .. } => {
                h.absorb(&[0x02]);
                h.absorb_u64(attestation_payload.len() as u64);
                h.absorb(attestation_payload);
            }
            Self::TemporalVdfProof { vdf_proof } => {
                h.absorb(&[0x03]);
                h.absorb(&vdf_proof.input);
                h.absorb_u64(vdf_proof.total_steps);
                h.absorb(&vdf_proof.output);
            }
            Self::PqtlsnGithubReceipt { receipt, eph_root: r } => {
                h.absorb(&[0x04]);
                h.absorb(r);
                h.absorb(&receipt_session_digest(receipt));
            }
            Self::PqtlsnDnsReceipt { receipt, eph_root: r } => {
                h.absorb(&[0x05]);
                h.absorb(r);
                h.absorb(&receipt_session_digest(receipt));
            }
            Self::DkimEmailReceipt { email_lc, dkim_header_bytes, eph_root: r, .. } => {
                h.absorb(&[0x06]);
                h.absorb_u64(email_lc.len() as u64);
                h.absorb(email_lc.as_bytes());
                h.absorb(r);
                h.absorb_u64(dkim_header_bytes.len() as u64);
                h.absorb(dkim_header_bytes);
            }
            Self::AuthmeshPresentation { claim, .. } => absorb_authmesh_claim(&mut h, claim),
        }
        h.digest32()
    }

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

    /// Compute canonical DKIM email witness digest bound to `(selector_domain_root, email_lc, eph_root, dkim_header_bytes)`.
    pub fn dkim_receipt_digest(
        selector_domain_root: &[u8; 32],
        email_lc: &str,
        eph_root: &[u8; 32],
        dkim_header_bytes: &[u8],
    ) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/WIBE/DKIM-WIT/v1");
        h.absorb(selector_domain_root);
        h.absorb_u64(email_lc.len() as u64);
        h.absorb(email_lc.as_bytes());
        h.absorb(eph_root);
        h.absorb_u64(dkim_header_bytes.len() as u64);
        h.absorb(dkim_header_bytes);
        h.digest32()
    }

    /// What `seat` makes of this witness for `condition` and `request`: `Ok(None)` for a witness
    /// that satisfies a condition with nothing to consume, `Ok(Some(_))` for an admitted claim
    /// on an `Authmesh` gate, whose one-shot discharges the seat consumes when it releases.
    fn check(
        &self,
        seat: SeatView<'_>,
        condition: &GateCondition,
        request: ReleaseRequest<'_>,
    ) -> Result<Option<Admitted>, GateReleaseError> {
        if condition.validate().is_err() {
            return Err(GateReleaseError::PredicateUnsatisfied);
        }
        if let Some(verifier) = seat.predicate_verifier
            && !verifier(condition, self)
        {
            return Err(GateReleaseError::PredicateUnsatisfied);
        }
        if let ReleaseRequest::BlindedShare { eph_root, .. } = request
            && condition.requires_eph_root_binding()
            && self.bound_eph_root() != Some(*eph_root)
        {
            return Err(GateReleaseError::PredicateUnsatisfied);
        }
        if let (GateCondition::AuthmeshPolicy(gate), Self::AuthmeshPresentation { keys, claim }) =
            (condition, self)
        {
            let era = seat.era.ok_or(AuthmeshRefusal::NoEra)?;
            let ring = keyring_of(keys).ok_or(AuthmeshRefusal::KeyIndexShared)?;
            let action = claim_action(&condition.gate_id(), request);
            return Ok(Some(gate.check(&ring, claim, action, era, seat.consumed)?));
        }
        if self.satisfies_stateless(seat.max_temporal_vdf_steps, condition) {
            Ok(None)
        } else {
            Err(GateReleaseError::PredicateUnsatisfied)
        }
    }

    /// The conditions decided by the witness and the condition alone.
    fn satisfies_stateless(&self, max_temporal_vdf_steps: u64, condition: &GateCondition) -> bool {
        let check_anchor = |digest: [u8; 32],
                            anchor: &[u8; 32],
                            att: &Option<(PqPublicKey, PqSignature)>|
         -> bool {
            match att {
                Some((pk, sig)) => Self::vk_anchor_digest(pk) == *anchor && pq_verify(pk, &digest, sig),
                None => digest == *anchor,
            }
        };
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
                check_anchor(digest, required_vk_or_cert_anchor, kernel_attestation)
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
                check_anchor(digest, required_notary_anchor, notary_attestation)
            }
            (
                GateCondition::TemporalEpoch { beacon_scope, epoch },
                Self::TemporalVdfProof { vdf_proof },
            ) => {
                *epoch > 0
                    && *epoch <= max_temporal_vdf_steps
                    && vdf_proof.input == *beacon_scope
                    && vdf_proof.total_steps == *epoch
                    && verify_parallel_with_limit(
                        vdf_proof,
                        b"DRG/GATE/TEMPORAL-VDF/v1",
                        max_temporal_vdf_steps,
                    )
                    .is_ok()
            }
            (
                GateCondition::PqtlsnGithubHandle { handle_lc, seat_pins, trust_anchors },
                Self::PqtlsnGithubReceipt { receipt, eph_root },
            ) => {
                if !is_canonical_github_handle(handle_lc) || *eph_root == [0u8; 32] {
                    return false;
                }
                let Some(call) =
                    read_gate_receipt(receipt, seat_pins, trust_anchors, "api.github.com", b"GET /user HTTP/1.1\r\n", eph_root)
                else {
                    return false;
                };
                call.json_str("login").is_ok_and(|login| login.to_ascii_lowercase() == *handle_lc)
            }
            (
                GateCondition::PqtlsnDnsOrigin { domain_lc, well_known_path, seat_pins, trust_anchors },
                Self::PqtlsnDnsReceipt { receipt, eph_root },
            ) => {
                if !is_canonical_dns_domain(domain_lc) || !is_canonical_origin_path(well_known_path) || *eph_root == [0u8; 32] {
                    return false;
                }
                let request_line = format!("GET {well_known_path} HTTP/1.1\r\n");
                let Some(call) =
                    read_gate_receipt(receipt, seat_pins, trust_anchors, domain_lc, request_line.as_bytes(), eph_root)
                else {
                    return false;
                };
                let stated: String = eph_root.iter().map(|b| format!("{b:02x}")).collect();
                call.json_str("eph_root").is_ok_and(|s| s == stated)
            }
            (
                GateCondition::DkimEmail {
                    email_lc,
                    selector_domain_root,
                },
                Self::DkimEmailReceipt {
                    email_lc: wit_email,
                    dkim_header_bytes,
                    eph_root,
                    dkim_attestation,
                },
            ) => {
                if !is_canonical_lower_ascii_nonempty(email_lc)
                    || !email_lc.contains('@')
                    || wit_email != email_lc
                    || dkim_header_bytes.is_empty()
                    || *eph_root == [0u8; 32]
                {
                    return false;
                }
                let digest = Self::dkim_receipt_digest(
                    selector_domain_root,
                    wit_email,
                    eph_root,
                    dkim_header_bytes,
                );
                check_anchor(digest, selector_domain_root, dkim_attestation)
            }
            _ => false,
        }
    }

    /// Whether a seat with `params` that has consumed no discharge would release the condition
    /// key of `condition` for this witness (checking any registered `params.predicate_verifier`
    /// callback, the encryptor-pinned anchor / VDF cap, and an `Authmesh` claim at `params.era`).
    pub fn verify_for(&self, params: &SecGatedParams, condition: &GateCondition) -> bool {
        self.check(
            params.seat_view(&ConsumedDischarges::default()),
            condition,
            ReleaseRequest::ConditionKey,
        )
        .is_ok()
    }
}

/// What a seat brings to checking a witness.
#[derive(Clone, Copy)]
struct SeatView<'a> {
    max_temporal_vdf_steps: u64,
    predicate_verifier: Option<&'a GatePredicateVerifierFn>,
    /// The seat's current era. An `Authmesh` claim is checked at it, never at an era the claim
    /// states.
    era: Option<u64>,
    /// The one-shot discharges this seat has consumed.
    consumed: &'a ConsumedDischarges,
}

impl From<AuthmeshRefusal> for GateReleaseError {
    fn from(refusal: AuthmeshRefusal) -> Self {
        Self::Authmesh(refusal)
    }
}

/// The hasher of a claim nullifier, with the gate and the claimant's `eph_root` absorbed.
fn claim_nullifier_hasher(gate_id: &[u8; 32], eph_root: &[u8; 32]) -> TurboShake256 {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/WIBE1/CLAIM-NF/v1");
    h.absorb(gate_id);
    h.absorb(eph_root);
    h
}

fn absorb_authmesh_claim<P>(h: &mut TurboShake256, claim: &AuthmeshClaim<P>) {
    h.absorb(&[0x07]);
    h.absorb(&claim.nullifier_bytes());
}

/// Check a claim on an `Authmesh` gate with the seat's own authenticator, for the entry points
/// that take one. A seat with a predicate hook releases only through witnesses the hook sees.
fn check_presented<A: CallAuthenticator>(
    seat: SeatView<'_>,
    gate: &AuthmeshGate,
    gate_id: &[u8; 32],
    auth: &A,
    claim: &AuthmeshClaim<A::Folded>,
    request: ReleaseRequest<'_>,
) -> Result<Admitted, AuthmeshRefusal> {
    if seat.predicate_verifier.is_some() {
        return Err(AuthmeshRefusal::HookNotConsulted);
    }
    let era = seat.era.ok_or(AuthmeshRefusal::NoEra)?;
    gate.check(auth, claim, claim_action(gate_id, request), era, seat.consumed)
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
                // Compute the mathematically minimal integer clearing scalar across all `t`-subsets
                // (`binom(N, t) <= 252` for `N <= 10`) using centered points `{1, -1, 2, -2, ...}`.
                let clearing_delta = minimal_vandermonde_clearing_delta(num_seats, threshold)?;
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
    /// Canonical ceremony digest binding `(crs_seed, profile, sharing)` against cross-ceremony replay (`H-01`).
    pub ceremony_id: [u8; 32],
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
    /// The seat's current era, at which it checks claims on `Authmesh` gates. A seat without
    /// one admits no such claim.
    pub era: Option<u64>,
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
            .field("era", &self.era)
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
        let ceremony_id = compute_ceremony_id(b"DRG/SEC-GATE/CEREMONY/v1", profile, &crs_seed, &sharing);

        Ok(Self {
            profile,
            crs_seed,
            ceremony_id,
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
            era: None,
        })
    }

    /// Attach a custom deterministic kernel / notary predicate verifier callback.
    pub fn with_predicate_verifier(mut self, verifier: GatePredicateVerifierFn) -> Self {
        self.predicate_verifier = Some(verifier);
        self
    }

    /// Set the seat's current era.
    pub fn with_era(mut self, era: u64) -> Self {
        self.era = Some(era);
        self
    }

    fn seat_view<'a>(&'a self, consumed: &'a ConsumedDischarges) -> SeatView<'a> {
        SeatView {
            max_temporal_vdf_steps: self.max_temporal_vdf_steps,
            predicate_verifier: self.predicate_verifier.as_ref(),
            era: self.era,
            consumed,
        }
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
    pub ceremony_id: [u8; 32],
    pub seat_idx: usize,
    /// `k x m_s` row-major Module-LWE public matrix `B_i`.
    pub b_i: Vec<Ring71Coeff>,
    /// `(cols - 1)` matrices, each `k x m_s` row-major, committing the `SEC` randomness rows.
    pub row_commitments: Vec<Vec<Ring71Coeff>>,
    /// Per-seat post-quantum public key authenticating DKG & `PartialExtractionShare` broadcasts.
    pub auth_pk: PqPublicKey,
    /// Full-contribution post-quantum signature over `(ceremony_id, crs_seed, seat_idx, b_i, row_commitments, auth_pk)` (`H-01`).
    pub auth_pop_sig: PqSignature,
}

/// Private bounded-norm DKG share sent from `from_seat` to `to_seat` (redacted in `Debug` and
/// zeroized on `Drop`).
#[derive(Clone)]
pub struct SeatDkgPrivatePackage {
    pub ceremony_id: [u8; 32],
    pub from_seat: usize,
    pub to_seat: usize,
    /// `k x m_s` short secret share `g_{to} * S_{from} + sum_{r>0} G_{to, r} * R_{S, r}^{(from)}`.
    pub s_share: Vec<Ring71Coeff>,
    /// `k x m_s` short error share `g_{to} * E_{from} + sum_{r>0} G_{to, r} * R_{E, r}^{(from)}`.
    pub e_share: Vec<Ring71Coeff>,
    /// Post-quantum signature by `from_seat`'s `auth_sk` authenticating this package (`H-01`).
    pub package_sig: PqSignature,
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

/// What a `SecGatedRelease` seat has released and consumed.
#[derive(Clone, Default)]
struct SeatReleaseState {
    /// `(gate_id, support)` released by this seat (`H1` collision & isolation guard).
    released_gates: Vec<([u8; 32], Vec<usize>)>,
    /// One-shot discharges consumed by admitted claims on `Authmesh` gates.
    consumed_discharges: ConsumedDischarges,
}

/// Aggregated long-term secret share held by seat `seat_idx` after dealer-free `(t, N)` DKG
/// (secrets redacted in `Debug` and zeroized on `Drop`; tracks released selector supports `H1`).
pub struct SeatSecretShare {
    pub seat_idx: usize,
    /// Bound CRS seed, ceremony ID, and profile preventing cross-CRS share reuse (`H-04`).
    pub crs_seed: [u8; 32],
    pub ceremony_id: [u8; 32],
    pub profile: SecGatedProfile,
    /// Aggregated `k x m_s` short share `S^{(j)}`.
    pub s_j: Vec<Ring71Coeff>,
    /// Aggregated `k x m_s` short share `E^{(j)}`.
    pub e_j: Vec<Ring71Coeff>,
    /// Per-seat post-quantum signing key authenticating outgoing partial release shares (`M2`).
    auth_sk: PqSecretKey,
    release_state: Mutex<SeatReleaseState>,
}

impl Clone for SeatSecretShare {
    fn clone(&self) -> Self {
        let snap = self.release_state.lock().map(|g| g.clone()).unwrap_or_default();
        Self {
            seat_idx: self.seat_idx,
            crs_seed: self.crs_seed,
            ceremony_id: self.ceremony_id,
            profile: self.profile,
            s_j: self.s_j.clone(),
            e_j: self.e_j.clone(),
            auth_sk: self.auth_sk.clone(),
            release_state: Mutex::new(snap),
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
    /// The one-shot discharges this seat has consumed.
    fn consumed_discharges(&self) -> Result<ConsumedDischarges, GateReleaseError> {
        let guard = self.release_state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(guard.consumed_discharges.clone())
    }

    /// Record the release of `gate_id` on support `supp`, refusing a selector collision, and
    /// consume the one-shot discharges of the admitted `Authmesh` claim it is released for. A
    /// refused release consumes nothing.
    fn check_and_record_support(
        &self,
        gate_id: &[u8; 32],
        supp: &[usize],
        admitted: Option<&Admitted>,
    ) -> Result<(), GateReleaseError> {
        let mut guard = self
            .release_state
            .lock()
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        let gates = &guard.released_gates;
        let released_before = match gates.iter().find(|(id, _)| id == gate_id) {
            Some((_, prev_supp)) if prev_supp.as_slice() == supp => true,
            Some(_) => return Err(GateReleaseError::SelectorCollision),
            None => false,
        };
        if !released_before {
            if gates.iter().any(|(_, prev_supp)| prev_supp.as_slice() == supp) {
                return Err(GateReleaseError::SelectorCollision);
            }
            if !gates.is_empty()
                && supp
                    .iter()
                    .all(|col| gates.iter().any(|(_, prev)| prev.binary_search(col).is_ok()))
            {
                return Err(GateReleaseError::SelectorCollision);
            }
        }
        if let Some(admitted) = admitted
            && !admitted.consume(&mut guard.consumed_discharges)
        {
            return Err(AuthmeshRefusal::DischargeConsumed.into());
        }
        if !released_before {
            guard.released_gates.push((*gate_id, supp.to_vec()));
        }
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
    let bcast_digest = dkg_broadcast_auth_digest(
        &params.ceremony_id,
        &params.crs_seed,
        seat_idx,
        &b_i,
        &row_commitments,
        &auth_pk,
    );
    let auth_pop_sig = pq_sign_with_rng(&auth_sk, &bcast_digest, rng)
        .map_err(|_| GateReleaseError::InvalidParameters)?;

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
        let pkg_digest = dkg_package_auth_digest(
            &params.ceremony_id,
            &params.crs_seed,
            seat_idx,
            to_seat,
            &bcast_digest,
            &s_share,
            &e_share,
        );
        let package_sig = pq_sign_with_rng(&auth_sk, &pkg_digest, rng)
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        packages.push(SeatDkgPrivatePackage {
            ceremony_id: params.ceremony_id,
            from_seat: seat_idx,
            to_seat,
            s_share,
            e_share,
            package_sig,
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
            ceremony_id: params.ceremony_id,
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
        if b.ceremony_id != params.ceremony_id
            || b.seat_idx != idx
            || b.b_i.len() != mat_len
            || b.row_commitments.len() != cols - 1
            || b.row_commitments.iter().any(|c| c.len() != mat_len)
        {
            return Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: idx });
        }
        let bcast_digest = dkg_broadcast_auth_digest(
            &params.ceremony_id,
            &params.crs_seed,
            idx,
            &b.b_i,
            &b.row_commitments,
            &b.auth_pk,
        );
        if !pq_verify(&b.auth_pk, &bcast_digest, &b.auth_pop_sig) {
            return Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: idx });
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
        let b = &broadcasts[from_idx];
        if b.ceremony_id != params.ceremony_id
            || b.seat_idx != from_idx
            || b.b_i.len() != mat_len
            || b.row_commitments.len() != cols - 1
            || b.row_commitments.iter().any(|c| c.len() != mat_len)
        {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        let bcast_digest = dkg_broadcast_auth_digest(
            &params.ceremony_id,
            &params.crs_seed,
            from_idx,
            &b.b_i,
            &b.row_commitments,
            &b.auth_pk,
        );
        if !pq_verify(&b.auth_pk, &bcast_digest, &b.auth_pop_sig) {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        if pkg.ceremony_id != params.ceremony_id
            || pkg.from_seat != from_idx
            || pkg.to_seat != seat_idx
            || pkg.s_share.len() != mat_len
            || pkg.e_share.len() != mat_len
        {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        let pkg_digest = dkg_package_auth_digest(
            &params.ceremony_id,
            &params.crs_seed,
            from_idx,
            seat_idx,
            &bcast_digest,
            &pkg.s_share,
            &pkg.e_share,
        );
        if !pq_verify(&b.auth_pk, &pkg_digest, &pkg.package_sig) {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        if matrix_norm_inf(&pkg.s_share) > params.max_single_deal_norm
            || matrix_norm_inf(&pkg.e_share) > params.max_single_deal_norm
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
        crs_seed: params.crs_seed,
        ceremony_id: params.ceremony_id,
        profile: params.profile,
        s_j,
        e_j,
        auth_sk,
        release_state: Mutex::new(SeatReleaseState::default()),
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
    condition.validate()?;
    let k = params.profile.module_rank();
    let m_s = params.profile.selector_columns();
    if mpk.b_master.len() != k * m_s {
        return Err(GateReleaseError::InvalidParameters);
    }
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
    let siv_tag = compute_siv_tag(&sym_key, &header_digest, payload);
    let encrypted_payload = xor_keystream(&sym_key, &header_digest, &siv_tag, payload);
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
    let admitted = witness.check(
        params.seat_view(&share.consumed_discharges()?),
        condition,
        ReleaseRequest::ConditionKey,
    )?;
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    extract_partial_checked_with_rng(params, share, &condition.gate_id(), admitted.as_ref(), &mut rng)
}

/// [`extract_partial_gated_os`] for a claim on an `Authmesh` gate checked with the seat's own
/// authenticator `auth`, which must hold the gate's root key ([`CallAuthenticator::key_commit`]).
/// A seat takes a folded presentation ([`dregg_authmesh::CallAuthority::Folded`]) this way. The
/// claimant tags [`AuthmeshGate::signing_message`] for [`ReleaseRequest::ConditionKey`].
pub fn extract_partial_presented_os<A: CallAuthenticator>(
    params: &SecGatedParams,
    share: &SeatSecretShare,
    gate: &AuthmeshGate,
    auth: &A,
    claim: &AuthmeshClaim<A::Folded>,
) -> Result<PartialExtractionShare, GateReleaseError> {
    let gate_id = GateCondition::AuthmeshPolicy(*gate).gate_id();
    let admitted = check_presented(
        params.seat_view(&share.consumed_discharges()?),
        gate,
        &gate_id,
        auth,
        claim,
        ReleaseRequest::ConditionKey,
    )?;
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    extract_partial_checked_with_rng(params, share, &gate_id, Some(&admitted), &mut rng)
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
    admitted: Option<&Admitted>,
    rng: &mut XofRng,
) -> Result<PartialExtractionShare, GateReleaseError> {
    if share.crs_seed != params.crs_seed
        || share.ceremony_id != params.ceremony_id
        || share.profile != params.profile
    {
        return Err(GateReleaseError::ReplayOrDuplicateQuery);
    }
    let k = params.profile.module_rank();
    let m_s = params.profile.selector_columns();
    if share.s_j.len() != k * m_s || share.e_j.len() != k * m_s {
        return Err(GateReleaseError::InvalidParameters);
    }
    let supp = params.cover_free_support(gate_id);
    share.check_and_record_support(gate_id, &supp, admitted)?;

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
        || mpk.abort_keys[culprit].len() != k * params.profile.selector_columns()
    {
        return Err(GateReleaseError::InsufficientOrInvalidQuorum);
    }
    // M-09: reject malformed shapes neutrally BEFORE expensive hashing and PQ verification.
    if partial.z_s.len() != k || partial.z_e.len() != k {
        return Err(GateReleaseError::InvalidParameters);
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
    if partial.gate_id != *gate_id {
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
    let mut plaintext = xor_keystream(&sym_key, &header_digest, &ct.siv_tag, &ct.encrypted_payload);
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

fn minimal_vandermonde_clearing_delta(
    num_seats: usize,
    threshold: usize,
) -> Result<i64, GateReleaseError> {
    let mut lcm_acc = 1i128;
    let mut subset: Vec<usize> = (0..threshold).collect();
    loop {
        let xs: Vec<i128> = subset
            .iter()
            .map(|&j| centered_eval_point(j) as i128)
            .collect();
        for u in 0..threshold {
            let mut num = 1i128;
            let mut den = 1i128;
            for v in 0..threshold {
                if v != u {
                    num = num
                        .checked_mul(xs[v])
                        .ok_or(GateReleaseError::InvalidParameters)?;
                    den = den
                        .checked_mul(xs[v] - xs[u])
                        .ok_or(GateReleaseError::InvalidParameters)?;
                }
            }
            let den_abs = den.abs();
            if den_abs == 0 {
                return Err(GateReleaseError::InvalidParameters);
            }
            let g = num.abs().gcd(&den_abs);
            let reduced_den = den_abs / g;
            lcm_acc = lcm_acc.lcm(&reduced_den);
        }
        if !next_combination(&mut subset, num_seats) {
            break;
        }
    }
    i64::try_from(lcm_acc).map_err(|_| GateReleaseError::InvalidParameters)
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

fn compute_ceremony_id(
    domain: &[u8],
    profile: SecGatedProfile,
    crs_seed: &[u8; 32],
    sharing: &SecSharingMatrix,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(domain);
    h.absorb(&[match profile {
        SecGatedProfile::Standard128 => 1,
        SecGatedProfile::CompactEveryday => 2,
    }]);
    h.absorb(crs_seed);
    h.absorb_u32(sharing.rows as u32);
    h.absorb_u32(sharing.cols as u32);
    h.absorb_u64(sharing.clearing_delta as u64);
    for &entry in &sharing.entries {
        h.absorb_u64(entry as u64);
    }
    h.digest32()
}

fn dkg_broadcast_auth_digest(
    ceremony_id: &[u8; 32],
    crs_seed: &[u8; 32],
    seat_idx: usize,
    b_i: &[Ring71Coeff],
    row_commitments: &[Vec<Ring71Coeff>],
    auth_pk: &PqPublicKey,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-BCAST-AUTH/v2");
    h.absorb(ceremony_id);
    h.absorb(crs_seed);
    h.absorb_u64(seat_idx as u64);
    h.absorb(&GatePredicateWitness::vk_anchor_digest(auth_pk));
    h.absorb_u32(b_i.len() as u32);
    for r in b_i {
        h.absorb(&r.to_wire_bytes());
    }
    h.absorb_u32(row_commitments.len() as u32);
    for row in row_commitments {
        h.absorb_u32(row.len() as u32);
        for r in row {
            h.absorb(&r.to_wire_bytes());
        }
    }
    h.digest32()
}

fn dkg_package_auth_digest(
    ceremony_id: &[u8; 32],
    crs_seed: &[u8; 32],
    from_seat: usize,
    to_seat: usize,
    broadcast_digest: &[u8; 32],
    s_share: &[Ring71Coeff],
    e_share: &[Ring71Coeff],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-PKG-AUTH/v2");
    h.absorb(ceremony_id);
    h.absorb(crs_seed);
    h.absorb_u64(from_seat as u64);
    h.absorb_u64(to_seat as u64);
    h.absorb(broadcast_digest);
    h.absorb_u32(s_share.len() as u32);
    for r in s_share {
        h.absorb(&r.to_wire_bytes());
    }
    h.absorb_u32(e_share.len() as u32);
    for r in e_share {
        h.absorb(&r.to_wire_bytes());
    }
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

fn xor_keystream(
    sym_key: &[u8; 32],
    header_digest: &[u8; 32],
    siv_tag: &[u8; 32],
    data: &[u8],
) -> Vec<u8> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/SEC-GATE/SIV-STREAM/v2");
    xof.absorb(sym_key);
    xof.absorb(header_digest);
    xof.absorb(siv_tag);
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

// ===============================================================================================
// Unbounded-User (`Q = inf`) `(t, N)` Threshold Blind Witness-KEM (`DRGWIBE1`)
// ===============================================================================================
//
// Switches from bounded `m_s = 256` noise-free column projection (`Q <= 25`, public key release)
// to 1-column Dual-Regev smudged partial decryption (`d^{(i)} = <s^{(i)}, U_hat> + p_dec^{(i)}`,
// `534 B` raw) wrapped under per-seat one-time FIPS 203 `ML-KEM-1024` ephemeral keys (`eph_root`):
// - `Q = inf` unbounded onboarding claims with zero `SelectorCollision` or Sybil matrix inversion;
// - 1-column `WitnessKemMasterPk` (`22,984 B` core wire for `Standard128` `k = 43`, `256x` smaller);
// - 1-carrier 4 bits/coeff + `Compress(48, 10)` `WitnessKemCiphertext` (`18,212 B` header);
// - `0` bits of payload leaked to observers or `< t` seats;
// - Self-proving `64 B` `seed_i` court slashing (`verify_eph_seed_fault_slash`) in `0` NIZKs that
//   exposes `0` honest seats and can never frame an honest seat.

/// Wire magic for serialized `DRGWIBE1` threshold blind Witness-KEM ciphertexts (`8 B`).
pub const DRGWIBE1_MAGIC: &[u8; 8] = b"DRGWIBE1";
/// Bit width `d_u = 48` for `Ring71` compressed `U` (`43 * 70 * 6 = 18,060 B` for `Standard128`).
pub const WIBE_COMPRESS_DU_BITS: u32 = 48;
/// Bit width `d_v = 10` for `Ring71` compressed single key-carrier `v` (`ceil(70 * 10 / 8) = 88 B`).
pub const WIBE_COMPRESS_DV_BITS: u32 = 10;
/// Exact compressed `v` carrier wire size in bytes (`ceil(70 * 10 / 8) = 88 B`).
pub const WIBE_V_COMPRESSED_BYTES: usize = (DEG71 * WIBE_COMPRESS_DV_BITS as usize).div_ceil(8);
/// Exact `Standard128` (`k = 43`) core `WitnessKemMasterPk` wire size (`32 + ceil(43*70*61/8) = 22,984 B`).
pub const WIBE_STANDARD128_MPK_WIRE_BYTES: usize = 32 + (43 * DEG71 * 61).div_ceil(8);
/// Exact `Standard128` (`k = 43`) `WitnessKemCiphertext` header wire size
/// (`gate_id(32) + U_comp(18,060) + v_comp(88) + siv_tag(32) = 18,212 B`).
pub const WIBE_STANDARD128_HEADER_BYTES: usize = 32 + (43 * DEG71 * 6) + WIBE_V_COMPRESSED_BYTES + 32;
/// Exact per-seat `ML-KEM-1024`-blinded partial envelope payload size (`4 + 32 + 1568 + 534 + 32 = 2,170 B`, + PQ sig).
pub const WIBE_BLINDED_SHARE_PAYLOAD_BYTES: usize = 4 + 32 + MLKEM1024_CT_BYTES + RING71_WIRE_BYTES + 32;
/// Strict 4-bit-per-coefficient threshold decoding radius `floor(p61 / 32) - 1` (`71,494,644,084,506,623`).
pub const WIBE_4BIT_DECISION_RADIUS: u128 = (P as u128 / 32) - 1;

/// Maximum `DRGWIBE1` payload length accepted for wire encoding/decoding (`16 MiB`, `M-09`/`M-10`).
pub const MAX_WIBE_PAYLOAD_BYTES: usize = 16 * 1024 * 1024;
/// Maximum `DRGWIBE1` compressed `U` byte length accepted during wire decode (`128 KiB`).
pub const MAX_WIBE_U_BYTES: usize = 128 * 1024;
/// Maximum `DRGWIBE1` `Π_wf` (`LNP-Lite`) proof byte length accepted during wire decode (`256 KiB`).
pub const MAX_WIBE_WF_PROOF_BYTES: usize = 256 * 1024;

/// Validated public parameters for `(t, N)` Threshold Blind Witness-KEM (`DRGWIBE1`) over `Ring71`
/// (`k = 43, eta = 4, beta = 500` for `Standard128`), including the cached `Phi71LnpLiteZk`
/// well-formedness proof CRS `Π_wf` closing the chosen-`U` inner-product oracle (`C-02`).
#[derive(Clone)]
pub struct WitnessKemParams {
    pub profile: SecGatedProfile,
    pub crs_seed: [u8; 32],
    /// Canonical ceremony digest binding `(crs_seed, profile, sharing)` (`H-01`, `H-04`).
    pub ceremony_id: [u8; 32],
    /// Verified primal-uSVP BKZ blocksize `beta` (`500` for `Standard128`, `316` for `CompactEveryday`).
    pub bkz_beta: usize,
    /// Public `k x k` CRS matrix `A` in power basis, NTT domain, and transpose NTT domain.
    pub a_coeff: Vec<Ring71Coeff>,
    pub a_ntt: Vec<Ring71Ntt>,
    pub a_t_ntt: Vec<Ring71Ntt>,
    pub sharing: SecSharingMatrix,
    /// Maximum infinity norm of one seat's 1-column DKG deal share.
    pub max_single_deal_norm: u64,
    /// Maximum infinity norm of one seat's aggregated 1-column `SEC` secret/error share.
    pub max_agg_share_norm: u64,
    /// Worst-case per-coefficient rounding error `err_u_max` of `Compress_48` over `p61` (`4,065`).
    pub err_u_max: u128,
    /// Worst-case per-coefficient rounding error `err_v_max` of `Compress_10` over `p61` (`1.117e15`).
    pub err_v_max: u128,
    /// Worst-case honest per-seat LWE + decompression residual `||-<e^{(i)}, r_c> + <s^{(i)}, e_u + delta_u>||_inf`.
    pub share_noise_bound: u128,
    /// Smudging noise half-width `beta_pdec` for `p_dec^{(i)} <- Uniform([-beta_pdec, beta_pdec])`.
    pub beta_pdec: u64,
    /// Certified integer smudging multiple `floor(beta_pdec / max(share_noise_bound, 1))` (`>= 1`, `64` default).
    pub certified_smudge_ratio: u64,
    /// Exact court-verification bound `share_noise_bound + beta_pdec` on `||d^{(i)} - <abort_key_i, r_c>||_inf`
    /// (every honest seat satisfies this with probability `1`; any cheating seat violating it is slashed).
    pub max_honest_share_residual: u64,
    /// Deterministic worst-case combined 4-bit decoding noise (`< WIBE_4BIT_DECISION_RADIUS`, `0` failure).
    pub worst_case_decode_noise: u128,
    /// `Phi71LnpLiteZk` proof shape for ciphertext well-formedness proof `Π_wf` (`A^T r_c + e_eff = U_hat`).
    pub wf_shape: LnpLiteShape,
    /// Minimum per-row `||U_hat[row]||_inf` (`ceil(sqrt(wf_shape.s_proven_sq))`) rejecting sparse/zero `U` (`C-02`).
    pub wf_min_row_inf: u64,
    wf_crs_seed: [u8; 32],
    wf_crs_cache: Arc<OnceLock<Arc<LnpLiteCrs>>>,
    /// Maximum `TemporalEpoch` VDF steps verified by a seat.
    pub max_temporal_vdf_steps: u64,
    /// Optional custom predicate verifier callback.
    pub predicate_verifier: Option<GatePredicateVerifierFn>,
    /// The seat's current era, at which it checks claims on `Authmesh` gates. A seat without
    /// one admits no such claim.
    pub era: Option<u64>,
}

impl fmt::Debug for WitnessKemParams {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WitnessKemParams")
            .field("profile", &self.profile)
            .field("crs_seed", &self.crs_seed)
            .field("bkz_beta", &self.bkz_beta)
            .field("sharing", &self.sharing)
            .field("beta_pdec", &self.beta_pdec)
            .field("max_honest_share_residual", &self.max_honest_share_residual)
            .field("worst_case_decode_noise", &self.worst_case_decode_noise)
            .field("era", &self.era)
            .finish()
    }
}

impl WitnessKemParams {
    /// Construct and validate `DRGWIBE1` parameters from a 32-byte public CRS seed, enforcing both
    /// primal-uSVP BKZ security (`beta >= 490` for `Standard128`, verified `500`) and deterministic
    /// zero-failure 4-bit decoding (`worst_case_decode_noise < floor(p61 / 32) - 1`).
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
        let min_beta = match profile.security_tier() {
            SecurityTier::Standard128 => 490usize,
            SecurityTier::Everyday80 => 310usize,
        };
        let bkz_beta = assert_lwe_security_tier(
            k * DEG71,
            (k + 1) * DEG71,
            P as u128,
            uniform_lwe_sigma(eta_i64.min(beta_r_i64)),
            profile.security_tier(),
        )
        .map_err(|_| GateReleaseError::InvalidParameters)?;
        if bkz_beta < min_beta {
            return Err(GateReleaseError::InvalidParameters);
        }

        let sharing = SecSharingMatrix::build(policy, &crs_seed)?;
        let n = policy.num_seats() as u64;
        let eta = eta_i64 as u64;
        let beta_r = beta_r_i64 as u64;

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

        let err_u_max = (P as u128).div_ceil(1u128 << (WIBE_COMPRESS_DU_BITS + 1));
        let err_v_max = (P as u128).div_ceil(1u128 << (WIBE_COMPRESS_DV_BITS + 1));
        let delta = sharing.clearing_delta.unsigned_abs() as u128;
        let master_secret_bound = (n as u128) * (eta as u128);
        let lwe_err = delta
            .checked_mul(k as u128)
            .and_then(|v| v.checked_mul(RING71_INF_EXPANSION))
            .and_then(|v| v.checked_mul(master_secret_bound))
            .and_then(|v| v.checked_mul(2 * (eta as u128) + err_u_max))
            .and_then(|v| v.checked_add(eta as u128))
            .and_then(|v| v.checked_add(err_v_max))
            .ok_or(GateReleaseError::InvalidParameters)?;

        if lwe_err >= WIBE_4BIT_DECISION_RADIUS {
            return Err(GateReleaseError::InvalidParameters);
        }

        let share_noise_bound = (k as u128)
            .checked_mul(RING71_INF_EXPANSION)
            .and_then(|v| v.checked_mul(max_agg_share_norm as u128))
            .and_then(|v| v.checked_mul(2 * (eta as u128) + err_u_max))
            .ok_or(GateReleaseError::InvalidParameters)?;

        let headroom = WIBE_4BIT_DECISION_RADIUS - lwe_err;
        let lam_l1 = (sharing.max_lambda_l1 as u128).max(1);
        let max_safe_pdec = headroom / (2 * lam_l1);
        let desired_pdec = share_noise_bound.max(1u128 << 24).saturating_mul(64);
        // Fail closed if headroom cannot supply at least `1x` smudging over `share_noise_bound` (`C-02`).
        if max_safe_pdec < share_noise_bound.max(1) {
            return Err(GateReleaseError::InvalidParameters);
        }
        let beta_pdec_u128 = desired_pdec.min(max_safe_pdec).max(1);
        let certified_smudge_ratio =
            u64::try_from(beta_pdec_u128 / share_noise_bound.max(1)).unwrap_or(u64::MAX);
        let beta_pdec = u64::try_from(beta_pdec_u128).map_err(|_| GateReleaseError::InvalidParameters)?;

        let worst_case_decode_noise = lwe_err
            .checked_add(
                lam_l1
                    .checked_mul(beta_pdec_u128)
                    .ok_or(GateReleaseError::InvalidParameters)?,
            )
            .ok_or(GateReleaseError::InvalidParameters)?;
        if worst_case_decode_noise >= WIBE_4BIT_DECISION_RADIUS {
            return Err(GateReleaseError::InvalidParameters);
        }

        let max_honest_residual_u128 = share_noise_bound
            .checked_add(beta_pdec_u128)
            .ok_or(GateReleaseError::InvalidParameters)?;
        if max_honest_residual_u128 >= (QUARTER_MODULUS as u128) {
            return Err(GateReleaseError::InvalidParameters);
        }
        let max_honest_share_residual =
            u64::try_from(max_honest_residual_u128).map_err(|_| GateReleaseError::InvalidParameters)?;

        let e_eff_inf = eta
            .checked_add(u64::try_from(err_u_max).map_err(|_| GateReleaseError::InvalidParameters)?)
            .ok_or(GateReleaseError::InvalidParameters)?;
        let wf_segments = [
            LnpSegment { rings: k, inf: eta },
            LnpSegment { rings: k, inf: e_eff_inf },
        ];
        let wf_s_bound_sq = (k as u128)
            .checked_mul(DEG71 as u128)
            .and_then(|c| {
                let r_sq = (eta as u128) * (eta as u128);
                let e_sq = (e_eff_inf as u128) * (e_eff_inf as u128);
                c.checked_mul(r_sq + e_sq)
            })
            .ok_or(GateReleaseError::InvalidParameters)?;
        let wf_shape = LnpLiteShape::new(profile.security_tier(), &wf_segments, wf_s_bound_sq)
            .ok_or(GateReleaseError::InvalidParameters)?;
        let wf_min_row_inf = u64::try_from(ceil_sqrt(wf_shape.s_proven_sq))
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        let wf_crs_seed = {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRG/WIBE1/WF-LNP-CRS/v1");
            h.absorb(&crs_seed);
            h.absorb_u32(k as u32);
            h.digest32()
        };

        let a_coeff = expand_wibe_crs_matrix(&crs_seed, k);
        let a_ntt: Vec<Ring71Ntt> = a_coeff.iter().map(Ring71Coeff::to_ntt).collect();
        let mut a_t_ntt = vec![Ring71Coeff::ZERO.to_ntt(); k * k];
        for r in 0..k {
            for c in 0..k {
                a_t_ntt[r * k + c] = a_ntt[c * k + r];
            }
        }
        let ceremony_id = compute_ceremony_id(b"DRG/WIBE1/CEREMONY/v1", profile, &crs_seed, &sharing);

        Ok(Self {
            profile,
            crs_seed,
            ceremony_id,
            bkz_beta,
            a_coeff,
            a_ntt,
            a_t_ntt,
            sharing,
            max_single_deal_norm,
            max_agg_share_norm,
            err_u_max,
            err_v_max,
            share_noise_bound,
            beta_pdec,
            certified_smudge_ratio,
            max_honest_share_residual,
            worst_case_decode_noise,
            wf_shape,
            wf_min_row_inf,
            wf_crs_seed,
            wf_crs_cache: Arc::new(OnceLock::new()),
            max_temporal_vdf_steps: DEFAULT_MAX_TEMPORAL_VDF_STEPS,
            predicate_verifier: None,
            era: None,
        })
    }

    /// Lazily expanded & cached `Phi71LnpLiteZk` CRS for `DRGWIBE1` ciphertext well-formedness
    /// proofs `Π_wf` (`C-02`).
    pub fn wf_crs(&self) -> &LnpLiteCrs {
        self.wf_crs_cache
            .get_or_init(|| Arc::new(LnpLiteCrs::setup(&self.wf_shape, self.wf_crs_seed)))
            .as_ref()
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

    /// Attach a custom deterministic predicate verifier callback.
    pub fn with_predicate_verifier(mut self, verifier: GatePredicateVerifierFn) -> Self {
        self.predicate_verifier = Some(verifier);
        self
    }

    /// Set the seat's current era.
    pub fn with_era(mut self, era: u64) -> Self {
        self.era = Some(era);
        self
    }

    fn seat_view<'a>(&'a self, consumed: &'a ConsumedDischarges) -> SeatView<'a> {
        SeatView {
            max_temporal_vdf_steps: self.max_temporal_vdf_steps,
            predicate_verifier: self.predicate_verifier.as_ref(),
            era: self.era,
            consumed,
        }
    }

    /// Expected compressed `U` byte length (`k * 70 * 6` = `18,060 B` for `Standard128`).
    pub const fn u_compressed_bytes(&self) -> usize {
        self.profile.module_rank() * DEG71 * (WIBE_COMPRESS_DU_BITS as usize / 8)
    }

    /// Expected core `mpk` wire length (`32 + ceil(k * 70 * 61 / 8)` = `22,984 B` for `Standard128`).
    pub const fn mpk_core_wire_bytes(&self) -> usize {
        32 + (self.profile.module_rank() * DEG71 * 61).div_ceil(8)
    }

    /// Expected `WitnessKemCiphertext` header wire length (`18,212 B` for `Standard128`).
    pub const fn ct_header_wire_bytes(&self) -> usize {
        32 + self.u_compressed_bytes() + WIBE_V_COMPRESSED_BYTES + 32
    }
}

/// 1-column dealer-free `(t, N)` DKG broadcast for `DRGWIBE1` (`256x` smaller than `SecGatedRelease`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessKemDkgBroadcast {
    pub ceremony_id: [u8; 32],
    pub seat_idx: usize,
    /// `k`-element 1-column Module-LWE public vector `b_i = A * s_i + e_i`.
    pub b_i: Vec<Ring71Coeff>,
    /// `(cols - 1)` 1-column `SEC` randomness row commitments.
    pub row_commitments: Vec<Vec<Ring71Coeff>>,
    pub auth_pk: PqPublicKey,
    /// Full-contribution post-quantum signature over `(ceremony_id, crs_seed, seat_idx, b_i, row_commitments, auth_pk)`.
    pub auth_pop_sig: PqSignature,
}

/// Private 1-column DKG package from `from_seat` to `to_seat` (redacted `Debug`, zeroized on `Drop`).
#[derive(Clone)]
pub struct WitnessKemDkgPrivatePackage {
    pub ceremony_id: [u8; 32],
    pub from_seat: usize,
    pub to_seat: usize,
    pub s_share: Vec<Ring71Coeff>,
    pub e_share: Vec<Ring71Coeff>,
    /// Post-quantum signature authenticating `(ceremony_id, crs_seed, from_seat, to_seat, bcast_digest, s_share, e_share)`.
    pub package_sig: PqSignature,
    auth_sk: Option<PqSecretKey>,
}

impl fmt::Debug for WitnessKemDkgPrivatePackage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WitnessKemDkgPrivatePackage")
            .field("from_seat", &self.from_seat)
            .field("to_seat", &self.to_seat)
            .field("s_share", &"<redacted>")
            .field("e_share", &"<redacted>")
            .finish()
    }
}

impl Drop for WitnessKemDkgPrivatePackage {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s_share);
        zeroize_rings(&mut self.e_share);
    }
}

/// 1-column `DRGWIBE1` master public key (`22,984 B` core wire for `Standard128`, `256x` smaller
/// than `SecGatedRelease`) plus per-seat 1-column `abort_key_j` and PQ share verification keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessKemMasterPk {
    pub crs_seed: [u8; 32],
    /// 1-column master vector `b_master = sum_i b_i = A * s + e in R_{p61}^k`.
    pub b_master: Vec<Ring71Coeff>,
    /// Per-seat 1-column public abort key `abort_key_j = A * s^{(j)} + e^{(j)} in R_{p61}^k`.
    pub abort_keys: Vec<Vec<Ring71Coeff>>,
    /// Per-seat post-quantum share authentication keys.
    pub seat_auth_pks: Vec<PqPublicKey>,
}

impl WitnessKemMasterPk {
    /// Canonical packed core master public key bytes (`crs_seed(32) || bitpack61(b_master)`):
    /// exact `22,984 B` for `Standard128` (`k = 43`).
    pub fn to_mpk_core_bytes(&self) -> Vec<u8> {
        let total_bits = self.b_master.len() * DEG71 * 61;
        let mut out = vec![0u8; 32 + total_bits.div_ceil(8)];
        out[..32].copy_from_slice(&self.crs_seed);
        let mut bit_pos = 0usize;
        for elem in &self.b_master {
            for &c in &elem.0 {
                let v = c.value();
                for b in 0..61usize {
                    if (v >> b) & 1 == 1 {
                        out[32 + (bit_pos >> 3)] |= 1u8 << (bit_pos & 7);
                    }
                    bit_pos += 1;
                }
            }
        }
        out
    }

    /// Decode `(crs_seed, b_master)` from [`Self::to_mpk_core_bytes`] with strict rank allowlist
    /// and overflow-checked bit arithmetic (`M-08`).
    pub fn decode_mpk_core_bytes(
        k: usize,
        bytes: &[u8],
    ) -> Result<([u8; 32], Vec<Ring71Coeff>), GateReleaseError> {
        if k != SecGatedProfile::Standard128.module_rank()
            && k != SecGatedProfile::CompactEveryday.module_rank()
        {
            return Err(GateReleaseError::InvalidParameters);
        }
        let total_bits = k
            .checked_mul(DEG71)
            .and_then(|v| v.checked_mul(61))
            .ok_or(GateReleaseError::InvalidParameters)?;
        let expected_len = 32usize
            .checked_add(total_bits.div_ceil(8))
            .ok_or(GateReleaseError::InvalidParameters)?;
        if bytes.len() != expected_len {
            return Err(GateReleaseError::InvalidParameters);
        }
        // Reject non-zero trailing pad bits.
        let rem_bits = total_bits % 8;
        if rem_bits != 0 && (bytes[expected_len - 1] >> rem_bits) != 0 {
            return Err(GateReleaseError::InvalidParameters);
        }
        let mut crs_seed = [0u8; 32];
        crs_seed.copy_from_slice(&bytes[..32]);
        let mut b_master = Vec::with_capacity(k);
        let mut bit_pos = 0usize;
        for _ in 0..k {
            let mut coeffs = [Fp::ZERO; DEG71];
            for coeff in &mut coeffs {
                let mut v = 0u64;
                for b in 0..61usize {
                    let bit = (bytes[32 + (bit_pos >> 3)] >> (bit_pos & 7)) & 1;
                    v |= (bit as u64) << b;
                    bit_pos += 1;
                }
                *coeff = Fp::from_canonical(v).ok_or(GateReleaseError::InvalidParameters)?;
            }
            b_master.push(Ring71Coeff(coeffs));
        }
        Ok((crs_seed, b_master))
    }

    /// Canonical 32-byte commitment to `(crs_seed, b_master)` bound into FO coin derivation.
    pub fn mpk_hash(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/WIBE/MPK-HASH/v1");
        h.absorb(&self.to_mpk_core_bytes());
        h.digest32()
    }
}

#[derive(Clone, Default)]
struct WibeSeatReplayState {
    consumed_u_keys: BTreeSet<[u8; 32]>,
    consumed_claim_keys: BTreeSet<[u8; 32]>,
    /// One-shot discharges consumed by admitted claims on `Authmesh` gates.
    consumed_discharges: ConsumedDischarges,
}

/// Aggregated 1-column `DRGWIBE1` secret share held by seat `seat_idx`, bound to
/// `(crs_seed, ceremony_id, profile)` and equipped with per-seat replay/query guards blocking
/// repeated same-`U` queries and replayed identity/claim nullifiers (`C-02`, `H-03`, `H-04`;
/// secrets redacted in `Debug` and zeroized on `Drop`).
pub struct WitnessKemSeatShare {
    pub seat_idx: usize,
    pub crs_seed: [u8; 32],
    pub ceremony_id: [u8; 32],
    pub profile: SecGatedProfile,
    pub s_j: Vec<Ring71Coeff>,
    pub e_j: Vec<Ring71Coeff>,
    auth_sk: PqSecretKey,
    replay_state: Mutex<WibeSeatReplayState>,
}

impl Clone for WitnessKemSeatShare {
    fn clone(&self) -> Self {
        let snap = self.replay_state.lock().map(|g| g.clone()).unwrap_or_default();
        Self {
            seat_idx: self.seat_idx,
            crs_seed: self.crs_seed,
            ceremony_id: self.ceremony_id,
            profile: self.profile,
            s_j: self.s_j.clone(),
            e_j: self.e_j.clone(),
            auth_sk: self.auth_sk.clone(),
            replay_state: Mutex::new(snap),
        }
    }
}

impl WitnessKemSeatShare {
    /// The one-shot discharges this seat has consumed.
    fn consumed_discharges(&self) -> Result<ConsumedDischarges, GateReleaseError> {
        let guard = self.replay_state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(guard.consumed_discharges.clone())
    }

    /// Record a query, refusing a repeated `U` or claim, and consume the one-shot discharges of
    /// the admitted `Authmesh` claim it answers. A refused query consumes nothing.
    fn check_and_record_query(
        &self,
        crs_seed: &[u8; 32],
        gate_id: &[u8; 32],
        u_hash: &[u8; 32],
        claim_nullifier: &[u8; 32],
        admitted: Option<&Admitted>,
    ) -> Result<(), GateReleaseError> {
        let u_key = {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRG/WIBE1/SEAT-U-QUERY/v1");
            h.absorb(crs_seed);
            h.absorb(gate_id);
            h.absorb(u_hash);
            h.digest32()
        };
        let claim_key = {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRG/WIBE1/SEAT-CLAIM-NF/v1");
            h.absorb(crs_seed);
            h.absorb(gate_id);
            h.absorb(claim_nullifier);
            h.digest32()
        };
        let mut guard = self
            .replay_state
            .lock()
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        if guard.consumed_u_keys.contains(&u_key) || guard.consumed_claim_keys.contains(&claim_key) {
            return Err(GateReleaseError::ReplayOrDuplicateQuery);
        }
        if let Some(admitted) = admitted
            && !admitted.consume(&mut guard.consumed_discharges)
        {
            return Err(AuthmeshRefusal::DischargeConsumed.into());
        }
        guard.consumed_u_keys.insert(u_key);
        guard.consumed_claim_keys.insert(claim_key);
        Ok(())
    }
}

impl fmt::Debug for WitnessKemSeatShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WitnessKemSeatShare")
            .field("seat_idx", &self.seat_idx)
            .field("crs_seed", &self.crs_seed)
            .field("s_j", &"<redacted>")
            .field("e_j", &"<redacted>")
            .field("auth_sk", &"<redacted>")
            .finish()
    }
}

impl Drop for WitnessKemSeatShare {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s_j);
        zeroize_rings(&mut self.e_j);
    }
}

/// Offline `DRGWIBE1` ciphertext: 1-carrier 4 bits/coeff + `Compress(48, 10)` (`18,212 B` header
/// for `Standard128`), plaintext-first key-committing `TurboSHAKE256-SIV`, and a verifiable
/// `Phi71LnpLiteZk` ciphertext well-formedness proof `Π_wf` (`wf_proof_bytes`) closing the
/// pre-FO chosen-`U` inner-product oracle (`C-02`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessKemCiphertext {
    pub gate_id: [u8; 32],
    /// Compressed `U = Compress_48(A^T r_c + e_u)` (`18,060 B` for `Standard128`).
    pub u_compressed: Vec<u8>,
    /// Compressed single key carrier `v = Compress_10((Delta * b_master)^T r_c + e_v + Encode_4bit(m_rand))` (`88 B`).
    pub v_compressed: [u8; WIBE_V_COMPRESSED_BYTES],
    /// Key-committing `TurboSHAKE256-SIV` tag binding `(gate_id, u_compressed, v_compressed, payload)`.
    pub siv_tag: [u8; 32],
    /// Stream-encrypted payload bytes (derived from `(k_sym, header_digest, siv_tag)` — true SIV).
    pub encrypted_payload: Vec<u8>,
    /// Serialized `Phi71LnpLiteZk` well-formedness proof `Π_wf` proving knowledge of short
    /// `(r_c, e_eff)` such that `A^T r_c + e_eff == Decompress_48(u_compressed)`.
    pub wf_proof_bytes: Vec<u8>,
}

impl WitnessKemCiphertext {
    /// Exact `(gate_id, u_compressed, v_compressed, siv_tag)` header wire bytes (`18,212 B` for `Standard128`).
    pub fn header_wire_bytes(&self) -> Vec<u8> {
        let mut out =
            Vec::with_capacity(32 + self.u_compressed.len() + WIBE_V_COMPRESSED_BYTES + 32);
        out.extend_from_slice(&self.gate_id);
        out.extend_from_slice(&self.u_compressed);
        out.extend_from_slice(&self.v_compressed);
        out.extend_from_slice(&self.siv_tag);
        out
    }

    /// 32-byte digest of `u_compressed` signed by each seat inside [`BlindedPartialDecryption`].
    pub fn u_hash(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/WIBE/U-HASH/v1");
        h.absorb(&self.gate_id);
        h.absorb(&self.u_compressed);
        h.digest32()
    }

    /// Compact `32 B` L1 memo commitment paired with the `32 B` `DRGPOOL5` `note_cm` (`64 B` L1 footprint),
    /// binding header, encrypted payload, and `Π_wf` (`M-11`).
    pub fn wibe_memo_hash(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/WIBE/MEMO-HASH/v2");
        h.absorb(&self.gate_id);
        h.absorb_u64(self.u_compressed.len() as u64);
        h.absorb(&self.u_compressed);
        h.absorb(&self.v_compressed);
        h.absorb(&self.siv_tag);
        h.absorb_u64(self.encrypted_payload.len() as u64);
        h.absorb(&self.encrypted_payload);
        h.absorb_u64(self.wf_proof_bytes.len() as u64);
        h.absorb(&self.wf_proof_bytes);
        h.digest32()
    }

    /// Checked versioned `DRGWIBE1` wire encoding enforcing `u32` bounds (`M-10`).
    pub fn encode_checked(&self) -> Result<Vec<u8>, GateReleaseError> {
        if self.u_compressed.len() > MAX_WIBE_U_BYTES
            || self.encrypted_payload.len() > MAX_WIBE_PAYLOAD_BYTES
            || self.wf_proof_bytes.len() > MAX_WIBE_WF_PROOF_BYTES
        {
            return Err(GateReleaseError::InvalidParameters);
        }
        let u_len = u32::try_from(self.u_compressed.len())
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        let pt_len = u32::try_from(self.encrypted_payload.len())
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        let wf_len = u32::try_from(self.wf_proof_bytes.len())
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        let mut out = Vec::with_capacity(
            8 + 4
                + 32
                + self.u_compressed.len()
                + WIBE_V_COMPRESSED_BYTES
                + 32
                + 4
                + self.encrypted_payload.len()
                + 4
                + self.wf_proof_bytes.len(),
        );
        out.extend_from_slice(DRGWIBE1_MAGIC);
        out.extend_from_slice(&u_len.to_le_bytes());
        out.extend_from_slice(&self.gate_id);
        out.extend_from_slice(&self.u_compressed);
        out.extend_from_slice(&self.v_compressed);
        out.extend_from_slice(&self.siv_tag);
        out.extend_from_slice(&pt_len.to_le_bytes());
        out.extend_from_slice(&self.encrypted_payload);
        out.extend_from_slice(&wf_len.to_le_bytes());
        out.extend_from_slice(&self.wf_proof_bytes);
        Ok(out)
    }

    /// Full versioned `DRGWIBE1` wire encoding (`magic(8) || u_len(4) || header || pt_len(4) || payload || wf_len(4) || wf_proof`).
    pub fn encode(&self) -> Vec<u8> {
        self.encode_checked()
            .expect("WitnessKemCiphertext exceeds maximum wire limits")
    }

    /// Decode a versioned `DRGWIBE1` wire ciphertext, enforcing exact size caps before allocating (`M-09`/`M-10`).
    pub fn decode(bytes: &[u8]) -> Result<Self, GateReleaseError> {
        if bytes.len() < 12 + 32 + WIBE_V_COMPRESSED_BYTES + 32 + 4 + 4
            || &bytes[..8] != DRGWIBE1_MAGIC
        {
            return Err(GateReleaseError::DecryptionFailed);
        }
        let u_len = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
        if u_len > MAX_WIBE_U_BYTES {
            return Err(GateReleaseError::DecryptionFailed);
        }
        let min_hdr = 12usize
            .checked_add(32)
            .and_then(|v| v.checked_add(u_len))
            .and_then(|v| v.checked_add(WIBE_V_COMPRESSED_BYTES))
            .and_then(|v| v.checked_add(32))
            .and_then(|v| v.checked_add(4))
            .ok_or(GateReleaseError::DecryptionFailed)?;
        if bytes.len() < min_hdr {
            return Err(GateReleaseError::DecryptionFailed);
        }
        let mut off = 12;
        let gate_id: [u8; 32] = bytes[off..off + 32].try_into().unwrap();
        off += 32;
        let u_end = off + u_len;
        let v_end = u_end + WIBE_V_COMPRESSED_BYTES;
        let siv_end = v_end + 32;
        let pt_len = u32::from_le_bytes(bytes[siv_end..siv_end + 4].try_into().unwrap()) as usize;
        if pt_len > MAX_WIBE_PAYLOAD_BYTES {
            return Err(GateReleaseError::DecryptionFailed);
        }
        let pt_start = siv_end + 4;
        let pt_end = pt_start
            .checked_add(pt_len)
            .ok_or(GateReleaseError::DecryptionFailed)?;
        let wf_hdr_end = pt_end
            .checked_add(4)
            .ok_or(GateReleaseError::DecryptionFailed)?;
        if bytes.len() < wf_hdr_end {
            return Err(GateReleaseError::DecryptionFailed);
        }
        let wf_len = u32::from_le_bytes(bytes[pt_end..wf_hdr_end].try_into().unwrap()) as usize;
        if wf_len > MAX_WIBE_WF_PROOF_BYTES {
            return Err(GateReleaseError::DecryptionFailed);
        }
        let total_end = wf_hdr_end
            .checked_add(wf_len)
            .ok_or(GateReleaseError::DecryptionFailed)?;
        if bytes.len() != total_end {
            return Err(GateReleaseError::DecryptionFailed);
        }
        let u_compressed = bytes[off..u_end].to_vec();
        let v_compressed: [u8; WIBE_V_COMPRESSED_BYTES] = bytes[u_end..v_end].try_into().unwrap();
        let siv_tag: [u8; 32] = bytes[v_end..siv_end].try_into().unwrap();
        let encrypted_payload = bytes[pt_start..pt_end].to_vec();
        let wf_proof_bytes = bytes[wf_hdr_end..total_end].to_vec();
        Ok(Self {
            gate_id,
            u_compressed,
            v_compressed,
            siv_tag,
            encrypted_payload,
            wf_proof_bytes,
        })
    }
}

/// 1-round recipient-blinded smudged partial decryption `d^{(i)} = <s^{(i)}, U_hat> + p_dec^{(i)}`
/// (`534 B` raw) encapsulated under the recipient's per-seat one-time FIPS 203 `ML-KEM-1024`
/// public key `ek_{eph, i}` committed in `eph_root`, authenticated by seat `i`'s PQ signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindedPartialDecryption {
    pub seat_idx: u32,
    pub gate_id: [u8; 32],
    pub eph_root: [u8; 32],
    pub ek_eph_i: [u8; MLKEM1024_EK_BYTES],
    pub ct_u_hash: [u8; 32],
    pub kem_ct: [u8; MLKEM1024_CT_BYTES],
    pub encrypted_share: [u8; RING71_WIRE_BYTES],
    pub siv_tag: [u8; 32],
    pub auth_sig: PqSignature,
}

impl BlindedPartialDecryption {
    /// Exact blinded envelope payload bytes (`seat_idx(4) + gate_id(32) + kem_ct(1568) + encrypted_share(534) + siv_tag(32) = 2,170 B`).
    pub const fn blinded_payload_wire_bytes(&self) -> usize {
        WIBE_BLINDED_SHARE_PAYLOAD_BYTES
    }
}

/// Reason a Byzantine cohort seat was deterministically convicted by [`verify_eph_seed_fault_slash`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WibeFaultReason {
    /// Seat signed a `kem_ct` / `siv_tag` / `encrypted_share` that failed authenticated `Ring71`
    /// decryption under Bob's genuine `ek_{eph, i}` derived from `seed_i`.
    MalformedBlindedShare,
    /// Seat signed a decryptable `d^{(i)}` violating `||d^{(i)} - <abort_key_i, r_c>||_inf <= max_honest_share_residual`.
    InconsistentPartialDecryption,
}

/// Zero-NIZK self-proving court verdict returned by [`verify_eph_seed_fault_slash`]
/// (synchronized with `Dsig.Crypto.WitnessKemAndPolicyRabe.SlashVerdict`, closing `H-05` / `F-04`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WibeFaultSlashVerdict {
    /// Evidence rejected (`seed_i` does not match `ek_{eph, i}`, invalid Merkle path, or opened
    /// encryption coins do not match `U`): **never frames an honest seat**.
    InvalidEvidenceNoSlash,
    /// Seat `seat_idx`'s blinded KEM/SIV/Ring71 envelope opened cleanly, **but** no verified
    /// `(r_c, e_u)` opening was supplied to check algebraic `abort_key_i` consistency: **neither
    /// slashed nor exonerated** (`H-05` / `F-04`).
    UnprovenMissingOpening { seat_idx: usize },
    /// Seat `seat_idx`'s blinded share opened cleanly **and** passed linear `abort_key_i`
    /// consistency against verified `(r_c, e_u)`: **seat exonerated**.
    HonestShareExonerated { seat_idx: usize },
    /// Seat `culprit` deterministically convicted with `0` NIZKs and `0` exposure of honest seats.
    Slashed {
        culprit: usize,
        reason: WibeFaultReason,
    },
}

/// Decrypted `DRGWIBE1` plaintext alongside FO-verified encryption coins `(m_rand, r_c, e_u)`
/// enabling zero-NIZK court slashing of any deviating seat without exposing honest seats.
#[derive(Clone)]
pub struct WitnessKemOpening {
    pub plaintext: Vec<u8>,
    pub m_rand: [u8; 32],
    pub r_c: Vec<Ring71Coeff>,
    pub e_u: Vec<Ring71Coeff>,
}

impl Drop for WitnessKemOpening {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.plaintext);
        zeroize_bytes(&mut self.m_rand);
        zeroize_rings(&mut self.r_c);
        zeroize_rings(&mut self.e_u);
    }
}

/// Compute canonical binary Merkle leaf for seat `seat_idx`'s one-time `ML-KEM-1024` `ek_eph`
/// (delegated to single-source `dsig_realcrypto::mlkem1024`, closing `F-07`).
pub fn wibe_eph_leaf_digest(seat_idx: usize, ek_eph: &[u8; MLKEM1024_EK_BYTES]) -> [u8; 32] {
    mlkem1024::wibe_eph_leaf_digest(seat_idx, ek_eph)
}

/// Compute canonical internal binary Merkle node for `eph_root`
/// (delegated to single-source `dsig_realcrypto::mlkem1024`, closing `F-07`).
pub fn wibe_eph_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    mlkem1024::wibe_eph_node_digest(left, right)
}

/// Verify that `(seat_idx, ek_eph)` opens to `eph_root` inside an `n_seats`-leaf binary Merkle tree
/// (delegated to single-source `dsig_realcrypto::mlkem1024`, enforcing `1..=64` without overflow).
pub fn verify_eph_merkle_proof(
    eph_root: &[u8; 32],
    seat_idx: usize,
    n_seats: usize,
    ek_eph: &[u8; MLKEM1024_EK_BYTES],
    merkle_path: &[[u8; 32]],
) -> bool {
    mlkem1024::verify_wibe_eph_merkle_proof(eph_root, seat_idx, n_seats, ek_eph, merkle_path)
}

/// Seat `seat_idx` executes its local step of the 1-column dealer-free `(t, N)` `DRGWIBE1` DKG.
pub fn wibe_dkg_deal_seat_os(
    params: &WitnessKemParams,
    seat_idx: usize,
) -> Result<(WitnessKemDkgBroadcast, Vec<WitnessKemDkgPrivatePackage>), GateReleaseError> {
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    wibe_dkg_deal_seat_with_rng(params, seat_idx, &mut rng)
}

/// Deterministic-RNG entrypoint for [`wibe_dkg_deal_seat_os`].
pub fn wibe_dkg_deal_seat_with_rng(
    params: &WitnessKemParams,
    seat_idx: usize,
    rng: &mut XofRng,
) -> Result<(WitnessKemDkgBroadcast, Vec<WitnessKemDkgPrivatePackage>), GateReleaseError> {
    let n = params.sharing.rows;
    let cols = params.sharing.cols;
    if seat_idx >= n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let k = params.profile.module_rank();
    let eta = params.profile.short_eta();
    let beta_r = params.profile.sec_randomness_bound();

    let mut s_i = sample_bounded_matrix(rng, k, 1, eta);
    let mut e_i = sample_bounded_matrix(rng, k, 1, eta);
    let b_i = mul_a_matrix_plus_e(&params.a_ntt, k, 1, &s_i, &e_i);

    let mut r_s_rows = Vec::with_capacity(cols - 1);
    let mut r_e_rows = Vec::with_capacity(cols - 1);
    let mut row_commitments = Vec::with_capacity(cols - 1);
    for _ in 1..cols {
        let rs = sample_bounded_matrix(rng, k, 1, beta_r);
        let re = sample_bounded_matrix(rng, k, 1, beta_r);
        let comm = mul_a_matrix_plus_e(&params.a_ntt, k, 1, &rs, &re);
        r_s_rows.push(rs);
        r_e_rows.push(re);
        row_commitments.push(comm);
    }

    let auth_params = PqAdaptorParams::with_crs_seed(params.profile.security_tier(), params.crs_seed);
    let (auth_pk, auth_sk) = PqSecretKey::keygen_with_rng(auth_params, rng)
        .map_err(|_| GateReleaseError::InvalidParameters)?;
    let bcast_digest = dkg_broadcast_auth_digest(
        &params.ceremony_id,
        &params.crs_seed,
        seat_idx,
        &b_i,
        &row_commitments,
        &auth_pk,
    );
    let auth_pop_sig = pq_sign_with_rng(&auth_sk, &bcast_digest, rng)
        .map_err(|_| GateReleaseError::InvalidParameters)?;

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
        let pkg_digest = dkg_package_auth_digest(
            &params.ceremony_id,
            &params.crs_seed,
            seat_idx,
            to_seat,
            &bcast_digest,
            &s_share,
            &e_share,
        );
        let package_sig = pq_sign_with_rng(&auth_sk, &pkg_digest, rng)
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        packages.push(WitnessKemDkgPrivatePackage {
            ceremony_id: params.ceremony_id,
            from_seat: seat_idx,
            to_seat,
            s_share,
            e_share,
            package_sig,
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
        WitnessKemDkgBroadcast {
            ceremony_id: params.ceremony_id,
            seat_idx,
            b_i,
            row_commitments,
            auth_pk,
            auth_pop_sig,
        },
        packages,
    ))
}

/// Publicly derive the 1-column [`WitnessKemMasterPk`] (`22,984 B` core wire for `Standard128`)
/// from the `N` DKG broadcasts.
pub fn wibe_dkg_derive_master_pk(
    params: &WitnessKemParams,
    broadcasts: &[WitnessKemDkgBroadcast],
) -> Result<WitnessKemMasterPk, GateReleaseError> {
    let n = params.sharing.rows;
    let cols = params.sharing.cols;
    let k = params.profile.module_rank();
    if broadcasts.len() != n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let mut seat_auth_pks = Vec::with_capacity(n);
    for (idx, b) in broadcasts.iter().enumerate() {
        if b.ceremony_id != params.ceremony_id
            || b.seat_idx != idx
            || b.b_i.len() != k
            || b.row_commitments.len() != cols - 1
            || b.row_commitments.iter().any(|c| c.len() != k)
        {
            return Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: idx });
        }
        let bcast_digest = dkg_broadcast_auth_digest(
            &params.ceremony_id,
            &params.crs_seed,
            idx,
            &b.b_i,
            &b.row_commitments,
            &b.auth_pk,
        );
        if !pq_verify(&b.auth_pk, &bcast_digest, &b.auth_pop_sig) {
            return Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: idx });
        }
        seat_auth_pks.push(b.auth_pk.clone());
    }

    let mut b_master = vec![Ring71Coeff::ZERO; k];
    for b in broadcasts {
        add_matrix_in_place(&mut b_master, &b.b_i);
    }
    let mut abort_keys = Vec::with_capacity(n);
    for j in 0..n {
        let mut ak_j = vec![Ring71Coeff::ZERO; k];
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
    Ok(WitnessKemMasterPk {
        crs_seed: params.crs_seed,
        b_master,
        abort_keys,
        seat_auth_pks,
    })
}

/// Verify incoming 1-column DKG packages for `seat_idx` and aggregate its [`WitnessKemSeatShare`].
pub fn wibe_dkg_finalize_seat(
    params: &WitnessKemParams,
    seat_idx: usize,
    broadcasts: &[WitnessKemDkgBroadcast],
    incoming: &[WitnessKemDkgPrivatePackage],
) -> Result<WitnessKemSeatShare, GateReleaseError> {
    let n = params.sharing.rows;
    let cols = params.sharing.cols;
    let k = params.profile.module_rank();
    if seat_idx >= n || broadcasts.len() != n || incoming.len() != n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let mut s_j = vec![Ring71Coeff::ZERO; k];
    let mut e_j = vec![Ring71Coeff::ZERO; k];
    for (from_idx, pkg) in incoming.iter().enumerate() {
        let b = &broadcasts[from_idx];
        if b.ceremony_id != params.ceremony_id
            || b.seat_idx != from_idx
            || b.b_i.len() != k
            || b.row_commitments.len() != cols - 1
            || b.row_commitments.iter().any(|c| c.len() != k)
        {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        let bcast_digest = dkg_broadcast_auth_digest(
            &params.ceremony_id,
            &params.crs_seed,
            from_idx,
            &b.b_i,
            &b.row_commitments,
            &b.auth_pk,
        );
        if !pq_verify(&b.auth_pk, &bcast_digest, &b.auth_pop_sig) {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        if pkg.ceremony_id != params.ceremony_id
            || pkg.from_seat != from_idx
            || pkg.to_seat != seat_idx
            || pkg.s_share.len() != k
            || pkg.e_share.len() != k
        {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        let pkg_digest = dkg_package_auth_digest(
            &params.ceremony_id,
            &params.crs_seed,
            from_idx,
            seat_idx,
            &bcast_digest,
            &pkg.s_share,
            &pkg.e_share,
        );
        if !pq_verify(&b.auth_pk, &pkg_digest, &pkg.package_sig) {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        if matrix_norm_inf(&pkg.s_share) > params.max_single_deal_norm
            || matrix_norm_inf(&pkg.e_share) > params.max_single_deal_norm
        {
            return Err(GateReleaseError::InvalidDkgContribution { culprit: from_idx });
        }
        let lhs = mul_a_matrix_plus_e(&params.a_ntt, k, 1, &pkg.s_share, &pkg.e_share);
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
    Ok(WitnessKemSeatShare {
        seat_idx,
        crs_seed: params.crs_seed,
        ceremony_id: params.ceremony_id,
        profile: params.profile,
        s_j,
        e_j,
        auth_sk,
        replay_state: Mutex::new(WibeSeatReplayState::default()),
    })
}

/// Run the full 1-column dealer-free `(t, N)` `DRGWIBE1` DKG in memory using OS CSPRNG entropy.
pub fn run_wibe_dealer_free_dkg_os(
    params: &WitnessKemParams,
) -> Result<(WitnessKemMasterPk, Vec<WitnessKemSeatShare>), GateReleaseError> {
    let n = params.sharing.rows;
    let mut broadcasts = Vec::with_capacity(n);
    let mut all_pkgs = Vec::with_capacity(n);
    for i in 0..n {
        let (b_i, pkgs_i) = wibe_dkg_deal_seat_os(params, i)?;
        broadcasts.push(b_i);
        all_pkgs.push(pkgs_i);
    }
    let mpk = wibe_dkg_derive_master_pk(params, &broadcasts)?;
    let mut shares = Vec::with_capacity(n);
    for j in 0..n {
        let incoming_j: Vec<WitnessKemDkgPrivatePackage> =
            (0..n).map(|i| all_pkgs[i][j].clone()).collect();
        shares.push(wibe_dkg_finalize_seat(params, j, &broadcasts, &incoming_j)?);
    }
    Ok((mpk, shares))
}

/// Run the full 1-column dealer-free `(t, N)` `DRGWIBE1` DKG deterministically from `seed`
/// (reproducible KATs & deterministic Devnet cohort initialization).
pub fn run_wibe_dealer_free_dkg_with_rng(
    params: &WitnessKemParams,
    rng: &mut XofRng,
) -> Result<(WitnessKemMasterPk, Vec<WitnessKemSeatShare>), GateReleaseError> {
    let n = params.sharing.rows;
    let mut broadcasts = Vec::with_capacity(n);
    let mut all_pkgs = Vec::with_capacity(n);
    for i in 0..n {
        let (b_i, pkgs_i) = wibe_dkg_deal_seat_with_rng(params, i, rng)?;
        broadcasts.push(b_i);
        all_pkgs.push(pkgs_i);
    }
    let mpk = wibe_dkg_derive_master_pk(params, &broadcasts)?;
    let mut shares = Vec::with_capacity(n);
    for j in 0..n {
        let incoming_j: Vec<WitnessKemDkgPrivatePackage> =
            (0..n).map(|i| all_pkgs[i][j].clone()).collect();
        shares.push(wibe_dkg_finalize_seat(params, j, &broadcasts, &incoming_j)?);
    }
    Ok((mpk, shares))
}

/// Offline non-interactive `DRGWIBE1` encryption of `payload` to an arbitrary [`GateCondition`]
/// (e.g., `github:handle`, `dns:ember.software`, `dkim:email`, `.zolean`, or `AuthmeshPolicy`)
/// using OS CSPRNG entropy.
pub fn encrypt_witness_kem_os(
    params: &WitnessKemParams,
    mpk: &WitnessKemMasterPk,
    condition: &GateCondition,
    payload: &[u8],
) -> Result<WitnessKemCiphertext, GateReleaseError> {
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    let mut m_rand = [0u8; 32];
    rng.fill(&mut m_rand);
    let ct = encrypt_witness_kem_with_m_rand(params, mpk, condition, payload, &m_rand);
    zeroize_bytes(&mut m_rand);
    ct
}

/// Deterministic FO `DRGWIBE1` encryption given 32-byte FO seed `m_rand`, producing a true
/// plaintext-first SIV ciphertext (`H-18`) paired with a verifiable `Phi71LnpLiteZk` ciphertext
/// well-formedness proof `Π_wf` (`C-02`).
pub fn encrypt_witness_kem_with_m_rand(
    params: &WitnessKemParams,
    mpk: &WitnessKemMasterPk,
    condition: &GateCondition,
    payload: &[u8],
    m_rand: &[u8; 32],
) -> Result<WitnessKemCiphertext, GateReleaseError> {
    condition.validate()?;
    let k = params.profile.module_rank();
    if mpk.crs_seed != params.crs_seed
        || mpk.b_master.len() != k
        || payload.len() > MAX_WIBE_PAYLOAD_BYTES
    {
        return Err(GateReleaseError::InvalidParameters);
    }
    let gate_id = condition.gate_id();
    let mpk_hash = mpk.mpk_hash();
    let (mut k_sym, mut r_seed) = wibe_fo_derive_coins(m_rand, &gate_id, &mpk_hash);
    let (u_compressed, v_compressed, mut r_c, mut e_u, u_vec) =
        wibe_compute_compressed_uv(params, &mpk.b_master, &r_seed, m_rand);

    // H-18: true plaintext-first SIV — compute tag first, then derive keystream from `(k_sym, header_digest, siv_tag)`.
    let header_digest = hash_wibe_header(&gate_id, &u_compressed, &v_compressed);
    let siv_tag = compute_wibe_siv_tag(&k_sym, &header_digest, payload);
    let encrypted_payload = xor_wibe_keystream(&k_sym, &header_digest, &siv_tag, payload);
    zeroize_bytes(&mut k_sym);

    // C-02: attach verifiable `Phi71LnpLiteZk` ciphertext well-formedness proof `Π_wf` proving
    // knowledge of short `(r_c, e_eff)` such that `A^T r_c + e_eff == Decompress_48(u_compressed)`.
    let mut wf_rng_seed = {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/WIBE1/WF-PROVE-RNG/v1");
        h.absorb(&r_seed);
        h.absorb(&siv_tag);
        h.digest32()
    };
    zeroize_bytes(&mut r_seed);
    let wf_res = prove_wibe_ciphertext_wf(
        params,
        &gate_id,
        &u_compressed,
        &v_compressed,
        &siv_tag,
        &r_c,
        &e_u,
        &u_vec,
        &wf_rng_seed,
    );
    zeroize_bytes(&mut wf_rng_seed);
    zeroize_rings(&mut r_c);
    zeroize_rings(&mut e_u);
    let wf_proof_bytes = wf_res?;

    Ok(WitnessKemCiphertext {
        gate_id,
        u_compressed,
        v_compressed,
        siv_tag,
        encrypted_payload,
        wf_proof_bytes,
    })
}

/// Verify `ct`'s `Phi71LnpLiteZk` ciphertext well-formedness proof `Π_wf` and non-sparse `U` gate
/// (`C-02`), returning the verified decompressed `U_hat` vector ONLY on success.
pub fn verify_wibe_ciphertext_wf(
    params: &WitnessKemParams,
    ct: &WitnessKemCiphertext,
) -> Result<Vec<Ring71Coeff>, GateReleaseError> {
    let k = params.profile.module_rank();
    if ct.u_compressed.len() != params.u_compressed_bytes()
        || ct.wf_proof_bytes.is_empty()
        || ct.wf_proof_bytes.len() > MAX_WIBE_WF_PROOF_BYTES
    {
        return Err(GateReleaseError::CiphertextWellFormednessFailed);
    }
    let u_hat = decompress_u_48(&ct.u_compressed, k)
        .map_err(|_| GateReleaseError::CiphertextWellFormednessFailed)?;
    // Reject sparse / zero / low-norm `U_hat` where `r_c = 0, e_eff = U_hat` could pass `LNP-Lite`.
    if u_hat.iter().any(|row| row.norm_inf() <= params.wf_min_row_inf) {
        return Err(GateReleaseError::CiphertextWellFormednessFailed);
    }
    let proof = LnpLiteProof::from_bytes(&params.wf_shape, &ct.wf_proof_bytes)
        .ok_or(GateReleaseError::CiphertextWellFormednessFailed)?;
    let mut tr = init_wibe_wf_transcript(
        &params.crs_seed,
        &ct.gate_id,
        &ct.u_compressed,
        &ct.v_compressed,
        &ct.siv_tag,
    );
    let u_hat_ntt: Vec<Ring71Ntt> = u_hat.iter().map(Ring71Coeff::to_ntt).collect();
    verify_lnp_lite(
        params.wf_crs(),
        &params.wf_shape,
        &mut tr,
        |ch| build_wibe_wf_statement(params, &u_hat_ntt, ch),
        &proof,
    )
    .map_err(|_| GateReleaseError::CiphertextWellFormednessFailed)?;
    Ok(u_hat)
}

/// Seat `share.seat_idx` verifies `witness` for `condition` (including `eph_root` binding for
/// identity/policy gates), checks `merkle_path_i` against `eph_root`, computes a single smudged
/// `534 B` `Ring71` partial decryption `d^{(i)} = <s^{(i)}, U_hat> + p_dec^{(i)}`, encapsulates it
/// under `ek_{eph, i}` (`ML-KEM-1024`), and signs the blinded envelope with `auth_sk`.
///
/// Supports unbounded `Q = inf` claims with zero `SelectorCollision` and leaks `0` bits to observers.
pub fn extract_blinded_partial_os(
    params: &WitnessKemParams,
    share: &WitnessKemSeatShare,
    condition: &GateCondition,
    witness: &GatePredicateWitness,
    ct: &WitnessKemCiphertext,
    eph_root: &[u8; 32],
    ek_eph_i: &[u8; MLKEM1024_EK_BYTES],
    merkle_path_i: &[[u8; 32]],
) -> Result<BlindedPartialDecryption, GateReleaseError> {
    let mut rng = XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?;
    extract_blinded_partial_with_rng(
        params,
        share,
        condition,
        witness,
        ct,
        eph_root,
        ek_eph_i,
        merkle_path_i,
        &mut rng,
    )
}

/// Deterministic-RNG entrypoint for [`extract_blinded_partial_os`].
pub fn extract_blinded_partial_with_rng(
    params: &WitnessKemParams,
    share: &WitnessKemSeatShare,
    condition: &GateCondition,
    witness: &GatePredicateWitness,
    ct: &WitnessKemCiphertext,
    eph_root: &[u8; 32],
    ek_eph_i: &[u8; MLKEM1024_EK_BYTES],
    merkle_path_i: &[[u8; 32]],
    rng: &mut XofRng,
) -> Result<BlindedPartialDecryption, GateReleaseError> {
    let gate_id = wibe_seat_frame(params, share, condition, ct)?;
    let admitted = witness.check(
        params.seat_view(&share.consumed_discharges()?),
        condition,
        ReleaseRequest::BlindedShare { eph_root, ciphertext: &ct.wibe_memo_hash() },
    )?;
    let claim_nf = witness.claim_nullifier(condition, eph_root);
    blinded_partial_of_checked_claim(
        params,
        share,
        gate_id,
        claim_nf,
        admitted.as_ref(),
        ct,
        eph_root,
        ek_eph_i,
        merkle_path_i,
        rng,
    )
}

/// [`extract_blinded_partial_with_rng`] for a claim on an `Authmesh` gate checked with the
/// seat's own authenticator `auth`, which must hold the gate's root key
/// ([`CallAuthenticator::key_commit`]). A seat takes a folded presentation
/// ([`dregg_authmesh::CallAuthority::Folded`]) this way. The claimant tags
/// [`AuthmeshGate::signing_message`] for [`ReleaseRequest::BlindedShare`] with this `eph_root`
/// and `ct.wibe_memo_hash()`.
pub fn extract_blinded_partial_presented_with_rng<A: CallAuthenticator>(
    params: &WitnessKemParams,
    share: &WitnessKemSeatShare,
    gate: &AuthmeshGate,
    auth: &A,
    claim: &AuthmeshClaim<A::Folded>,
    ct: &WitnessKemCiphertext,
    eph_root: &[u8; 32],
    ek_eph_i: &[u8; MLKEM1024_EK_BYTES],
    merkle_path_i: &[[u8; 32]],
    rng: &mut XofRng,
) -> Result<BlindedPartialDecryption, GateReleaseError> {
    let gate_id = wibe_seat_frame(params, share, &GateCondition::AuthmeshPolicy(*gate), ct)?;
    let admitted = check_presented(
        params.seat_view(&share.consumed_discharges()?),
        gate,
        &gate_id,
        auth,
        claim,
        ReleaseRequest::BlindedShare { eph_root, ciphertext: &ct.wibe_memo_hash() },
    )?;
    let mut h = claim_nullifier_hasher(&gate_id, eph_root);
    absorb_authmesh_claim(&mut h, claim);
    blinded_partial_of_checked_claim(
        params,
        share,
        gate_id,
        h.digest32(),
        Some(&admitted),
        ct,
        eph_root,
        ek_eph_i,
        merkle_path_i,
        rng,
    )
}

/// The identity of `condition`, once the seat's share belongs to `params` and `ct` is a
/// ciphertext of this ceremony under that condition.
fn wibe_seat_frame(
    params: &WitnessKemParams,
    share: &WitnessKemSeatShare,
    condition: &GateCondition,
    ct: &WitnessKemCiphertext,
) -> Result<[u8; 32], GateReleaseError> {
    condition.validate()?;
    if share.crs_seed != params.crs_seed
        || share.ceremony_id != params.ceremony_id
        || share.profile != params.profile
    {
        return Err(GateReleaseError::ReplayOrDuplicateQuery);
    }
    let gate_id = condition.gate_id();
    if share.seat_idx >= params.sharing.rows
        || share.s_j.len() != params.profile.module_rank()
        || ct.gate_id != gate_id
        || ct.u_compressed.len() != params.u_compressed_bytes()
    {
        return Err(GateReleaseError::InvalidParameters);
    }
    Ok(gate_id)
}

/// The seat's blinded share of `ct` for a claim it has checked. `admitted` is the claim on an
/// `Authmesh` gate, whose one-shot discharges are consumed in the same step that records the
/// query, after the ciphertext's own checks.
fn blinded_partial_of_checked_claim(
    params: &WitnessKemParams,
    share: &WitnessKemSeatShare,
    gate_id: [u8; 32],
    claim_nf: [u8; 32],
    admitted: Option<&Admitted>,
    ct: &WitnessKemCiphertext,
    eph_root: &[u8; 32],
    ek_eph_i: &[u8; MLKEM1024_EK_BYTES],
    merkle_path_i: &[[u8; 32]],
    rng: &mut XofRng,
) -> Result<BlindedPartialDecryption, GateReleaseError> {
    if mlkem1024::validate_ek(ek_eph_i).is_err()
        || !verify_eph_merkle_proof(eph_root, share.seat_idx, params.sharing.rows, ek_eph_i, merkle_path_i)
    {
        return Err(GateReleaseError::PredicateUnsatisfied);
    }

    // C-02: Verify `Π_wf` (`Phi71LnpLiteZk` shortness + non-sparse `U`) BEFORE computing `<s_j, U_hat> + p_dec`!
    let u_hat = verify_wibe_ciphertext_wf(params, ct)?;

    // C-02 / H-03 / H-04: Enforce per-seat replay & duplicate-`U` rejection BEFORE secret dot product!
    let ct_u_hash = ct.u_hash();
    share.check_and_record_query(&params.crs_seed, &gate_id, &ct_u_hash, &claim_nf, admitted)?;

    let mut inner = Ring71Acc::ZERO;
    for row in 0..params.profile.module_rank() {
        inner.add_assign(&share.s_j[row].to_ntt().mul(&u_hat[row].to_ntt()));
    }
    let p_dec = sample_bounded_matrix(rng, 1, 1, params.beta_pdec as i64)[0];
    let d_i = inner.reduce().add(&p_dec);

    sign_blinded_partial_share_with_rng(
        params,
        share,
        gate_id,
        *eph_root,
        *ek_eph_i,
        ct_u_hash,
        &d_i,
        rng,
    )
}

/// Encapsulate and sign an explicit `Ring71Coeff` share `d_i` under `ek_eph_i` using `share.auth_sk`
/// (shared by honest extraction and Byzantine fault-slashing tests).
pub fn sign_blinded_partial_share_with_rng(
    params: &WitnessKemParams,
    share: &WitnessKemSeatShare,
    gate_id: [u8; 32],
    eph_root: [u8; 32],
    ek_eph_i: [u8; MLKEM1024_EK_BYTES],
    ct_u_hash: [u8; 32],
    d_i: &Ring71Coeff,
    rng: &mut XofRng,
) -> Result<BlindedPartialDecryption, GateReleaseError> {
    let mut kem_coins = [0u8; 32];
    rng.fill(&mut kem_coins);
    let (kem_ct, mut k_i) = mlkem1024::encapsulate_deterministic(&ek_eph_i, &kem_coins)
        .map_err(|_| GateReleaseError::InvalidParameters)?;
    zeroize_bytes(&mut kem_coins);

    let mut raw_share = d_i.to_wire_bytes();
    let siv_tag = wibe_blinded_share_siv(
        &k_i,
        &gate_id,
        share.seat_idx as u32,
        &ct_u_hash,
        &kem_ct,
        &raw_share,
    );
    let encrypted_share = wibe_blinded_share_xor(
        &k_i,
        &gate_id,
        share.seat_idx as u32,
        &ct_u_hash,
        &kem_ct,
        &siv_tag,
        &raw_share,
    );
    zeroize_bytes(&mut raw_share);
    zeroize_bytes(&mut k_i);

    let auth_msg = wibe_blinded_partial_auth_digest(
        &params.crs_seed,
        share.seat_idx as u32,
        &gate_id,
        &eph_root,
        &ek_eph_i,
        &ct_u_hash,
        &kem_ct,
        &encrypted_share,
        &siv_tag,
    );
    let auth_sig = pq_sign_with_rng(&share.auth_sk, &auth_msg, rng)
        .map_err(|_| GateReleaseError::InvalidParameters)?;

    Ok(BlindedPartialDecryption {
        seat_idx: share.seat_idx as u32,
        gate_id,
        eph_root,
        ek_eph_i,
        ct_u_hash,
        kem_ct,
        encrypted_share,
        siv_tag,
        auth_sig,
    })
}

/// Verify seat `partial.seat_idx`'s post-quantum signature on a [`BlindedPartialDecryption`]
/// without opening the recipient-blinded `ML-KEM-1024` wrapper.
pub fn verify_blinded_partial_signature(
    params: &WitnessKemParams,
    mpk: &WitnessKemMasterPk,
    partial: &BlindedPartialDecryption,
) -> Result<(), GateReleaseError> {
    let seat = partial.seat_idx as usize;
    if seat >= params.sharing.rows || mpk.seat_auth_pks.len() != params.sharing.rows {
        return Err(GateReleaseError::InsufficientOrInvalidQuorum);
    }
    let auth_msg = wibe_blinded_partial_auth_digest(
        &params.crs_seed,
        partial.seat_idx,
        &partial.gate_id,
        &partial.eph_root,
        &partial.ek_eph_i,
        &partial.ct_u_hash,
        &partial.kem_ct,
        &partial.encrypted_share,
        &partial.siv_tag,
    );
    if !pq_verify(&mpk.seat_auth_pks[seat], &auth_msg, &partial.auth_sig) {
        return Err(GateReleaseError::UnauthenticatedPartialShare { claimed_seat: seat });
    }
    Ok(())
}

/// Recipient locally unblinds one seat's [`BlindedPartialDecryption`] using their one-time
/// `ML-KEM-1024` decapsulation key `dk_eph_i`.
pub fn unblind_partial_decryption(
    dk_eph_i: &MlKem1024DecapsKey,
    partial: &BlindedPartialDecryption,
) -> Result<Ring71Coeff, GateReleaseError> {
    if dk_eph_i.encapsulation_key() != &partial.ek_eph_i {
        return Err(GateReleaseError::DecryptionFailed);
    }
    let mut k_i = dk_eph_i
        .decapsulate(&partial.kem_ct)
        .map_err(|_| GateReleaseError::DecryptionFailed)?;
    let mut raw_share = wibe_blinded_share_xor(
        &k_i,
        &partial.gate_id,
        partial.seat_idx,
        &partial.ct_u_hash,
        &partial.kem_ct,
        &partial.siv_tag,
        &partial.encrypted_share,
    );
    let expected_siv = wibe_blinded_share_siv(
        &k_i,
        &partial.gate_id,
        partial.seat_idx,
        &partial.ct_u_hash,
        &partial.kem_ct,
        &raw_share,
    );
    zeroize_bytes(&mut k_i);
    let mut diff = 0u8;
    for (a, b) in expected_siv.iter().zip(partial.siv_tag.iter()) {
        diff |= a ^ b;
    }
    if diff != 0 {
        zeroize_bytes(&mut raw_share);
        return Err(GateReleaseError::DecryptionFailed);
    }
    let out = Ring71Coeff::from_wire_bytes(&raw_share).ok_or(GateReleaseError::DecryptionFailed);
    zeroize_bytes(&mut raw_share);
    out
}

/// Combine `>= t` locally unblinded `(seat_idx, d^{(i)})` shares, threshold-decode the 1-carrier
/// 4-bit/coeff FO seed `m_rand`, verify full FO re-encryption `(U, v)` and key-committing SIV tag,
/// and return the decrypted [`WitnessKemOpening`] (zero failure for honest quorums).
pub fn combine_and_decrypt_witness_kem(
    params: &WitnessKemParams,
    mpk: &WitnessKemMasterPk,
    ct: &WitnessKemCiphertext,
    unblinded_shares: &[(usize, Ring71Coeff)],
) -> Result<WitnessKemOpening, GateReleaseError> {
    let k = params.profile.module_rank();
    if mpk.crs_seed != params.crs_seed
        || mpk.b_master.len() != k
        || ct.u_compressed.len() != params.u_compressed_bytes()
    {
        return Err(GateReleaseError::InvalidParameters);
    }
    if unblinded_shares.len() < params.sharing.policy.min_active_seats() {
        return Err(GateReleaseError::InsufficientOrInvalidQuorum);
    }

    let mut ordered: Vec<(usize, Ring71Coeff)> = unblinded_shares.to_vec();
    ordered.sort_by_key(|(seat, _)| *seat);
    let active_seats: Vec<usize> = ordered.iter().map(|(s, _)| *s).collect();
    let lambdas = params.sharing.reconstruction_weights(&active_seats)?;

    let v_hat = decompress_v_10(&ct.v_compressed)?;
    let mut combined = Ring71Coeff::ZERO;
    for ((_, d_i), &lam) in ordered.iter().zip(lambdas.iter()) {
        if lam != 0 {
            let scaled = scale_ring(d_i, lam);
            combined = combined.add(&scaled);
        }
    }
    let w = v_hat.sub(&combined);
    let mut m_rand = decode_key_4bit_256(&w);

    let mpk_hash = mpk.mpk_hash();
    let (mut k_sym, mut r_seed) = wibe_fo_derive_coins(&m_rand, &ct.gate_id, &mpk_hash);
    let (u_check, v_check, mut r_c, mut e_u, _u_vec) =
        wibe_compute_compressed_uv(params, &mpk.b_master, &r_seed, &m_rand);
    zeroize_bytes(&mut r_seed);

    // Constant-time full FO ciphertext re-encryption check.
    let mut fo_diff = u8::from(u_check.len() != ct.u_compressed.len());
    for (a, b) in u_check.iter().zip(ct.u_compressed.iter()) {
        fo_diff |= a ^ b;
    }
    for (a, b) in v_check.iter().zip(ct.v_compressed.iter()) {
        fo_diff |= a ^ b;
    }

    let header_digest = hash_wibe_header(&ct.gate_id, &ct.u_compressed, &ct.v_compressed);
    let mut plaintext = xor_wibe_keystream(&k_sym, &header_digest, &ct.siv_tag, &ct.encrypted_payload);
    let expected_tag = compute_wibe_siv_tag(&k_sym, &header_digest, &plaintext);
    zeroize_bytes(&mut k_sym);
    let mut tag_diff = 0u8;
    for (a, b) in expected_tag.iter().zip(ct.siv_tag.iter()) {
        tag_diff |= a ^ b;
    }
    if (fo_diff | tag_diff) != 0 {
        zeroize_bytes(&mut m_rand);
        zeroize_bytes(&mut plaintext);
        zeroize_rings(&mut r_c);
        zeroize_rings(&mut e_u);
        return Err(GateReleaseError::DecryptionFailed);
    }

    Ok(WitnessKemOpening {
        plaintext,
        m_rand,
        r_c,
        e_u,
    })
}

/// Self-proving `64 B` `seed_i` court slashing (`0` NIZKs, exposes `0` honest seats, never frames
/// an honest seat!).
///
/// 1. Verifies seat `i`'s PQ signature FIRST (forged messages return
///    [`GateReleaseError::UnauthenticatedPartialShare`] and can never frame seat `i`).
/// 2. Deterministically recomputes `(ek', dk') = ML-KEM-1024.KeyGen_internal(seed_i[..32], seed_i[32..])`
///    and checks `ek' == partial.ek_eph_i` + `verify_eph_merkle_proof` (if Bob submits a bogus
///    `seed_i`, returns `InvalidEvidenceNoSlash` — zero framing!).
/// 3. Decapsulates `partial.kem_ct` with `dk'` and verifies SIV + `Ring71Coeff` wire validity:
///    any malformed `kem_ct` / AEAD / encoding deterministically convicts seat `i`!
/// 4. If `opened_r_c_and_e_u` is provided (verified against `ct.u_compressed` and short `eta` bounds),
///    checks `||d^{(i)} - <abort_key_i, r_c>||_inf <= params.max_honest_share_residual`:
///    honest seats satisfy this deterministically (`HonestShareExonerated`), while any seat that
///    signed a corrupted `d^{(i)}` is deterministically convicted (`Slashed`)!
pub fn verify_eph_seed_fault_slash(
    params: &WitnessKemParams,
    mpk: &WitnessKemMasterPk,
    ct: &WitnessKemCiphertext,
    partial: &BlindedPartialDecryption,
    seed_i_64b: &[u8; 64],
    merkle_path_i: &[[u8; 32]],
    opened_r_c_and_e_u: Option<(&[Ring71Coeff], &[Ring71Coeff])>,
) -> Result<WibeFaultSlashVerdict, GateReleaseError> {
    // 1. Authenticate seat signature FIRST (zero framing of honest seats by unauthenticated forgeries).
    verify_blinded_partial_signature(params, mpk, partial)?;
    let seat = partial.seat_idx as usize;
    let k = params.profile.module_rank();
    if partial.gate_id != ct.gate_id || partial.ct_u_hash != ct.u_hash() {
        return Ok(WibeFaultSlashVerdict::InvalidEvidenceNoSlash);
    }

    // 2. Deterministically recompute `(ek', dk')` from ONLY culprit seat `i`'s `64 B` `seed_i`.
    let mut d_seed = [0u8; 32];
    let mut z_seed = [0u8; 32];
    d_seed.copy_from_slice(&seed_i_64b[..32]);
    z_seed.copy_from_slice(&seed_i_64b[32..64]);
    let dk_eph_i = MlKem1024DecapsKey::keygen_from_seed(&d_seed, &z_seed);
    zeroize_bytes(&mut d_seed);
    zeroize_bytes(&mut z_seed);

    if dk_eph_i.encapsulation_key() != &partial.ek_eph_i
        || !verify_eph_merkle_proof(
            &partial.eph_root,
            seat,
            params.sharing.rows,
            &partial.ek_eph_i,
            merkle_path_i,
        )
    {
        return Ok(WibeFaultSlashVerdict::InvalidEvidenceNoSlash);
    }

    // 3. Unblind `d^{(i)}`; any malformed `kem_ct`, bad SIV tag, or non-canonical `Ring71` convicts!
    let Ok(d_i) = unblind_partial_decryption(&dk_eph_i, partial) else {
        return Ok(WibeFaultSlashVerdict::Slashed {
            culprit: seat,
            reason: WibeFaultReason::MalformedBlindedShare,
        });
    };

    // 4. Algebraic consistency check against `abort_key_i` using verified `(r_c, e_u)` (`H-05` / `F-04`).
    //    When `opened_r_c_and_e_u` is `None`, NEVER exonerate an algebraically unchecked share!
    let Some((r_c, e_u)) = opened_r_c_and_e_u else {
        return Ok(WibeFaultSlashVerdict::UnprovenMissingOpening { seat_idx: seat });
    };
    let eta = params.profile.short_eta() as u64;
    if r_c.len() != k
        || e_u.len() != k
        || mpk.abort_keys.len() != params.sharing.rows
        || mpk.abort_keys[seat].len() != k
        || matrix_norm_inf(r_c) > eta
        || matrix_norm_inf(e_u) > eta
    {
        return Ok(WibeFaultSlashVerdict::InvalidEvidenceNoSlash);
    }
    let u_recomp = mul_a_matrix_plus_e(&params.a_t_ntt, k, 1, r_c, e_u);
    let u_recomp_bytes = compress_u_48(&u_recomp);
    if u_recomp_bytes != ct.u_compressed {
        return Ok(WibeFaultSlashVerdict::InvalidEvidenceNoSlash);
    }
    let mut expected = Ring71Acc::ZERO;
    for row in 0..k {
        expected.add_assign(&mpk.abort_keys[seat][row].to_ntt().mul(&r_c[row].to_ntt()));
    }
    let residual = d_i.sub(&expected.reduce());
    if residual.norm_inf() > params.max_honest_share_residual {
        return Ok(WibeFaultSlashVerdict::Slashed {
            culprit: seat,
            reason: WibeFaultReason::InconsistentPartialDecryption,
        });
    }

    Ok(WibeFaultSlashVerdict::HonestShareExonerated { seat_idx: seat })
}

// ---- `DRGWIBE1` Internal Helpers ----

fn expand_wibe_crs_matrix(crs_seed: &[u8; 32], k: usize) -> Vec<Ring71Coeff> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/WIBE1/CRS-A/v1");
    xof.absorb(crs_seed);
    xof.absorb_u32(k as u32);
    (0..(k * k))
        .map(|_| Ring71Coeff(core::array::from_fn(|_| xof.squeeze_fp())))
        .collect()
}

#[inline]
fn compress_p61(x: u64, d: u32) -> u64 {
    let p = P as u128;
    let num = ((x as u128) << d) + (p >> 1);
    ((num / p) as u64) & ((1u64 << d) - 1)
}

#[inline]
fn decompress_p61(y: u64, d: u32) -> Fp {
    let p = P as u128;
    let num = (y as u128) * p + (1u128 << (d - 1));
    Fp::new((num >> d) as u64)
}

fn compress_u_48(u: &[Ring71Coeff]) -> Vec<u8> {
    let mut out = Vec::with_capacity(u.len() * DEG71 * 6);
    for elem in u {
        for &c in &elem.0 {
            let q = compress_p61(c.value(), WIBE_COMPRESS_DU_BITS);
            out.extend_from_slice(&q.to_le_bytes()[..6]);
        }
    }
    out
}

fn decompress_u_48(bytes: &[u8], k: usize) -> Result<Vec<Ring71Coeff>, GateReleaseError> {
    if bytes.len() != k * DEG71 * 6 {
        return Err(GateReleaseError::DecryptionFailed);
    }
    let mut out = Vec::with_capacity(k);
    let mut off = 0usize;
    for _ in 0..k {
        let mut coeffs = [Fp::ZERO; DEG71];
        for coeff in &mut coeffs {
            let mut le = [0u8; 8];
            le[..6].copy_from_slice(&bytes[off..off + 6]);
            off += 6;
            let q = u64::from_le_bytes(le);
            *coeff = decompress_p61(q, WIBE_COMPRESS_DU_BITS);
        }
        out.push(Ring71Coeff(coeffs));
    }
    Ok(out)
}

fn compress_v_10(v: &Ring71Coeff) -> [u8; WIBE_V_COMPRESSED_BYTES] {
    let mut out = [0u8; WIBE_V_COMPRESSED_BYTES];
    let mut bit_pos = 0usize;
    for &c in &v.0 {
        let q = compress_p61(c.value(), WIBE_COMPRESS_DV_BITS);
        for b in 0..WIBE_COMPRESS_DV_BITS as usize {
            if (q >> b) & 1 == 1 {
                out[bit_pos >> 3] |= 1u8 << (bit_pos & 7);
            }
            bit_pos += 1;
        }
    }
    out
}

fn decompress_v_10(bytes: &[u8; WIBE_V_COMPRESSED_BYTES]) -> Result<Ring71Coeff, GateReleaseError> {
    // 70 * 10 = 700 bits = 87 * 8 + 4 -> top 4 bits of byte 87 must be zero.
    if (bytes[WIBE_V_COMPRESSED_BYTES - 1] >> 4) != 0 {
        return Err(GateReleaseError::DecryptionFailed);
    }
    let mut coeffs = [Fp::ZERO; DEG71];
    let mut bit_pos = 0usize;
    for coeff in &mut coeffs {
        let mut q = 0u64;
        for b in 0..WIBE_COMPRESS_DV_BITS as usize {
            let bit = (bytes[bit_pos >> 3] >> (bit_pos & 7)) & 1;
            q |= (bit as u64) << b;
            bit_pos += 1;
        }
        *coeff = decompress_p61(q, WIBE_COMPRESS_DV_BITS);
    }
    Ok(Ring71Coeff(coeffs))
}

/// Encode 256 bits (`32 B`) into ONE `Ring71Coeff` carrier at `4 bits/coeff` across coefficients
/// `0..64` (`c_j = round(nib_j * p61 / 16)`).
fn encode_key_4bit_256(key: &[u8; 32]) -> Ring71Coeff {
    let mut coeffs = [Fp::ZERO; DEG71];
    let p = P as u128;
    for byte_idx in 0..32usize {
        let b = key[byte_idx];
        let lo = (b & 0x0F) as u128;
        let hi = (b >> 4) as u128;
        coeffs[2 * byte_idx] = Fp::new(((lo * p + 8) / 16) as u64);
        coeffs[2 * byte_idx + 1] = Fp::new(((hi * p + 8) / 16) as u64);
    }
    Ring71Coeff(coeffs)
}

/// Threshold-decode 256 bits (`32 B`) from ONE noisy `Ring71Coeff` carrier (`4 bits/coeff`, exact
/// whenever `|err| < floor(p61 / 32) - 1`).
fn decode_key_4bit_256(carrier: &Ring71Coeff) -> [u8; 32] {
    let mut key = [0u8; 32];
    let p = P as u128;
    let half_p = p >> 1;
    for byte_idx in 0..32usize {
        let c_lo = carrier.0[2 * byte_idx].value() as u128;
        let c_hi = carrier.0[2 * byte_idx + 1].value() as u128;
        let lo = (((c_lo * 16 + half_p) / p) as u8) & 0x0F;
        let hi = (((c_hi * 16 + half_p) / p) as u8) & 0x0F;
        key[byte_idx] = lo | (hi << 4);
    }
    key
}

fn wibe_fo_derive_coins(
    m_rand: &[u8; 32],
    gate_id: &[u8; 32],
    mpk_hash: &[u8; 32],
) -> ([u8; 32], [u8; 32]) {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/WIBE/FO/v1");
    xof.absorb(m_rand);
    xof.absorb(gate_id);
    xof.absorb(mpk_hash);
    let mut buf = [0u8; 64];
    xof.squeeze(&mut buf);
    let mut k_sym = [0u8; 32];
    let mut r_seed = [0u8; 32];
    k_sym.copy_from_slice(&buf[..32]);
    r_seed.copy_from_slice(&buf[32..64]);
    zeroize_bytes(&mut buf);
    (k_sym, r_seed)
}

fn wibe_compute_compressed_uv(
    params: &WitnessKemParams,
    b_master: &[Ring71Coeff],
    r_seed: &[u8; 32],
    m_rand: &[u8; 32],
) -> (
    Vec<u8>,
    [u8; WIBE_V_COMPRESSED_BYTES],
    Vec<Ring71Coeff>,
    Vec<Ring71Coeff>,
    Vec<Ring71Coeff>,
) {
    let k = params.profile.module_rank();
    let eta = params.profile.short_eta();
    let mut rng = XofRng::from_seed(*r_seed);
    let r_c = sample_bounded_matrix(&mut rng, k, 1, eta);
    let e_u = sample_bounded_matrix(&mut rng, k, 1, eta);
    let mut e_v = sample_bounded_matrix(&mut rng, 1, 1, eta);

    let u_vec = mul_a_matrix_plus_e(&params.a_t_ntt, k, 1, &r_c, &e_u);
    let u_compressed = compress_u_48(&u_vec);

    let delta_b = scale_matrix(b_master, params.sharing.clearing_delta);
    let mut v_acc = Ring71Acc::ZERO;
    for row in 0..k {
        v_acc.add_assign(&delta_b[row].to_ntt().mul(&r_c[row].to_ntt()));
    }
    let mut encoded = encode_key_4bit_256(m_rand);
    let v_ring = v_acc.reduce().add(&e_v[0]).add(&encoded);
    let v_compressed = compress_v_10(&v_ring);
    zeroize_rings(&mut e_v);
    encoded = Ring71Coeff::ZERO;
    core::hint::black_box(&encoded);
    (u_compressed, v_compressed, r_c, e_u, u_vec)
}

fn init_wibe_wf_transcript(
    crs_seed: &[u8; 32],
    gate_id: &[u8; 32],
    u_compressed: &[u8],
    v_compressed: &[u8; WIBE_V_COMPRESSED_BYTES],
    siv_tag: &[u8; 32],
) -> Transcript {
    let mut tr = Transcript::new(b"DRG/WIBE1/CT-WF-PROOF/v1");
    tr.absorb_bytes(b"wibe/crs", crs_seed);
    tr.absorb_bytes(b"wibe/gate", gate_id);
    tr.absorb_bytes(b"wibe/u", u_compressed);
    tr.absorb_bytes(b"wibe/v", v_compressed);
    tr.absorb_bytes(b"wibe/siv", siv_tag);
    tr
}

fn build_wibe_wf_statement<T: WordChannel>(
    params: &WitnessKemParams,
    u_hat_ntt: &[Ring71Ntt],
    tr: &mut T,
) -> LnpStatement {
    let k = params.profile.module_rank();
    let gamma_ntt: Vec<Ring71Ntt> = (0..k)
        .map(|_| sample_uniform71(tr, b"wibe/wf-gamma").to_ntt())
        .collect();
    // `<gamma, A^T r_c + e_eff> = <A gamma, r_c> + <gamma, e_eff> = <gamma, U_hat>`.
    // Since `params.a_t_ntt[r * k + c] == params.a_ntt[c * k + r]`, `(A gamma)[c] = sum_r a_ntt[c * k + r] * gamma[r]`.
    let mut lin = Vec::with_capacity(2 * k);
    for c in 0..k {
        let mut acc = Ring71Acc::ZERO;
        for r in 0..k {
            acc.add_assign(&params.a_ntt[c * k + r].mul(&gamma_ntt[r]));
        }
        lin.push(acc.reduce().to_ntt());
    }
    lin.extend_from_slice(&gamma_ntt);
    let mut rhs_acc = Ring71Acc::ZERO;
    for r in 0..k {
        rhs_acc.add_assign(&gamma_ntt[r].mul(&u_hat_ntt[r]));
    }
    LnpStatement {
        lin,
        rhs: rhs_acc.reduce(),
        traces: Vec::new(),
    }
}

fn prove_wibe_ciphertext_wf(
    params: &WitnessKemParams,
    gate_id: &[u8; 32],
    u_compressed: &[u8],
    v_compressed: &[u8; WIBE_V_COMPRESSED_BYTES],
    siv_tag: &[u8; 32],
    r_c: &[Ring71Coeff],
    e_u: &[Ring71Coeff],
    u_vec: &[Ring71Coeff],
    wf_rng_seed: &[u8; 32],
) -> Result<Vec<u8>, GateReleaseError> {
    let k = params.profile.module_rank();
    let u_hat = decompress_u_48(u_compressed, k)?;
    if u_hat.iter().any(|row| row.norm_inf() <= params.wf_min_row_inf) {
        return Err(GateReleaseError::CiphertextWellFormednessFailed);
    }
    // `e_eff = e_u + (u_hat - u_vec)` satisfies `A^T r_c + e_eff == u_hat (mod p61)` with `||e_eff||_inf <= eta + err_u_max`.
    let mut s = Vec::with_capacity(2 * k);
    s.extend_from_slice(r_c);
    for row in 0..k {
        let delta = u_hat[row].sub(&u_vec[row]);
        s.push(e_u[row].add(&delta));
    }
    let u_hat_ntt: Vec<Ring71Ntt> = u_hat.iter().map(Ring71Coeff::to_ntt).collect();
    let mut tr = init_wibe_wf_transcript(&params.crs_seed, gate_id, u_compressed, v_compressed, siv_tag);
    let mut rng = XofRng::from_seed(*wf_rng_seed);
    let prove_res = prove_lnp_lite(
        params.wf_crs(),
        &params.wf_shape,
        &mut tr,
        &s,
        |ch| build_wibe_wf_statement(params, &u_hat_ntt, ch),
        &mut rng,
    );
    zeroize_rings(&mut s);
    let (proof, _) = prove_res.map_err(|_| GateReleaseError::CiphertextWellFormednessFailed)?;
    let bytes = proof.to_bytes(&params.wf_shape);
    if bytes.len() > MAX_WIBE_WF_PROOF_BYTES {
        return Err(GateReleaseError::CiphertextWellFormednessFailed);
    }
    Ok(bytes)
}

fn hash_wibe_header(
    gate_id: &[u8; 32],
    u_compressed: &[u8],
    v_compressed: &[u8; WIBE_V_COMPRESSED_BYTES],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/WIBE/CT-HDR/v1");
    h.absorb(gate_id);
    h.absorb_u32(u_compressed.len() as u32);
    h.absorb(u_compressed);
    h.absorb(v_compressed);
    h.digest32()
}

fn xor_wibe_keystream(
    k_sym: &[u8; 32],
    header_digest: &[u8; 32],
    siv_tag: &[u8; 32],
    data: &[u8],
) -> Vec<u8> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/WIBE/SIV-STREAM/v2");
    xof.absorb(k_sym);
    xof.absorb(header_digest);
    xof.absorb(siv_tag);
    let mut out = vec![0u8; data.len()];
    xof.squeeze(&mut out);
    for (o, &b) in out.iter_mut().zip(data.iter()) {
        *o ^= b;
    }
    out
}

fn compute_wibe_siv_tag(k_sym: &[u8; 32], header_digest: &[u8; 32], plaintext: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/WIBE/SIV-TAG/v1");
    h.absorb(k_sym);
    h.absorb(header_digest);
    h.absorb_u64(plaintext.len() as u64);
    h.absorb(plaintext);
    h.digest32()
}

fn wibe_blinded_share_xor(
    k_i: &[u8; 32],
    gate_id: &[u8; 32],
    seat_idx: u32,
    ct_u_hash: &[u8; 32],
    kem_ct: &[u8; MLKEM1024_CT_BYTES],
    siv_tag: &[u8; 32],
    data: &[u8; RING71_WIRE_BYTES],
) -> [u8; RING71_WIRE_BYTES] {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/WIBE/SHARE-STREAM/v2");
    xof.absorb(k_i);
    xof.absorb(gate_id);
    xof.absorb_u32(seat_idx);
    xof.absorb(ct_u_hash);
    xof.absorb(kem_ct);
    xof.absorb(siv_tag);
    let mut out = [0u8; RING71_WIRE_BYTES];
    xof.squeeze(&mut out);
    for (o, &b) in out.iter_mut().zip(data.iter()) {
        *o ^= b;
    }
    out
}

fn wibe_blinded_share_siv(
    k_i: &[u8; 32],
    gate_id: &[u8; 32],
    seat_idx: u32,
    ct_u_hash: &[u8; 32],
    kem_ct: &[u8; MLKEM1024_CT_BYTES],
    plaintext_share: &[u8; RING71_WIRE_BYTES],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/WIBE/SHARE-SIV/v1");
    h.absorb(k_i);
    h.absorb(gate_id);
    h.absorb_u32(seat_idx);
    h.absorb(ct_u_hash);
    h.absorb(kem_ct);
    h.absorb(plaintext_share);
    h.digest32()
}

fn wibe_blinded_partial_auth_digest(
    crs_seed: &[u8; 32],
    seat_idx: u32,
    gate_id: &[u8; 32],
    eph_root: &[u8; 32],
    ek_eph_i: &[u8; MLKEM1024_EK_BYTES],
    ct_u_hash: &[u8; 32],
    kem_ct: &[u8; MLKEM1024_CT_BYTES],
    encrypted_share: &[u8; RING71_WIRE_BYTES],
    siv_tag: &[u8; 32],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/WIBE/BLIND-PARTIAL-AUTH/v1");
    h.absorb(crs_seed);
    h.absorb_u32(seat_idx);
    h.absorb(gate_id);
    h.absorb(eph_root);
    h.absorb(ek_eph_i);
    h.absorb(ct_u_hash);
    h.absorb(kem_ct);
    h.absorb(encrypted_share);
    h.absorb(siv_tag);
    h.digest32()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::authmesh_gate::{
        AuthFailure, AuthGrant, CallAuthenticator, CallAuthority, CallEvidence, DelegationLink,
        Digest50, DischargeToken, GrantScope, HostId, IdCommit, PrincipalGenesis, PrincipalId,
        SignedDischarge, Target, ThirdPartyCaveat, discharge_message, link_message,
    };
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

    fn build_test_eph_tree(
        seed_base: u8,
        n_seats: usize,
    ) -> (
        [u8; 32],
        Vec<[u8; 64]>,
        Vec<MlKem1024DecapsKey>,
        Vec<Vec<[u8; 32]>>,
    ) {
        let mut seeds = Vec::with_capacity(n_seats);
        let mut dks = Vec::with_capacity(n_seats);
        let mut leaves = Vec::with_capacity(n_seats.next_power_of_two());
        for j in 0..n_seats {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRG/WIBE/TEST-EPH/v1");
            h.absorb(&[seed_base]);
            h.absorb_u32(j as u32);
            let mut s = [0u8; 64];
            h.squeeze(&mut s);
            let d: [u8; 32] = s[..32].try_into().unwrap();
            let z: [u8; 32] = s[32..64].try_into().unwrap();
            let dk = MlKem1024DecapsKey::keygen_from_seed(&d, &z);
            leaves.push(wibe_eph_leaf_digest(j, dk.encapsulation_key()));
            seeds.push(s);
            dks.push(dk);
        }
        let width = n_seats.next_power_of_two();
        let pad = {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRG/WIBE/EPH-PAD/v1");
            h.digest32()
        };
        while leaves.len() < width {
            leaves.push(pad);
        }
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let cur = levels.last().unwrap();
            let mut next = Vec::with_capacity(cur.len() / 2);
            for pair in cur.chunks_exact(2) {
                next.push(wibe_eph_node_digest(&pair[0], &pair[1]));
            }
            levels.push(next);
        }
        let root = levels.last().unwrap()[0];
        let mut paths = Vec::with_capacity(n_seats);
        for j in 0..n_seats {
            let mut path = Vec::with_capacity(levels.len() - 1);
            let mut idx = j;
            for lvl in 0..(levels.len() - 1) {
                path.push(levels[lvl][idx ^ 1]);
                idx >>= 1;
            }
            assert!(verify_eph_merkle_proof(
                &root,
                j,
                n_seats,
                dks[j].encapsulation_key(),
                &path
            ));
            paths.push(path);
        }
        (root, seeds, dks, paths)
    }

    /// Symmetric test tags for principals named by their key bytes, so that a gate can pin the
    /// root's key commitment without ML-DSA signing in this crate's tests.
    #[derive(Default)]
    struct MacPinned {
        ring: dregg_authmesh::MacKeyring,
        commits: std::collections::BTreeMap<PrincipalId, IdCommit>,
    }

    impl MacPinned {
        fn enroll(&mut self, key: [u8; 32]) -> PrincipalId {
            let genesis = PrincipalGenesis::of_key(&key);
            self.ring.enroll(genesis.id(), key);
            self.commits.insert(genesis.id(), genesis.commit());
            genesis.id()
        }

        fn tag(&self, principal: PrincipalId, host: &HostId, message: &Digest50) -> Vec<u8> {
            self.ring.tag(principal, &dregg_authmesh::host_bound_message(host, message)).unwrap()
        }
    }

    impl CallAuthenticator for MacPinned {
        type Folded = core::convert::Infallible;
        fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
            self.ring.verify(principal, message, tag)
        }
        fn verify_folded(&self, _: PrincipalId, _: PrincipalId, _: &Digest50, proof: &Self::Folded) -> Option<AuthGrant> {
            match *proof {}
        }
        fn key_commit(&self, principal: PrincipalId) -> Option<IdCommit> {
            self.commits.get(&principal).copied()
        }
    }

    const MESH_HOST: HostId = [0x5E; 32];
    const MESH_TARGET: Target = (71, 42);
    const SETTLE: u64 = 1 << 3;
    const MESH_MAX_ERA: u64 = 50;

    struct Mesh {
        keys: MacPinned,
        payer: PrincipalId,
        payee: PrincipalId,
        auditor: PrincipalId,
        notary: PrincipalId,
        gate: AuthmeshGate,
    }

    fn mesh() -> Mesh {
        let mut keys = MacPinned::default();
        let payer = keys.enroll([0xA1; 32]);
        let payee = keys.enroll([0xA2; 32]);
        let auditor = keys.enroll([0xA3; 32]);
        let notary = keys.enroll([0xA9; 32]);
        let gate = AuthmeshGate::of_root_key(
            MESH_HOST,
            &[0xA1; 32],
            GrantScope::Object(MESH_TARGET.0, MESH_TARGET.1),
            SETTLE,
            MESH_MAX_ERA,
        );
        assert_eq!(gate.root(), payer);
        Mesh { keys, payer, payee, auditor, notary, gate }
    }

    impl Mesh {
        fn grant(&self, holder: PrincipalId, ops_mask: u64) -> AuthGrant {
            AuthGrant {
                root: self.payer,
                holder,
                scope: GrantScope::Object(MESH_TARGET.0, MESH_TARGET.1),
                ops_mask,
                offset: 0,
                cap: 500,
                expiry_era: MESH_MAX_ERA,
                caveats: vec![],
            }
        }

        /// The payer's tagged link to `grant`, presented by `caller` and tagged by `caller` for
        /// `request`.
        fn claim(
            &self,
            caller: PrincipalId,
            grant: AuthGrant,
            evidence: CallEvidence,
            request: ReleaseRequest<'_>,
        ) -> AuthmeshClaim<core::convert::Infallible> {
            let own = AuthGrant::own(self.payer);
            let link_tag = self.keys.tag(self.payer, &MESH_HOST, &link_message(&own, &grant));
            let mut claim = AuthmeshClaim {
                caller,
                target: MESH_TARGET,
                authority: CallAuthority::Chain(vec![DelegationLink { grant, tag: link_tag }]),
                evidence,
                tag: vec![],
            };
            let gate_id = GateCondition::AuthmeshPolicy(self.gate).gate_id();
            let m = self.gate.signing_message(&gate_id, &claim, request);
            claim.tag = self.keys.ring.tag(caller, &m).unwrap();
            claim
        }

        fn discharge(&self, nonce: u64) -> CallEvidence {
            let token = DischargeToken {
                verifier: self.notary,
                caveat_id: 4,
                subject: self.payee,
                target_scope: GrantScope::Object(MESH_TARGET.0, MESH_TARGET.1),
                discharge_nonce: nonce,
                call_bind: None,
                expiry_era: MESH_MAX_ERA,
            };
            let tag = self.keys.tag(self.notary, &MESH_HOST, &discharge_message(&token));
            CallEvidence { amplifier: None, discharges: vec![SignedDischarge { token, tag, transcript: None }] }
        }
    }

    #[test]
    fn authmesh_gate_releases_a_share_only_for_a_presented_grant_at_the_seats_era() {
        let m = mesh();
        let base = WitnessKemParams::setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x4D; 32],
        )
        .unwrap();
        let params = base.clone().with_era(MESH_MAX_ERA);
        let mut dkg_rng = XofRng::from_seed([0x4E; 32]);
        let (mpk, shares) = run_wibe_dealer_free_dkg_with_rng(&params, &mut dkg_rng).unwrap();
        let cond = GateCondition::AuthmeshPolicy(m.gate);
        let ct = encrypt_witness_kem_os(&params, &mpk, &cond, b"payer-tagged link").unwrap();
        let ct_digest = ct.wibe_memo_hash();
        let (eph_root, _seeds, dks, paths) = build_test_eph_tree(0x61, 3);
        let (other_root, _, _, _) = build_test_eph_tree(0x62, 3);
        let ours = ReleaseRequest::BlindedShare { eph_root: &eph_root, ciphertext: &ct_digest };
        let theirs = ReleaseRequest::BlindedShare { eph_root: &other_root, ciphertext: &ct_digest };
        let mut rng = XofRng::from_seed([0x4F; 32]);
        let mut extract = |params: &WitnessKemParams, seat: usize, gate: &AuthmeshGate, claim: &AuthmeshClaim<core::convert::Infallible>| {
            extract_blinded_partial_presented_with_rng(
                params,
                &shares[seat],
                gate,
                &m.keys,
                claim,
                &ct,
                &eph_root,
                dks[seat].encapsulation_key(),
                &paths[seat],
                &mut rng,
            )
        };
        let refused = |r: AuthmeshRefusal| Err::<BlindedPartialDecryption, _>(GateReleaseError::Authmesh(r));

        let good = m.claim(m.payee, m.grant(m.payee, SETTLE), CallEvidence::default(), ours);
        // A seat with no era admits no claim.
        assert_eq!(extract(&base, 0, &m.gate, &good), refused(AuthmeshRefusal::NoEra));
        // A seat past the gate's last era. The grant is still live there: the gate decides.
        let later = WitnessKemParams { era: Some(MESH_MAX_ERA + 1), ..base.clone() };
        let long_grant = AuthGrant { expiry_era: MESH_MAX_ERA + 10, ..m.grant(m.payee, SETTLE) };
        let long = m.claim(m.payee, long_grant, CallEvidence::default(), ours);
        assert_eq!(extract(&later, 0, &m.gate, &long), refused(AuthmeshRefusal::PolicyNotSatisfied));
        // The auditor presents the payee's link.
        let as_auditor = m.claim(m.auditor, m.grant(m.payee, SETTLE), CallEvidence::default(), ours);
        assert_eq!(extract(&params, 0, &m.gate, &as_auditor), refused(AuthmeshRefusal::Auth(AuthFailure::BadLinkTag)));
        // A grant without the required operation verifies and does not satisfy the gate.
        let read_only = m.claim(m.payee, m.grant(m.payee, 1), CallEvidence::default(), ours);
        assert_eq!(extract(&params, 0, &m.gate, &read_only), refused(AuthmeshRefusal::PolicyNotSatisfied));
        // A claim tagged for another `eph_root`.
        let elsewhere = m.claim(m.payee, m.grant(m.payee, SETTLE), CallEvidence::default(), theirs);
        assert_eq!(extract(&params, 0, &m.gate, &elsewhere), refused(AuthmeshRefusal::Auth(AuthFailure::BadCallTag)));
        // A gate pinning a commitment whose index is the payer's but which is not the payer's
        // key: the root is not the principal the seat holds there.
        let mut at_payer = AuthmeshGate { root_commit: PrincipalGenesis::of_key(&[0xB1; 32]).commit(), ..m.gate };
        at_payer.root_commit[..8].copy_from_slice(&m.payer.to_le_bytes());
        assert_eq!(at_payer.root(), m.payer);
        let action = claim_action(&GateCondition::AuthmeshPolicy(at_payer).gate_id(), ours);
        assert_eq!(
            at_payer.check(&m.keys, &good, action, MESH_MAX_ERA, &ConsumedDischarges::default()),
            Err(AuthmeshRefusal::RootKeyNotPinned)
        );
        // A gate that requires no operation is not a condition: no seat checks a claim on it.
        let any_root = AuthmeshGate { required_ops_mask: 0, ..m.gate };
        assert_eq!(GateCondition::AuthmeshPolicy(any_root).validate(), Err(GateReleaseError::InvalidParameters));
        assert_eq!(extract(&params, 0, &any_root, &good), Err(GateReleaseError::InvalidParameters));
        // A seat with a predicate hook does not take this path.
        let hooked = params.clone().with_predicate_verifier(Arc::new(|_, _| true));
        assert_eq!(extract(&hooked, 0, &m.gate, &good), refused(AuthmeshRefusal::HookNotConsulted));

        let b0 = extract(&params, 0, &m.gate, &good).unwrap();
        let b2 = extract(&params, 2, &m.gate, &good).unwrap();
        // The same claim again at one seat.
        assert_eq!(extract(&params, 0, &m.gate, &good), Err(GateReleaseError::ReplayOrDuplicateQuery));
        drop(extract);
        let d0 = unblind_partial_decryption(&dks[0], &b0).unwrap();
        let d2 = unblind_partial_decryption(&dks[2], &b2).unwrap();
        let opening = combine_and_decrypt_witness_kem(&params, &mpk, &ct, &[(0, d0), (2, d2)]).unwrap();
        assert_eq!(opening.plaintext, b"payer-tagged link");
    }

    #[test]
    fn authmesh_gate_consumes_a_one_shot_discharge_once_per_seat() {
        let m = mesh();
        let params = SecGatedParams::setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x6D; 32],
        )
        .unwrap()
        .with_era(MESH_MAX_ERA);
        let (mpk, shares) = run_dealer_free_dkg_os(&params).unwrap();
        let gate = m.gate;
        let caveat = ThirdPartyCaveat { verifier: m.notary, caveat_id: 4 };
        let held = AuthGrant { caveats: vec![caveat], ..m.grant(m.payee, SETTLE) };
        let cond = GateCondition::AuthmeshPolicy(gate);
        let ct = encrypt_offline_os(&params, &mpk, &cond, b"discharged payload").unwrap();
        let claim = |nonce| m.claim(m.payee, held.clone(), m.discharge(nonce), ReleaseRequest::ConditionKey);
        let release = |seat: usize, c: &AuthmeshClaim<core::convert::Infallible>| {
            extract_partial_presented_os(&params, &shares[seat], &gate, &m.keys, c)
        };

        // Without the discharge the caveat holds the grant back.
        let bare = m.claim(m.payee, held.clone(), CallEvidence::default(), ReleaseRequest::ConditionKey);
        assert_eq!(release(0, &bare), Err(GateReleaseError::Authmesh(AuthmeshRefusal::PolicyNotSatisfied)));
        let first = claim(77);
        let p0 = release(0, &first).unwrap();
        let p1 = release(1, &first).unwrap();
        // Seat 0 has consumed discharge 77; seat 2 has not.
        assert_eq!(
            release(0, &first),
            Err(GateReleaseError::Authmesh(AuthmeshRefusal::Auth(AuthFailure::DischargeReplayed)))
        );
        assert!(release(2, &first).is_ok());
        // A fresh discharge is a fresh claim at seat 0.
        assert!(release(0, &claim(78)).is_ok());
        let sk = aggregate_condition_key(&params, &mpk, &cond, &[p0, p1]).unwrap();
        assert_eq!(decrypt_with_condition_key(&params, &sk, &ct).unwrap(), b"discharged payload");
    }

    #[test]
    fn drgwibe1_standard128_sizes_unbounded_claims_and_all_new_gate_conditions() {
        let params = WitnessKemParams::setup(
            SecGatedProfile::Standard128,
            SecAccessPolicy::ExactThreshold {
                threshold: 2,
                num_seats: 3,
            },
            [0x19u8; 32],
        )
        .expect("Standard128 (2, 3) DRGWIBE1 setup");
        assert_eq!(params.bkz_beta, 500, "Ring71 k=43 eta=4 must verify beta=500");
        assert!(
            params.worst_case_decode_noise * 60 < WIBE_4BIT_DECISION_RADIUS,
            "Standard128 (2, 3) must maintain >60x deterministic L_inf margin (noise={}, rad={})",
            params.worst_case_decode_noise,
            WIBE_4BIT_DECISION_RADIUS
        );
        // Verify `(3, 5)` and `(5, 8)` `Standard128` setup deterministically below `p61/32`.
        for (t, n) in [(2usize, 2usize), (3, 5), (5, 8)] {
            let p = WitnessKemParams::setup(
                SecGatedProfile::Standard128,
                SecAccessPolicy::ExactThreshold {
                    threshold: t,
                    num_seats: n,
                },
                [0x2Au8; 32],
            )
            .expect("Standard128 (t, N) DRGWIBE1 setup");
            assert!(p.worst_case_decode_noise < WIBE_4BIT_DECISION_RADIUS);
        }

        let mut dkg_rng = XofRng::from_seed([0x7Cu8; 32]);
        let (mpk, shares) = run_wibe_dealer_free_dkg_with_rng(&params, &mut dkg_rng).unwrap();
        let mpk_bytes = mpk.to_mpk_core_bytes();
        assert_eq!(mpk_bytes.len(), WIBE_STANDARD128_MPK_WIRE_BYTES);
        assert_eq!(mpk_bytes.len(), 22_984);
        let (dec_crs, dec_b) = WitnessKemMasterPk::decode_mpk_core_bytes(43, &mpk_bytes).unwrap();
        assert_eq!(dec_crs, mpk.crs_seed);
        assert_eq!(dec_b, mpk.b_master);

        // Build notary PQ keypair for `pqtlsn` / DKIM witnesses.
        let mut notary_rng = XofRng::from_seed([0x88u8; 32]);
        let (notary_pk, notary_sk) = PqSecretKey::keygen_with_rng(
            PqAdaptorParams::new(SecurityTier::Everyday80),
            &mut notary_rng,
        )
        .unwrap();
        let notary_anchor = GatePredicateWitness::vk_anchor_digest(&notary_pk);

        // Q = 40 distinct claims (more than SecGatedRelease's ~25 SelectorCollision cap) with zero
        // SelectorCollision, over the DKIM identity gate and the theorem gate. The pqtlsn identity
        // gates are claimed with real receipts, each fixing one `eph_root` (its statement's
        // context), and Authmesh gates have their own tests below.
        for q_idx in 0..40u32 {
            let (eph_root, _seeds, dks, paths) = build_test_eph_tree((q_idx as u8).wrapping_add(1), 3);
            let (cond, wit) = match q_idx % 4 {
                0..=2 => {
                    let email = format!("alice{q_idx}@dregg.org");
                    let dkim_hdr = b"DKIM-Signature: v=1; d=dregg.org".to_vec();
                    let d = GatePredicateWitness::dkim_receipt_digest(
                        &notary_anchor,
                        &email,
                        &eph_root,
                        &dkim_hdr,
                    );
                    let sig = pq_sign(&notary_sk, &d).unwrap();
                    (
                        GateCondition::DkimEmail {
                            email_lc: email.clone(),
                            selector_domain_root: notary_anchor,
                        },
                        GatePredicateWitness::DkimEmailReceipt {
                            email_lc: email,
                            dkim_header_bytes: dkim_hdr,
                            eph_root,
                            dkim_attestation: Some((notary_pk.clone(), sig)),
                        },
                    )
                }
                _ => sample_theorem_gate(q_idx as u8),
            };

            let payload = format!("50 USDC DRGPOOL5 claim_seed + AuthGrant #{q_idx}");
            let ct = encrypt_witness_kem_os(&params, &mpk, &cond, payload.as_bytes()).unwrap();
            assert_eq!(ct.header_wire_bytes().len(), WIBE_STANDARD128_HEADER_BYTES);
            assert_eq!(ct.header_wire_bytes().len(), 18_212);
            let encoded = ct.encode();
            assert_eq!(WitnessKemCiphertext::decode(&encoded).unwrap(), ct);

            // Front-running resistance: passing a different `eph_root` MUST be rejected!
            if q_idx == 0 {
                let (other_root, _, other_dks, other_paths) = build_test_eph_tree(0xFE, 3);
                assert_eq!(
                    extract_blinded_partial_os(
                        &params,
                        &shares[0],
                        &cond,
                        &wit,
                        &ct,
                        &other_root,
                        other_dks[0].encapsulation_key(),
                        &other_paths[0],
                    ),
                    Err(GateReleaseError::PredicateUnsatisfied)
                );
            }

            // 1-round recipient-blinded extraction from 2 of 3 seats.
            let b0 = extract_blinded_partial_os(
                &params,
                &shares[0],
                &cond,
                &wit,
                &ct,
                &eph_root,
                dks[0].encapsulation_key(),
                &paths[0],
            )
            .unwrap();
            let b2 = extract_blinded_partial_os(
                &params,
                &shares[2],
                &cond,
                &wit,
                &ct,
                &eph_root,
                dks[2].encapsulation_key(),
                &paths[2],
            )
            .unwrap();
            assert_eq!(b0.blinded_payload_wire_bytes(), 2_170);
            verify_blinded_partial_signature(&params, &mpk, &b0).unwrap();
            verify_blinded_partial_signature(&params, &mpk, &b2).unwrap();

            // Wrong seat decapsulation key cannot unblind seat 0's share.
            assert!(unblind_partial_decryption(&dks[1], &b0).is_err());

            let d0 = unblind_partial_decryption(&dks[0], &b0).unwrap();
            let d2 = unblind_partial_decryption(&dks[2], &b2).unwrap();
            let opening =
                combine_and_decrypt_witness_kem(&params, &mpk, &ct, &[(0, d0), (2, d2)]).unwrap();
            assert_eq!(opening.plaintext, payload.as_bytes());
        }
    }

    #[test]
    fn drgwibe1_zero_nizk_64b_seed_fault_slashing_and_zero_honest_framing() {
        let params = WitnessKemParams::setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold {
                threshold: 2,
                num_seats: 3,
            },
            [0x44u8; 32],
        )
        .unwrap();
        let mut dkg_rng = XofRng::from_seed([0x55u8; 32]);
        let (mpk, shares) = run_wibe_dealer_free_dkg_with_rng(&params, &mut dkg_rng).unwrap();
        let (eph_root, seeds, dks, paths) = build_test_eph_tree(0x77, 3);

        let mut notary_rng = XofRng::from_seed([0x91u8; 32]);
        let (notary_pk, notary_sk) = PqSecretKey::keygen_with_rng(
            PqAdaptorParams::new(SecurityTier::Everyday80),
            &mut notary_rng,
        )
        .unwrap();
        let anchor = GatePredicateWitness::vk_anchor_digest(&notary_pk);
        let cond = GateCondition::DkimEmail {
            email_lc: "emberian@dregg.org".to_string(),
            selector_domain_root: anchor,
        };
        let hdr = b"DKIM-Signature: v=1; d=dregg.org".to_vec();
        let d = GatePredicateWitness::dkim_receipt_digest(&anchor, "emberian@dregg.org", &eph_root, &hdr);
        let wit = GatePredicateWitness::DkimEmailReceipt {
            email_lc: "emberian@dregg.org".to_string(),
            dkim_header_bytes: hdr,
            eph_root,
            dkim_attestation: Some((notary_pk, pq_sign(&notary_sk, &d).unwrap())),
        };

        let ct = encrypt_witness_kem_os(&params, &mpk, &cond, b"escrow-secret-50-usdc").unwrap();

        // Honest seats 0 and 1 decrypt cleanly and recover `(r_c, e_u)`.
        let b0 = extract_blinded_partial_os(
            &params,
            &shares[0],
            &cond,
            &wit,
            &ct,
            &eph_root,
            dks[0].encapsulation_key(),
            &paths[0],
        )
        .unwrap();
        let b1 = extract_blinded_partial_os(
            &params,
            &shares[1],
            &cond,
            &wit,
            &ct,
            &eph_root,
            dks[1].encapsulation_key(),
            &paths[1],
        )
        .unwrap();
        let d0 = unblind_partial_decryption(&dks[0], &b0).unwrap();
        let d1 = unblind_partial_decryption(&dks[1], &b1).unwrap();
        let opening =
            combine_and_decrypt_witness_kem(&params, &mpk, &ct, &[(0, d0), (1, d1)]).unwrap();
        assert_eq!(opening.plaintext, b"escrow-secret-50-usdc");

        // Zero honest-seat framing:
        // (a) Submitting honest seat 0's genuine `seed_0` exonerates seat 0!
        assert_eq!(
            verify_eph_seed_fault_slash(
                &params,
                &mpk,
                &ct,
                &b0,
                &seeds[0],
                &paths[0],
                Some((&opening.r_c, &opening.e_u)),
            )
            .unwrap(),
            WibeFaultSlashVerdict::HonestShareExonerated { seat_idx: 0 }
        );
        // (b) Submitting a bogus `seed_0` (e.g., seat 1's seed) returns `InvalidEvidenceNoSlash`!
        assert_eq!(
            verify_eph_seed_fault_slash(
                &params,
                &mpk,
                &ct,
                &b0,
                &seeds[1],
                &paths[0],
                Some((&opening.r_c, &opening.e_u)),
            )
            .unwrap(),
            WibeFaultSlashVerdict::InvalidEvidenceNoSlash
        );
        // (c) Third-party tampering without seat 0's `auth_sk` returns `UnauthenticatedPartialShare`!
        let mut framed_b0 = b0.clone();
        framed_b0.encrypted_share[0] ^= 0xFF;
        assert_eq!(
            verify_eph_seed_fault_slash(&params, &mpk, &ct, &framed_b0, &seeds[0], &paths[0], None),
            Err(GateReleaseError::UnauthenticatedPartialShare { claimed_seat: 0 })
        );

        // Case 1: Malicious seat 2 signs a corrupted algebraic `d^{(2)}` -> deterministically slashed
        // using ONLY seat 2's `64 B` `seed_2` (honest seats 0 and 1's seeds never touched!).
        let mut bad_rng = XofRng::from_seed([0xCCu8; 32]);
        let mut corrupt_d2 = Ring71Coeff::ZERO;
        corrupt_d2.0[0] = Fp::new(P / 4);
        let b2_bad_alg = sign_blinded_partial_share_with_rng(
            &params,
            &shares[2],
            cond.gate_id(),
            eph_root,
            *dks[2].encapsulation_key(),
            ct.u_hash(),
            &corrupt_d2,
            &mut bad_rng,
        )
        .unwrap();
        assert_eq!(
            verify_eph_seed_fault_slash(
                &params,
                &mpk,
                &ct,
                &b2_bad_alg,
                &seeds[2],
                &paths[2],
                Some((&opening.r_c, &opening.e_u)),
            )
            .unwrap(),
            WibeFaultSlashVerdict::Slashed {
                culprit: 2,
                reason: WibeFaultReason::InconsistentPartialDecryption,
            }
        );

        // Case 2: Malicious seat 2 signs a garbage `kem_ct` / `siv_tag` -> deterministically slashed
        // with `None` (does not even require opening `r_c`!) using ONLY `seed_2`!
        let mut b2_bad_kem = b2_bad_alg;
        b2_bad_kem.kem_ct[7] ^= 0x55;
        let bad_msg = wibe_blinded_partial_auth_digest(
            &params.crs_seed,
            b2_bad_kem.seat_idx,
            &b2_bad_kem.gate_id,
            &b2_bad_kem.eph_root,
            &b2_bad_kem.ek_eph_i,
            &b2_bad_kem.ct_u_hash,
            &b2_bad_kem.kem_ct,
            &b2_bad_kem.encrypted_share,
            &b2_bad_kem.siv_tag,
        );
        b2_bad_kem.auth_sig = pq_sign_with_rng(&shares[2].auth_sk, &bad_msg, &mut bad_rng).unwrap();
        assert_eq!(
            verify_eph_seed_fault_slash(&params, &mpk, &ct, &b2_bad_kem, &seeds[2], &paths[2], None)
                .unwrap(),
            WibeFaultSlashVerdict::Slashed {
                culprit: 2,
                reason: WibeFaultReason::MalformedBlindedShare,
            }
        );

        // H-05 / F-04 negative test: decryptable but algebraically corrupted share with `None`
        // opening MUST return `UnprovenMissingOpening` and NEVER `HonestShareExonerated`!
        let b2_bad_alg_again = sign_blinded_partial_share_with_rng(
            &params,
            &shares[2],
            cond.gate_id(),
            eph_root,
            *dks[2].encapsulation_key(),
            ct.u_hash(),
            &corrupt_d2,
            &mut bad_rng,
        )
        .unwrap();
        assert_eq!(
            verify_eph_seed_fault_slash(&params, &mpk, &ct, &b2_bad_alg_again, &seeds[2], &paths[2], None)
                .unwrap(),
            WibeFaultSlashVerdict::UnprovenMissingOpening { seat_idx: 2 }
        );
    }

    #[test]
    fn drgwibe1_closes_chosen_u_oracle_replay_dkg_framing_crs_reuse_and_siv_reuse() {
        let params = WitnessKemParams::setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold {
                threshold: 2,
                num_seats: 3,
            },
            [0x61u8; 32],
        )
        .unwrap();
        let mut dkg_rng = XofRng::from_seed([0x62u8; 32]);
        let (mpk, shares) = run_wibe_dealer_free_dkg_with_rng(&params, &mut dkg_rng).unwrap();

        let mut notary_rng = XofRng::from_seed([0x63u8; 32]);
        let (notary_pk, notary_sk) = PqSecretKey::keygen_with_rng(
            PqAdaptorParams::new(SecurityTier::Everyday80),
            &mut notary_rng,
        )
        .unwrap();
        let anchor = GatePredicateWitness::vk_anchor_digest(&notary_pk);

        // M-12: uppercase handle rejected identically at encryption time.
        let bad_upper_cond = GateCondition::PqtlsnGithubHandle {
            handle_lc: "Alice".to_string(),
            seat_pins: vec![[0x11; 32]],
            trust_anchors: vec![vec![0x30]],
        };
        assert_eq!(
            encrypt_witness_kem_os(&params, &mpk, &bad_upper_cond, b"nope"),
            Err(GateReleaseError::InvalidParameters)
        );

        let cond = GateCondition::DkimEmail {
            email_lc: "alice@dregg.org".to_string(),
            selector_domain_root: anchor,
        };
        let (eph_root_1, _s1, dks_1, paths_1) = build_test_eph_tree(0x11, 3);
        let (eph_root_2, _s2, dks_2, paths_2) = build_test_eph_tree(0x22, 3);
        let hdr = b"DKIM-Signature: v=1; d=dregg.org".to_vec();
        let d1 = GatePredicateWitness::dkim_receipt_digest(&anchor, "alice@dregg.org", &eph_root_1, &hdr);
        let wit1 = GatePredicateWitness::DkimEmailReceipt {
            email_lc: "alice@dregg.org".to_string(),
            dkim_header_bytes: hdr.clone(),
            eph_root: eph_root_1,
            dkim_attestation: Some((notary_pk.clone(), pq_sign(&notary_sk, &d1).unwrap())),
        };
        let d2 = GatePredicateWitness::dkim_receipt_digest(&anchor, "alice@dregg.org", &eph_root_2, &hdr);
        let wit2 = GatePredicateWitness::DkimEmailReceipt {
            email_lc: "alice@dregg.org".to_string(),
            dkim_header_bytes: hdr,
            eph_root: eph_root_2,
            dkim_attestation: Some((notary_pk, pq_sign(&notary_sk, &d2).unwrap())),
        };

        // H-18: repeated `m_rand` on two equal-length plaintexts produces independent keystreams!
        let fixed_m = [0xABu8; 32];
        let pt1 = b"SECRET_PAYLOAD_ALPHA_00000000001";
        let pt2 = b"SECRET_PAYLOAD_BRAVO_00000000002";
        let ct1 = encrypt_witness_kem_with_m_rand(&params, &mpk, &cond, pt1, &fixed_m).unwrap();
        let ct2 = encrypt_witness_kem_with_m_rand(&params, &mpk, &cond, pt2, &fixed_m).unwrap();
        assert_ne!(ct1.siv_tag, ct2.siv_tag);
        let ct_xor: Vec<u8> = ct1
            .encrypted_payload
            .iter()
            .zip(&ct2.encrypted_payload)
            .map(|(a, b)| a ^ b)
            .collect();
        let pt_xor: Vec<u8> = pt1.iter().zip(pt2.iter()).map(|(a, b)| a ^ b).collect();
        assert_ne!(ct_xor, pt_xor, "H-18 true SIV must prevent keystream reuse");
        // M-11: distinct payloads must yield distinct `wibe_memo_hash`.
        assert_ne!(ct1.wibe_memo_hash(), ct2.wibe_memo_hash());

        // C-02 attack A: sparse chosen one-row `U` rejected BEFORE partial extraction!
        let mut sparse_ct = ct1.clone();
        sparse_ct.u_compressed.fill(0);
        sparse_ct.u_compressed[0] = 0xFF;
        assert_eq!(
            extract_blinded_partial_os(
                &params,
                &shares[0],
                &cond,
                &wit1,
                &sparse_ct,
                &eph_root_1,
                dks_1[0].encapsulation_key(),
                &paths_1[0],
            ),
            Err(GateReleaseError::CiphertextWellFormednessFailed)
        );

        // C-02 attack B: tampered dense `U` with replayed `Π_wf` rejected BEFORE partial extraction!
        let mut tampered_u_ct = ct1.clone();
        tampered_u_ct.u_compressed[17] ^= 0x40;
        assert_eq!(
            extract_blinded_partial_os(
                &params,
                &shares[0],
                &cond,
                &wit1,
                &tampered_u_ct,
                &eph_root_1,
                dks_1[0].encapsulation_key(),
                &paths_1[0],
            ),
            Err(GateReleaseError::CiphertextWellFormednessFailed)
        );

        // First honest extraction on `ct1` succeeds.
        let _b0 = extract_blinded_partial_os(
            &params,
            &shares[0],
            &cond,
            &wit1,
            &ct1,
            &eph_root_1,
            dks_1[0].encapsulation_key(),
            &paths_1[0],
        )
        .unwrap();

        // C-02 attack C: repeating the SAME `U` on the same seat even with a fresh `eph_root_2`
        // and fresh witness MUST be rejected (`ReplayOrDuplicateQuery`)!
        assert_eq!(
            extract_blinded_partial_os(
                &params,
                &shares[0],
                &cond,
                &wit2,
                &ct1,
                &eph_root_2,
                dks_2[0].encapsulation_key(),
                &paths_2[0],
            ),
            Err(GateReleaseError::ReplayOrDuplicateQuery)
        );

        // H-03 attack: replaying the SAME witness (`wit1`) against a brand-new ciphertext `ct_fresh`
        // MUST be rejected (`ReplayOrDuplicateQuery`)!
        let ct_fresh = encrypt_witness_kem_os(&params, &mpk, &cond, b"second escrow").unwrap();
        assert_eq!(
            extract_blinded_partial_os(
                &params,
                &shares[0],
                &cond,
                &wit1,
                &ct_fresh,
                &eph_root_1,
                dks_1[0].encapsulation_key(),
                &paths_1[0],
            ),
            Err(GateReleaseError::ReplayOrDuplicateQuery)
        );

        // H-04 attack: cross-CRS share reuse MUST be rejected before extraction!
        let other_params = WitnessKemParams::setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold {
                threshold: 2,
                num_seats: 3,
            },
            [0x71u8; 32],
        )
        .unwrap();
        assert_eq!(
            extract_blinded_partial_os(
                &other_params,
                &shares[0],
                &cond,
                &wit2,
                &ct_fresh,
                &eph_root_2,
                dks_2[0].encapsulation_key(),
                &paths_2[0],
            ),
            Err(GateReleaseError::ReplayOrDuplicateQuery)
        );

        // H-01 attack: third-party network tampering of an honest dealer's DKG broadcast or private
        // package MUST return neutral `UnauthenticatedDkgMessage`, NEVER framing `InvalidDkgContribution`!
        let mut dkg_rng2 = XofRng::from_seed([0x99u8; 32]);
        let mut bcasts = Vec::new();
        let mut all_pkgs = Vec::new();
        for i in 0..3 {
            let (b, p) = wibe_dkg_deal_seat_with_rng(&params, i, &mut dkg_rng2).unwrap();
            bcasts.push(b);
            all_pkgs.push(p);
        }
        let mut framed_bcasts = bcasts.clone();
        framed_bcasts[1].b_i[0].0[0] += Fp::ONE;
        assert_eq!(
            wibe_dkg_derive_master_pk(&params, &framed_bcasts),
            Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: 1 })
        );
        let mut incoming_0: Vec<WitnessKemDkgPrivatePackage> =
            (0..3).map(|i| all_pkgs[i][0].clone()).collect();
        incoming_0[2].s_share[0].0[0] += Fp::ONE;
        assert_eq!(
            wibe_dkg_finalize_seat(&params, 0, &bcasts, &incoming_0).unwrap_err(),
            GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: 2 }
        );
    }

    /// The GitHub and web-origin gates on real `pqtlsn-receipt/6` fixtures from pqtlsn's offline
    /// TLS 1.3 server (`panzk-zktls/tests/fixtures/pqtlsn/gate-*`): each statement's `context` is
    /// the claimant's `eph_root`.
    #[test]
    fn pqtlsn_gates_release_for_a_receipt_bound_to_the_claimants_eph_root() {
        const GITHUB: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/gate-github-user.pqtlsn"
        ));
        const GITHUB_PINS: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/gate-github-user.pins.hex"
        ));
        const GITHUB_ROOT: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/gate-github-user.root.der"
        ));
        const DNS: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/gate-dns-origin.pqtlsn"
        ));
        const DNS_PINS: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/gate-dns-origin.pins.hex"
        ));
        const DNS_ROOT: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/gate-dns-origin.root.der"
        ));
        let pins = |hex: &str| -> Vec<[u8; 32]> {
            hex.lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .map(|l| core::array::from_fn(|i| u8::from_str_radix(&l[2 * i..2 * i + 2], 16).unwrap()))
                .collect()
        };
        let context = |receipt: &[u8], hex: &str| {
            panzk_zktls::pqtlsn_receipt::verify_receipt(receipt, &pins(hex)).unwrap().statement.core.context
        };
        let params = SecGatedParams::setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x6E; 32],
        )
        .unwrap();

        // GitHub: the receipt's `login` under the pinned seats and root, bound to its eph_root.
        let gh_eph = context(GITHUB, GITHUB_PINS);
        let gh = GateCondition::PqtlsnGithubHandle {
            handle_lc: "emberian".into(),
            seat_pins: pins(GITHUB_PINS),
            trust_anchors: vec![GITHUB_ROOT.to_vec()],
        };
        let gh_wit = GatePredicateWitness::PqtlsnGithubReceipt { receipt: GITHUB.to_vec(), eph_root: gh_eph };
        assert!(gh_wit.verify_for(&params, &gh));
        assert_eq!(gh_wit.bound_eph_root(), Some(gh_eph));
        let with = |f: &dyn Fn(&mut GateCondition)| {
            let mut c = gh.clone();
            f(&mut c);
            assert_ne!(c.gate_id(), gh.gate_id());
            gh_wit.verify_for(&params, &c)
        };
        // Another handle, other seats, no root the chain reaches.
        assert!(!with(&|c| if let GateCondition::PqtlsnGithubHandle { handle_lc, .. } = c { *handle_lc = "alice".into() }));
        assert!(!with(&|c| if let GateCondition::PqtlsnGithubHandle { seat_pins, .. } = c { seat_pins[0][0] ^= 1 }));
        assert!(!with(&|c| if let GateCondition::PqtlsnGithubHandle { trust_anchors, .. } = c { *trust_anchors = vec![DNS_ROOT.to_vec()] }));
        // Another eph_root than the statement's context, a changed record, one signature.
        let mut other_eph = gh_eph;
        other_eph[0] ^= 1;
        let refused = |w: GatePredicateWitness| !w.verify_for(&params, &gh);
        assert!(refused(GatePredicateWitness::PqtlsnGithubReceipt { receipt: GITHUB.to_vec(), eph_root: other_eph }));
        let changed = |f: &dyn Fn(&mut panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt)| {
            let mut r = panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt::from_bytes(GITHUB).unwrap();
            f(&mut r);
            GatePredicateWitness::PqtlsnGithubReceipt { receipt: r.to_bytes(), eph_root: gh_eph }
        };
        assert!(refused(changed(&|r| r.response_records[0][8] ^= 1)));
        assert!(refused(changed(&|r| r.signatures.truncate(1))));
        // The claim nullifier names the session, not the bytes: one signature dropped is the
        // same claim.
        let dropped = changed(&|r| r.signatures.truncate(r.signatures.len() - 1));
        assert_eq!(dropped.claim_nullifier(&gh, &gh_eph), gh_wit.claim_nullifier(&gh, &gh_eph));

        // Web origin: the page at the pinned path states the claimant's eph_root.
        let dns_eph = context(DNS, DNS_PINS);
        let origin = |domain: &str, path: &str| GateCondition::PqtlsnDnsOrigin {
            domain_lc: domain.into(),
            well_known_path: path.into(),
            seat_pins: pins(DNS_PINS),
            trust_anchors: vec![DNS_ROOT.to_vec()],
        };
        let dns = origin("alice.test", "/.well-known/dregg-gate.json");
        let dns_wit = GatePredicateWitness::PqtlsnDnsReceipt { receipt: DNS.to_vec(), eph_root: dns_eph };
        assert!(dns_wit.verify_for(&params, &dns));
        assert!(!dns_wit.verify_for(&params, &origin("alice.test", "/.well-known/dregg.json")));
        assert!(!dns_wit.verify_for(&params, &origin("bob.test", "/.well-known/dregg-gate.json")));
        let mut other_dns_eph = dns_eph;
        other_dns_eph[31] ^= 1;
        assert!(!GatePredicateWitness::PqtlsnDnsReceipt { receipt: DNS.to_vec(), eph_root: other_dns_eph }.verify_for(&params, &dns));
        // A receipt for the other gate's server is not this gate's.
        assert!(!GatePredicateWitness::PqtlsnDnsReceipt { receipt: GITHUB.to_vec(), eph_root: gh_eph }.verify_for(&params, &dns));
    }
}

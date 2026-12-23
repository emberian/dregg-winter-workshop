//! Release of a decryption key by a `(t, N)` committee once a condition holds (`SecGatedRelease`), from
//! Module-LWE over `Ring71 = Z_{p61}[X] / Phi_71(X)`, with no dealer.
//!
//! A released condition key is public and opens every payload under its condition for everyone. To
//! release an escrow to one claimant use [`crate::gate_slot`].
//!
//! # Cryptographic Architecture
//!
//! 1. **Post-Quantum Module-Rank Scaling (`Ring71`, `d = 70`, `q = p61 = 2^61 - 2^54 + 1`):**
//!    Fixes the cyclotomic ring degree at `DEG71 = 70` and scales concrete security strictly via
//!    module rank `k` (`CompactEveryday` `k = 31`, `Standard128` `k = 43`), staying wholly outside
//!    high-degree low-rank cyclotomic regimes while retaining zero-divisor-free field structure
//!    `R_q = GF(p61^70)`.
//!
//! 2. **Dealer-Free `(t, N)` DKG with Shamir Sharing over `F_{p61}` and Per-Seat Share Keys:**
//!    - Each seat `i in 0..N` samples a short Module-LWE secret `(S_i, E_i)` from operating-system
//!      CSPRNG entropy and broadcasts `B_i = A * S_i + E_i` (`mpk = sum_i B_i`).
//!    - Each seat shares `S_i` over the public matrix `G = [g | G_hat]` with every coefficient beyond
//!      the secret drawn uniformly from `R_q`: seat `j` receives `P_i(x_j) = sum_r G[j, r] P_{i, r}`
//!      with `P_{i, 0} = S_i`. For every set `U` whose rows of `G_hat` have full rank mod `p61` (any
//!      `t - 1` seats of the exact threshold policy), the map from the uniform coefficients to `U`'s
//!      shares is a bijection for every value of `S_i`, so `U`'s shares are uniform and independent
//!      of the secret. `E_i` is never shared: decryption needs only the secret.
//!    - The dealer also broadcasts, for every seat `j`, the share key
//!      `T_{i, j} = A'_j P_i(x_j) + F_{i, j}` for seat `j`'s public matrix `A'_j` with `k' > k` rows
//!      and a short error `F_{i, j}`. It is a Module-LWE sample whose secret is the uniform share,
//!      so it hides the share from everyone but seat `j`; and because `A'_j` is tall, no second
//!      share opens it with a short error (a second opening is a short vector in the lattice of
//!      `A'_j`, a Module-SIS solution of rank `k' - k`). This is what a uniform field share needs in
//!      place of the square-matrix abort key of a short share. Every seat has its own matrix: the
//!      shares of one dealing are linearly related, and keys under one matrix would inherit the
//!      relation with only the short errors left over, which gives the errors and then the secret
//!      to `t - 1` seats. Under independent matrices the keys of the other seats are Module-LWE
//!      samples of the dealer's secret, `k + N k'` of them counting `B_i`, and the parameters are
//!      checked at that count.
//!    - The dealer proves ([`AmortizedSharingProof`]) that the share keys hold a sharing of a secret
//!      that opens `B_i` with a short error, with a challenge hashed after `B_i` and the keys:
//!      exact openings with a bounded slack for the `m_s` columns (binary challenges, amortized
//!      over the columns). A relaxed proof (`c B_i = A z_S + z_E` for a short challenge difference `c`) would
//!      not do: `(S, E) = (S', E') / (1 - X)` passes one for every challenge divisible by `1 - X`,
//!      one in `71`, and then no released key decrypts and nobody is to blame.
//!    - Seat `j` checks its signed package against `T_{i, j}`. A package that misses its key is
//!      published as a [`DkgComplaint`], which anyone judges from signed messages: it convicts the
//!      dealer, or the complainer when the package does open the key. Every failed check at setup
//!      names a seat by a message that seat signed, or names nobody (a message nobody signed). A
//!      package that was never sent is the one fault that leaves no signed evidence.
//!    - The seats' summed keys `T^{(j)} = sum_i T_{i, j}` go into the master public key.
//!
//! 3. **Offline Non-Interactive Encryption to Arbitrary Future Predicates (`GateCondition`):**
//!    - Canonical domain-separated identity digest
//!      `id = TurboSHAKE256("DRG/GATE/v2" || kind_tag || canonical_fields)` covering:
//!      * [`GateCondition::TheoremVerified`] (`"zolean-verified"` environment & goal hashes),
//!      * [`GateCondition::AttestedWebFact`] (notary quorum root & predicate digest),
//!      * [`GateCondition::TemporalEpoch`] (unbiasable sequential beacon scope & epoch).
//!    - Maps `id` to a pseudorandom weight-`w_phi` selector `phi(id) in {0, 1}^{m_s}`
//!      (Fisher-Yates from an XOF of `(crs_seed, id)`, [`SecGatedParams::selector_support`]). The
//!      profiles take `m_s = 1024` and `w_phi = 20` (`C(1024, 20) > 2^138` selectors);
//!      [`SecGatedParams::setup_with_selector`] takes another geometry.
//!    - Wraps arbitrary-length payloads under key-committing `TurboSHAKE256`-SIV authenticated
//!      encryption bound to the Dual-Regev Module-LWE syndrome `[U | v]`.
//!
//! 4. **`O(1)`-in-Payloads 1-Round Decryption-Key Release:**
//!    - Once `t` active seats verify a [`GatePredicateWitness`] for `condition`, each active seat
//!      `i` broadcasts **one** signed share `z^{(i)} = S^{(i)} * phi(id)` of the slot key.
//!    - Anyone checks a share: its seat's signature (an unsigned or re-signed share is
//!      [`GateReleaseError::UnauthenticatedPartialShare`] and names nobody), then
//!      `||T^{(i)} phi(id) - A'_i z^{(i)}||_inf <= w_phi N eta` against the seat's share key. A signed
//!      share that fails is [`GateReleaseError::IdentifiableAbort`] and is its own evidence. An
//!      honest seat's share passes, and a share that passes is the sharing's own.
//!    - Any `t` shares that pass interpolate `sk_id = S * phi(id)`, which opens the master key:
//!      `||sk_id||_inf <= key_s_bound` and `||B * phi(id) - A * sk_id||_inf <= key_e_bound`.
//!    - The aggregated slot key `sk_id` unlocks **all `M` sealed payloads** for `condition` in
//!      `O(1)` quorum work, and every accepted `sk_id` decrypts every honest ciphertext
//!      (`worst_case_accepted_noise < floor(p61 / 4)`), for any dealers whose proofs verified.
//!
//! # How many conditions one ceremony opens
//!
//! A released key is exact: `sk_id = S * phi(id)` is the sum of the `w_phi` columns of the master
//! secret that `phi(id)` selects, with nothing added. The master key has no trapdoor, so those
//! `m_s` columns are all the secret there is, and one ceremony opens a bounded number of
//! conditions.
//!
//! - **The budget.** A seat releases [`SecGatedParams::max_releases`] distinct conditions and
//!   then answers [`GateReleaseError::ReleaseBudgetExhausted`] to a new one; a condition it has
//!   released it answers again. A key takes `t` seats, so the seats together open at most
//!   [`SecGatedParams::max_condition_keys`] `= floor(N * max_releases / t)` conditions. After that
//!   the committee runs a new ceremony. A payload still sealed under the old master key stays
//!   sealed: a sender who cannot seal again uses [`crate::gate_slot`], where every slot has its own
//!   committed key.
//! - **What an unreleased condition rests on.** While one column of its support is outside every
//!   released support, opening it is Module-LWE on that column: every released key is computed
//!   without it. After `Q` releases chosen without regard to it, all `w_phi` of its columns are
//!   covered with probability about `(1 - (1 - w_phi / m_s)^Q)^w_phi`: `2^-37` at `Q = 16` and
//!   `2^-9.6` at `Q = 64` for `m_s = 1024, w_phi = 20`
//!   ([`SecGatedParams::covered_support_probability`]; a seat reports its own count of uncovered
//!   columns, [`SeatSecretShare::uncovered_column_count`]). A condition whose support is covered
//!   still has a key the released keys do not determine, as long as its selector is outside their
//!   linear span. It then rests on Module-LWE given the released keys as exact linear hints, and
//!   this module has no reduction for that.
//! - **Released conditions someone chose.** Whoever can have conditions of their choosing
//!   released covers a chosen condition's support with about `w_phi` of them, and opens it
//!   outright with released selectors that span its own. The cheapest spanning set known here
//!   keeps `G = max_condition_keys` selectors inside `G` columns that contain the target's, at
//!   `C(m_s, w_phi) / C(G, w_phi)` hashes for each. Setup refuses a budget where that is below
//!   `2^64`, the work of finding two conditions with one selector among `C(m_s, w_phi) >= 2^128`.
//!   A seat serving conditions that anyone can make true (a theorem under the claimant's own key,
//!   a delay anyone can compute) also spends its budget on whoever asks first: such a seat limits
//!   what it serves with [`SecGatedParams::with_predicate_verifier`].
//! - **A seat's memory.** What a seat has released and which one-shot discharges it has consumed
//!   live in memory. The host writes [`SeatSecretShare::state_bytes`] to durable storage before a
//!   release leaves it and restarts the seat with [`SeatSecretShare::restore_state`]: a seat
//!   restarted without them would start a new budget and admit a consumed discharge again.

use core::fmt;
use std::collections::BTreeSet;
use std::sync::{Arc, Mutex};

use dregg_authmesh::ConsumedDischarges;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, centered_fp,
    fp_from_signed, sis_rank_ring71_for_tier,
};
use num_bigint::BigUint;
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
use crate::siv::Siv;
use crate::pq_vdf::{PqVdfCheckpointProof, verify_parallel_with_limit};

/// Custom deterministic verifier hook consulted by honest seats before releasing partial shares.
pub type GatePredicateVerifierFn =
    Arc<dyn Fn(&GateCondition, &GatePredicateWitness) -> bool + Send + Sync>;

/// Default upper bound on `TemporalEpoch` VDF steps verified by a committee seat.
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

/// Columns `m_s` of the master secret under [`SecGatedParams::setup`].
pub const DEFAULT_SELECTOR_COLUMNS: usize = 1024;

/// Columns `w_phi` a condition's selector takes under [`SecGatedParams::setup`]
/// (`C(1024, 20) > 2^138`).
pub const DEFAULT_SELECTOR_WEIGHT: usize = 20;

/// The most conditions a seat releases under [`SecGatedParams::setup`]: a condition chosen without
/// regard to `64` released ones has all its columns covered with probability about `2^-9.6`
/// ([`SecGatedParams::covered_support_probability`]).
pub const DEFAULT_MAX_RELEASES: usize = 64;

/// The most columns a selector geometry may have.
pub const MAX_SELECTOR_COLUMNS: usize = 1 << 14;

/// `log2` of the hashes a selector attack must cost: `C(m_s, w_phi) >= 2^(2 * 64)` puts two
/// conditions with one selector at `2^64`, and a spanning set of released selectors is held to the
/// same work ([`SecGatedParams::setup_with_selector`]).
pub const SELECTOR_WORK_BITS: u32 = 64;

/// Module-LWE security. The selector of a condition is a set of `w_phi` of the `m_s` columns; with
/// `C(m_s, w_phi)` sets, two conditions with one set, where a release for either opens both, take
/// about `sqrt(C(m_s, w_phi))` hashes to find (`2^69` at `m_s = 1024, w_phi = 20`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecGatedProfile {
    /// Rank `k = 43` over `Ring71` (`3010` integer secret dimensions, `beta = 500`, `132.5b`
    /// quantum Core-SVP). At the default selector the decryption noise admits up to 11 seats.
    Standard128,
    /// Rank `k = 31` over `Ring71` (`2170` integer secret dimensions, `beta = 316`, `83.7b`
    /// quantum Core-SVP).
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

    /// Short noise bound `eta` for per-seat DKG secrets and encryption coins (`beta >= 500` / `316`).
    pub const fn short_eta(self) -> i64 {
        4
    }
}

/// Threshold / ramp access structure of the linear secret sharing over `F_{p61}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecAccessPolicy {
    /// Exact `(t, N)` threshold access structure (`1 <= threshold <= num_seats <= 10`): Shamir
    /// sharing at the points `{1, -1, 2, -2, ...}` with uniform coefficients mod `p61`. Every subset
    /// of `>= threshold` seats reconstructs with integer cleared-Lagrange weights
    /// (`lambda^T G_act = (clearing_delta, 0, ..., 0)`); the shares of any `< threshold` seats are
    /// uniform and independent of the secret.
    ExactThreshold { threshold: usize, num_seats: usize },
    /// Sparse signed bipartite expander ramp access structure (after `arXiv:2611.30063`'s matrices):
    /// `G = [1_N | G_hat]` with `G_hat` of row weight `<= left_degree` and entries in
    /// `{-2, -1, 1, 2}`, uniform coefficients mod `p61`, privacy for every set of at most
    /// `privacy_threshold` seats (their rows of `G_hat` have full rank mod `p61`), and integer
    /// reconstruction on every set of `>= recon_threshold` seats.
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
    /// A dealer signed a DKG contribution whose sharing proof fails, or a package that misses the
    /// share key it published for the receiving seat.
    InvalidDkgContribution { culprit: usize },
    /// A DKG broadcast or private package failed signature authentication (third-party tampering
    /// or replay — neutral error that never blames an honest dealer as `InvalidDkgContribution`).
    UnauthenticatedDkgMessage { claimed_seat: usize },
    /// Gating predicate certificate/witness failed cryptographic trust-anchor or VDF verification.
    PredicateUnsatisfied,
    /// A claim on an `Authmesh` gate was not admitted by this seat.
    Authmesh(AuthmeshRefusal),
    /// Two conditions with one selector: the key of the one this seat released opens the other.
    SelectorCollision,
    /// This seat has released [`SecGatedParams::max_releases`] conditions and releases no new one
    /// under this master key.
    ReleaseBudgetExhausted,
    /// A seat has not signed the assignment of this slot to this gate, or has assigned it to another.
    SlotNotAssigned { seat: usize },
    /// Seat rejected a replayed claim nullifier or a cross-CRS share query.
    ReplayOrDuplicateQuery,
    /// Partial share failed per-seat post-quantum signature authentication (anti-framing guard:
    /// an unauthenticated message cannot blame `claimed_seat` as an `IdentifiableAbort` culprit).
    UnauthenticatedPartialShare { claimed_seat: usize },
    /// Seat `culprit` signed a release share for this condition that does not open its share key
    /// (bounded mode). The signed share is the evidence, for anyone holding the same master key.
    IdentifiableAbort { culprit: usize },
    /// A release share its seat signed for another condition. It may be that seat's honest share
    /// for that condition, shown where it does not belong: it is evidence against nobody.
    ShareForAnotherCondition { seat: usize },
    /// Every share opens its seat's key, and the key they interpolate does not open the master
    /// public key. Shares that open their keys are the sharing's own for a setup whose dealer proofs
    /// were verified, so this names a setup that skipped that verification.
    InconsistentReleaseShares,
    /// Decryption failed key-committing AEAD tag check (wrong condition key or tampered payload).
    DecryptionFailed,
}

/// Future epistemic, computational, identity, policy, or temporal predicate to which payloads can
/// be encrypted completely offline and non-interactively.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GateCondition {
    /// Unlocks on a statement, signed under the key the encryptor pinned
    /// (`required_vk_or_cert_anchor == vk_anchor_digest(&kernel_pk)`), that `goal_expr_hash` is
    /// proved under `env_root`, or on the preimage of a certificate digest the encryptor pinned.
    /// The seat checks the signature or the digest and no proof: a seat that checks the `.zolean`
    /// itself does so in its `predicate_verifier`.
    TheoremVerified {
        env_root: [u8; 32],
        goal_expr_hash: [u8; 32],
        required_vk_or_cert_anchor: [u8; 32],
    },
    /// Unlocks on a statement about `predicate_digest` signed under the one key pinned as
    /// `required_notary_anchor`, or on the preimage of a pinned digest. `notary_quorum_root` is part
    /// of what is signed; the seat does not check a quorum under it.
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
    /// Unlocks on a statement, signed under the key pinned as `attestor`, that the holder of
    /// `email_lc` named the claimant's one-time `eph_root`. How the attestor knows (a DKIM
    /// signature, a mailbox login) is between it and the encryptor who pinned it.
    AttestedEmail {
        email_lc: String,
        /// [`GatePredicateWitness::vk_anchor_digest`] of the attestor's key.
        attestor: [u8; 32],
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
    /// `0x04` `pqtlsn` GitHub handle, `0x05` `pqtlsn` DNS origin, `0x06` attested email,
    /// `0x07` `Authmesh` policy).
    pub const fn kind_tag(&self) -> u8 {
        match self {
            Self::TemporalEpoch { .. } => 0x01,
            Self::TheoremVerified { .. } => 0x02,
            Self::AttestedWebFact { .. } => 0x03,
            Self::PqtlsnGithubHandle { .. } => 0x04,
            Self::PqtlsnDnsOrigin { .. } => 0x05,
            Self::AttestedEmail { .. } => 0x06,
            Self::AuthmeshPolicy(_) => 0x07,
        }
    }

    /// Whether a release to one claimant MUST verify that the witness states the claimant's
    /// one-time `eph_root`, which the attestation over an identity receipt covers. A claim on an
    /// `Authmesh` gate states none: the claimant's own tag covers the `eph_root` and slot
    /// the seat is asked about ([`ReleaseRequest::Slot`]).
    pub const fn requires_eph_root_binding(&self) -> bool {
        matches!(
            self,
            Self::PqtlsnGithubHandle { .. } | Self::PqtlsnDnsOrigin { .. } | Self::AttestedEmail { .. }
        )
    }

    /// Validate canonical syntax of every [`GateCondition`] identically across encryption and
    /// extraction (prevents encrypting to an uppercase or malformed identity that can never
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
            Self::AttestedEmail { email_lc, .. } => {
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
            Self::AttestedEmail { email_lc, attestor } => {
                h.absorb(b"DRG/GATE/ID/attested-email");
                let norm = email_lc.to_ascii_lowercase();
                h.absorb_u64(norm.len() as u64);
                h.absorb(norm.as_bytes());
                h.absorb(attestor);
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
/// [`crate::gate_slot::SeatPolicy`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GatePredicateWitness {
    /// The certificate bytes of a [`GateCondition::TheoremVerified`]: signed by the pinned key, or
    /// the preimage of the pinned digest.
    TheoremCertificate {
        proof_transcript: Vec<u8>,
        kernel_attestation: Option<(PqPublicKey, PqSignature)>,
    },
    /// The payload of an [`GateCondition::AttestedWebFact`]: signed by the pinned key, or the
    /// preimage of the pinned digest.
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
    /// The attestor's signature over `email_lc`, the claimant's one-time `eph_root` and whatever
    /// `evidence` the attestor chose to publish, which the seat does not read.
    EmailAttestation {
        email_lc: String,
        evidence: Vec<u8>,
        eph_root: [u8; 32],
        attestation: (PqPublicKey, PqSignature),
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

/// What names a `pqtlsn` receipt's session for replay: Keccak-256 of its signed message (the
/// statement and its preimage), which re-serializing the receipt or dropping a signature does not
/// change; the receipt's bytes when they do not parse (such a receipt never verifies).
fn receipt_session_digest(receipt: &[u8]) -> [u8; 32] {
    match panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt::from_bytes(receipt) {
        Ok(r) => panzk_zktls::pqtlsn_receipt::statement_digest(&r.signed_message),
        Err(_) => panzk_zktls::pqtlsn_receipt::statement_digest(receipt),
    }
}

/// Read a gate's `pqtlsn` receipt: it verifies under `seat_pins`, its chain validates to one of
/// `trust_anchors` at the statement's time, its server is `server`, its one request opens with the
/// public `request_line`, its statement's `context` (the 32 bytes the session signs for its
/// caller) is the claimant's `eph_root`, and its response is one HTTP/1.1 `200 OK` with a JSON
/// body. The response is read from the plaintext opened under the disclosed `SATS_0`; that
/// disclosure is temporary: the witnessed-call proof replaces it.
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
            | Self::EmailAttestation { eph_root, .. } => Some(*eph_root),
            Self::TheoremCertificate { .. }
            | Self::WebFactAttestation { .. }
            | Self::TemporalVdfProof { .. }
            | Self::AuthmeshPresentation { .. } => None,
        }
    }

    /// Canonical 32-byte claim nullifier digest uniquely identifying this witness presentation
    /// (a seat refuses a replayed witness).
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
            Self::EmailAttestation { email_lc, evidence, eph_root: r, .. } => {
                h.absorb(&[0x06]);
                h.absorb_u64(email_lc.len() as u64);
                h.absorb(email_lc.as_bytes());
                h.absorb(r);
                h.absorb_u64(evidence.len() as u64);
                h.absorb(evidence);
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

    /// What an attestor signs for [`Self::EmailAttestation`].
    pub fn email_attestation_digest(
        attestor: &[u8; 32],
        email_lc: &str,
        eph_root: &[u8; 32],
        evidence: &[u8],
    ) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/GATE/EMAIL-ATTESTATION/v1");
        h.absorb(attestor);
        h.absorb_u64(email_lc.len() as u64);
        h.absorb(email_lc.as_bytes());
        h.absorb(eph_root);
        h.absorb_u64(evidence.len() as u64);
        h.absorb(evidence);
        h.digest32()
    }

    /// What `seat` makes of this witness for `condition` and `request`: `Ok(None)` for a witness
    /// that satisfies a condition with nothing to consume, `Ok(Some(_))` for an admitted claim
    /// on an `Authmesh` gate, whose one-shot discharges the seat consumes when it releases.
    pub(crate) fn check(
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
        if let ReleaseRequest::Slot { eph_root, .. } = request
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
                GateCondition::AttestedEmail { email_lc, attestor },
                Self::EmailAttestation { email_lc: wit_email, evidence, eph_root, attestation: (pk, sig) },
            ) => {
                is_canonical_email(email_lc)
                    && wit_email == email_lc
                    && *eph_root != [0u8; 32]
                    && Self::vk_anchor_digest(pk) == *attestor
                    && pq_verify(pk, &Self::email_attestation_digest(attestor, email_lc, eph_root, evidence), sig)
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
pub(crate) struct SeatView<'a> {
    pub(crate) max_temporal_vdf_steps: u64,
    pub(crate) predicate_verifier: Option<&'a GatePredicateVerifierFn>,
    /// The seat's current era. An `Authmesh` claim is checked at it, never at an era the claim
    /// states.
    pub(crate) era: Option<u64>,
    /// The one-shot discharges this seat has consumed.
    pub(crate) consumed: &'a ConsumedDischarges,
}

impl From<AuthmeshRefusal> for GateReleaseError {
    fn from(refusal: AuthmeshRefusal) -> Self {
        Self::Authmesh(refusal)
    }
}

/// The hasher of a claim nullifier, with the gate and the claimant's `eph_root` absorbed.
pub(crate) fn claim_nullifier_hasher(gate_id: &[u8; 32], eph_root: &[u8; 32]) -> TurboShake256 {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/WIBE1/CLAIM-NF/v1");
    h.absorb(gate_id);
    h.absorb(eph_root);
    h
}

pub(crate) fn absorb_authmesh_claim<P>(h: &mut TurboShake256, claim: &AuthmeshClaim<P>) {
    h.absorb(&[0x07]);
    h.absorb(&claim.nullifier_bytes());
}

/// Check a claim on an `Authmesh` gate with the seat's own authenticator, for the entry points
/// that take one. A seat with a predicate hook releases only through witnesses the hook sees.
pub(crate) fn check_presented<A: CallAuthenticator>(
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

/// Public sharing matrix `G = [g | G_hat]` with small integer entries, read mod `p61`: seat `j`'s
/// share of a secret `P_0` is `sum_r G[j, r] P_r` for coefficients `P_1, ...` uniform in `R_q`.
/// Reconstruction weights are integers: `lambda^T G_act = (clearing_delta, 0, ..., 0)`.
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
                for j in 0..num_seats {
                    let x = centered_eval_point(j);
                    entries[j * cols] = 1;
                    let mut xp = 1i64;
                    for c in 1..cols {
                        xp = xp
                            .checked_mul(x)
                            .ok_or(GateReleaseError::InvalidParameters)?;
                        entries[j * cols + c] = xp;
                    }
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
/// the sharing matrix `G`, the seats' share-key matrices `A'_j`, BKZ Core-SVP verification, and the
/// condition-key acceptance bounds.
#[derive(Clone)]
pub struct SecGatedParams {
    pub profile: SecGatedProfile,
    pub crs_seed: [u8; 32],
    /// Columns `m_s` of the master secret, of every seat's share and of every share key.
    pub selector_columns: usize,
    /// Columns `w_phi` in the selector of a condition.
    pub selector_weight: usize,
    /// Distinct conditions a seat releases under this master key.
    pub max_releases: usize,
    /// Canonical ceremony digest binding `(crs_seed, profile, selector_columns, selector_weight,
    /// max_releases, sharing, share_key_rank)` against cross-ceremony replay.
    pub ceremony_id: [u8; 32],
    /// Public `k x k` CRS matrix `A` in NTT domain for fast matrix-vector products, plus power basis.
    pub a_coeff: Vec<Ring71Coeff>,
    pub a_ntt: Vec<Ring71Ntt>,
    /// Precomputed transpose `A^T` in NTT domain for Dual-Regev offline encryption.
    pub a_t_ntt: Vec<Ring71Ntt>,
    pub sharing: SecSharingMatrix,
    /// Rows `k'` of every seat's share-key matrix: `k' - k` is the Module-SIS rank at which a
    /// seat's share key `T = A'_j sigma + F` has one opening `sigma` among errors up to the proven
    /// bounds.
    pub share_key_rank: usize,
    /// Public share-key matrices `A'_j in R_q^{k' x k}` in NTT form, row-major, one per seat. They
    /// are independent: the keys of the seats outside a coalition are then Module-LWE samples of a
    /// dealer's secret under independent matrices. Under one shared matrix two such keys would be
    /// `a_1 A' S + F_1` and `a_2 A' S + F_2` for public scalars, and `a_2 T_1 - a_1 T_2` would
    /// have no `S` left: the short errors, and then `S`, follow from it.
    pub share_a_ntt: Vec<Vec<Ring71Ntt>>,
    /// Parameters of a dealer's [`AmortizedSharingProof`].
    pub dealer_proof: AmortizedProofParams,
    /// Bound `w_phi * N * eta` on `||T^{(j)} phi(id) - A'_j z||_inf` for an accepted release share `z`
    /// of seat `j`. An honest seat's share meets it: the seat checked at setup that its summed share
    /// opens its summed key within `N eta` per column.
    pub release_share_bound: u64,
    /// Bound on `||sk_id||_inf` of an accepted condition key: `w_phi * N * dealer_proof.secret_bound()`
    /// bounds `||S * phi(id)||_inf` for `N` dealers whose proofs verified.
    pub key_s_bound: u64,
    /// Bound on `||B * phi(id) - A * sk_id||_inf` of an accepted condition key (the same value).
    pub key_e_bound: u64,
    /// Worst-case decryption error infinity norm under any accepted condition key:
    /// `k * 140 * eta * (key_s_bound + key_e_bound) + eta` (guaranteed strictly `< QUARTER_MODULUS`).
    pub worst_case_accepted_noise: u128,
    /// Maximum `TemporalEpoch` VDF steps a seat will evaluate during verification.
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
            .field("selector_columns", &self.selector_columns)
            .field("selector_weight", &self.selector_weight)
            .field("max_releases", &self.max_releases)
            .field("sharing", &self.sharing)
            .field("share_key_rank", &self.share_key_rank)
            .field("dealer_proof", &self.dealer_proof)
            .field("release_share_bound", &self.release_share_bound)
            .field("key_s_bound", &self.key_s_bound)
            .field("key_e_bound", &self.key_e_bound)
            .field("worst_case_accepted_noise", &self.worst_case_accepted_noise)
            .field("max_temporal_vdf_steps", &self.max_temporal_vdf_steps)
            .field("has_predicate_verifier", &self.predicate_verifier.is_some())
            .field("era", &self.era)
            .finish()
    }
}

/// The least share-key rank `k'` for `SecGatedRelease` with `n_seats` seats, with the dealer-proof
/// parameters at that rank. Two openings of one seat's projected key `T^{(j)} phi(id)`, the sharing's
/// own (error at most `w_phi N key_error_bound`) and an accepted release share (error at most
/// `w_phi N eta`), differ by `d != 0` with `||A'_j d||_inf <= w_phi N (key_error_bound + eta)`: a
/// vector of that length in the `q`-ary lattice of `A'_j`, which is a Module-SIS solution of rank
/// `k' - k` for the parity-check matrix of `A'_j`. `k'` is the least rank at which the tier's
/// Core-SVP bound excludes it.
fn bounded_share_key_rank(
    profile: SecGatedProfile,
    n_seats: usize,
    selector_columns: usize,
    selector_weight: usize,
) -> Result<(usize, AmortizedProofParams), GateReleaseError> {
    let tier = profile.security_tier();
    let k = profile.module_rank();
    let eta = profile.short_eta() as u64;
    let w_phi = selector_weight as u128;
    let mut kp = k + 1;
    for _ in 0..16 {
        let pp = AmortizedProofParams::new(tier, k, kp, selector_columns, eta, n_seats)
            .ok_or(GateReleaseError::InvalidParameters)?;
        let inf = w_phi * (n_seats as u128) * (pp.key_error_bound() as u128 + eta as u128);
        let beta_sq = inf
            .checked_mul(inf)
            .and_then(|v| v.checked_mul((kp * DEG71) as u128))
            .ok_or(GateReleaseError::InvalidParameters)?;
        let need = k + sis_rank_ring71_for_tier(beta_sq, 1, tier);
        if need <= kp {
            return Ok((kp, pp));
        }
        kp = need;
    }
    Err(GateReleaseError::InvalidParameters)
}

/// `C(n, k)`.
fn binomial(n: usize, k: usize) -> BigUint {
    if k > n {
        return BigUint::default();
    }
    let mut acc = BigUint::from(1u32);
    for i in 0..k.min(n - k) {
        acc = acc * (n - i) / (i + 1);
    }
    acc
}

/// The conditions `n_seats` seats open together when each releases `max_releases` and a key takes
/// `quorum` of them: `floor(n_seats * max_releases / quorum)`.
fn condition_key_budget(policy: SecAccessPolicy, max_releases: usize) -> usize {
    policy.num_seats().saturating_mul(max_releases) / policy.min_active_seats().max(1)
}

/// `C(m_s, w_phi) >= 2^SELECTOR_WORK_BITS * C(keys, w_phi)`: selectors of `keys` released
/// conditions that span a chosen one, all inside `keys` columns, cost at least
/// `2^SELECTOR_WORK_BITS` hashes each.
fn spanning_set_is_out_of_reach(selector_columns: usize, selector_weight: usize, keys: usize) -> bool {
    binomial(selector_columns, selector_weight)
        >= binomial(keys, selector_weight) << SELECTOR_WORK_BITS
}

impl SecGatedParams {
    /// Construct and validate parameters from a 32-byte public CRS seed, with the default selector
    /// (`m_s = 1024, w_phi = 20`) and the largest release budget up to [`DEFAULT_MAX_RELEASES`]
    /// that [`Self::setup_with_selector`] accepts for `policy`: `64` when a key takes more than
    /// half of the seats, fewer when a small quorum lets the seats open many more conditions
    /// together than any one of them releases.
    pub fn setup(
        profile: SecGatedProfile,
        policy: SecAccessPolicy,
        crs_seed: [u8; 32],
    ) -> Result<Self, GateReleaseError> {
        let (m_s, w_phi) = (DEFAULT_SELECTOR_COLUMNS, DEFAULT_SELECTOR_WEIGHT);
        let max_releases = (1..=DEFAULT_MAX_RELEASES)
            .rev()
            .find(|&q| spanning_set_is_out_of_reach(m_s, w_phi, condition_key_budget(policy, q)))
            .ok_or(GateReleaseError::InvalidParameters)?;
        Self::setup_with_selector(profile, policy, crs_seed, m_s, w_phi, max_releases)
    }

    /// [`Self::setup`] with a chosen selector geometry and release budget. A wider selector
    /// (`selector_columns`) serves more conditions and costs as much more in every DKG message;
    /// the decryption noise grows with `selector_columns * selector_weight * num_seats`.
    ///
    /// Refused unless all of these hold:
    /// - `1 <= selector_weight < selector_columns <= MAX_SELECTOR_COLUMNS`, and
    ///   `C(selector_columns, selector_weight) >= 2^128`: two conditions with one selector take
    ///   `2^64` hashes to find;
    /// - `1 <= max_releases < selector_columns`, and
    ///   `C(selector_columns, selector_weight) >= 2^64 * C(G, selector_weight)` for
    ///   `G = floor(num_seats * max_releases / quorum)`, the conditions the seats open together
    ///   ([`Self::max_condition_keys`]): released selectors that span a chosen condition's inside
    ///   `G` columns take `2^64` hashes each;
    /// - the worst-case decryption noise of an accepted condition key is below `floor(p61 / 4)`;
    /// - the Module-LWE and Module-SIS instances meet the profile's Core-SVP tier.
    pub fn setup_with_selector(
        profile: SecGatedProfile,
        policy: SecAccessPolicy,
        crs_seed: [u8; 32],
        selector_columns: usize,
        selector_weight: usize,
        max_releases: usize,
    ) -> Result<Self, GateReleaseError> {
        let k = profile.module_rank();
        let eta_i64 = profile.short_eta();
        if eta_i64 <= 0 {
            return Err(GateReleaseError::InvalidParameters);
        }
        if selector_weight == 0
            || selector_weight >= selector_columns
            || selector_columns > MAX_SELECTOR_COLUMNS
            || binomial(selector_columns, selector_weight).bits() <= u64::from(2 * SELECTOR_WORK_BITS)
            || max_releases == 0
            || max_releases >= selector_columns
        {
            return Err(GateReleaseError::InvalidParameters);
        }
        let sharing = SecSharingMatrix::build(policy, &crs_seed)?;
        if !spanning_set_is_out_of_reach(
            selector_columns,
            selector_weight,
            condition_key_budget(policy, max_releases),
        ) {
            return Err(GateReleaseError::InvalidParameters);
        }
        let n = policy.num_seats() as u64;
        let eta = eta_i64 as u64;
        let w_phi = selector_weight as u64;
        let (share_key_rank, dealer_proof) =
            bounded_share_key_rank(profile, policy.num_seats(), selector_columns, selector_weight)?;

        // Primal-uSVP BKZ Core-SVP gate on the DKG keys (`70*k` samples), on Dual-Regev offline
        // ciphertexts (`70*(k + 1)` samples per key-carrier column), and on a dealer's secret given
        // its key and every seat's share key (`70*(k + N k')` samples: the keys of the seats outside
        // a coalition are samples on the secret once the coalition's shares are subtracted).
        let min_beta = match profile.security_tier() {
            SecurityTier::Standard128 => 490usize,
            SecurityTier::Everyday80 => 310usize,
        };
        for samples in [(k + 1) * DEG71, (k + policy.num_seats() * share_key_rank) * DEG71] {
            let beta_lwe = assert_lwe_security_tier(
                k * DEG71,
                samples,
                P as u128,
                uniform_lwe_sigma(eta_i64),
                profile.security_tier(),
            )
            .map_err(|_| GateReleaseError::InvalidParameters)?;
            if beta_lwe < min_beta {
                return Err(GateReleaseError::InvalidParameters);
            }
        }

        // `S = sum_i S_i` over `N` dealers, each with a proven `||S_i||_inf <= secret_bound`,
        // projected on `w_phi` columns.
        let key_s_bound = w_phi
            .checked_mul(n)
            .and_then(|v| v.checked_mul(dealer_proof.secret_bound()))
            .ok_or(GateReleaseError::InvalidParameters)?;
        let key_e_bound = key_s_bound;
        let release_share_bound = w_phi
            .checked_mul(n)
            .and_then(|v| v.checked_mul(eta))
            .ok_or(GateReleaseError::InvalidParameters)?;
        // `v - sk^T U = (B phi - A sk)^T R_c - sk^T E_u + e_v + floor(q/2) key`.
        let worst_case_accepted_noise = ((k as u128) * RING71_INF_EXPANSION * (eta as u128))
            .checked_mul((key_s_bound as u128) + (key_e_bound as u128))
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
        let share_a_ntt: Vec<Vec<Ring71Ntt>> = (0..policy.num_seats())
            .map(|j| expand_share_key_matrix(b"DRG/SEC-GATE/SHARE-KEY-A/v1", &crs_seed, j, share_key_rank, k))
            .collect();
        let ceremony_id = compute_ceremony_id(
            b"DRG/SEC-GATE/CEREMONY/v4",
            profile,
            &crs_seed,
            [selector_columns, selector_weight, max_releases],
            &sharing,
            share_key_rank,
        );

        Ok(Self {
            profile,
            crs_seed,
            selector_columns,
            selector_weight,
            max_releases,
            ceremony_id,
            a_coeff,
            a_ntt,
            a_t_ntt,
            sharing,
            share_key_rank,
            share_a_ntt,
            dealer_proof,
            release_share_bound,
            key_s_bound,
            key_e_bound,
            worst_case_accepted_noise,
            max_temporal_vdf_steps: DEFAULT_MAX_TEMPORAL_VDF_STEPS,
            predicate_verifier: None,
            era: None,
        })
    }

    /// The DKG's view of these parameters: `k x m_s` secrets.
    fn dkg_frame(&self) -> DkgFrame<'_> {
        DkgFrame {
            ceremony_id: &self.ceremony_id,
            crs_seed: &self.crs_seed,
            tier: self.profile.security_tier(),
            k: self.profile.module_rank(),
            cols: self.selector_columns,
            eta: self.profile.short_eta(),
            a_ntt: &self.a_ntt,
            sharing: &self.sharing,
            kp: self.share_key_rank,
            share_a_ntt: &self.share_a_ntt,
            proof: self.dealer_proof,
        }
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

    /// The selector of `gate_id`: a sorted `w_phi`-element subset of `0..m_s`, a pseudorandom
    /// function of `(crs_seed, gate_id)`.
    pub fn selector_support(&self, gate_id: &[u8; 32]) -> Vec<usize> {
        selector_support(&self.crs_seed, self.selector_columns, self.selector_weight, gate_id)
    }

    /// The conditions the seats open together: each key takes a quorum of seats and each seat
    /// releases [`Self::max_releases`], so `floor(num_seats * max_releases / quorum)`.
    pub fn max_condition_keys(&self) -> usize {
        condition_key_budget(self.sharing.policy, self.max_releases)
    }

    /// `(1 - (1 - w_phi / m_s)^released)^w_phi`: the probability that every column of one
    /// condition's selector is in the selector of some of `released` other conditions, when the
    /// selectors are independent. Below it, the condition has a column no released key touches.
    pub fn covered_support_probability(&self, released: usize) -> f64 {
        let miss = 1.0 - self.selector_weight as f64 / self.selector_columns as f64;
        (1.0 - miss.powi(released.min(i32::MAX as usize) as i32)).powi(self.selector_weight as i32)
    }
}

/// A sorted `w_phi`-element subset of `0..m_s` by unbiased Fisher-Yates sampling from an XOF of
/// `(crs_seed, gate_id)`.
fn selector_support(crs_seed: &[u8; 32], m_s: usize, w_phi: usize, gate_id: &[u8; 32]) -> Vec<usize> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/GATE/PHI/v2");
    xof.absorb(crs_seed);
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

/// A dealer's proof that the share keys it published hold a sharing of the short secret behind
/// its `B_i`, for the `m_s` columns of `SecGatedRelease` at once (the amortized protocol for
/// preimages of a linear map, with binary challenges).
///
/// With `P_0 = S_i` and `P_r` the other coefficients of the sharing polynomial, the dealer masks
/// `Y_0, Y_E` (short), `Y_r` (uniform in `R_q`) and `Y_{F, j}` (short), each with `reps` columns,
/// commits to `W = A Y_0 + Y_E` and `W_j = A'_j (sum_r G[j, r] Y_r) + Y_{F, j}` by `w_digest`, is given
/// `C in {0, 1}^{m_s x reps}` hashed from the statement and `w_digest`, and answers
/// `Q_r = Y_r + P_r C`, `Z_E = Y_E + E_i C`, `Z_{F, j} = Y_{F, j} + F_{i, j} C`. The short answers are
/// rejection-sampled into fixed boxes, so they are uniform there whatever the secrets are, and the
/// others are uniform in `R_q`.
///
/// For each column `c`, two accepting answers to challenges that differ only in column `c` differ,
/// at a repetition where bit `c` differs, by an exact opening of column `c`: `B_i[c] = A s + e` with
/// `||s||_inf, ||e||_inf <= secret_bound`, and `T_{i, j}[c] = A'_j (sum_r G[j, r] p_r) + f_j` with
/// `p_0 = s` and `||f_j||_inf <= key_error_bound`. An interactive dealer that answers with
/// probability above `2^(1 - reps)` knows such openings; with the challenge hashed, a dealer without
/// them succeeds with about that probability per hash it computes (`reps` is 128 or 80).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AmortizedSharingProof {
    /// Digest of the first message `(W, W_1, ..., W_N)`.
    pub w_digest: [u8; 32],
    /// `Q_r` (`k x reps`, row-major) for every column `r` of `G`.
    pub q: Vec<Vec<Ring71Coeff>>,
    /// `Z_E` (`k x reps`).
    pub z_e: Vec<Ring71Coeff>,
    /// `Z_{F, j}` (`k' x reps`) for every seat `j`.
    pub z_f: Vec<Vec<Ring71Coeff>>,
}

/// Broadcast DKG contribution from seat `seat_idx`: its key share `B_i = A * S_i + E_i`, every seat's share key, the proof that the share keys hold a sharing
/// of the short secret behind `B_i`, and its post-quantum signing key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatDkgBroadcast {
    pub ceremony_id: [u8; 32],
    pub seat_idx: usize,
    /// `k x cols` row-major Module-LWE public matrix `B_i` (`cols = m_s`).
    pub b_i: Vec<Ring71Coeff>,
    /// `share_keys[j] = A'_j P_i(x_j) + F_{i, j}` (`k' x cols`): a Module-LWE sample under seat `j`'s
    /// own matrix whose secret is seat `j`'s share, uniform in `R_q`, and whose error is short.
    /// `A'_j` has more rows than columns, so the key has one opening.
    pub share_keys: Vec<Vec<Ring71Coeff>>,
    pub proof: AmortizedSharingProof,
    /// Per-seat post-quantum public key authenticating DKG and release messages.
    pub auth_pk: PqPublicKey,
    /// Signature over every field above.
    pub auth_pop_sig: PqSignature,
}

/// Private DKG package from `from_seat` to `to_seat` (redacted in `Debug`, zeroized on `Drop`).
#[derive(Clone)]
pub struct SeatDkgPrivatePackage {
    pub ceremony_id: [u8; 32],
    pub from_seat: usize,
    pub to_seat: usize,
    /// `P_from(x_to) = sum_r G[to, r] P_{from, r}` with `P_{from, 0} = S_from`: uniform in
    /// `R_q^{k x cols}` jointly over any set of seats too small to reconstruct.
    pub s_share: Vec<Ring71Coeff>,
    /// Post-quantum signature by `from_seat`'s `auth_sk` over this package and its broadcast.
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
            .finish()
    }
}

impl Drop for SeatDkgPrivatePackage {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s_share);
    }
}

/// A seat's complaint about a dealer: the dealer's signed package, published under the seat's own
/// signature. [`dkg_judge_complaint`] decides it from the signed broadcasts alone. It convicts the
/// dealer when the dealer signed the package and the package misses the share key the dealer
/// published for that seat; otherwise it convicts the complainer, who signed it. Publishing the
/// package reveals one share of that dealer's polynomial, the complainer's own.
///
/// A package that never arrived, or arrived unsigned, proves nothing and supports no complaint: the
/// seat can only say so. Nothing here settles that case. Having the dealer publish the package
/// would give everyone that seat's share of the dealer's secret, which is one share too many when
/// the seat is honest and `t - 1` others are not.
///
/// The verdict is relative to the broadcasts the judge holds. A dealer that signs two broadcasts,
/// deals a bad package under one and shows the judge the other, has the complainer convicted: the
/// DKG needs a broadcast channel on which every party and every judge see the same broadcasts.
#[derive(Clone, Debug)]
pub struct DkgComplaint {
    pub complainer: usize,
    pub package: SeatDkgPrivatePackage,
    pub complaint_sig: PqSignature,
}

/// The first bytes of [`SeatSecretShare::secret_bytes`].
const SEAT_SECRET_MAGIC: &[u8] = b"DRG/SEC-GATE/SEAT-SECRET/v1";

/// What a `SecGatedRelease` seat has released and consumed.
#[derive(Clone, Default)]
struct SeatReleaseState {
    /// The conditions this seat has released.
    released: BTreeSet<[u8; 32]>,
    /// Their selectors: two conditions with one selector have one key.
    released_supports: BTreeSet<Vec<usize>>,
    /// Bit `c` is set when column `c` is in the selector of a released condition.
    covered: Vec<u64>,
    /// One-shot discharges consumed by admitted claims on `Authmesh` gates.
    consumed_discharges: ConsumedDischarges,
}

impl SeatReleaseState {
    /// Whether `gate_id`, with selector `supp`, would be a new release: `Ok(false)` when this seat
    /// has released it, an error when it may not be released.
    fn is_new_release(
        &self,
        gate_id: &[u8; 32],
        supp: &[usize],
        max_releases: usize,
    ) -> Result<bool, GateReleaseError> {
        if self.released.contains(gate_id) {
            return Ok(false);
        }
        if self.released.len() >= max_releases {
            return Err(GateReleaseError::ReleaseBudgetExhausted);
        }
        if self.released_supports.contains(supp) {
            return Err(GateReleaseError::SelectorCollision);
        }
        Ok(true)
    }

    /// Record a release [`Self::is_new_release`] found new, on `supp`, a subset of `0..m_s`.
    fn record(&mut self, gate_id: &[u8; 32], supp: Vec<usize>, m_s: usize) {
        self.covered.resize(m_s.div_ceil(64), 0);
        for &col in &supp {
            self.covered[col / 64] |= 1 << (col % 64);
        }
        self.released.insert(*gate_id);
        self.released_supports.insert(supp);
    }

    fn covered_columns(&self) -> usize {
        self.covered.iter().map(|w| w.count_ones() as usize).sum()
    }
}

/// Aggregated long-term secret share held by seat `seat_idx` after dealer-free `(t, N)` DKG
/// (secrets redacted in `Debug` and zeroized on `Drop`; tracks released selector supports).
pub struct SeatSecretShare {
    pub seat_idx: usize,
    /// Bound CRS seed, ceremony ID, and profile preventing cross-CRS share reuse.
    pub crs_seed: [u8; 32],
    pub ceremony_id: [u8; 32],
    pub profile: SecGatedProfile,
    /// The selector geometry and release budget of the ceremony ([`SecGatedParams`]).
    pub selector_columns: usize,
    pub selector_weight: usize,
    pub max_releases: usize,
    /// Aggregated `k x m_s` share `S^{(j)} = sum_i P_i(x_j)` of the master secret, an element of
    /// `R_q^{k x m_s}` (not short).
    pub s_j: Vec<Ring71Coeff>,
    /// Per-seat post-quantum signing key authenticating outgoing partial release shares.
    auth_sk: PqSecretKey,
    release_state: Mutex<SeatReleaseState>,
}

impl Clone for SeatSecretShare {
    fn clone(&self) -> Self {
        let snap = self.release_state.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).clone();
        Self {
            seat_idx: self.seat_idx,
            crs_seed: self.crs_seed,
            ceremony_id: self.ceremony_id,
            profile: self.profile,
            selector_columns: self.selector_columns,
            selector_weight: self.selector_weight,
            max_releases: self.max_releases,
            s_j: self.s_j.clone(),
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
            .field("auth_sk", &"<redacted>")
            .finish()
    }
}

impl Drop for SeatSecretShare {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s_j);
    }
}

impl SeatSecretShare {
    /// The one-shot discharges this seat has consumed.
    fn consumed_discharges(&self) -> Result<ConsumedDischarges, GateReleaseError> {
        let guard = self.release_state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(guard.consumed_discharges.clone())
    }

    /// Record the release of `gate_id` and consume the one-shot discharges of the admitted
    /// `Authmesh` claim it is released for. A new condition is refused once the budget is spent
    /// ([`GateReleaseError::ReleaseBudgetExhausted`]) and when a released condition has its
    /// selector ([`GateReleaseError::SelectorCollision`]); a released condition is answered again.
    /// A refused release records and consumes nothing. The work is `O(w_phi log max_releases)`.
    fn record_release(
        &self,
        gate_id: &[u8; 32],
        admitted: Option<&Admitted>,
    ) -> Result<Vec<usize>, GateReleaseError> {
        let supp = selector_support(&self.crs_seed, self.selector_columns, self.selector_weight, gate_id);
        let mut guard = self
            .release_state
            .lock()
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        let is_new = guard.is_new_release(gate_id, &supp, self.max_releases)?;
        if let Some(admitted) = admitted
            && !admitted.consume(&mut guard.consumed_discharges)
        {
            return Err(AuthmeshRefusal::DischargeConsumed.into());
        }
        if is_new {
            guard.record(gate_id, supp.clone(), self.selector_columns);
        }
        Ok(supp)
    }

    /// The distinct conditions this seat has released, out of [`SecGatedParams::max_releases`].
    pub fn released_gate_count(&self) -> Result<usize, GateReleaseError> {
        let guard = self.release_state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(guard.released.len())
    }

    /// The columns of the master secret in no selector this seat has released. A condition with
    /// one of them in its selector has a column that none of this seat's released keys touches.
    pub fn uncovered_column_count(&self) -> Result<usize, GateReleaseError> {
        let guard = self.release_state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(self.selector_columns - guard.covered_columns())
    }

    /// What this seat has released and consumed, for [`Self::restore_state`]: the conditions and the
    /// discharges, each in ascending order. It holds no secret. The host stores it durably before a
    /// release share leaves the seat.
    pub fn state_bytes(&self) -> Result<Vec<u8>, GateReleaseError> {
        let guard = self.release_state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        let mut out = self.state_header().to_vec();
        out.extend((guard.released.len() as u64).to_le_bytes());
        out.extend(guard.released.iter().flatten());
        out.extend((guard.consumed_discharges.iter().len() as u64).to_le_bytes());
        for (issuer, nonce) in guard.consumed_discharges.iter() {
            out.extend(issuer.to_le_bytes());
            out.extend(nonce.to_le_bytes());
        }
        Ok(out)
    }

    /// Take up what [`Self::state_bytes`] wrote, on a seat that has released and consumed nothing
    /// (one just rebuilt by [`Self::from_secret_bytes`]). Bytes of another seat or ceremony, with
    /// conditions or discharges repeated or out of order, with two conditions of one selector, with
    /// more conditions than the budget, or with anything left over are refused and leave the seat
    /// as it was.
    pub fn restore_state(&self, state: &[u8]) -> Result<(), GateReleaseError> {
        fn word(bytes: &mut &[u8]) -> Option<u64> {
            Some(u64::from_le_bytes(*bytes.split_off(..8)?.as_array()?))
        }
        let decode = |mut rest: &[u8]| -> Option<SeatReleaseState> {
            let mut restored = SeatReleaseState::default();
            let released = word(&mut rest)?;
            if released > self.max_releases as u64 {
                return None;
            }
            for _ in 0..released {
                let gate_id: [u8; 32] = *rest.split_off(..32)?.as_array()?;
                let supp = selector_support(&self.crs_seed, self.selector_columns, self.selector_weight, &gate_id);
                let ascending = restored.released.last().is_none_or(|last| *last < gate_id);
                if !ascending || !restored.is_new_release(&gate_id, &supp, self.max_releases).ok()? {
                    return None;
                }
                restored.record(&gate_id, supp, self.selector_columns);
            }
            let consumed = word(&mut rest)?;
            let mut keys = BTreeSet::new();
            for _ in 0..consumed {
                let key = (word(&mut rest)?, word(&mut rest)?);
                if keys.last().is_some_and(|last| *last >= key) {
                    return None;
                }
                keys.insert(key);
            }
            restored.consumed_discharges = keys.into_iter().collect();
            rest.is_empty().then_some(restored)
        };
        let restored = state
            .strip_prefix(&self.state_header())
            .and_then(decode)
            .ok_or(GateReleaseError::InvalidParameters)?;
        let mut guard = self.release_state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        if !guard.released.is_empty() || guard.consumed_discharges.iter().len() != 0 {
            return Err(GateReleaseError::ReplayOrDuplicateQuery);
        }
        *guard = restored;
        Ok(())
    }

    /// The seat's share and signing key, for [`Self::from_secret_bytes`]. These bytes are the
    /// seat's whole secret: the host keeps them as it keeps the seat.
    pub fn secret_bytes(&self) -> Vec<u8> {
        let auth = self.auth_sk.to_secret_bytes();
        let mut out = Vec::with_capacity(
            SEAT_SECRET_MAGIC.len() + 48 + auth.len() + self.s_j.len() * RING71_WIRE_BYTES,
        );
        out.extend(SEAT_SECRET_MAGIC);
        out.extend(self.ceremony_id);
        out.extend((self.seat_idx as u64).to_le_bytes());
        out.extend((auth.len() as u64).to_le_bytes());
        out.extend(auth);
        for ring in &self.s_j {
            out.extend(ring.to_wire_bytes());
        }
        out
    }

    /// The seat [`Self::secret_bytes`] wrote for the ceremony of `params`, having released and
    /// consumed nothing: [`Self::restore_state`] gives it back what it had.
    pub fn from_secret_bytes(params: &SecGatedParams, bytes: &[u8]) -> Result<Self, GateReleaseError> {
        let parse = |mut rest: &[u8]| -> Option<Self> {
            let ceremony_id: [u8; 32] = *rest.split_off(..32)?.as_array()?;
            let seat_idx = usize::try_from(u64::from_le_bytes(*rest.split_off(..8)?.as_array()?)).ok()?;
            let auth_len = usize::try_from(u64::from_le_bytes(*rest.split_off(..8)?.as_array()?)).ok()?;
            let auth_sk = PqSecretKey::from_secret_bytes(rest.split_off(..auth_len)?).ok()?;
            let len = params.profile.module_rank() * params.selector_columns;
            if ceremony_id != params.ceremony_id
                || seat_idx >= params.sharing.rows
                || rest.len() != len * RING71_WIRE_BYTES
            {
                return None;
            }
            let s_j = rest
                .chunks_exact(RING71_WIRE_BYTES)
                .map(|chunk| Ring71Coeff::from_wire_bytes(chunk.as_array()?))
                .collect::<Option<Vec<_>>>()?;
            Some(Self {
                seat_idx,
                crs_seed: params.crs_seed,
                ceremony_id,
                profile: params.profile,
                selector_columns: params.selector_columns,
                selector_weight: params.selector_weight,
                max_releases: params.max_releases,
                s_j,
                auth_sk,
                release_state: Mutex::new(SeatReleaseState::default()),
            })
        };
        bytes
            .strip_prefix(SEAT_SECRET_MAGIC)
            .and_then(parse)
            .ok_or(GateReleaseError::InvalidParameters)
    }

    /// What names this seat's state: the ceremony, the seat and its signing key.
    fn state_header(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/SEC-GATE/SEAT-STATE/v1");
        h.absorb(&self.ceremony_id);
        h.absorb(&self.crs_seed);
        h.absorb_u64(self.seat_idx as u64);
        h.absorb(&GatePredicateWitness::vk_anchor_digest(&self.auth_sk.pk));
        h.digest32()
    }

    /// Sign an explicit `(gate_id, z_s)` pair under this seat's `auth_sk` (the honest release path,
    /// and tests of signed shares that deviate from the sharing polynomial).
    pub fn sign_partial_payload_with_rng(
        &self,
        params: &SecGatedParams,
        gate_id: [u8; 32],
        z_s: Vec<Ring71Coeff>,
        rng: &mut XofRng,
    ) -> Result<PartialExtractionShare, GateReleaseError> {
        let msg = partial_share_auth_digest(&params.crs_seed, self.seat_idx, &gate_id, &z_s);
        let auth_sig = pq_sign_with_rng(&self.auth_sk, &msg, rng)
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(PartialExtractionShare {
            seat_idx: self.seat_idx,
            gate_id,
            z_s,
            auth_sig,
        })
    }
}

/// Master public key `mpk = sum_i B_i`, per-seat post-quantum share verification keys, and the
/// seats' share keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MasterPublicKey {
    /// `k x m_s` master Module-LWE matrix `B = sum_{i=0}^{N-1} B_i = A * S + E`.
    pub b_master: Vec<Ring71Coeff>,
    /// Per-seat post-quantum signature verification keys (`N` keys, verified by PoP during DKG).
    pub seat_auth_pks: Vec<PqPublicKey>,
    /// `seat_share_keys[j] = sum_i T_{i, j} = A'_j S^{(j)} + F^{(j)}` (`k' x m_s`), the key a release
    /// share of seat `j` is checked against.
    pub seat_share_keys: Vec<Vec<Ring71Coeff>>,
}

impl MasterPublicKey {
    /// Project `B * phi(id) in R_q^k` for a 32-byte `gate_id`.
    pub fn condition_syndrome(&self, params: &SecGatedParams, gate_id: &[u8; 32]) -> Vec<Ring71Coeff> {
        let k = params.profile.module_rank();
        let m_s = params.selector_columns;
        let supp = params.selector_support(gate_id);
        project_columns(&self.b_master, k, m_s, &supp)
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
    /// `4` key-carrier ring elements `v = b_id^T * R_c + e_v + floor(q/2) * encode(K)`.
    pub v_carriers: [Ring71Coeff; KEY_CARRIER_RINGS],
    /// 32-byte key-committing SIV authentication tag binding `(gate_id, U, v, payload)`.
    pub siv_tag: [u8; 32],
    /// Stream-encrypted payload bytes (`len == plaintext.len()`).
    pub encrypted_payload: Vec<u8>,
}

/// 1-round share of a condition key broadcast by an active seat, authenticated by the seat's
/// post-quantum signing key `auth_sig`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialExtractionShare {
    pub seat_idx: usize,
    pub gate_id: [u8; 32],
    /// `z_S^{(i)} = S^{(i)} * phi(id) in R_q^k`, seat `i`'s share of `sk_id = S * phi(id)`.
    pub z_s: Vec<Ring71Coeff>,
    /// Post-quantum signature authenticating `(crs_seed, seat_idx, gate_id, z_s)`.
    pub auth_sig: PqSignature,
}

/// Compact aggregated `O(1)` condition decryption key `sk_id` unlocking arbitrarily many sealed
/// ciphertexts encrypted to `gate_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionDecryptionKey {
    pub gate_id: [u8; 32],
    /// `sk_id = Delta^{-1} sum_{j in T} lambda_{T, j} * z_S^{(j)} = S * phi(id)` for a
    /// reconstructing subset `T` of the released shares (`k` `Ring71` elements).
    pub sk_vec: Vec<Ring71Coeff>,
}

/// Seat `seat_idx` executes its local step of the 1-round dealer-free `(t, N)` DKG using OS CSPRNG
/// (`/dev/urandom`).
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
    dkg_deal(&params.dkg_frame(), seat_idx, rng)
}

/// Publicly derive [`MasterPublicKey`] (`mpk = sum_i B_i` and the seats' share keys) from the `N`
/// DKG broadcasts, checking each dealer's signature and its proof that its share keys hold a sharing
/// of the short secret behind its `B_i`. A signed broadcast whose proof fails is
/// [`GateReleaseError::InvalidDkgContribution`] and is itself the evidence.
pub fn dkg_derive_master_public_key(
    params: &SecGatedParams,
    broadcasts: &[SeatDkgBroadcast],
) -> Result<MasterPublicKey, GateReleaseError> {
    let (b_master, seat_auth_pks, seat_share_keys) = dkg_master_key(&params.dkg_frame(), broadcasts)?;
    Ok(MasterPublicKey {
        b_master,
        seat_auth_pks,
        seat_share_keys,
    })
}

/// Check all `N` incoming DKG packages for `seat_idx` against the share keys their dealers
/// published for it, naming a dealer whose signed package misses its key
/// ([`dkg_complain_seat`] turns that into evidence anyone can check), and return the seat's
/// aggregated share. The dealers' proofs are checked by [`dkg_derive_master_public_key`].
pub fn dkg_finalize_seat(
    params: &SecGatedParams,
    seat_idx: usize,
    broadcasts: &[SeatDkgBroadcast],
    incoming: &[SeatDkgPrivatePackage],
) -> Result<SeatSecretShare, GateReleaseError> {
    let (s_j, auth_sk) = dkg_finalize(&params.dkg_frame(), seat_idx, broadcasts, incoming)?;
    Ok(SeatSecretShare {
        seat_idx,
        crs_seed: params.crs_seed,
        ceremony_id: params.ceremony_id,
        profile: params.profile,
        selector_columns: params.selector_columns,
        selector_weight: params.selector_weight,
        max_releases: params.max_releases,
        s_j,
        auth_sk,
        release_state: Mutex::new(SeatReleaseState::default()),
    })
}

/// Seat `seat_idx` publishes the package it received from `dealer` as a signed [`DkgComplaint`].
pub fn dkg_complain_seat(
    params: &SecGatedParams,
    seat_idx: usize,
    dealer: usize,
    incoming: &[SeatDkgPrivatePackage],
    rng: &mut XofRng,
) -> Result<DkgComplaint, GateReleaseError> {
    dkg_complain(&params.dkg_frame(), seat_idx, dealer, incoming, rng)
}

/// The seat a [`DkgComplaint`] convicts, from the signed broadcasts and the complaint alone: the
/// dealer when it signed a package for the complainer that misses the share key it published for
/// that seat, and otherwise the complainer. A complaint or broadcast that is not signed by its seat
/// is [`GateReleaseError::UnauthenticatedDkgMessage`] and convicts nobody.
pub fn dkg_judge_complaint(
    params: &SecGatedParams,
    broadcasts: &[SeatDkgBroadcast],
    complaint: &DkgComplaint,
) -> Result<usize, GateReleaseError> {
    dkg_judge(&params.dkg_frame(), broadcasts, complaint)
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
    encrypt_offline_with_rng(params, mpk, condition, payload, &mut rng)
}

/// [`encrypt_offline_os`] with the caller's coins. A condition that is not canonical, and so could
/// never be released, and a master key of another shape are refused.
pub fn encrypt_offline_with_rng(
    params: &SecGatedParams,
    mpk: &MasterPublicKey,
    condition: &GateCondition,
    payload: &[u8],
    rng: &mut XofRng,
) -> Result<GatedCiphertext, GateReleaseError> {
    condition.validate()?;
    let gate_id = condition.gate_id();
    let k = params.profile.module_rank();
    let eta = params.profile.short_eta();
    if mpk.b_master.len() != k * params.selector_columns {
        return Err(GateReleaseError::InvalidParameters);
    }

    let mut sym_key = [0u8; 32];
    rng.fill(&mut sym_key);

    // `b_id = B * phi(id) in R_q^k`.
    let b_id = mpk.condition_syndrome(params, &gate_id);
    let b_id_ntt: Vec<Ring71Ntt> = b_id.iter().map(Ring71Coeff::to_ntt).collect();

    // Sample short Dual-Regev coins `R_c in R^{k x 4}`, `E_u in R^{k x 4}`, `e_v in R^4`.
    let mut r_c = sample_bounded_matrix(rng, k, KEY_CARRIER_RINGS, eta);
    let mut e_u = sample_bounded_matrix(rng, k, KEY_CARRIER_RINGS, eta);
    let mut e_v = sample_bounded_matrix(rng, 1, KEY_CARRIER_RINGS, eta);

    // `U = A^T * R_c + E_u in R_q^{k x 4}`.
    let u_matrix = mul_a_matrix_plus_e(&params.a_t_ntt, k, KEY_CARRIER_RINGS, &r_c, &e_u);

    // `v_col = sum_{row=0}^{k-1} b_id[row] * R_c[row, col] + e_v[col] + floor(q/2) * key_bits`.
    let mut encoded_key = encode_key_256(&sym_key);
    let v_carriers: [Ring71Coeff; KEY_CARRIER_RINGS] = core::array::from_fn(|col| {
        let mut acc = Ring71Acc::ZERO;
        for row in 0..k {
            let r_ntt = r_c[row * KEY_CARRIER_RINGS + col].to_ntt();
            acc.add_assign(&b_id_ntt[row].mul(&r_ntt));
        }
        acc.reduce().add(&e_v[col]).add(&encoded_key[col])
    });
    zeroize_rings(&mut r_c);
    zeroize_rings(&mut e_u);
    zeroize_rings(&mut e_v);
    zeroize_rings(&mut encoded_key);

    let header_digest = hash_ciphertext_header(&gate_id, &u_matrix, &v_carriers);
    let siv_tag = PAYLOAD_SIV.tag(&sym_key, &header_digest, payload);
    let encrypted_payload = PAYLOAD_SIV.xor(&sym_key, &header_digest, &siv_tag, payload);
    zeroize_bytes(&mut sym_key);

    Ok(GatedCiphertext {
        gate_id,
        u_matrix,
        v_carriers,
        siv_tag,
        encrypted_payload,
    })
}

/// Seat `share.seat_idx` verifies `witness` for `condition`, counts the condition against its
/// release budget, and emits **1** authenticated partial extraction share `z^{(i)}`.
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

/// The release of `gate_id` by a seat that has checked its witness: recorded against the seat's
/// budget, then signed.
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
        || (share.selector_columns, share.selector_weight, share.max_releases)
            != (params.selector_columns, params.selector_weight, params.max_releases)
    {
        return Err(GateReleaseError::ReplayOrDuplicateQuery);
    }
    let k = params.profile.module_rank();
    let m_s = params.selector_columns;
    if share.s_j.len() != k * m_s {
        return Err(GateReleaseError::InvalidParameters);
    }
    let supp = share.record_release(gate_id, admitted)?;

    let z_s = project_columns(&share.s_j, k, m_s, &supp);
    share.sign_partial_payload_with_rng(params, *gate_id, z_s, rng)
}

/// Check a single seat's release share: its post-quantum signature FIRST (an
/// unsigned or altered share returns [`GateReleaseError::UnauthenticatedPartialShare`] and never
/// names the seat), then that the seat signed it for `gate_id` (a share signed for another condition
/// is [`GateReleaseError::ShareForAnotherCondition`] and names nobody: anyone can show a seat's
/// honest share for one condition where another is asked for), then that the share opens the seat's
/// share key at `phi(id)`: `||T^{(j)} phi(id) - A'_j z||_inf <= release_share_bound`.
///
/// A share signed for `gate_id` that fails the last check is
/// [`GateReleaseError::IdentifiableAbort`], and the share with its signature is the evidence:
/// anyone holding the same `mpk` repeats this check. The signature does not cover `mpk`, so the
/// evidence is only as good as the agreement on the DKG broadcasts `mpk` was derived from. An honest
/// seat's share passes, because the seat checked at setup that its summed share opens its summed
/// key within `N eta` per column. A share that passes is the sharing's own `S^{(j)} phi(id)`: a
/// second opening of the projected key would give a short vector in the lattice of `A'_j`
/// ([`SecGatedParams::share_key_rank`]).
pub fn verify_partial_share(
    params: &SecGatedParams,
    mpk: &MasterPublicKey,
    gate_id: &[u8; 32],
    partial: &PartialExtractionShare,
) -> Result<(), GateReleaseError> {
    let k = params.profile.module_rank();
    let m_s = params.selector_columns;
    let kp = params.share_key_rank;
    let culprit = partial.seat_idx;
    if culprit >= params.sharing.rows
        || mpk.seat_auth_pks.len() != params.sharing.rows
        || mpk.seat_share_keys.len() != params.sharing.rows
        || mpk.seat_share_keys[culprit].len() != kp * m_s
    {
        return Err(GateReleaseError::InsufficientOrInvalidQuorum);
    }
    // reject malformed shapes neutrally BEFORE expensive hashing and PQ verification.
    if partial.z_s.len() != k {
        return Err(GateReleaseError::InvalidParameters);
    }
    let auth_msg = partial_share_auth_digest(&params.crs_seed, culprit, &partial.gate_id, &partial.z_s);
    if !pq_verify(&mpk.seat_auth_pks[culprit], &auth_msg, &partial.auth_sig) {
        return Err(GateReleaseError::UnauthenticatedPartialShare {
            claimed_seat: culprit,
        });
    }
    if partial.gate_id != *gate_id {
        return Err(GateReleaseError::ShareForAnotherCondition { seat: culprit });
    }
    let supp = params.selector_support(gate_id);
    let key_id = project_columns(&mpk.seat_share_keys[culprit], kp, m_s, &supp);
    if !share_opens_key(&params.share_a_ntt[culprit], kp, k, 1, &key_id, &partial.z_s, params.release_share_bound) {
        return Err(GateReleaseError::IdentifiableAbort { culprit });
    }
    Ok(())
}

/// Aggregate `>= t` release shares into **one** compact `O(1)` [`ConditionDecryptionKey`].
///
/// Every share is checked first ([`verify_partial_share`]): a share its seat did not sign stops
/// the aggregation without naming anyone, and a signed share that does not open its seat's key
/// stops it with [`GateReleaseError::IdentifiableAbort`] naming the seat (the caller drops that
/// share and keeps the evidence). Shares that pass are the sharing's own, so the first
/// reconstructing set of them interpolates `sk = Delta^{-1} sum lambda_j z_S^{(j)} = S * phi(id)`.
/// The key is still checked against the master key (`||sk||_inf <= key_s_bound`,
/// `||B phi(id) - A sk||_inf <= key_e_bound`); [`GateReleaseError::InconsistentReleaseShares`] would
/// mean a setup whose dealer proofs were not verified.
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
    check_active_seats(&params.sharing, &active_seats)?;

    let gate_id = condition.gate_id();
    for p in &ordered {
        verify_partial_share(params, mpk, &gate_id, p)?;
    }

    let k = params.profile.module_rank();
    let lambdas = params.sharing.reconstruction_weights(&active_seats)?;
    let mut sk_vec = vec![Ring71Coeff::ZERO; k];
    for (p, &lam) in ordered.iter().zip(&lambdas) {
        add_scaled_matrix_in_place(&mut sk_vec, &p.z_s, lam);
    }
    let delta_inv = fp_from_signed(params.sharing.clearing_delta).inverse();
    let sk_vec: Vec<Ring71Coeff> = sk_vec.iter().map(|r| r.scale(delta_inv)).collect();
    let b_id = mpk.condition_syndrome(params, &gate_id);
    if !condition_key_opens(params, &b_id, &sk_vec) {
        return Err(GateReleaseError::InconsistentReleaseShares);
    }
    Ok(ConditionDecryptionKey { gate_id, sk_vec })
}

/// `sk` opens the master key at `b_id = B * phi(id)`: `||sk||_inf <= key_s_bound` and
/// `||b_id - A * sk||_inf <= key_e_bound`.
fn condition_key_opens(params: &SecGatedParams, b_id: &[Ring71Coeff], sk: &[Ring71Coeff]) -> bool {
    let k = params.profile.module_rank();
    if sk.len() != k || b_id.len() != k || matrix_norm_inf(sk) > params.key_s_bound {
        return false;
    }
    let a_sk = mul_a_matrix_plus_e(&params.a_ntt, k, 1, sk, &vec![Ring71Coeff::ZERO; k]);
    b_id.iter()
        .zip(&a_sk)
        .all(|(b, a)| b.sub(a).norm_inf() <= params.key_e_bound)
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
    let mut plaintext = PAYLOAD_SIV.xor(&sym_key, &header_digest, &ct.siv_tag, &ct.encrypted_payload);
    let expected_tag = PAYLOAD_SIV.tag(&sym_key, &header_digest, &plaintext);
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

// Dealer-Free DKG Core

/// What the dealer-free DKG reads from the parameters: secrets are `k x cols` (`cols = m_s`).
struct DkgFrame<'a> {
    ceremony_id: &'a [u8; 32],
    crs_seed: &'a [u8; 32],
    tier: SecurityTier,
    k: usize,
    cols: usize,
    eta: i64,
    a_ntt: &'a [Ring71Ntt],
    sharing: &'a SecSharingMatrix,
    /// Rows `k'` of every seat's share-key matrix.
    kp: usize,
    /// `A'_j in R_q^{k' x k}` in NTT form, row-major, for every seat `j`.
    share_a_ntt: &'a [Vec<Ring71Ntt>],
    proof: AmortizedProofParams,
}

/// Parameters of [`AmortizedSharingProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AmortizedProofParams {
    /// Parallel repetitions: the knowledge error is `2^-reps` per shared column.
    pub reps: usize,
    /// `cols * eta`, which bounds `||X c||_inf` for a binary challenge column `c` and `||X||_inf <= eta`.
    pub beta: u64,
    /// Mask width of the responses for the secret and its key error.
    pub gamma_s: u64,
    /// Mask width of the responses for the seats' share-key errors.
    pub gamma_f: u64,
}

impl AmortizedProofParams {
    /// `gamma = REJECTION_RATIO * beta * (masked coefficients)`: each of the two boxes accepts with
    /// probability about `e^(-1 / REJECTION_RATIO)`.
    const REJECTION_RATIO: u64 = 8;

    fn new(tier: SecurityTier, k: usize, kp: usize, cols: usize, eta: u64, n_seats: usize) -> Option<Self> {
        let reps = match tier {
            SecurityTier::Standard128 => 128usize,
            SecurityTier::Everyday80 => 80usize,
        };
        let beta = (cols as u64).checked_mul(eta)?;
        let n_s = u64::try_from(2usize.checked_mul(k)?.checked_mul(reps)?.checked_mul(DEG71)?).ok()?;
        let n_f = u64::try_from(n_seats.checked_mul(kp)?.checked_mul(reps)?.checked_mul(DEG71)?).ok()?;
        let gamma_s = beta.checked_mul(n_s)?.checked_mul(Self::REJECTION_RATIO)?;
        let gamma_f = beta.checked_mul(n_f)?.checked_mul(Self::REJECTION_RATIO)?;
        (beta > 0 && gamma_s < QUARTER_MODULUS && gamma_f < QUARTER_MODULUS).then_some(Self {
            reps,
            beta,
            gamma_s,
            gamma_f,
        })
    }

    /// Largest accepted `||Q_0||_inf` and `||Z_E||_inf`.
    pub const fn accept_s(&self) -> u64 {
        self.gamma_s - self.beta
    }

    /// Largest accepted `||Z_{F, j}||_inf`.
    pub const fn accept_f(&self) -> u64 {
        self.gamma_f - self.beta
    }

    /// Bound on `||S_i||_inf` and `||E_i||_inf` of the opening an accepting dealer knows (the
    /// difference of two accepted responses).
    pub const fn secret_bound(&self) -> u64 {
        2 * self.accept_s()
    }

    /// Bound on the error of every share key an accepting dealer published.
    pub const fn key_error_bound(&self) -> u64 {
        2 * self.accept_f()
    }
}

/// Attempts at a rejection-sampled sharing proof; all fail with probability below `2^-64`.
const SHARING_PROOF_MAX_ATTEMPTS: usize = 64;

impl DkgFrame<'_> {
    fn len(&self) -> usize {
        self.k * self.cols
    }

    fn key_len(&self) -> usize {
        self.kp * self.cols
    }
}

/// `A'_j (sum_r G[j, r] coeffs[r])` for `k x width` matrices `coeffs`: the image of seat `j`'s
/// evaluation under its own share-key matrix.
fn seat_key_image(frame: &DkgFrame<'_>, seat: usize, width: usize, coeffs: &[Vec<Ring71Coeff>]) -> Vec<Ring71Coeff> {
    let mut at_seat = eval_sharing_row(frame.sharing, seat, coeffs);
    let image = mul_rect_matrix(&frame.share_a_ntt[seat], frame.kp, frame.k, width, &at_seat, None);
    zeroize_rings(&mut at_seat);
    image
}

/// `share` opens the share key `key = M share + F` with `||F||_inf <= bound`, for the seat's
/// share-key matrix `M` (`share_a_ntt`).
fn share_opens_key(
    share_a_ntt: &[Ring71Ntt],
    kp: usize,
    k: usize,
    cols: usize,
    key: &[Ring71Coeff],
    share: &[Ring71Coeff],
    bound: u64,
) -> bool {
    if key.len() != kp * cols || share.len() != k * cols {
        return false;
    }
    let image = mul_rect_matrix(share_a_ntt, kp, k, cols, share, None);
    key.iter().zip(&image).all(|(t, a)| t.sub(a).norm_inf() <= bound)
}

/// One dealer's step: sample `(S_i, E_i)` and the uniform coefficients of its sharing polynomial,
/// publish `B_i` and every seat's share key, and prove that the keys hold a sharing of the short
/// secret behind `B_i`.
fn dkg_deal(
    frame: &DkgFrame<'_>,
    seat_idx: usize,
    rng: &mut XofRng,
) -> Result<(SeatDkgBroadcast, Vec<SeatDkgPrivatePackage>), GateReleaseError> {
    let n = frame.sharing.rows;
    let g_cols = frame.sharing.cols;
    if seat_idx >= n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let (k, kp, cols, len) = (frame.k, frame.kp, frame.cols, frame.len());

    let s_i = sample_bounded_matrix(rng, k, cols, frame.eta);
    let mut e_i = sample_bounded_matrix(rng, k, cols, frame.eta);
    let b_i = mul_a_matrix_plus_e(frame.a_ntt, k, cols, &s_i, &e_i);

    let auth_params = PqAdaptorParams::with_crs_seed(frame.tier, *frame.crs_seed);
    let keygen = PqSecretKey::keygen_with_rng(auth_params, rng);

    // The sharing polynomial `P_i` (coefficient `0` is `S_i`, the others uniform in `R_q`), one
    // `k x cols` matrix per column of `G`; seat `j`'s share `P_i(x_j)` and its key
    // `A'_j P_i(x_j) + F_{i, j}`.
    let mut poly: Vec<Vec<Ring71Coeff>> = Vec::with_capacity(g_cols);
    poly.push(s_i);
    for _ in 1..g_cols {
        poly.push(sample_uniform_matrix(rng, len));
    }
    let mut key_errs: Vec<Vec<Ring71Coeff>> =
        (0..n).map(|_| sample_dealer_key_error(rng, kp, cols, frame.eta)).collect();
    let mut shares: Vec<Vec<Ring71Coeff>> = (0..n).map(|j| eval_sharing_row(frame.sharing, j, &poly)).collect();
    let share_keys: Vec<Vec<Ring71Coeff>> = (0..n)
        .map(|j| mul_rect_matrix(&frame.share_a_ntt[j], kp, k, cols, &shares[j], Some(&key_errs[j])))
        .collect();

    let dealt = keygen.map_err(|_| GateReleaseError::InvalidParameters).and_then(|(auth_pk, auth_sk)| {
        let stmt = dealer_statement_digest(frame, seat_idx, &auth_pk, &b_i, &share_keys);
        let proof = prove_dealer_sharing(frame, &stmt, &poly, &e_i, &key_errs, rng)?;
        Ok((auth_pk, auth_sk, stmt, proof))
    });
    for m in poly.iter_mut().chain(key_errs.iter_mut()) {
        zeroize_rings(m);
    }
    zeroize_rings(&mut e_i);
    let (auth_pk, auth_sk, stmt, proof) = match dealt {
        Ok(v) => v,
        Err(e) => {
            for s in shares.iter_mut() {
                zeroize_rings(s);
            }
            return Err(e);
        }
    };

    let bcast_digest = dkg_broadcast_auth_digest(frame, seat_idx, &stmt, &proof);
    let auth_pop_sig = pq_sign_with_rng(&auth_sk, &bcast_digest, rng)
        .map_err(|_| GateReleaseError::InvalidParameters)?;

    let mut packages = Vec::with_capacity(n);
    for (to_seat, s_share) in shares.into_iter().enumerate() {
        let pkg_digest = dkg_package_auth_digest(frame, seat_idx, to_seat, &bcast_digest, &s_share);
        let package_sig = pq_sign_with_rng(&auth_sk, &pkg_digest, rng)
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        packages.push(SeatDkgPrivatePackage {
            ceremony_id: *frame.ceremony_id,
            from_seat: seat_idx,
            to_seat,
            s_share,
            package_sig,
            auth_sk: if to_seat == seat_idx {
                Some(auth_sk.clone())
            } else {
                None
            },
        });
    }

    Ok((
        SeatDkgBroadcast {
            ceremony_id: *frame.ceremony_id,
            seat_idx,
            b_i,
            share_keys,
            proof,
            auth_pk,
            auth_pop_sig,
        },
        packages,
    ))
}

/// The error `F_{i, j}` of one share key: `k' x cols` with coefficients in `[-eta, eta]`.
fn sample_dealer_key_error(rng: &mut XofRng, kp: usize, cols: usize, eta: i64) -> Vec<Ring71Coeff> {
    sample_bounded_matrix(rng, kp, cols, eta)
}

/// Shape and signature of dealer `idx`'s broadcast; returns the digest of its statement and the
/// digest it signed. A failure is [`GateReleaseError::UnauthenticatedDkgMessage`]: nothing in an
/// unsigned message is the dealer's.
fn check_dkg_broadcast(
    frame: &DkgFrame<'_>,
    idx: usize,
    b: &SeatDkgBroadcast,
) -> Result<([u8; 32], [u8; 32]), GateReleaseError> {
    if b.ceremony_id != *frame.ceremony_id
        || b.seat_idx != idx
        || b.b_i.len() != frame.len()
        || b.share_keys.len() != frame.sharing.rows
        || b.share_keys.iter().any(|t| t.len() != frame.key_len())
    {
        return Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: idx });
    }
    let stmt = dealer_statement_digest(frame, idx, &b.auth_pk, &b.b_i, &b.share_keys);
    let digest = dkg_broadcast_auth_digest(frame, idx, &stmt, &b.proof);
    if !pq_verify(&b.auth_pk, &digest, &b.auth_pop_sig) {
        return Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: idx });
    }
    Ok((stmt, digest))
}

/// `mpk = sum_i B_i`, the seats' signing keys and the seats' share keys `T^{(j)} = sum_i T_{i, j}`,
/// once every broadcast is signed and every dealer's sharing proof verifies.
#[allow(clippy::type_complexity)]
fn dkg_master_key(
    frame: &DkgFrame<'_>,
    broadcasts: &[SeatDkgBroadcast],
) -> Result<(Vec<Ring71Coeff>, Vec<PqPublicKey>, Vec<Vec<Ring71Coeff>>), GateReleaseError> {
    let n = frame.sharing.rows;
    if broadcasts.len() != n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let mut stmts = Vec::with_capacity(n);
    for (idx, b) in broadcasts.iter().enumerate() {
        stmts.push(check_dkg_broadcast(frame, idx, b)?.0);
    }
    for (idx, b) in broadcasts.iter().enumerate() {
        if !verify_amortized_sharing(frame, &frame.proof, &stmts[idx], &b.b_i, &b.share_keys, &b.proof) {
            return Err(GateReleaseError::InvalidDkgContribution { culprit: idx });
        }
    }
    let mut b_master = vec![Ring71Coeff::ZERO; frame.len()];
    let mut seat_keys = vec![vec![Ring71Coeff::ZERO; frame.key_len()]; n];
    for b in broadcasts {
        add_matrix_in_place(&mut b_master, &b.b_i);
        for (sum, t) in seat_keys.iter_mut().zip(&b.share_keys) {
            add_matrix_in_place(sum, t);
        }
    }
    Ok((b_master, broadcasts.iter().map(|b| b.auth_pk.clone()).collect(), seat_keys))
}

/// Seat `seat_idx` checks each dealer's signed package against the share key the dealer published
/// for it and sums the shares. The sum must open the sum of the keys within `N eta`; when it does
/// not, some dealer's package misses its own key by more than `eta`, and that dealer is named.
fn dkg_finalize(
    frame: &DkgFrame<'_>,
    seat_idx: usize,
    broadcasts: &[SeatDkgBroadcast],
    incoming: &[SeatDkgPrivatePackage],
) -> Result<(Vec<Ring71Coeff>, PqSecretKey), GateReleaseError> {
    let n = frame.sharing.rows;
    let len = frame.len();
    if seat_idx >= n || broadcasts.len() != n || incoming.len() != n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let mut s_j = vec![Ring71Coeff::ZERO; len];
    let mut key_sum = vec![Ring71Coeff::ZERO; frame.key_len()];
    for (from_idx, pkg) in incoming.iter().enumerate() {
        let b = &broadcasts[from_idx];
        let (_, bcast_digest) = check_dkg_broadcast(frame, from_idx, b)?;
        if pkg.ceremony_id != *frame.ceremony_id
            || pkg.from_seat != from_idx
            || pkg.to_seat != seat_idx
            || pkg.s_share.len() != len
        {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        let pkg_digest = dkg_package_auth_digest(frame, from_idx, seat_idx, &bcast_digest, &pkg.s_share);
        if !pq_verify(&b.auth_pk, &pkg_digest, &pkg.package_sig) {
            return Err(GateReleaseError::UnauthenticatedDkgMessage {
                claimed_seat: from_idx,
            });
        }
        add_matrix_in_place(&mut s_j, &pkg.s_share);
        add_matrix_in_place(&mut key_sum, &b.share_keys[seat_idx]);
    }
    // Both messages of every dealer are signed: from here on a mismatch is a dealer's.
    let total_bound = (n as u64) * (frame.eta as u64);
    if !share_opens_key(&frame.share_a_ntt[seat_idx], frame.kp, frame.k, frame.cols, &key_sum, &s_j, total_bound) {
        for (from_idx, pkg) in incoming.iter().enumerate() {
            if !dealer_package_opens(frame, seat_idx, &broadcasts[from_idx].share_keys[seat_idx], &pkg.s_share) {
                return Err(GateReleaseError::InvalidDkgContribution { culprit: from_idx });
            }
        }
        return Err(GateReleaseError::InvalidParameters);
    }
    let Some(auth_sk) = incoming[seat_idx].auth_sk.clone() else {
        return Err(GateReleaseError::InvalidDkgContribution { culprit: seat_idx });
    };
    if auth_sk.pk != broadcasts[seat_idx].auth_pk {
        return Err(GateReleaseError::InvalidDkgContribution { culprit: seat_idx });
    }
    Ok((s_j, auth_sk))
}

/// A dealer's package for `seat` opens the key the dealer published for that seat within `eta`.
fn dealer_package_opens(frame: &DkgFrame<'_>, seat: usize, key: &[Ring71Coeff], s_share: &[Ring71Coeff]) -> bool {
    share_opens_key(&frame.share_a_ntt[seat], frame.kp, frame.k, frame.cols, key, s_share, frame.eta as u64)
}

/// Seat `seat_idx` publishes dealer `dealer`'s signed package under its own signature.
fn dkg_complain(
    frame: &DkgFrame<'_>,
    seat_idx: usize,
    dealer: usize,
    incoming: &[SeatDkgPrivatePackage],
    rng: &mut XofRng,
) -> Result<DkgComplaint, GateReleaseError> {
    let n = frame.sharing.rows;
    if seat_idx >= n || dealer >= n || incoming.len() != n {
        return Err(GateReleaseError::InvalidParameters);
    }
    let Some(auth_sk) = incoming[seat_idx].auth_sk.as_ref() else {
        return Err(GateReleaseError::InvalidParameters);
    };
    let pkg = &incoming[dealer];
    let package = SeatDkgPrivatePackage {
        ceremony_id: pkg.ceremony_id,
        from_seat: pkg.from_seat,
        to_seat: pkg.to_seat,
        s_share: pkg.s_share.clone(),
        package_sig: pkg.package_sig.clone(),
        auth_sk: None,
    };
    let msg = dkg_complaint_auth_digest(frame, seat_idx, &package);
    let complaint_sig =
        pq_sign_with_rng(auth_sk, &msg, rng).map_err(|_| GateReleaseError::InvalidParameters)?;
    Ok(DkgComplaint {
        complainer: seat_idx,
        package,
        complaint_sig,
    })
}

/// Who a complaint convicts, from the signed broadcasts and the complaint alone.
fn dkg_judge(
    frame: &DkgFrame<'_>,
    broadcasts: &[SeatDkgBroadcast],
    complaint: &DkgComplaint,
) -> Result<usize, GateReleaseError> {
    let n = frame.sharing.rows;
    let complainer = complaint.complainer;
    if broadcasts.len() != n || complainer >= n {
        return Err(GateReleaseError::InvalidParameters);
    }
    check_dkg_broadcast(frame, complainer, &broadcasts[complainer])?;
    let pkg = &complaint.package;
    let msg = dkg_complaint_auth_digest(frame, complainer, pkg);
    if !pq_verify(&broadcasts[complainer].auth_pk, &msg, &complaint.complaint_sig) {
        return Err(GateReleaseError::UnauthenticatedDkgMessage {
            claimed_seat: complainer,
        });
    }
    // The complaint is the complainer's. It convicts the dealer only with a package the dealer
    // signed for this seat that misses the dealer's own key.
    let dealer = pkg.from_seat;
    if dealer >= n
        || pkg.to_seat != complainer
        || pkg.ceremony_id != *frame.ceremony_id
        || pkg.s_share.len() != frame.len()
    {
        return Ok(complainer);
    }
    let (_, bcast_digest) = check_dkg_broadcast(frame, dealer, &broadcasts[dealer])?;
    let pkg_digest = dkg_package_auth_digest(frame, dealer, complainer, &bcast_digest, &pkg.s_share);
    if !pq_verify(&broadcasts[dealer].auth_pk, &pkg_digest, &pkg.package_sig)
        || dealer_package_opens(frame, complainer, &broadcasts[dealer].share_keys[complainer], &pkg.s_share)
    {
        return Ok(complainer);
    }
    Ok(dealer)
}

/// `sum_r G[row, r] coeffs[r]` mod `p61`.
fn eval_sharing_row(sharing: &SecSharingMatrix, row: usize, coeffs: &[Vec<Ring71Coeff>]) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; coeffs.first().map_or(0, Vec::len)];
    for (r, coeff) in coeffs.iter().enumerate() {
        add_scaled_matrix_in_place(&mut out, coeff, sharing.get(row, r));
    }
    out
}

/// `len` elements of `R_q` with every coefficient uniform in `F_{p61}`.
fn sample_uniform_matrix(rng: &mut XofRng, len: usize) -> Vec<Ring71Coeff> {
    (0..len)
        .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())))
        .collect()
}

/// A dealer's proof for the statement digested as `stmt`.
fn prove_dealer_sharing(
    frame: &DkgFrame<'_>,
    stmt: &[u8; 32],
    poly: &[Vec<Ring71Coeff>],
    e_i: &[Ring71Coeff],
    key_errs: &[Vec<Ring71Coeff>],
    rng: &mut XofRng,
) -> Result<AmortizedSharingProof, GateReleaseError> {
    for _ in 0..SHARING_PROOF_MAX_ATTEMPTS {
        let (proof, accepted) = amortized_sharing_attempt(frame, &frame.proof, stmt, poly, e_i, key_errs, rng);
        if accepted {
            return Ok(proof);
        }
    }
    Err(GateReleaseError::InvalidParameters)
}

/// One attempt at [`AmortizedSharingProof`]: the candidate proof and whether its responses lie in
/// the accepted boxes (a rejected candidate depends on the secrets and is never published).
fn amortized_sharing_attempt(
    frame: &DkgFrame<'_>,
    pp: &AmortizedProofParams,
    stmt: &[u8; 32],
    poly: &[Vec<Ring71Coeff>],
    e_i: &[Ring71Coeff],
    key_errs: &[Vec<Ring71Coeff>],
    rng: &mut XofRng,
) -> (AmortizedSharingProof, bool) {
    let (k, kp, cols, reps) = (frame.k, frame.kp, frame.cols, pp.reps);
    let n = frame.sharing.rows;

    let mut y: Vec<Vec<Ring71Coeff>> = Vec::with_capacity(poly.len());
    y.push(sample_bounded_matrix(rng, k, reps, pp.gamma_s as i64));
    for _ in 1..poly.len() {
        y.push(sample_uniform_matrix(rng, k * reps));
    }
    let mut y_e = sample_bounded_matrix(rng, k, reps, pp.gamma_s as i64);
    let mut y_f: Vec<Vec<Ring71Coeff>> =
        (0..n).map(|_| sample_bounded_matrix(rng, kp, reps, pp.gamma_f as i64)).collect();

    let w = mul_a_matrix_plus_e(frame.a_ntt, k, reps, &y[0], &y_e);
    let w_seats: Vec<Vec<Ring71Coeff>> = (0..n)
        .map(|j| {
            let mut t = seat_key_image(frame, j, reps, &y);
            add_matrix_in_place(&mut t, &y_f[j]);
            t
        })
        .collect();
    let w_digest = sharing_commit_digest(&w, &w_seats);
    let chal = amortized_challenge(stmt, &w_digest, cols, reps);

    let masked = |y: &[Ring71Coeff], x: &[Ring71Coeff], rows: usize| {
        let mut z = mul_binary_challenge(x, rows, cols, &chal);
        add_matrix_in_place(&mut z, y);
        z
    };
    let q: Vec<Vec<Ring71Coeff>> = y.iter().zip(poly).map(|(y_r, p_r)| masked(&y_r[..], &p_r[..], k)).collect();
    let z_e = masked(&y_e[..], e_i, k);
    let z_f: Vec<Vec<Ring71Coeff>> = y_f.iter().zip(key_errs).map(|(y_j, f_j)| masked(&y_j[..], &f_j[..], kp)).collect();
    for m in y.iter_mut().chain(y_f.iter_mut()) {
        zeroize_rings(m);
    }
    zeroize_rings(&mut y_e);

    let accepted = matrix_norm_inf(&q[0]) <= pp.accept_s()
        && matrix_norm_inf(&z_e) <= pp.accept_s()
        && z_f.iter().all(|z| matrix_norm_inf(z) <= pp.accept_f());
    (AmortizedSharingProof { w_digest, q, z_e, z_f }, accepted)
}

fn verify_amortized_sharing(
    frame: &DkgFrame<'_>,
    pp: &AmortizedProofParams,
    stmt: &[u8; 32],
    b_i: &[Ring71Coeff],
    share_keys: &[Vec<Ring71Coeff>],
    proof: &AmortizedSharingProof,
) -> bool {
    let (k, kp, cols, reps) = (frame.k, frame.kp, frame.cols, pp.reps);
    let n = frame.sharing.rows;
    if proof.q.len() != frame.sharing.cols
        || proof.q.iter().any(|q| q.len() != k * reps)
        || proof.z_e.len() != k * reps
        || proof.z_f.len() != n
        || proof.z_f.iter().any(|z| z.len() != kp * reps)
    {
        return false;
    }
    if matrix_norm_inf(&proof.q[0]) > pp.accept_s()
        || matrix_norm_inf(&proof.z_e) > pp.accept_s()
        || proof.z_f.iter().any(|z| matrix_norm_inf(z) > pp.accept_f())
    {
        return false;
    }
    let chal = amortized_challenge(stmt, &proof.w_digest, cols, reps);
    // `W = A Q_0 + Z_E - B_i C` and `W_j = A'_j (sum_r G[j, r] Q_r) + Z_{F, j} - T_{i, j} C`.
    let mut w = mul_a_matrix_plus_e(frame.a_ntt, k, reps, &proof.q[0], &proof.z_e);
    sub_matrix_in_place(&mut w, &mul_binary_challenge(b_i, k, cols, &chal));
    let w_seats: Vec<Vec<Ring71Coeff>> = (0..n)
        .map(|j| {
            let mut t = seat_key_image(frame, j, reps, &proof.q);
            add_matrix_in_place(&mut t, &proof.z_f[j]);
            sub_matrix_in_place(&mut t, &mul_binary_challenge(&share_keys[j], kp, cols, &chal));
            t
        })
        .collect();
    sharing_commit_digest(&w, &w_seats) == proof.w_digest
}

/// The binary challenge matrix `C in {0, 1}^{cols x reps}` as the selected columns of each
/// repetition, hashed from the statement and the prover's first message.
fn amortized_challenge(stmt: &[u8; 32], w_digest: &[u8; 32], cols: usize, reps: usize) -> Vec<Vec<usize>> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/SEC-GATE/DKG-SHARING-CHAL/v1");
    xof.absorb(stmt);
    xof.absorb(w_digest);
    (0..reps)
        .map(|_| {
            let mut selected = Vec::with_capacity(cols / 2 + 8);
            let mut word = 0u64;
            for c in 0..cols {
                if c % 64 == 0 {
                    word = xof.squeeze_u64();
                }
                if (word >> (c % 64)) & 1 == 1 {
                    selected.push(c);
                }
            }
            selected
        })
        .collect()
}

/// `X C` for `X` (`rows x cols`, row-major) and a binary `C` given by [`amortized_challenge`]:
/// entry `(row, r)` is the sum of `X[row, c]` over the columns `c` selected in repetition `r`.
fn mul_binary_challenge(x: &[Ring71Coeff], rows: usize, cols: usize, chal: &[Vec<usize>]) -> Vec<Ring71Coeff> {
    let per_row: Vec<Vec<Ring71Coeff>> = dsig_field::par::map_range(rows, 1, |row| {
        let x_row = &x[row * cols..(row + 1) * cols];
        chal.iter()
            .map(|selected| {
                let mut acc = Ring71Coeff::ZERO;
                for &c in selected {
                    acc = acc.add(&x_row[c]);
                }
                acc
            })
            .collect()
    });
    per_row.into_iter().flatten().collect()
}

/// Digest of the first message `(W, W_1, ..., W_N)` of [`AmortizedSharingProof`].
fn sharing_commit_digest(w: &[Ring71Coeff], w_seats: &[Vec<Ring71Coeff>]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-SHARING-COMMIT/v1");
    absorb_rings(&mut h, w);
    h.absorb_u32(w_seats.len() as u32);
    for w_j in w_seats {
        absorb_rings(&mut h, w_j);
    }
    h.digest32()
}

fn absorb_rings(h: &mut TurboShake256, rings: &[Ring71Coeff]) {
    h.absorb_u64(rings.len() as u64);
    for r in rings {
        h.absorb(&r.to_wire_bytes());
    }
}

/// What a dealer's proof is about: the ceremony, the dealer and its signing key, `B_i` and every
/// seat's share key.
fn dealer_statement_digest(
    frame: &DkgFrame<'_>,
    seat_idx: usize,
    auth_pk: &PqPublicKey,
    b_i: &[Ring71Coeff],
    share_keys: &[Vec<Ring71Coeff>],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-STATEMENT/v1");
    h.absorb(frame.ceremony_id);
    h.absorb(frame.crs_seed);
    h.absorb_u64(seat_idx as u64);
    h.absorb(&GatePredicateWitness::vk_anchor_digest(auth_pk));
    absorb_rings(&mut h, b_i);
    h.absorb_u32(share_keys.len() as u32);
    for t in share_keys {
        absorb_rings(&mut h, t);
    }
    h.digest32()
}

/// Sorted, distinct seats of the sharing (the shape every reconstruction weight assumes).
fn check_active_seats(sharing: &SecSharingMatrix, active_seats: &[usize]) -> Result<(), GateReleaseError> {
    if active_seats.windows(2).any(|w| w[0] >= w[1]) || active_seats.iter().any(|&s| s >= sharing.rows) {
        return Err(GateReleaseError::InsufficientOrInvalidQuorum);
    }
    Ok(())
}

// Internal Algebraic, Sampling & Integer Lattice Helpers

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

/// Rank of `mat` over `F_{p61}` (Gaussian elimination).
fn rank_mod_p61(mat: &[Vec<Fp>]) -> usize {
    let mut a = mat.to_vec();
    let rows = a.len();
    let cols = a.first().map_or(0, Vec::len);
    let mut rank = 0usize;
    for c in 0..cols {
        let Some(piv) = (rank..rows).find(|&r| a[r][c] != Fp::ZERO) else {
            continue;
        };
        a.swap(rank, piv);
        let inv = a[rank][c].inverse();
        for r in 0..rows {
            if r != rank && a[r][c] != Fp::ZERO {
                let f = a[r][c] * inv;
                for cc in c..cols {
                    let sub = f * a[rank][cc];
                    a[r][cc] -= sub;
                }
            }
        }
        rank += 1;
        if rank == rows {
            break;
        }
    }
    rank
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

/// Deterministic certified builder for `SecAccessPolicy::LosslessExpanderRamp`:
/// exhaustively verifies (1) `rank_{p61}(G_hat|_U) == privacy_threshold` across **every** coalition
/// `U` of size `privacy_threshold` (so the shares of any set of at most `privacy_threshold` seats are
/// uniform and independent of the secret) and (2) exact integer reconstruction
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
        for j in 0..num_seats {
            entries[j * cols] = 1;
            let supp = &balanced_supports[j % balanced_supports.len()];
            for &c in supp {
                let val = COEFF_POOL[(xof.squeeze_u64() as usize) % COEFF_POOL.len()];
                entries[j * cols + 1 + c] = val;
            }
        }

        // 1. Certify privacy across EVERY coalition `U` of size `privacy_threshold` (and so every
        //    smaller one): `rank_{p61}(G_hat|_U) == |U|`, so `U`'s shares, `g_U * S + G_hat|_U * R`
        //    with `R` uniform, are uniform whatever `S` is.
        let mut coal: Vec<usize> = (0..privacy_threshold).collect();
        let mut priv_ok = true;
        loop {
            let g_hat_u: Vec<Vec<Fp>> = coal
                .iter()
                .map(|&seat| {
                    (1..cols)
                        .map(|c| fp_from_signed(entries[seat * cols + c]))
                        .collect()
                })
                .collect();
            if rank_mod_p61(&g_hat_u) != privacy_threshold {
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
    mul_rect_matrix(m_ntt, k, k, cols, x, Some(e))
}

/// Compute `M * X` (plus `E` when given) for `M in R_q^{rows x inner}` (NTT form, row-major),
/// `X in R_q^{inner x cols}` and `E in R_q^{rows x cols}`.
fn mul_rect_matrix(
    m_ntt: &[Ring71Ntt],
    rows: usize,
    inner: usize,
    cols: usize,
    x: &[Ring71Coeff],
    e: Option<&[Ring71Coeff]>,
) -> Vec<Ring71Coeff> {
    let x_ntt: Vec<Ring71Ntt> = x.iter().map(Ring71Coeff::to_ntt).collect();
    let row_of = |r: usize| -> Vec<Ring71Coeff> {
        (0..cols)
            .map(|c| {
                let mut acc = Ring71Acc::ZERO;
                for mid in 0..inner {
                    acc.add_assign(&m_ntt[r * inner + mid].mul(&x_ntt[mid * cols + c]));
                }
                let v = acc.reduce();
                match e {
                    Some(e) => v.add(&e[r * cols + c]),
                    None => v,
                }
            })
            .collect()
    };
    if rows * cols >= 64 {
        dsig_field::par::map_range(rows, 1, row_of).into_iter().flatten().collect()
    } else {
        (0..rows).flat_map(row_of).collect()
    }
}

fn sub_matrix_in_place(dst: &mut [Ring71Coeff], src: &[Ring71Coeff]) {
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        *d = d.sub(s);
    }
}

fn compute_ceremony_id(
    domain: &[u8],
    profile: SecGatedProfile,
    crs_seed: &[u8; 32],
    selector: [usize; 3],
    sharing: &SecSharingMatrix,
    share_key_rank: usize,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(domain);
    h.absorb(&[match profile {
        SecGatedProfile::Standard128 => 1,
        SecGatedProfile::CompactEveryday => 2,
    }]);
    h.absorb(crs_seed);
    for value in selector {
        h.absorb_u64(value as u64);
    }
    h.absorb_u32(sharing.rows as u32);
    h.absorb_u32(sharing.cols as u32);
    h.absorb_u64(sharing.clearing_delta as u64);
    for &entry in &sharing.entries {
        h.absorb_u64(entry as u64);
    }
    h.absorb_u32(share_key_rank as u32);
    h.digest32()
}

/// Seat `seat`'s share-key matrix `A'_seat in R_q^{kp x k}` in NTT form, row-major.
fn expand_share_key_matrix(domain: &[u8], crs_seed: &[u8; 32], seat: usize, kp: usize, k: usize) -> Vec<Ring71Ntt> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(domain);
    xof.absorb(crs_seed);
    xof.absorb_u32(seat as u32);
    xof.absorb_u32(kp as u32);
    xof.absorb_u32(k as u32);
    (0..(kp * k))
        .map(|_| Ring71Coeff(core::array::from_fn(|_| xof.squeeze_fp())).to_ntt())
        .collect()
}

fn dealer_proof_digest(p: &AmortizedSharingProof) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-PROOF/v1");
    h.absorb(&[1]);
    h.absorb(&p.w_digest);
    h.absorb_u32(p.q.len() as u32);
    for q in &p.q {
        absorb_rings(&mut h, q);
    }
    absorb_rings(&mut h, &p.z_e);
    h.absorb_u32(p.z_f.len() as u32);
    for z in &p.z_f {
        absorb_rings(&mut h, z);
    }
    h.digest32()
}

fn dkg_broadcast_auth_digest(
    frame: &DkgFrame<'_>,
    seat_idx: usize,
    statement_digest: &[u8; 32],
    proof: &AmortizedSharingProof,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-BCAST-AUTH/v4");
    h.absorb(frame.ceremony_id);
    h.absorb(frame.crs_seed);
    h.absorb_u64(seat_idx as u64);
    h.absorb(statement_digest);
    h.absorb(&dealer_proof_digest(proof));
    h.digest32()
}

fn dkg_package_auth_digest(
    frame: &DkgFrame<'_>,
    from_seat: usize,
    to_seat: usize,
    broadcast_digest: &[u8; 32],
    s_share: &[Ring71Coeff],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-PKG-AUTH/v4");
    h.absorb(frame.ceremony_id);
    h.absorb(frame.crs_seed);
    h.absorb_u64(from_seat as u64);
    h.absorb_u64(to_seat as u64);
    h.absorb(broadcast_digest);
    absorb_rings(&mut h, s_share);
    h.digest32()
}

/// What a complaining seat signs: its index and the dealer's package as it received it.
fn dkg_complaint_auth_digest(frame: &DkgFrame<'_>, complainer: usize, pkg: &SeatDkgPrivatePackage) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/DKG-COMPLAINT/v1");
    h.absorb(frame.ceremony_id);
    h.absorb(frame.crs_seed);
    h.absorb_u64(complainer as u64);
    h.absorb_u64(pkg.from_seat as u64);
    h.absorb_u64(pkg.to_seat as u64);
    h.absorb(&pkg.ceremony_id);
    absorb_rings(&mut h, &pkg.s_share);
    let sig = pkg.package_sig.to_bytes();
    h.absorb_u64(sig.len() as u64);
    h.absorb(&sig);
    h.digest32()
}

fn partial_share_auth_digest(
    crs_seed: &[u8; 32],
    seat_idx: usize,
    gate_id: &[u8; 32],
    z_s: &[Ring71Coeff],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/SEC-GATE/PARTIAL-AUTH/v2");
    h.absorb(crs_seed);
    h.absorb_u64(seat_idx as u64);
    h.absorb(gate_id);
    h.absorb_u32(z_s.len() as u32);
    for r in z_s {
        h.absorb(&r.to_wire_bytes());
    }
    h.digest32()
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

/// The payload encryption of this module and of [`crate::gate_slot`].
pub(crate) const PAYLOAD_SIV: Siv =
    Siv { tag: b"DRG/SEC-GATE/SIV-TAG/v1", stream: b"DRG/SEC-GATE/SIV-STREAM/v2" };

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::authmesh_gate::{
        AuthFailure, AuthGrant, CallAuthenticator, CallAuthority, CallEvidence, DelegationLink,
        Digest50, DischargeToken, GrantScope, HostId, IdCommit, PrincipalGenesis, PrincipalId,
        SignedDischarge, Target, ThirdPartyCaveat, discharge_message, link_message,
    };
    use crate::pq_adaptor_sig::sign as pq_sign;
    use crate::pq_vdf::prove_streaming_checkpoints;

    /// The ceremony of `profile` and `policy` on a 256-column selector of weight 32 with a budget
    /// of 8 releases: a quarter of the DKG work of the profiles' selector, for the tests of the
    /// sharing, the dealing and the conditions. The tests of the budget run the profiles' own.
    fn narrow_setup(
        profile: SecGatedProfile,
        policy: SecAccessPolicy,
        crs_seed: [u8; 32],
    ) -> Result<SecGatedParams, GateReleaseError> {
        SecGatedParams::setup_with_selector(profile, policy, crs_seed, 256, 32, 8)
    }

    fn narrow_setup_os(profile: SecGatedProfile, policy: SecAccessPolicy) -> Result<SecGatedParams, GateReleaseError> {
        let mut seed = [0u8; 32];
        XofRng::from_os().map_err(|_| GateReleaseError::Entropy)?.fill(&mut seed);
        narrow_setup(profile, policy, seed)
    }

    /// A condition that anyone opens by showing the preimage of its pinned digest.
    fn preimage_gate(tag: u16) -> (GateCondition, GatePredicateWitness) {
        let notary_quorum_root = [0x71; 32];
        let mut predicate_digest = [0u8; 32];
        predicate_digest[..2].copy_from_slice(&tag.to_le_bytes());
        let attestation_payload = format!("fact {tag}").into_bytes();
        let required_notary_anchor = GatePredicateWitness::web_attestation_digest(
            &notary_quorum_root,
            &predicate_digest,
            &attestation_payload,
        );
        (
            GateCondition::AttestedWebFact { notary_quorum_root, predicate_digest, required_notary_anchor },
            GatePredicateWitness::WebFactAttestation { attestation_payload, notary_attestation: None },
        )
    }

    pub(crate) fn sample_theorem_gate(tag: u8) -> (GateCondition, GatePredicateWitness) {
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
            let params = narrow_setup_os(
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
                    extract_partial_gated_os(&params, &shares[idx], &cond, &witness)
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
                    extract_partial_gated_os(&params, &shares[idx], &cond, &witness)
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
        let params = narrow_setup_os(
            SecGatedProfile::Standard128,
            SecAccessPolicy::ExactThreshold {
                threshold: 2,
                num_seats: 3,
            },
        )
        .expect("Standard128 (2, 3) params");
        let (mpk, shares) = run_dealer_free_dkg_os(&params).expect("Standard128 DKG");

        // Gate on an unbiasable sequential TurboSHAKE12 VDF epoch.
        let beacon_scope = [0x33u8; 32];
        let epoch = 64u64;
        let cond = GateCondition::TemporalEpoch {
            beacon_scope,
            epoch,
        };

        // `M = 12` independent senders seal distinct payloads offline BEFORE the VDF finishes.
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

        // Quorum executes ONE `O(1)` 1-round release (2 partial shares total, independent of M=12.).
        let p0 = extract_partial_gated_os(&params, &shares[0], &cond, &witness).unwrap();
        let p2 = extract_partial_gated_os(&params, &shares[2], &cond, &witness).unwrap();
        let sk_id = aggregate_condition_key(&params, &mpk, &cond, &[p2, p0]).unwrap();

        // Single `sk_id` unlocks all `M = 12` ciphertexts locally.
        let unlocked = decrypt_batch_with_condition_key(&params, &sk_id, &ciphertexts).unwrap();
        assert_eq!(unlocked, payloads);
    }

    #[test]
    fn wrong_condition_semantic_security_and_predicate_refusal() {
        let params = narrow_setup_os(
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

        // empty `[]` and bogus `[0x00]` transcripts MUST be rejected.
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
            extract_partial_gated_os(&params, &shares[0], &cond_a, &bogus_zero_witness),
            Err(GateReleaseError::PredicateUnsatisfied)
        );
        // Custom verifier callback rejection check.
        let strict_params =
            params.clone().with_predicate_verifier(Arc::new(|_, _| false));
        assert_eq!(
            extract_partial_gated_os(&strict_params, &shares[0], &cond_a, &witness_a),
            Err(GateReleaseError::PredicateUnsatisfied)
        );

        // Witness for theorem A cannot satisfy theorem B or web-fact condition.
        assert_eq!(
            extract_partial_gated_os(&params, &shares[0], &cond_b, &witness_a),
            Err(GateReleaseError::PredicateUnsatisfied)
        );
        assert_eq!(
            extract_partial_gated_os(&params, &shares[0], &web_cond, &witness_a),
            Err(GateReleaseError::PredicateUnsatisfied)
        );

        let ct_b =
            encrypt_offline_os(&params, &mpk, &cond_b, b"secret for theorem B only").unwrap();

        // Release valid key for condition A (`sk_A`).
        let partials_a: Vec<PartialExtractionShare> = [0usize, 1, 4]
            .iter()
            .map(|&i| extract_partial_gated_os(&params, &shares[i], &cond_a, &witness_a).unwrap())
            .collect();
        let sk_a = aggregate_condition_key(&params, &mpk, &cond_a, &partials_a).unwrap();

        // Direct decryption with `sk_A` fails, and even forging the `gate_id` tag onto `sk_A`'s
        // lattice vector fails key-committing AEAD recovery on `ct_B`.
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
    fn a_release_share_off_the_polynomial_names_its_signer_and_an_honest_seat_is_never_named() {
        let params = narrow_setup_os(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold {
                threshold: 3,
                num_seats: 5,
            },
        )
        .unwrap();
        let (mpk, shares) = run_dealer_free_dkg_os(&params).unwrap();
        let (cond, witness) = sample_theorem_gate(0x55);
        let gate_id = cond.gate_id();
        let ct = encrypt_offline_os(&params, &mpk, &cond, b"attributed share").unwrap();

        let p0 = extract_partial_gated_os(&params, &shares[0], &cond, &witness).unwrap();
        let p1 = extract_partial_gated_os(&params, &shares[1], &cond, &witness).unwrap();
        let p3_base = extract_partial_gated_os(&params, &shares[3], &cond, &witness).unwrap();
        let p4 = extract_partial_gated_os(&params, &shares[4], &cond, &witness).unwrap();

        // Every honest seat's share opens its own share key: nobody can have it named.
        for p in [&p0, &p1, &p3_base, &p4] {
            assert_eq!(verify_partial_share(&params, &mpk, &gate_id, p), Ok(()));
        }

        // a share altered by anyone but its seat is `UnauthenticatedPartialShare` and names no one.
        let mut p3_framed = p3_base.clone();
        p3_framed.z_s[0].0[0] += Fp::ONE;
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p4.clone(), p3_framed, p1.clone()]),
            Err(GateReleaseError::UnauthenticatedPartialShare { claimed_seat: 3 })
        );
        // Seat 3's valid share presented as seat 1's is not seat 1's: seat 1 is not named.
        let mut p3_as_1 = p3_base.clone();
        p3_as_1.seat_idx = 1;
        assert_eq!(
            verify_partial_share(&params, &mpk, &gate_id, &p3_as_1),
            Err(GateReleaseError::UnauthenticatedPartialShare { claimed_seat: 1 })
        );

        // Seat 3 signs a share off the sharing polynomial. It is named from its signed share alone,
        // with exactly `t` shares and with more.
        let mut rng = XofRng::from_seed([0x3A; 32]);
        let mut z_s_off = p3_base.z_s.clone();
        z_s_off[0].0[0] += Fp::ONE;
        let p3_off = shares[3]
            .sign_partial_payload_with_rng(&params, gate_id, z_s_off, &mut rng)
            .unwrap();
        assert_eq!(
            verify_partial_share(&params, &mpk, &gate_id, &p3_off),
            Err(GateReleaseError::IdentifiableAbort { culprit: 3 })
        );
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p4.clone(), p3_off.clone(), p1.clone()]),
            Err(GateReleaseError::IdentifiableAbort { culprit: 3 })
        );
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p4.clone(), p3_off, p1.clone(), p0.clone()]),
            Err(GateReleaseError::IdentifiableAbort { culprit: 3 })
        );
        // Seat 3 signs another seat's valid share as its own: it does not open seat 3's key.
        let p3_copy = shares[3]
            .sign_partial_payload_with_rng(&params, gate_id, p4.z_s.clone(), &mut rng)
            .unwrap();
        assert_eq!(
            verify_partial_share(&params, &mpk, &gate_id, &p3_copy),
            Err(GateReleaseError::IdentifiableAbort { culprit: 3 })
        );
        // Without the named share the three others reconstruct the key.
        let sk = aggregate_condition_key(&params, &mpk, &cond, &[p4.clone(), p1.clone(), p0])
            .expect("three shares that open their keys");
        assert_eq!(decrypt_with_condition_key(&params, &sk, &ct).unwrap(), b"attributed share");

        // Seat 4's honest share for this condition, shown for another condition, names nobody: it
        // is public once released, and anyone could show it there.
        let (other_cond, _) = sample_theorem_gate(0x56);
        assert_eq!(
            verify_partial_share(&params, &mpk, &other_cond.gate_id(), &p4),
            Err(GateReleaseError::ShareForAnotherCondition { seat: 4 })
        );
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &other_cond, &[p1.clone(), p3_base.clone(), p4.clone()]),
            Err(GateReleaseError::ShareForAnotherCondition { seat: 1 })
        );
        // The same for a share a seat signed for the other condition, shown for this one.
        let p4_other = shares[4]
            .sign_partial_payload_with_rng(&params, other_cond.gate_id(), p4.z_s.clone(), &mut rng)
            .unwrap();
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[p1, p3_base, p4_other]),
            Err(GateReleaseError::ShareForAnotherCondition { seat: 4 })
        );

        // Debug redacts secret shares, and distinct gate supports do not collide across 2048 gates.
        assert!(format!("{:?}", shares[0]).contains("<redacted>"));
        let mut seen_supports = std::collections::BTreeSet::new();
        for idx in 0..2048u32 {
            let mut gid = [0u8; 32];
            gid[..4].copy_from_slice(&idx.to_le_bytes());
            assert!(seen_supports.insert(params.selector_support(&gid)));
        }
    }

    #[test]
    fn sec_lossless_expander_ramp_sharing_end_to_end() {
        let params = narrow_setup(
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
        // no unauthorized coalition of size `<= privacy_threshold` can certify reconstruction.
        assert_eq!(
            params.sharing.reconstruction_weights(&[0, 1, 2]),
            Err(GateReleaseError::InsufficientOrInvalidQuorum)
        );
        // Every set of at most `privacy_threshold` seats has rows of `G_hat` of full rank mod `p61`,
        // so its shares are uniform whatever the secret is.
        let g = &params.sharing;
        for size in 1..=3usize {
            let mut set: Vec<usize> = (0..size).collect();
            loop {
                let rows: Vec<Vec<Fp>> = set
                    .iter()
                    .map(|&j| (1..g.cols).map(|c| fp_from_signed(g.get(j, c))).collect())
                    .collect();
                assert_eq!(rank_mod_p61(&rows), size, "seats {set:?}");
                if !next_combination(&mut set, g.rows) {
                    break;
                }
            }
        }
        let (mpk, shares) = run_dealer_free_dkg_os(&params).expect("expander DKG");
        let (cond, witness) = sample_theorem_gate(0x99);
        let ct = encrypt_offline_os(&params, &mpk, &cond, b"SEC lossless-expander ramp unlock")
            .expect("encrypt");

        let active = [0usize, 1, 2, 4, 6, 8, 9];
        let partials: Vec<PartialExtractionShare> = active
            .iter()
            .map(|&i| extract_partial_gated_os(&params, &shares[i], &cond, &witness).unwrap())
            .collect();
        let sk_id = aggregate_condition_key(&params, &mpk, &cond, &partials)
            .expect("expander ramp integer HNF reconstruction");
        let pt = decrypt_with_condition_key(&params, &sk_id, &ct).expect("expander decrypt");
        assert_eq!(pt, b"SEC lossless-expander ramp unlock");
    }

    /// Symmetric test tags for principals named by their key bytes, so that a gate can pin the
    /// root's key commitment without ML-DSA signing in this crate's tests.
    #[derive(Default)]
    pub(crate) struct MacPinned {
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
    const MESH_TARGET: Target = Target::index(71, 42);
    pub(crate) const SETTLE: u64 = 1 << 3;
    pub(crate) const MESH_MAX_ERA: u64 = 50;

    pub(crate) struct Mesh {
        pub(crate) keys: MacPinned,
        pub(crate) payer: PrincipalId,
        pub(crate) payee: PrincipalId,
        pub(crate) auditor: PrincipalId,
        pub(crate) notary: PrincipalId,
        pub(crate) gate: AuthmeshGate,
    }

    pub(crate) fn mesh() -> Mesh {
        let mut keys = MacPinned::default();
        let payer = keys.enroll([0xA1; 32]);
        let payee = keys.enroll([0xA2; 32]);
        let auditor = keys.enroll([0xA3; 32]);
        let notary = keys.enroll([0xA9; 32]);
        let gate = AuthmeshGate::of_root_key(
            MESH_HOST,
            &[0xA1; 32],
            GrantScope::on(MESH_TARGET),
            SETTLE,
            MESH_MAX_ERA,
        );
        assert_eq!(gate.root(), payer);
        Mesh { keys, payer, payee, auditor, notary, gate }
    }

    impl Mesh {
        pub(crate) fn grant(&self, holder: PrincipalId, ops_mask: u64) -> AuthGrant {
            AuthGrant {
                root: self.payer,
                holder,
                scope: GrantScope::on(MESH_TARGET),
                ops_mask,
                offset: 0,
                cap: 500,
                expiry_era: MESH_MAX_ERA,
                caveats: vec![],
            }
        }

        /// The payer's tagged link to `grant`, presented by `caller` and tagged by `caller` for
        /// `request`.
        pub(crate) fn claim(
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

        pub(crate) fn discharge(&self, nonce: u64) -> CallEvidence {
            let token = DischargeToken {
                verifier: self.notary,
                caveat_id: 4,
                subject: self.payee,
                target_scope: GrantScope::on(MESH_TARGET),
                discharge_nonce: nonce,
                call_bind: None,
                expiry_era: MESH_MAX_ERA,
            };
            let tag = self.keys.tag(self.notary, &MESH_HOST, &discharge_message(&token));
            CallEvidence { amplifier: None, discharges: vec![SignedDischarge { token, tag, transcript: None }] }
        }
    }

    #[test]
    fn authmesh_gate_consumes_a_one_shot_discharge_once_per_seat() {
        let m = mesh();
        let params = narrow_setup(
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
    fn a_ceremony_releases_its_whole_budget_and_then_only_what_it_has_released() {
        let params = SecGatedParams::setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0xB6; 32],
        )
        .unwrap();
        assert_eq!(
            (params.selector_columns, params.selector_weight, params.max_releases),
            (DEFAULT_SELECTOR_COLUMNS, DEFAULT_SELECTOR_WEIGHT, DEFAULT_MAX_RELEASES)
        );
        assert_eq!(params.max_condition_keys(), 96);
        let at_budget = params.covered_support_probability(params.max_releases);
        assert!(at_budget > 1.2e-3 && at_budget < 1.4e-3, "{at_budget}");
        assert!(params.covered_support_probability(16) < 1e-11);

        let (mpk, shares) = run_dealer_free_dkg_os(&params).unwrap();
        let mut rng = XofRng::from_seed([0xB7; 32]);
        let release = |cond: &GateCondition, witness: &GatePredicateWitness| {
            [0usize, 2].map(|j| extract_partial_gated_os(&params, &shares[j], cond, witness))
        };
        let mut covered = BTreeSet::new();
        let mut sealed = Vec::new();
        for i in 0..params.max_releases {
            let (cond, witness) = preimage_gate(i as u16);
            let payload = format!("payload {i}").into_bytes();
            let ct = encrypt_offline_with_rng(&params, &mpk, &cond, &payload, &mut rng).unwrap();
            let partials = release(&cond, &witness).map(Result::unwrap);
            let sk = aggregate_condition_key(&params, &mpk, &cond, &partials).unwrap();
            assert_eq!(decrypt_with_condition_key(&params, &sk, &ct).unwrap(), payload);

            covered.extend(params.selector_support(&cond.gate_id()));
            assert_eq!(shares[0].released_gate_count().unwrap(), i + 1);
            assert_eq!(
                shares[0].uncovered_column_count().unwrap(),
                params.selector_columns - covered.len()
            );
            sealed.push((cond, witness, ct, payload, partials));
        }

        // The budget of seats 0 and 2 is spent: they refuse a new condition, and seat 1, which
        // has released nothing, does not open it alone.
        let (cond, witness) = preimage_gate(1000);
        assert_eq!(release(&cond, &witness), [(); 2].map(|()| Err(GateReleaseError::ReleaseBudgetExhausted)));
        assert_eq!(shares[0].released_gate_count().unwrap(), params.max_releases);
        let lone = extract_partial_gated_os(&params, &shares[1], &cond, &witness).unwrap();
        assert_eq!(
            aggregate_condition_key(&params, &mpk, &cond, &[lone]),
            Err(GateReleaseError::InsufficientOrInvalidQuorum)
        );

        // Every released condition is still answered, with the share given before.
        for (cond, witness, ct, payload, partials) in &sealed {
            let again = release(cond, witness).map(Result::unwrap);
            assert!(again.iter().zip(partials).all(|(a, b)| a.z_s == b.z_s));
            let sk = aggregate_condition_key(&params, &mpk, cond, &again).unwrap();
            assert_eq!(&decrypt_with_condition_key(&params, &sk, ct).unwrap(), payload);
        }
        assert_eq!(shares[0].released_gate_count().unwrap(), params.max_releases);
    }

    #[test]
    fn a_restarted_seat_keeps_what_it_released_and_consumed() {
        let m = mesh();
        let policy = SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 };
        let params = narrow_setup(SecGatedProfile::CompactEveryday, policy, [0xD1; 32])
            .unwrap()
            .with_era(MESH_MAX_ERA);
        let (mpk, shares) = run_dealer_free_dkg_os(&params).unwrap();
        let seat = &shares[0];
        let gate = m.gate;
        let caveat = ThirdPartyCaveat { verifier: m.notary, caveat_id: 4 };
        let held = AuthGrant { caveats: vec![caveat], ..m.grant(m.payee, SETTLE) };
        let claim = |nonce| m.claim(m.payee, held.clone(), m.discharge(nonce), ReleaseRequest::ConditionKey);
        let presented = |seat: &SeatSecretShare, c: &AuthmeshClaim<core::convert::Infallible>| {
            extract_partial_presented_os(&params, seat, &gate, &m.keys, c)
        };
        let fact = |seat: &SeatSecretShare, tag: u16| {
            let (cond, witness) = preimage_gate(tag);
            extract_partial_gated_os(&params, seat, &cond, &witness)
        };

        let spent = claim(77);
        let mesh_share = presented(seat, &spent).unwrap();
        let fact_share = fact(seat, 1).unwrap();
        let state = seat.state_bytes().unwrap();
        let secret = seat.secret_bytes();
        let restart = || SeatSecretShare::from_secret_bytes(&params, &secret).unwrap();

        // Restarted without its state, the seat has forgotten both: it counts from zero and
        // admits the spent discharge again.
        let forgetful = restart();
        assert_eq!(forgetful.released_gate_count().unwrap(), 0);
        assert!(presented(&forgetful, &spent).is_ok());

        let restarted = restart();
        restarted.restore_state(&state).unwrap();
        assert_eq!(restarted.state_bytes().unwrap(), state);
        assert_eq!(restarted.released_gate_count().unwrap(), 2);
        assert_eq!(restarted.uncovered_column_count().unwrap(), seat.uncovered_column_count().unwrap());
        assert_eq!(
            presented(&restarted, &spent),
            Err(GateReleaseError::Authmesh(AuthmeshRefusal::Auth(AuthFailure::DischargeReplayed)))
        );
        // It answers what it released with the shares it gave, and they still open the key.
        assert_eq!(presented(&restarted, &claim(78)).unwrap().z_s, mesh_share.z_s);
        let again = fact(&restarted, 1).unwrap();
        assert_eq!(again.z_s, fact_share.z_s);
        let (cond, _) = preimage_gate(1);
        aggregate_condition_key(&params, &mpk, &cond, &[again, fact(&shares[1], 1).unwrap()]).unwrap();
        // Its budget goes on from where it was.
        assert_eq!(restarted.released_gate_count().unwrap(), 2);
        for tag in 2..params.max_releases as u16 {
            fact(&restarted, tag).unwrap();
        }
        assert_eq!(fact(&restarted, 100), Err(GateReleaseError::ReleaseBudgetExhausted));

        // A seat that has released or consumed does not take up a state.
        assert_eq!(restarted.restore_state(&state), Err(GateReleaseError::ReplayOrDuplicateQuery));

        let refused = |seat: &SeatSecretShare, bytes: &[u8]| {
            seat.restore_state(bytes) == Err(GateReleaseError::InvalidParameters)
                && seat.released_gate_count().unwrap() == 0
        };
        // Another seat's state, and a state with a byte changed, missing or added.
        let other_seat = SeatSecretShare::from_secret_bytes(&params, &shares[1].secret_bytes()).unwrap();
        assert!(refused(&other_seat, &state));
        let mut changed = state.clone();
        changed[0] ^= 1;
        assert!(refused(&restart(), &changed));
        assert!(refused(&restart(), &state[..state.len() - 1]));
        assert!(refused(&restart(), &[state.as_slice(), &[0]].concat()));
        // A condition or a discharge written twice or out of order, more conditions than the budget.
        let written = |gates: &[[u8; 32]], discharges: &[(u64, u64)]| {
            let mut out = state[..32].to_vec();
            out.extend((gates.len() as u64).to_le_bytes());
            out.extend(gates.iter().flatten());
            out.extend((discharges.len() as u64).to_le_bytes());
            for (issuer, nonce) in discharges {
                out.extend(issuer.to_le_bytes());
                out.extend(nonce.to_le_bytes());
            }
            out
        };
        let mut gates: Vec<[u8; 32]> =
            (0..=params.max_releases as u16).map(|tag| preimage_gate(tag).0.gate_id()).collect();
        gates.sort_unstable();
        assert!(restart().restore_state(&written(&gates[..2], &[(5, 6), (5, 7)])).is_ok());
        assert!(refused(&restart(), &written(&[gates[0], gates[0]], &[])));
        assert!(refused(&restart(), &written(&[gates[1], gates[0]], &[])));
        assert!(refused(&restart(), &written(&gates, &[])));
        assert!(refused(&restart(), &written(&gates[..1], &[(5, 6), (5, 6)])));
        assert!(refused(&restart(), &written(&gates[..1], &[(5, 7), (5, 6)])));

        // The seat's secret is for its own ceremony, whole.
        let other_ceremony = narrow_setup(SecGatedProfile::CompactEveryday, policy, [0xD2; 32]).unwrap();
        assert!(SeatSecretShare::from_secret_bytes(&other_ceremony, &secret).is_err());
        assert!(SeatSecretShare::from_secret_bytes(&params, &secret[..secret.len() - 1]).is_err());
        let mut altered = secret.clone();
        let auth_secret_at = SEAT_SECRET_MAGIC.len() + 48 + restarted.auth_sk.pk.to_bytes().len() + 4;
        altered[auth_secret_at] ^= 1;
        assert!(SeatSecretShare::from_secret_bytes(&params, &altered).is_err());
    }

    #[test]
    fn setup_holds_a_selector_and_a_budget_to_their_bounds() {
        let seed = [0x5C; 32];
        let two_of_three = SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 };
        let with = |profile, policy, m_s, w_phi, q| {
            SecGatedParams::setup_with_selector(profile, policy, seed, m_s, w_phi, q).map(|_| ())
        };
        let compact = SecGatedProfile::CompactEveryday;
        let refused = Err(GateReleaseError::InvalidParameters);

        // Fewer than `2^128` selectors (`C(64, 8) < 2^33`, `C(1024, 18) < 2^128 <= C(1024, 19)`).
        assert_eq!(with(compact, two_of_three, 64, 8, 4), refused);
        assert_eq!(with(compact, two_of_three, 1024, 18, 64), refused);
        assert_eq!(with(compact, two_of_three, 1024, 19, 64), Ok(()));
        // A selector that is no proper subset of the columns, or too wide.
        assert_eq!(with(compact, two_of_three, 1024, 0, 4), refused);
        assert_eq!(with(compact, two_of_three, 40, 40, 4), refused);
        assert_eq!(with(compact, two_of_three, MAX_SELECTOR_COLUMNS + 1, 20, 4), refused);
        // No budget, or one that is not below the number of columns.
        assert_eq!(with(compact, two_of_three, 1024, 20, 0), refused);
        assert_eq!(with(compact, two_of_three, 256, 32, 256), refused);
        // A budget that lets the seats release selectors spanning a chosen one inside few columns:
        // 96 keys on 256 columns of weight 32 is `2^51` hashes a selector, 60 keys is `2^78`.
        assert_eq!(with(compact, two_of_three, 256, 32, 64), refused);
        assert_eq!(with(compact, two_of_three, 256, 32, 40), Ok(()));
        // A quorum of 2 of 10 opens five times what a seat releases: the default budget is 24.
        let two_of_ten = SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 10 };
        assert_eq!(with(compact, two_of_ten, 1024, 20, 64), refused);
        assert_eq!(with(compact, two_of_ten, 1024, 20, 25), refused);
        let params = SecGatedParams::setup(compact, two_of_ten, seed).unwrap();
        assert_eq!((params.max_releases, params.max_condition_keys()), (24, 120));
        // Twice the columns is twice the decryption noise, which `Standard128` at 8 seats has no
        // room for.
        let five_of_eight = SecAccessPolicy::ExactThreshold { threshold: 5, num_seats: 8 };
        assert_eq!(with(SecGatedProfile::Standard128, five_of_eight, 2048, 20, 8), refused);
        assert_eq!(with(SecGatedProfile::Standard128, five_of_eight, 1024, 20, 8), Ok(()));

        // The profiles' selector at committees of 2 to 10 seats: the share-key ranks, mask widths
        // and noise that `Dsig.Crypto.SecGatedRelease` pins (`shipped_profiles_noise_lt_quarter_p61`,
        // `shipped_noise_values`).
        for (profile, gamma_s, ranks, gamma_f_at_10, noise_at_10) in [
            (compact, 11_377_049_600u64, [51usize, 52, 53, 55, 55], 100_925_440_000u64, 158_004_407_959_552_004u128),
            (SecGatedProfile::Standard128, 25_249_710_080, [71, 72, 74, 76, 77], 226_072_985_600, 486_410_336_075_776_004),
        ] {
            for ((t, n), k_prime) in [(2usize, 2usize), (2, 3), (3, 5), (5, 8), (6, 10)].into_iter().zip(ranks) {
                let policy = SecAccessPolicy::ExactThreshold { threshold: t, num_seats: n };
                let params = SecGatedParams::setup(profile, policy, seed).unwrap();
                assert_eq!(params.share_key_rank, k_prime, "{profile:?} ({t}, {n})");
                assert_eq!(params.dealer_proof.gamma_s, gamma_s);
                assert_eq!(params.max_releases, DEFAULT_MAX_RELEASES);
                assert!(params.worst_case_accepted_noise < QUARTER_MODULUS as u128);
                if n == 10 {
                    assert_eq!(params.dealer_proof.gamma_f, gamma_f_at_10);
                    assert_eq!(params.worst_case_accepted_noise, noise_at_10);
                }
            }
        }
    }

    #[test]
    fn encryption_refuses_a_condition_that_is_not_canonical_and_a_key_of_another_shape() {
        let policy = SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 2 };
        let params = narrow_setup(SecGatedProfile::CompactEveryday, policy, [0xE1; 32]).unwrap();
        let (mpk, _) = run_dealer_free_dkg_os(&params).unwrap();
        let mut rng = XofRng::from_seed([0xE2; 32]);
        let (cond, _) = preimage_gate(7);
        assert!(encrypt_offline_with_rng(&params, &mpk, &cond, b"sealed", &mut rng).is_ok());
        let never = GateCondition::TemporalEpoch { beacon_scope: [0x33; 32], epoch: 0 };
        assert_eq!(
            encrypt_offline_with_rng(&params, &mpk, &never, b"sealed", &mut rng),
            Err(GateReleaseError::InvalidParameters)
        );
        // The master key of a ceremony with another number of columns.
        let wider = SecGatedParams::setup(SecGatedProfile::CompactEveryday, policy, [0xE1; 32]).unwrap();
        assert_eq!(
            encrypt_offline_with_rng(&wider, &mpk, &cond, b"sealed", &mut rng),
            Err(GateReleaseError::InvalidParameters)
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
        let params = narrow_setup(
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

    /// What a coalition of `t - 1` seats computes from its aggregated shares by interpolating over
    /// the integers: the honest sharing polynomial satisfies `f(0) = L(0) + R_{t-1} prod_j (-x_j)`
    /// for the coalition's interpolant `L`, so `f(0)` is known modulo `prod_j |x_j|`. Returns the
    /// unique candidate in `[-bound, bound]` for every coefficient, or `None` when some coefficient
    /// has no candidate or several.
    fn integer_interpolation_candidate(
        coalition: &[(usize, &[Ring71Coeff])],
        bound: i128,
    ) -> Option<Vec<Ring71Coeff>> {
        let xs: Vec<i128> = coalition.iter().map(|(seat, _)| centered_eval_point(*seat) as i128).collect();
        let m = xs.len();
        let mut nums = vec![1i128; m];
        let mut dens = vec![1i128; m];
        for u in 0..m {
            for v in 0..m {
                if v != u {
                    nums[u] *= xs[v];
                    dens[u] *= xs[v] - xs[u];
                }
            }
        }
        let d: i128 = dens.iter().fold(1i128, |acc, &den| acc.lcm(&den.abs()));
        let modulus: i128 = xs.iter().map(|x| x.abs()).product();
        let rings = coalition[0].1.len();
        let mut out = Vec::with_capacity(rings);
        for ring in 0..rings {
            let mut coeffs = [Fp::ZERO; DEG71];
            for (i, coeff) in coeffs.iter_mut().enumerate() {
                let mut dl0 = 0i128;
                for u in 0..m {
                    let y = centered_fp(coalition[u].1[ring].0[i]) as i128;
                    dl0 += nums[u] * (d / dens[u]) * y;
                }
                let mut found = None;
                for c in -bound..=bound {
                    if (d * c - dl0).rem_euclid(d * modulus) == 0 {
                        if found.is_some() {
                            return None;
                        }
                        found = Some(c);
                    }
                }
                *coeff = fp_from_signed(found? as i64);
            }
            out.push(Ring71Coeff(coeffs));
        }
        Some(out)
    }

    /// `s` opens `b = A s + e` with `||e||_inf <= e_bound`: `s` is the master secret.
    fn opens_master_key(params: &SecGatedParams, b: &[Ring71Coeff], s: &[Ring71Coeff], e_bound: u64) -> bool {
        let (k, cols) = (params.profile.module_rank(), params.selector_columns);
        let a_s = mul_a_matrix_plus_e(&params.a_ntt, k, cols, s, &vec![Ring71Coeff::ZERO; k * cols]);
        b.iter().zip(&a_s).all(|(b_r, as_r)| b_r.sub(as_r).norm_inf() <= e_bound)
    }

    /// Solve `M x = y` over `F_{p61}` for an invertible square `M`.
    fn solve_mod_p61(m: &[Vec<Fp>], y: &[Fp]) -> Option<Vec<Fp>> {
        let n = m.len();
        let mut a: Vec<Vec<Fp>> = m.iter().zip(y).map(|(row, &v)| {
            let mut r = row.clone();
            r.push(v);
            r
        }).collect();
        for c in 0..n {
            let piv = (c..n).find(|&r| a[r][c] != Fp::ZERO)?;
            a.swap(c, piv);
            let inv = a[c][c].inverse();
            for cc in c..=n {
                a[c][cc] *= inv;
            }
            for r in 0..n {
                if r != c && a[r][c] != Fp::ZERO {
                    let f = a[r][c];
                    for cc in c..=n {
                        let sub = f * a[c][cc];
                        a[r][cc] -= sub;
                    }
                }
            }
        }
        Some(a.iter().map(|row| row[n]).collect())
    }

    #[test]
    fn t_minus_one_seats_learn_nothing_about_the_master_secret() {
        let (t, n) = (5usize, 8usize);
        let params = narrow_setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: t, num_seats: n },
            [0x5Eu8; 32],
        )
        .expect("(5, 8) setup");
        let (mpk, shares) = run_dealer_free_dkg_os(&params).unwrap();
        let eta = params.profile.short_eta();
        let master_bound = (n as i128) * (eta as i128);
        let k = params.profile.module_rank();

        // Integer interpolation by the four seats with the largest points (x = 3, -3, 4, -4), which
        // recovered every coefficient of the master secret from integer shares with randomness in
        // `[-5, 5]`, yields no key that opens the master key.
        let coalition: Vec<(usize, &[Ring71Coeff])> =
            [4usize, 5, 6, 7].iter().map(|&j| (j, shares[j].s_j.as_slice())).collect();
        if let Some(s) = integer_interpolation_candidate(&coalition, master_bound) {
            assert!(!opens_master_key(&params, &mpk.b_master, &s, master_bound as u64));
        }

        // The shares are full-width elements of `R_q`: about half of their coefficients lie beyond
        // `p61 / 4` in absolute value (a short share would have none).
        let mut wide = 0usize;
        for (_, share) in &coalition {
            wide += share.iter().flat_map(|r| r.0).filter(|&c| centered_fp(c).unsigned_abs() > QUARTER_MODULUS).count();
        }
        let total = coalition.iter().map(|(_, share)| share.len() * DEG71).sum::<usize>();
        assert!(4 * wide > total && 4 * wide < 3 * total, "{wide} of {total} coefficients beyond p/4");

        // Exactly: for every coalition `C` of `t - 1` seats, `[x_j^r]_{j in C, r = 1..t-1}` is
        // invertible mod `p61`. So for every candidate secret `s'` there is exactly one choice of the
        // uniform coefficients `R_1..R_{t-1}` giving `C` its shares; `C`'s shares are uniform and
        // independent of the secret. Shown concretely on the shares above: they are consistent with
        // the secret `s' = 0`, through the unique coefficients solved below.
        let mut set: Vec<usize> = (0..t - 1).collect();
        loop {
            let vand: Vec<Vec<Fp>> = set
                .iter()
                .map(|&j| (1..t).map(|r| fp_from_signed(params.sharing.get(j, r))).collect())
                .collect();
            assert_eq!(rank_mod_p61(&vand), t - 1, "coalition {set:?}");
            if !next_combination(&mut set, n) {
                break;
            }
        }
        let vand: Vec<Vec<Fp>> = [4usize, 5, 6, 7]
            .iter()
            .map(|&j| (1..t).map(|r| fp_from_signed(params.sharing.get(j, r))).collect())
            .collect();
        for ring in 0..k {
            for i in 0..DEG71 {
                let y: Vec<Fp> = coalition.iter().map(|(_, sh)| sh[ring].0[i]).collect();
                let coeffs = solve_mod_p61(&vand, &y).expect("invertible");
                for (row, (_, sh)) in coalition.iter().enumerate() {
                    let at_secret_zero: Fp = (0..t - 1).map(|r| vand[row][r] * coeffs[r]).fold(Fp::ZERO, |a, b| a + b);
                    assert_eq!(at_secret_zero, sh[ring].0[i]);
                }
            }
        }

        // And `t` seats reconstruct: a ciphertext opens from shares of seats 0, 2, 3, 5, 7.
        let (cond, wit) = sample_theorem_gate(0x5B);
        let ct = encrypt_offline_os(&params, &mpk, &cond, b"five of eight").unwrap();
        let released: Vec<_> = [0usize, 2, 3, 5, 7]
            .iter()
            .map(|&j| extract_partial_gated_os(&params, &shares[j], &cond, &wit).unwrap())
            .collect();
        let key = aggregate_condition_key(&params, &mpk, &cond, &released).unwrap();
        assert_eq!(decrypt_with_condition_key(&params, &key, &ct).unwrap(), b"five of eight");
    }

    /// The three dealings of a `(2, 3)` ceremony.
    fn deal_three(params: &SecGatedParams, rng: &mut XofRng) -> (Vec<SeatDkgBroadcast>, Vec<Vec<SeatDkgPrivatePackage>>) {
        let mut bcasts = Vec::new();
        let mut pkgs = Vec::new();
        for i in 0..3 {
            let (b, p) = dkg_deal_seat_with_rng(params, i, rng).unwrap();
            bcasts.push(b);
            pkgs.push(p);
        }
        (bcasts, pkgs)
    }

    /// Re-sign a broadcast with its dealer's key after changing it.
    fn resign_broadcast(frame: &DkgFrame<'_>, b: &mut SeatDkgBroadcast, sk: &PqSecretKey, rng: &mut XofRng) -> [u8; 32] {
        let stmt = dealer_statement_digest(frame, b.seat_idx, &b.auth_pk, &b.b_i, &b.share_keys);
        let digest = dkg_broadcast_auth_digest(frame, b.seat_idx, &stmt, &b.proof);
        b.auth_pop_sig = pq_sign_with_rng(sk, &digest, rng).unwrap();
        digest
    }

    #[test]
    fn a_package_that_misses_its_share_key_names_the_dealer_and_a_false_complaint_names_the_complainer() {
        let params = narrow_setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x6Au8; 32],
        )
        .unwrap();
        let frame = params.dkg_frame();
        let mut rng = XofRng::from_seed([0x6Bu8; 32]);
        let (bcasts, pkgs) = deal_three(&params, &mut rng);
        let dealer_sk = pkgs[1][1].auth_sk.clone().unwrap();
        let incoming = |j: usize| -> Vec<SeatDkgPrivatePackage> { (0..3).map(|i| pkgs[i][j].clone()).collect() };
        assert!(dkg_finalize_seat(&params, 0, &bcasts, &incoming(0)).is_ok());

        // Dealer 1 signs a share for seat 0 that is not the one its key for seat 0 holds.
        let mut bad = incoming(0);
        bad[1].s_share[0].0[0] += Fp::ONE;
        let (_, digest) = check_dkg_broadcast(&frame, 1, &bcasts[1]).unwrap();
        let msg = dkg_package_auth_digest(&frame, 1, 0, &digest, &bad[1].s_share);
        bad[1].package_sig = pq_sign_with_rng(&dealer_sk, &msg, &mut rng).unwrap();
        assert_eq!(
            dkg_finalize_seat(&params, 0, &bcasts, &bad).unwrap_err(),
            GateReleaseError::InvalidDkgContribution { culprit: 1 }
        );
        // Seat 0 publishes the signed package, and anyone convicts dealer 1 from signed messages.
        let complaint = dkg_complain_seat(&params, 0, 1, &bad, &mut rng).unwrap();
        assert_eq!(dkg_judge_complaint(&params, &bcasts, &complaint), Ok(1));

        // Framing an honest dealer. Seat 0 complains about dealer 2's package, which opens its key:
        // the complaint convicts seat 0.
        let honest = incoming(0);
        let false_complaint = dkg_complain_seat(&params, 0, 2, &honest, &mut rng).unwrap();
        assert_eq!(dkg_judge_complaint(&params, &bcasts, &false_complaint), Ok(0));
        // Seat 0 alters dealer 2's package (it cannot sign as dealer 2) and complains: seat 0 again.
        let mut altered = incoming(0);
        altered[2].s_share[0].0[0] += Fp::ONE;
        let altered_complaint = dkg_complain_seat(&params, 0, 2, &altered, &mut rng).unwrap();
        assert_eq!(dkg_judge_complaint(&params, &bcasts, &altered_complaint), Ok(0));

        // Framing an honest seat. A complaint in seat 2's name that seat 2 did not sign, and seat 0's
        // complaint with its package altered afterwards, convict nobody.
        let mut in_another_name = complaint.clone();
        in_another_name.complainer = 2;
        assert_eq!(
            dkg_judge_complaint(&params, &bcasts, &in_another_name),
            Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: 2 })
        );
        let mut tampered = false_complaint.clone();
        tampered.package.s_share[0].0[0] += Fp::ONE;
        assert_eq!(
            dkg_judge_complaint(&params, &bcasts, &tampered),
            Err(GateReleaseError::UnauthenticatedDkgMessage { claimed_seat: 0 })
        );
    }

    #[test]
    fn a_key_contribution_that_cancels_the_others_is_named() {
        let params = narrow_setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x7Au8; 32],
        )
        .unwrap();
        let frame = params.dkg_frame();
        let mut rng = XofRng::from_seed([0x7Bu8; 32]);
        let (bcasts, pkgs) = deal_three(&params, &mut rng);
        assert!(dkg_derive_master_public_key(&params, &bcasts).is_ok());
        // Every honest proof verifies for its own dealer's statement and for no other dealer's.
        let stmt_of = |idx: usize, b: &SeatDkgBroadcast| dealer_statement_digest(&frame, idx, &b.auth_pk, &b.b_i, &b.share_keys);
        assert!(verify_amortized_sharing(&frame, &frame.proof, &stmt_of(0, &bcasts[0]), &bcasts[0].b_i, &bcasts[0].share_keys, &bcasts[0].proof));
        assert!(!verify_amortized_sharing(&frame, &frame.proof, &stmt_of(1, &bcasts[0]), &bcasts[0].b_i, &bcasts[0].share_keys, &bcasts[0].proof));

        // Dealer 2 publishes `b_2 = A s' + e' - b_0 - b_1`, so that the master key would be
        // `A s' + e'` with `s'` its own. It can sign that broadcast, and it holds no proof for it.
        let (k, cols) = (frame.k, frame.cols);
        let s_own = sample_bounded_matrix(&mut rng, k, cols, frame.eta);
        let e_own = sample_bounded_matrix(&mut rng, k, cols, frame.eta);
        let mut b2 = mul_a_matrix_plus_e(&params.a_ntt, k, cols, &s_own, &e_own);
        for r in 0..k * cols {
            b2[r] = b2[r].sub(&bcasts[0].b_i[r]).sub(&bcasts[1].b_i[r]);
        }
        let dealer_sk = pkgs[2][2].auth_sk.clone().unwrap();
        let mut cancelling = bcasts.clone();
        cancelling[2].b_i = b2;
        resign_broadcast(&frame, &mut cancelling[2], &dealer_sk, &mut rng);
        assert_eq!(
            dkg_derive_master_public_key(&params, &cancelling),
            Err(GateReleaseError::InvalidDkgContribution { culprit: 2 })
        );
    }

    /// A dealing whose `B_i` is for one short secret and whose shares and share keys are a sharing
    /// of another: every package opens its key, so no seat has a complaint. The proof is the one
    /// the dealer's prover makes from its true opening of `B_i`.
    fn deal_mismatched(
        frame: &DkgFrame<'_>,
        seat_idx: usize,
        rng: &mut XofRng,
    ) -> (SeatDkgBroadcast, Vec<SeatDkgPrivatePackage>) {
        let (k, kp, cols) = (frame.k, frame.kp, frame.cols);
        let n = frame.sharing.rows;
        let s = sample_bounded_matrix(rng, k, cols, frame.eta);
        let e = sample_bounded_matrix(rng, k, cols, frame.eta);
        let b_i = mul_a_matrix_plus_e(frame.a_ntt, k, cols, &s, &e);
        let tail: Vec<Vec<Ring71Coeff>> = (1..frame.sharing.cols).map(|_| sample_uniform_matrix(rng, k * cols)).collect();
        let mut shared = vec![sample_bounded_matrix(rng, k, cols, frame.eta)];
        shared.extend(tail.iter().cloned());
        let mut proved = vec![s];
        proved.extend(tail);
        let key_errs: Vec<Vec<Ring71Coeff>> = (0..n).map(|_| sample_bounded_matrix(rng, kp, cols, frame.eta)).collect();
        let share_keys: Vec<Vec<Ring71Coeff>> = (0..n)
            .map(|j| {
                let mut t = seat_key_image(frame, j, cols, &shared);
                add_matrix_in_place(&mut t, &key_errs[j]);
                t
            })
            .collect();
        let auth_params = PqAdaptorParams::with_crs_seed(frame.tier, *frame.crs_seed);
        let (auth_pk, auth_sk) = PqSecretKey::keygen_with_rng(auth_params, rng).unwrap();
        let stmt = dealer_statement_digest(frame, seat_idx, &auth_pk, &b_i, &share_keys);
        let proof = loop {
            let (proof, accepted) = amortized_sharing_attempt(frame, &frame.proof, &stmt, &proved, &e, &key_errs, rng);
            if accepted {
                break proof;
            }
        };
        let bcast_digest = dkg_broadcast_auth_digest(frame, seat_idx, &stmt, &proof);
        let auth_pop_sig = pq_sign_with_rng(&auth_sk, &bcast_digest, rng).unwrap();
        let packages = (0..n)
            .map(|to_seat| {
                let s_share = eval_sharing_row(frame.sharing, to_seat, &shared);
                let msg = dkg_package_auth_digest(frame, seat_idx, to_seat, &bcast_digest, &s_share);
                SeatDkgPrivatePackage {
                    ceremony_id: *frame.ceremony_id,
                    from_seat: seat_idx,
                    to_seat,
                    s_share,
                    package_sig: pq_sign_with_rng(&auth_sk, &msg, rng).unwrap(),
                    auth_sk: (to_seat == seat_idx).then(|| auth_sk.clone()),
                }
            })
            .collect();
        (
            SeatDkgBroadcast {
                ceremony_id: *frame.ceremony_id,
                seat_idx,
                b_i,
                share_keys,
                proof,
                auth_pk,
                auth_pop_sig,
            },
            packages,
        )
    }

    #[test]
    fn a_dealer_whose_shares_are_not_of_the_secret_behind_its_key_is_named() {
        let params = narrow_setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x81u8; 32],
        )
        .unwrap();
        let frame = params.dkg_frame();
        let mut rng = XofRng::from_seed([0x82u8; 32]);
        let mut bcasts = Vec::new();
        let mut pkgs = Vec::new();
        for i in 0..3 {
            let (b, p) = if i == 1 {
                deal_mismatched(&frame, 1, &mut rng)
            } else {
                dkg_deal_seat_with_rng(&params, i, &mut rng).unwrap()
            };
            bcasts.push(b);
            pkgs.push(p);
        }
        // Every seat's package from dealer 1 opens the key dealer 1 published for it, and each seat
        // finalizes: nothing at the seats shows the fault.
        for j in 0..3 {
            let incoming: Vec<SeatDkgPrivatePackage> = (0..3).map(|i| pkgs[i][j].clone()).collect();
            assert!(dkg_finalize_seat(&params, j, &bcasts, &incoming).is_ok());
        }
        // Its proof does: the dealer is named before any key exists.
        assert_eq!(
            dkg_derive_master_public_key(&params, &bcasts).err(),
            Some(GateReleaseError::InvalidDkgContribution { culprit: 1 })
        );
        // The same dealer with an honest dealing is accepted.
        let (b, _) = dkg_deal_seat_with_rng(&params, 1, &mut rng).unwrap();
        bcasts[1] = b;
        assert!(dkg_derive_master_public_key(&params, &bcasts).is_ok());

    }

    #[test]
    fn a_sharing_proof_for_a_secret_that_is_not_short_or_for_a_chosen_challenge_is_refused() {
        let params = narrow_setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x84u8; 32],
        )
        .unwrap();
        let frame = params.dkg_frame();
        let pp = params.dealer_proof;
        let (k, kp, cols, reps) = (frame.k, frame.kp, frame.cols, pp.reps);
        let n = frame.sharing.rows;
        let mut rng = XofRng::from_seed([0x85u8; 32]);
        let auth_params = PqAdaptorParams::with_crs_seed(frame.tier, *frame.crs_seed);
        let (auth_pk, _auth_sk) = PqSecretKey::keygen_with_rng(auth_params, &mut rng).unwrap();
        let keys_of = |poly: &[Vec<Ring71Coeff>], key_errs: &[Vec<Ring71Coeff>]| -> Vec<Vec<Ring71Coeff>> {
            (0..n)
                .map(|j| {
                    let mut t = seat_key_image(&frame, j, cols, poly);
                    add_matrix_in_place(&mut t, &key_errs[j]);
                    t
                })
                .collect()
        };
        let key_errs: Vec<Vec<Ring71Coeff>> = (0..n).map(|_| sample_bounded_matrix(&mut rng, kp, cols, frame.eta)).collect();

        // (1) `(S, E) = (S', E') / (1 - X)` for short `(S', E')`: not short. A proof by a short
        // challenge `c` with `c S` short exists for every `c` divisible by `1 - X` (one in `71`, and
        // the challenge is hashed, so the dealer tries until it gets one). The binary challenge
        // leaves the dealer its own `S` in the response, and the response is over the bound.
        let mut one_minus_x = Ring71Coeff::ZERO;
        one_minus_x.0[0] = Fp::ONE;
        one_minus_x.0[1] = fp_from_signed(-1);
        let inv = one_minus_x.inverse().unwrap().to_ntt();
        let widen = |m: Vec<Ring71Coeff>| -> Vec<Ring71Coeff> { m.iter().map(|r| inv.mul(&r.to_ntt()).reduce()).collect() };
        let s_wide = widen(sample_bounded_matrix(&mut rng, k, cols, frame.eta));
        let e_wide = widen(sample_bounded_matrix(&mut rng, k, cols, frame.eta));
        assert!(matrix_norm_inf(&s_wide) > QUARTER_MODULUS / 2);
        let b_wide = mul_a_matrix_plus_e(frame.a_ntt, k, cols, &s_wide, &e_wide);
        let poly_wide = vec![s_wide, sample_uniform_matrix(&mut rng, k * cols)];
        let keys_wide = keys_of(&poly_wide, &key_errs);
        let stmt_wide = dealer_statement_digest(&frame, 0, &auth_pk, &b_wide, &keys_wide);
        let (proof_wide, accepted) =
            amortized_sharing_attempt(&frame, &pp, &stmt_wide, &poly_wide, &e_wide, &key_errs, &mut rng);
        assert!(!accepted);
        assert!(!verify_amortized_sharing(&frame, &pp, &stmt_wide, &b_wide, &keys_wide, &proof_wide));

        // The same construction with the short `(S', E')` is accepted.
        let s = sample_bounded_matrix(&mut rng, k, cols, frame.eta);
        let e = sample_bounded_matrix(&mut rng, k, cols, frame.eta);
        let b = mul_a_matrix_plus_e(frame.a_ntt, k, cols, &s, &e);
        let poly = vec![s, sample_uniform_matrix(&mut rng, k * cols)];
        let keys = keys_of(&poly, &key_errs);
        let stmt = dealer_statement_digest(&frame, 0, &auth_pk, &b, &keys);
        let proof = loop {
            let (proof, accepted) = amortized_sharing_attempt(&frame, &pp, &stmt, &poly, &e, &key_errs, &mut rng);
            if accepted {
                break proof;
            }
        };
        assert!(verify_amortized_sharing(&frame, &pp, &stmt, &b, &keys, &proof));

        // (2) A key and share keys with no opening at all, and responses fitted to a challenge chosen
        // before the first message: `W` and `W_j` are computed from the responses. The verifier's
        // challenge is hashed from `W`, `W_j`, so it is another one.
        let b_any = sample_uniform_matrix(&mut rng, k * cols);
        let keys_any: Vec<Vec<Ring71Coeff>> = (0..n).map(|_| sample_uniform_matrix(&mut rng, kp * cols)).collect();
        let stmt_any = dealer_statement_digest(&frame, 0, &auth_pk, &b_any, &keys_any);
        let chosen = amortized_challenge(&stmt_any, &[0u8; 32], cols, reps);
        let q = vec![
            sample_bounded_matrix(&mut rng, k, reps, pp.accept_s() as i64),
            sample_uniform_matrix(&mut rng, k * reps),
        ];
        let z_e = sample_bounded_matrix(&mut rng, k, reps, pp.accept_s() as i64);
        let z_f: Vec<Vec<Ring71Coeff>> =
            (0..n).map(|_| sample_bounded_matrix(&mut rng, kp, reps, pp.accept_f() as i64)).collect();
        let mut w = mul_a_matrix_plus_e(frame.a_ntt, k, reps, &q[0], &z_e);
        sub_matrix_in_place(&mut w, &mul_binary_challenge(&b_any, k, cols, &chosen));
        let w_seats: Vec<Vec<Ring71Coeff>> = (0..n)
            .map(|j| {
                let mut t = seat_key_image(&frame, j, reps, &q);
                add_matrix_in_place(&mut t, &z_f[j]);
                sub_matrix_in_place(&mut t, &mul_binary_challenge(&keys_any[j], kp, cols, &chosen));
                t
            })
            .collect();
        let fitted = AmortizedSharingProof {
            w_digest: sharing_commit_digest(&w, &w_seats),
            q,
            z_e,
            z_f,
        };
        assert!(!verify_amortized_sharing(&frame, &pp, &stmt_any, &b_any, &keys_any, &fitted));
    }

    #[test]
    fn a_share_key_hides_its_share_behind_a_short_error_and_opens_to_it() {
        let params = narrow_setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x86u8; 32],
        )
        .unwrap();
        let frame = params.dkg_frame();
        let (k, kp, cols) = (frame.k, frame.kp, frame.cols);
        let mut rng = XofRng::from_seed([0x87u8; 32]);
        let (bcasts, pkgs) = deal_three(&params, &mut rng);
        let mpk = dkg_derive_master_public_key(&params, &bcasts).unwrap();
        let eta = frame.eta as u64;
        for j in 0..3 {
            // Dealer 0's key for seat `j` is `A'_j` times the share plus an error within `eta` that is
            // not zero: without it the key would be a linear image of the share, which `A'_j` (more
            // rows than columns) determines.
            let image = mul_rect_matrix(&frame.share_a_ntt[j], kp, k, cols, &pkgs[0][j].s_share, None);
            let err: Vec<Ring71Coeff> = bcasts[0].share_keys[j].iter().zip(&image).map(|(t, a)| t.sub(a)).collect();
            assert!(matrix_norm_inf(&err) <= eta);
            let nonzero = err.iter().flat_map(|r| r.0).filter(|&c| c != Fp::ZERO).count();
            assert!(2 * nonzero > kp * cols * DEG71, "{nonzero} of {} error coefficients are non-zero", kp * cols * DEG71);
            // The seat's summed share opens its summed key within `N eta`, and no other seat's does.
            let incoming: Vec<SeatDkgPrivatePackage> = (0..3).map(|i| pkgs[i][j].clone()).collect();
            let share = dkg_finalize_seat(&params, j, &bcasts, &incoming).unwrap();
            assert!(share_opens_key(&frame.share_a_ntt[j], kp, k, cols, &mpk.seat_share_keys[j], &share.s_j, 3 * eta));
            let other = (j + 1) % 3;
            assert!(!share_opens_key(&frame.share_a_ntt[other], kp, k, cols, &mpk.seat_share_keys[other], &share.s_j, 3 * eta));
        }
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

    /// One dealer of a `(2, 3)` ceremony, seen by the coalition `{seat 0}` (`x = 1`). With its share
    /// `sigma_0 = S + P_1` the other seats' shares are `sigma_1 = 2 S - sigma_0` (`x = -1`) and
    /// `sigma_2 = 2 sigma_0 - S` (`x = 2`), so their keys, less what the coalition knows, are
    /// `T'_1 = 2 A'_1 S + F_1` and `T'_2 = -A'_2 S + F_2`: Module-LWE samples of the secret. Under one
    /// matrix for both seats `T'_1 + 2 T'_2 = F_1 + 2 F_2` would have no `S` in it, the two short
    /// errors would follow from it coefficient by coefficient, and `S` from them. The seats' matrices
    /// are independent, and the combination is as wide as the field.
    #[test]
    fn the_share_keys_of_two_seats_outside_a_coalition_do_not_cancel_the_dealers_secret() {
        let params = narrow_setup(
            SecGatedProfile::CompactEveryday,
            SecAccessPolicy::ExactThreshold { threshold: 2, num_seats: 3 },
            [0x88u8; 32],
        )
        .unwrap();
        let frame = params.dkg_frame();
        let (k, kp, cols) = (frame.k, frame.kp, frame.cols);
        let eta = frame.eta as u64;
        let mut rng = XofRng::from_seed([0x89u8; 32]);
        let (b, pkgs) = dkg_deal_seat_with_rng(&params, 0, &mut rng).unwrap();
        assert_eq!(
            [params.sharing.get(0, 1), params.sharing.get(1, 1), params.sharing.get(2, 1)],
            [1, -1, 2]
        );
        let sigma_0 = &pkgs[0].s_share;
        let less_known = |seat: usize, scalar: i64| -> Vec<Ring71Coeff> {
            let known = mul_rect_matrix(&frame.share_a_ntt[seat], kp, k, cols, &scale_matrix(sigma_0, scalar), None);
            b.share_keys[seat].iter().zip(&known).map(|(t, a)| t.sub(a)).collect()
        };
        let t1 = less_known(1, -1);
        let t2 = less_known(2, 2);
        // They are samples of the secret (the test reads `S` off two shares to say so).
        let half = fp_from_signed(2).inverse();
        let s: Vec<Ring71Coeff> = sigma_0.iter().zip(&pkgs[1].s_share).map(|(a, c)| a.add(c).scale(half)).collect();
        let a1_s = mul_rect_matrix(&frame.share_a_ntt[1], kp, k, cols, &s, None);
        let a2_s = mul_rect_matrix(&frame.share_a_ntt[2], kp, k, cols, &s, None);
        let f1: Vec<Ring71Coeff> = t1.iter().zip(&a1_s).map(|(t, a)| t.sub(&scale_ring(a, 2))).collect();
        let f2: Vec<Ring71Coeff> = t2.iter().zip(&a2_s).map(|(t, a)| t.add(a)).collect();
        assert!(matrix_norm_inf(&s) <= eta && matrix_norm_inf(&f1) <= eta && matrix_norm_inf(&f2) <= eta);
        // And the combination that cancels `S` under one shared matrix (leaving `F_1 + 2 F_2`, of
        // norm at most `3 eta`) cancels nothing here.
        let combined: Vec<Ring71Coeff> = t1.iter().zip(&t2).map(|(x, y)| x.add(&scale_ring(y, 2))).collect();
        assert!(matrix_norm_inf(&combined) > QUARTER_MODULUS, "norm {}", matrix_norm_inf(&combined));
    }


    /// Sizes and test-profile times of the share keys and the proofs
    /// (`--ignored --nocapture`; a test binary's times include debug assertions).
    #[test]
    #[ignore]
    fn measure_share_key_and_proof_costs() {
        use std::time::Instant;
        let ring = RING71_WIRE_BYTES;
        let proof_bytes = |p: &AmortizedSharingProof| {
            32 + (p.q.iter().map(Vec::len).sum::<usize>() + p.z_e.len() + p.z_f.iter().map(Vec::len).sum::<usize>()) * ring
        };
        for (profile, t, n) in [
            (SecGatedProfile::CompactEveryday, 2usize, 3usize),
            (SecGatedProfile::CompactEveryday, 5, 8),
            (SecGatedProfile::Standard128, 2, 3),
            (SecGatedProfile::Standard128, 5, 8),
        ] {
            let policy = SecAccessPolicy::ExactThreshold { threshold: t, num_seats: n };
            let mut rng = XofRng::from_seed([0x91u8; 32]);

            let params = SecGatedParams::setup(profile, policy, [0x90u8; 32]).unwrap();
            let frame = params.dkg_frame();
            let t0 = Instant::now();
            let (b, pkgs) = dkg_deal_seat_with_rng(&params, 0, &mut rng).unwrap();
            let deal = t0.elapsed();
            let t0 = Instant::now();
            let (stmt, _) = check_dkg_broadcast(&frame, 0, &b).unwrap();
            assert!(verify_amortized_sharing(&frame, &frame.proof, &stmt, &b.b_i, &b.share_keys, &b.proof));
            let verify = t0.elapsed();
            let t0 = Instant::now();
            assert!(dealer_package_opens(&frame, 1, &b.share_keys[1], &pkgs[1].s_share));
            let open = t0.elapsed();
            let key_id = project_columns(&b.share_keys[1], frame.kp, frame.cols, &params.selector_support(&[7u8; 32]));
            let z = project_columns(&pkgs[1].s_share, frame.k, frame.cols, &params.selector_support(&[7u8; 32]));
            let t0 = Instant::now();
            assert!(share_opens_key(&frame.share_a_ntt[1], frame.kp, frame.k, 1, &key_id, &z, params.release_share_bound));
            let release_check = t0.elapsed();
            println!(
                "MEASURE bounded {profile:?} ({t},{n}): k'={} reps={} | per dealer: B_i {} B, share keys {} B ({} B per seat), proof {} B, package {} B | deal {deal:?}, verify a dealer {verify:?}, check a package {open:?}, check a release share {release_check:?} | mpk share key per seat {} B",
                frame.kp,
                params.dealer_proof.reps,
                b.b_i.len() * ring,
                b.share_keys.iter().map(Vec::len).sum::<usize>() * ring,
                b.share_keys[0].len() * ring,
                proof_bytes(&b.proof),
                pkgs[1].s_share.len() * ring,
                b.share_keys[0].len() * ring,
            );
        }
    }
}

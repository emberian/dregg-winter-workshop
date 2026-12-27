//! Carry-Free Malicious Post-Quantum `(t, N)` Collaborative Proving (`coZodaBinPcs`) over
//! Additive Binary Witness Shares (`GF(2^64) subset GF(2^320)`).
//!
//! # Execution Modes & Security Boundary
//!
//! * **Multi-process dealerless RSS prover ([`rss_driver`]):** Each host runs in its own OS
//!   process starting with ONLY its own additive binary witness share and its own `(d, N)` RSS
//!   seeds agreed over an authenticated host mesh (`dark-3pc-core::net::tcp`). All `BinExt` Beaver
//!   triples, `D = 0` MAC checks, commit-before-reveal `T = 0` product checks, and unanimous RSS
//!   openings come from [`crate::rss_pcg`] with zero trusted dealer (`1`-colluder privacy on `3`
//!   hosts under `(1, 3)` RSS; `2`-colluder privacy on `5` hosts under `(2, 5)` RSS).
//!   - Phase 0 rejects an invalid witness with overwhelming probability (false-accept error
//!     `<= (L + 1) / 2^320` for `L` linear constraints, including `lambda = 0` and batching roots)
//!     before committing to any ZODA matrix or releasing any sumcheck round.
//!   - Active tampering on malformed frames names the sender via [`CoSnarkError::IdentifiableAbort`];
//!     holder disagreements on unanimous RSS openings or `D`/`T` checks abort conservatively with
//!     [`CoSnarkError::VerificationFailed`] rather than risking majority-vote false accusation.
//!   - Enable `hiding_shape = Some(...)` for zero-knowledge hiding of opened ZODA rows, columns,
//!     and partial projections against up to `d` colluders; plain mode (`hiding_shape = None`)
//!     reveals queried per-seat ZODA fibers in the assembled proof.
//!   - The emitted proof is verified by [`verify_co_zoda`] unchanged.
//! * **In-process reference / fault-injection harnesses (`prove_co_prefix_binpcs`, `prove_co_zoda`):**
//!   The `t <= N - 1` dishonest-majority IT-MAC guarantee below is a property of the protocol; those legacy
//!   single-process entry points run all `N` seats in one address space and sum shares in memory
//!   inside `PairwiseMacNetwork::beaver_triple` / `beaver_triple_gf64`. For multi-host execution
//!   without a dealer, use [`rss_driver`] over an authenticated mesh.
//!
//! # Architecture & Security Properties
//!
//! Given `N >= 2` mutually distrustful prover seats holding carry-free additive binary witness
//! shares `w_0, ..., w_{N-1} : Vec<u64>` whose bitwise XOR equals the logical witness
//! `w = XOR_{i=0..N-1} w_i`, this module produces a standard, publicly verifiable `Qrom128`
//! [`PrefixBinPcs`] or [`TensorZodaPlan`] proof satisfying:
//!
//! 1. **`0`-of-`N` Public Post-Quantum Soundness (`Qrom128`):** Even if all `N` co-provers
//!    collude maliciously, a stateless single public verifier checks the emitted proof against
//!    `Qrom128` (`<= 2^-128` multi-round quantum random-oracle soundness at `t = 2^64` queries,
//!    pure `TurboSHAKE256` + Lin–Chung–Han additive Reed–Solomon codes, zero elliptic curves,
//!    zero lattice trapdoors, zero integer carries).
//! 2. **Zero-Knowledge / Privacy Boundary (Mode-Specific):**
//!    * **Multi-process dealerless RSS (`rss_driver`):** Provides honest-majority `d`-colluder
//!      privacy (`d = 1` on `3` hosts under `(1, 3)` RSS; `d = 2` on `5` hosts under `(2, 5)` RSS).
//!      Hiding of opened ZODA rows, columns, and partial projections requires `hiding_shape = Some(...)`
//!      (fresh OS CSPRNG uniform hiding rows/cols and 5-limb virtual mask matrices); plain mode
//!      (`hiding_shape = None`) discloses queried per-seat fibers in the assembled proof.
//!    * **Legacy in-process protocol (`prove_co_prefix_binpcs`, `prove_co_zoda`):** Models
//!      dishonest-majority `t <= N - 1` zero-knowledge (when hiding is enabled) using independent
//!      per-seat OS CSPRNG pad blocks (`2^pad_bits > queries`), uniform rows (`>= 16`), straightline
//!      prefix-causal pad coupling (`PrefixZkBlind`), and `Char2Mask` product masks — executed
//!      inside one process for reference/fault-injection testing only.
//! 3. **Malicious coSNARK Invariants (`ePrint 2025/1026`):**
//!    * **OS CSPRNG Entropy Default:** All production entry points draw fresh per-seat blinding
//!      pads, masks, and `BinExt` (`320`-bit) pairwise IT-MAC keys from `/dev/urandom` via
//!      [`dsig_field::rng::XofRng::from_os`]. Deterministic seeds exist exclusively behind explicit
//!      `*_with_fixed_seed_for_testing` helpers.
//!    * **Mandatory Pre-Opening Witness-Relation Gate:** Before emitting any commitment root,
//!      sumcheck round polynomial, lane evaluation, or proximity fiber, seats evaluate the batched
//!      witness relation residual `[R_batch]` under `BinExt` IT-MACs, multiply by a secret-shared
//!      random nonzero scalar `[lambda]` (`[Z_check] = [lambda] * [R_batch]`), and open `Z_check`
//!      with MAC verification. If the combined witness is invalid (`R_batch != 0`), `Z_check` is
//!      uniform in `BinExt \ {0}` and the protocol aborts immediately with
//!      [`CoSnarkError::InvalidWitnessRelation`] and zero honest-share leakage.
//!    * **Per-Round Pairwise `BinExt` IT-MAC Gate with [`CoSnarkError::IdentifiableAbort`]:**
//!      Every intermediate opening — Beaver triples, quadratic sumcheck rounds, ring-switching
//!      lane evaluations, Stage-0 fold rounds, Stage-1 hand-offs, and ZODA partial evaluations —
//!      is authenticated by pairwise `320`-bit `BinExt` IT-MACs (`<= 2^-320` forgery) and checked
//!      before absorbing into Fiat–Shamir or drawing the next challenge, pinpointing any deviating
//!      seat `culprit` before subsequent rounds execute.

pub mod rss_driver;

use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::encode_round_evals;
use dsig_field::Field;

use crate::ext::{BinExt, dot, dot_gf64, mul_add_slice, scale_slice};
use crate::gf64::GF2_64;
use crate::merkle::{BIN_DIGEST_BYTES, BinDigest, bin_root_from_opening, hash_leaf_gf64};
use crate::pcs::prefix::{
    HidingBlindProver, PrefixBinPcs, PrefixBinPcsProof, PrefixProverState, build_stage0_weights,
    commit_prefix_hiding, prefix_lane_evals, verify_prefix_core,
};
use crate::pcs::{
    BinPcsError, BinTarget, MAX_CLAIMS, PhiLut, WORD_CLAIM_INDEX_BITS, WordClaim, powers_alpha,
};
use crate::poly::{eq_eval, eq_table, fold};
use crate::transcript::BinTranscript;
use crate::zk_sumcheck::{self, Char2Mask, MaskedProver, ZkSumcheckProof};
use crate::zoda::{
    TREE_ZODA_X, TREE_ZODA_Y, TREE_ZODA_Z, TensorZodaPlan, ZodaCommitment, ZodaError,
    TensorEncoder, ZodaSampleProof,
};
#[cfg(test)]
use crate::zoda::{commit_zoda, lch_encode_gf64};

const CO_PREFIX_DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"coprf/01");
const CO_ZODA_DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"cozod/01");
const DOMAIN_COIN_COMMIT: u8 = 0x51;

// ================================================================================================
// Errors, Configuration, Entropy & Audit Telemetry
// ================================================================================================

/// Errors returned by collaborative `coZodaBinPcs` provers and verifiers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoSnarkError {
    /// Requires `n_parties >= 2` and `1 <= threshold < n_parties`.
    InvalidPartyParams,
    /// Witness share count, witness length, or constraint index is invalid.
    Shape,
    /// Underlying `BinPcs` / `PrefixBinPcs` error.
    Pcs(BinPcsError),
    /// Underlying Tensor `Zoda` error.
    Zoda(ZodaError),
    /// Operating-system CSPRNG (`/dev/urandom`) could not be read.
    EntropyUnavailable,
    /// Mandatory `ePrint 2025/1026` pre-opening witness-relation gate rejected: the combined
    /// witness `XOR_i w_i` violates the public statement. Aborted BEFORE emitting any commitment,
    /// sumcheck message, or proximity query (zero honest-share leakage).
    InvalidWitnessRelation,
    /// Pairwise `BinExt` (`320`-bit) IT-MAC verification detected active tampering by seat
    /// `culprit` before proceeding to the next round.
    IdentifiableAbort { culprit: usize },
    /// Hiding margin is insufficient for `(N-1, N)` zero-knowledge (e.g., `PrefixBinPcs`
    /// general-position failure or `CoZoda` hiding rows/cols `< sample_rows + 5`).
    InsufficientHidingPadding,
    /// `PrefixProverState` was constructed via a device-only accelerator lacking CPU Stage-0 rows/tree.
    UnsupportedAcceleratedState,
    /// Public verifier rejected the collaborative masked quadratic sumcheck.
    SumcheckVerification,
    /// Public verifier rejected the proof transcript, commitments, or relation checks.
    VerificationFailed,
}

impl From<BinPcsError> for CoSnarkError {
    fn from(e: BinPcsError) -> Self {
        CoSnarkError::Pcs(e)
    }
}

impl From<ZodaError> for CoSnarkError {
    fn from(e: ZodaError) -> Self {
        CoSnarkError::Zoda(e)
    }
}

/// General `(t, N)` committee configuration (`N >= 2`, `1 <= t <= N - 1`, supporting full
/// dishonest majority `t = N - 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoProverConfig {
    pub n_parties: usize,
    pub threshold: usize,
}

impl CoProverConfig {
    /// Construct a validated `(threshold, n_parties)` configuration.
    pub fn new(threshold: usize, n_parties: usize) -> Result<Self, CoSnarkError> {
        if n_parties < 2 || threshold == 0 || threshold >= n_parties {
            return Err(CoSnarkError::InvalidPartyParams);
        }
        Ok(Self { n_parties, threshold })
    }

    /// Dishonest-majority `(N - 1, N)` configuration tolerating up to `N - 1` actively malicious seats.
    pub fn dishonest_majority(n_parties: usize) -> Result<Self, CoSnarkError> {
        Self::new(n_parties.saturating_sub(1), n_parties)
    }
}

/// Per-seat cryptographic randomness stream (OS `/dev/urandom` by default).
pub struct SeatRng(XofRng);

impl SeatRng {
    /// Draw fresh `256`-bit seed from `/dev/urandom`.
    pub fn from_os() -> Result<Self, CoSnarkError> {
        XofRng::from_os()
            .map(Self)
            .map_err(|_| CoSnarkError::EntropyUnavailable)
    }

    /// Deterministic RNG strictly for reproducible test vectors and fault-injection harnesses.
    pub fn from_fixed_seed_for_testing(seed: [u8; 32]) -> Self {
        Self(XofRng::from_seed(seed))
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.0.next_u64()
    }

    #[inline]
    pub fn next_gf64(&mut self) -> GF2_64 {
        GF2_64(self.0.next_u64())
    }

    #[inline]
    pub fn next_ext(&mut self) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(self.0.next_u64())))
    }

    /// Sample a uniform nonzero `BinExt` element.
    pub fn next_nonzero_ext(&mut self) -> BinExt {
        loop {
            let x = self.next_ext();
            if x != BinExt::ZERO {
                return x;
            }
        }
    }
}

/// Optional execution telemetry verifying that an abort on invalid witnesses or mid-round
/// tampering never emits downstream commitments, sumcheck rounds, or proximity fibers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CoSnarkTelemetry {
    pub precheck_z_value: Option<BinExt>,
    pub emitted_commitments: usize,
    pub emitted_quad_rounds: usize,
    pub emitted_lane_evals: usize,
    pub emitted_stage0_rounds: usize,
    pub emitted_stage1_handoffs: usize,
    pub emitted_fibers: usize,
}

/// Explicit adversarial fault-injection points for active-security verification tests.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TamperSpec {
    #[default]
    None,
    CoinCommitReveal { culprit: usize },
    PreCheckShare { culprit: usize, delta: BinExt },
    PreCheckMac { culprit: usize, delta: BinExt },
    QuadSumcheckRoundShare { round: usize, culprit: usize, delta: BinExt },
    QuadSumcheckRoundMac { round: usize, culprit: usize, delta: BinExt },
    LaneEvalShare { culprit: usize, lane: usize, delta: BinExt },
    LaneEvalMac { culprit: usize, lane: usize, delta: BinExt },
    Stage0FoldRoundShare { round: usize, culprit: usize, delta: BinExt },
    Stage0FoldRoundMac { round: usize, culprit: usize, delta: BinExt },
    Stage1HandOffShare { culprit: usize, delta: BinExt },
    ZodaPartialYShare { culprit: usize, row: usize, delta: BinExt },
    ZodaPartialWShare { culprit: usize, col: usize, delta: BinExt },
    ZodaPartialMac { culprit: usize, delta: BinExt },
}

// ================================================================================================
// Pairwise 320-Bit BinExt IT-MAC Authentication Engine (<= 2^-320 Forgery, IdentifiableAbort)
// ================================================================================================

/// Pairwise `BinExt` (`320`-bit) IT-MAC key network across `N >= 2` seats.
///
/// For every ordered pair `(sender = i, verifier = j)` with `i != j`:
/// * verifier `j` holds a secret uniform key `mac_keys[j][i] in BinExt` drawn from `/dev/urandom`,
/// * every authenticated value `x = XOR_i x_i` equips sender `i` with `tags[i][j]` and verifier `j`
///   with `keys[j][i]` satisfying `tags[i][j] == keys[j][i] ^ mac_keys[j][i] * x_i`.
///
/// Every linear operation over `BinExt` (including `GF2_64` scalar multiplication, Möbius transform,
/// LCH additive NTT, multilinear folding, and sumcheck evaluation) preserves this invariant locally
/// with zero communication. Any active tampering by seat `c` fails every honest verifier `j != c`'s
/// MAC equation with probability `1 - 2^-320`, pinpointing `IdentifiableAbort { culprit: c }`.
#[derive(Clone)]
struct PairwiseMacNetwork {
    n: usize,
    /// `mac_keys[verifier][sender]`: verifier's private `BinExt` key authenticating `sender`.
    mac_keys: Vec<Vec<BinExt>>,
    /// Subset of seat indices whose MAC verifications are enforced (all seats `0..n` by default,
    /// or a single honest seat `[h]` in dishonest-majority `(N-1, N)` tests).
    verifiers: Vec<usize>,
}

/// Authenticated additive `BinExt` sharing across `N` seats with pairwise `320`-bit IT-MACs.
#[derive(Clone, Debug)]
struct AuthBinExt {
    shares: Vec<BinExt>,
    /// `tags[sender][verifier]` held by `sender`.
    tags: Vec<Vec<BinExt>>,
    /// `keys[verifier][sender]` held by `verifier`.
    keys: Vec<Vec<BinExt>>,
}

impl PairwiseMacNetwork {
    fn new(n: usize, rngs: &mut [SeatRng], verifiers: Vec<usize>) -> Self {
        assert_eq!(rngs.len(), n);
        let mut mac_keys = vec![vec![BinExt::ZERO; n]; n];
        for verifier in 0..n {
            for sender in 0..n {
                if verifier != sender {
                    mac_keys[verifier][sender] = rngs[verifier].next_ext();
                }
            }
        }
        Self { n, mac_keys, verifiers }
    }

    fn zero(&self) -> AuthBinExt {
        AuthBinExt {
            shares: vec![BinExt::ZERO; self.n],
            tags: vec![vec![BinExt::ZERO; self.n]; self.n],
            keys: vec![vec![BinExt::ZERO; self.n]; self.n],
        }
    }

    /// Authenticate a vector of additive shares `shares[0..N]` with fresh pairwise IT-MAC keys/tags.
    fn authenticate(&self, shares: Vec<BinExt>, rngs: &mut [SeatRng]) -> AuthBinExt {
        assert_eq!(shares.len(), self.n);
        let mut tags = vec![vec![BinExt::ZERO; self.n]; self.n];
        let mut keys = vec![vec![BinExt::ZERO; self.n]; self.n];
        for verifier in 0..self.n {
            for sender in 0..self.n {
                if verifier != sender {
                    let k = rngs[verifier].next_ext();
                    keys[verifier][sender] = k;
                    tags[sender][verifier] = k ^ (self.mac_keys[verifier][sender] * shares[sender]);
                }
            }
        }
        AuthBinExt { shares, tags, keys }
    }

    fn authenticate_gf64(&self, shares: &[GF2_64], rngs: &mut [SeatRng]) -> AuthBinExt {
        let ext_shares = shares.iter().map(|&g| BinExt::from_gf64(g)).collect();
        self.authenticate(ext_shares, rngs)
    }

    /// Add a public constant `c` into an authenticated sharing (shifts seat `0`'s share and updates
    /// all verifiers' `keys[v][0]` without touching seat `0`'s tag).
    fn add_public(&self, x: &AuthBinExt, c: BinExt) -> AuthBinExt {
        let mut out = x.clone();
        out.shares[0] ^= c;
        for verifier in 1..self.n {
            out.keys[verifier][0] ^= self.mac_keys[verifier][0] * c;
        }
        out
    }

    /// Generate one authenticated random `BinExt` Beaver triple `(a, b, c = a * b)` from fresh
    /// per-seat OS CSPRNG entropy.
    fn beaver_triple(&self, rngs: &mut [SeatRng]) -> (AuthBinExt, AuthBinExt, AuthBinExt) {
        let a_shares: Vec<BinExt> = (0..self.n).map(|i| rngs[i].next_ext()).collect();
        let b_shares: Vec<BinExt> = (0..self.n).map(|i| rngs[i].next_ext()).collect();
        let a_tot = a_shares.iter().copied().fold(BinExt::ZERO, |acc, v| acc ^ v);
        let b_tot = b_shares.iter().copied().fold(BinExt::ZERO, |acc, v| acc ^ v);
        let c_tot = a_tot * b_tot;
        let mut c_shares: Vec<BinExt> = (0..self.n - 1).map(|i| rngs[i].next_ext()).collect();
        let c_last = c_shares.iter().copied().fold(c_tot, |acc, v| acc ^ v);
        c_shares.push(c_last);
        (
            self.authenticate(a_shares, rngs),
            self.authenticate(b_shares, rngs),
            self.authenticate(c_shares, rngs),
        )
    }

    /// Generate one authenticated random `GF2_64` multiplication triple `(a, b, c = a * b)` lifted
    /// into `BinExt` (used to generate blinding rows for quadratic zero-check without leaking shares).
    fn beaver_triple_gf64(&self, rngs: &mut [SeatRng]) -> (Vec<GF2_64>, Vec<GF2_64>, Vec<GF2_64>) {
        let a_shares: Vec<GF2_64> = (0..self.n).map(|i| rngs[i].next_gf64()).collect();
        let b_shares: Vec<GF2_64> = (0..self.n).map(|i| rngs[i].next_gf64()).collect();
        let a_tot = a_shares.iter().copied().fold(GF2_64::ZERO, |acc, v| acc ^ v);
        let b_tot = b_shares.iter().copied().fold(GF2_64::ZERO, |acc, v| acc ^ v);
        let c_tot = a_tot * b_tot;
        let mut c_shares: Vec<GF2_64> = (0..self.n - 1).map(|i| rngs[i].next_gf64()).collect();
        let c_last = c_shares.iter().copied().fold(c_tot, |acc, v| acc ^ v);
        c_shares.push(c_last);
        (a_shares, b_shares, c_shares)
    }

    /// Open an authenticated `BinExt` value with mandatory pairwise IT-MAC verification.
    ///
    /// Returns `Err(CoSnarkError::IdentifiableAbort { culprit })` immediately if any seat's opened
    /// share or MAC tag fails any honest verifier's `320`-bit MAC check.
    fn open_and_verify(
        &self,
        val: &AuthBinExt,
        share_fault: Option<(usize, BinExt)>,
        mac_fault: Option<(usize, BinExt)>,
    ) -> Result<BinExt, CoSnarkError> {
        let mut opened = val.shares.clone();
        if let Some((culprit, delta)) = share_fault
            && culprit < self.n
        {
            opened[culprit] ^= delta;
        }
        for sender in 0..self.n {
            for &verifier in &self.verifiers {
                if verifier == sender {
                    continue;
                }
                let mut tag = val.tags[sender][verifier];
                if let Some((culprit, delta)) = mac_fault
                    && culprit == sender
                {
                    tag ^= delta;
                }
                let expected = val.keys[verifier][sender] ^ (self.mac_keys[verifier][sender] * opened[sender]);
                if tag != expected {
                    return Err(CoSnarkError::IdentifiableAbort { culprit: sender });
                }
            }
        }
        Ok(opened.into_iter().fold(BinExt::ZERO, |acc, v| acc ^ v))
    }

    /// Authenticated Beaver multiplication `[x] * [y]` with per-opening MAC verification.
    fn mul_beaver(
        &self,
        x: &AuthBinExt,
        y: &AuthBinExt,
        rngs: &mut [SeatRng],
        d_share_fault: Option<(usize, BinExt)>,
        d_mac_fault: Option<(usize, BinExt)>,
    ) -> Result<AuthBinExt, CoSnarkError> {
        let (a, b, c) = self.beaver_triple(rngs);
        let d_auth = x.add(&a);
        let e_auth = y.add(&b);
        let d = self.open_and_verify(&d_auth, d_share_fault, d_mac_fault)?;
        let e = self.open_and_verify(&e_auth, None, None)?;
        // z = c ^ d*b ^ e*a ^ (d*e)
        let db = b.scale(d);
        let ea = a.scale(e);
        let sum = c.add(&db).add(&ea);
        Ok(self.add_public(&sum, d * e))
    }

    /// Two-phase isolated Commit-then-Reveal `N`-party coin toss in `BinExt` (each seat commits
    /// `(seat || 32-byte hiding_nonce || r)` via `TurboSHAKE256` before any seat reveals, with
    /// constant-time runtime verification).
    fn coin_toss_ext(
        &self,
        rngs: &mut [SeatRng],
        coin_fault: Option<usize>,
    ) -> Result<BinExt, CoSnarkError> {
        let mut private_draws: Vec<([u8; 32], BinExt)> = Vec::with_capacity(self.n);
        let mut commits: Vec<BinDigest> = Vec::with_capacity(self.n);
        // Phase A: collect all `N` commitments before any reveal envelope is formed.
        for (i, rng) in rngs.iter_mut().enumerate() {
            let mut nonce = [0u8; 32];
            for chunk in 0..4 {
                nonce[8 * chunk..8 * (chunk + 1)].copy_from_slice(&rng.next_u64().to_le_bytes());
            }
            let r = rng.next_ext();
            let mut input = [0u8; 80];
            input[..8].copy_from_slice(&(i as u64).to_le_bytes());
            input[8..40].copy_from_slice(&nonce);
            input[40..].copy_from_slice(&r.to_bytes());
            let mut com = [0u8; BIN_DIGEST_BYTES];
            turboshake256(&input, DOMAIN_COIN_COMMIT, &mut com);
            commits.push(com);
            private_draws.push((nonce, r));
        }
        // Phase B: seats emit reveals and peers check commitments in constant time at runtime.
        let reveals: Vec<([u8; 32], BinExt)> = private_draws
            .into_iter()
            .enumerate()
            .map(|(i, (nonce, mut r))| {
                if coin_fault == Some(i) {
                    r ^= BinExt::ONE;
                }
                (nonce, r)
            })
            .collect();
        for (i, (&(nonce, r), &com)) in reveals.iter().zip(&commits).enumerate() {
            let mut input = [0u8; 80];
            input[..8].copy_from_slice(&(i as u64).to_le_bytes());
            input[8..40].copy_from_slice(&nonce);
            input[40..].copy_from_slice(&r.to_bytes());
            let mut check = [0u8; BIN_DIGEST_BYTES];
            turboshake256(&input, DOMAIN_COIN_COMMIT, &mut check);
            let mut diff = 0u8;
            for b in 0..BIN_DIGEST_BYTES {
                diff |= check[b] ^ com[b];
            }
            if diff != 0 {
                return Err(CoSnarkError::IdentifiableAbort { culprit: i });
            }
        }
        Ok(reveals.into_iter().fold(BinExt::ZERO, |acc, (_, v)| acc ^ v))
    }

    /// Certify an authenticated candidate `[lambda]` is nonzero (`XOR_i lambda_i != 0`) with zero
    /// leakage via Bar-Ilan–Beaver invertibility (`open([lambda] * [mu]) != 0` for fresh `[mu]`).
    fn verify_nonzero_lambda_candidate(
        &self,
        lambda_auth: &AuthBinExt,
        rngs: &mut [SeatRng],
    ) -> Result<bool, CoSnarkError> {
        let mu_shares: Vec<BinExt> = (0..self.n).map(|i| rngs[i].next_ext()).collect();
        let mu_auth = self.authenticate(mu_shares, rngs);
        let prod_auth = self.mul_beaver(lambda_auth, &mu_auth, rngs, None, None)?;
        let prod_open = self.open_and_verify(&prod_auth, None, None)?;
        Ok(prod_open != BinExt::ZERO)
    }

    /// Jointly sample an authenticated uniform nonzero `[lambda]` in `BinExt \ {0}`, restarting on
    /// the witness-independent `< 2 * 2^-320` zero-product event so `XOR_i lambda_i == 0` is impossible.
    fn sample_joint_nonzero_lambda(&self, rngs: &mut [SeatRng]) -> Result<AuthBinExt, CoSnarkError> {
        for _ in 0..64 {
            let lambda_shares: Vec<BinExt> = (0..self.n).map(|i| rngs[i].next_ext()).collect();
            let lambda_auth = self.authenticate(lambda_shares, rngs);
            if self.verify_nonzero_lambda_candidate(&lambda_auth, rngs)? {
                return Ok(lambda_auth);
            }
        }
        Err(CoSnarkError::EntropyUnavailable)
    }
}

impl AuthBinExt {
    // Same order as AuthVec::planes, including the zero diagonal entries.
    fn cells_mut(&mut self) -> impl Iterator<Item = &mut BinExt> {
        self.shares.iter_mut().chain(self.tags.iter_mut().flatten()).chain(self.keys.iter_mut().flatten())
    }

    fn add(&self, rhs: &Self) -> Self {
        let n = self.shares.len();
        let shares = (0..n).map(|i| self.shares[i] ^ rhs.shares[i]).collect();
        let tags = (0..n)
            .map(|i| (0..n).map(|j| self.tags[i][j] ^ rhs.tags[i][j]).collect())
            .collect();
        let keys = (0..n)
            .map(|j| (0..n).map(|i| self.keys[j][i] ^ rhs.keys[j][i]).collect())
            .collect();
        Self { shares, tags, keys }
    }

    fn add_assign(&mut self, rhs: &Self) {
        let n = self.shares.len();
        for i in 0..n {
            self.shares[i] ^= rhs.shares[i];
            for j in 0..n {
                self.tags[i][j] ^= rhs.tags[i][j];
                self.keys[i][j] ^= rhs.keys[i][j];
            }
        }
    }

    fn scale(&self, c: BinExt) -> Self {
        let n = self.shares.len();
        let shares = (0..n).map(|i| c * self.shares[i]).collect();
        let tags = (0..n)
            .map(|i| (0..n).map(|j| c * self.tags[i][j]).collect())
            .collect();
        let keys = (0..n)
            .map(|j| (0..n).map(|i| c * self.keys[j][i]).collect())
            .collect();
        Self { shares, tags, keys }
    }
}

/// Vector of `L` authenticated `BinExt` elements stored in Structure-of-Arrays layout per seat so
/// dot-products, Möbius transforms, and folds use hardware-accelerated `BinExt` slice kernels.
#[derive(Clone)]
struct AuthVec {
    n: usize,
    len: usize,
    /// `shares[seat][idx]`
    shares: Vec<Vec<BinExt>>,
    /// `tags[sender][verifier][idx]` (empty when `sender == verifier`)
    tags: Vec<Vec<Vec<BinExt>>>,
    /// `keys[verifier][sender][idx]` (empty when `verifier == sender`)
    keys: Vec<Vec<Vec<BinExt>>>,
}

impl AuthVec {
    // Shares, sender-major tags, verifier-major keys. Empty diagonal planes
    // keep the same positions as their zero entries in AuthBinExt.
    fn planes(&self) -> impl Iterator<Item = &Vec<BinExt>> {
        self.shares.iter().chain(self.tags.iter().flatten()).chain(self.keys.iter().flatten())
    }

    fn planes_mut(&mut self) -> impl Iterator<Item = &mut Vec<BinExt>> {
        self.shares.iter_mut().chain(self.tags.iter_mut().flatten()).chain(self.keys.iter_mut().flatten())
    }

    fn authenticate_gf64_rows(
        net: &PairwiseMacNetwork,
        seat_words: &[impl AsRef<[GF2_64]>],
        rngs: &mut [SeatRng],
    ) -> Self {
        let n = net.n;
        let len = seat_words[0].as_ref().len();
        let shares: Vec<Vec<BinExt>> = seat_words
            .iter()
            .map(|w| w.as_ref().iter().map(|&g| BinExt::from_gf64(g)).collect())
            .collect();
        let mut tags = vec![vec![Vec::new(); n]; n];
        let mut keys = vec![vec![Vec::new(); n]; n];
        for verifier in 0..n {
            for sender in 0..n {
                if verifier == sender {
                    continue;
                }
                let mk = net.mac_keys[verifier][sender];
                let mut k_vec = Vec::with_capacity(len);
                let mut t_vec = Vec::with_capacity(len);
                for &w in seat_words[sender].as_ref() {
                    let k = rngs[verifier].next_ext();
                    let t = k ^ mk.mul_gf64(w);
                    k_vec.push(k);
                    t_vec.push(t);
                }
                keys[verifier][sender] = k_vec;
                tags[sender][verifier] = t_vec;
            }
        }
        Self { n, len, shares, tags, keys }
    }

    fn zero(n: usize, len: usize) -> Self {
        let mut tags = vec![vec![Vec::new(); n]; n];
        let mut keys = vec![vec![Vec::new(); n]; n];
        for i in 0..n {
            for j in 0..n {
                if i != j {
                    tags[i][j] = vec![BinExt::ZERO; len];
                    keys[i][j] = vec![BinExt::ZERO; len];
                }
            }
        }
        Self {
            n,
            len,
            shares: vec![vec![BinExt::ZERO; len]; n],
            tags,
            keys,
        }
    }

    fn get(&self, idx: usize) -> AuthBinExt {
        let mut tags = vec![vec![BinExt::ZERO; self.n]; self.n];
        let mut keys = vec![vec![BinExt::ZERO; self.n]; self.n];
        for i in 0..self.n {
            for j in 0..self.n {
                if i != j {
                    tags[i][j] = self.tags[i][j][idx];
                    keys[i][j] = self.keys[i][j][idx];
                }
            }
        }
        AuthBinExt {
            shares: (0..self.n).map(|i| self.shares[i][idx]).collect(),
            tags,
            keys,
        }
    }

    /// Public linear combination `sum_k weights[k] * self[k]` (zero communication, preserves MACs).
    fn dot_public(&self, weights: &[BinExt]) -> AuthBinExt {
        assert_eq!(weights.len(), self.len);
        let shares = (0..self.n).map(|i| dot(&self.shares[i], weights)).collect();
        let mut tags = vec![vec![BinExt::ZERO; self.n]; self.n];
        let mut keys = vec![vec![BinExt::ZERO; self.n]; self.n];
        for i in 0..self.n {
            for j in 0..self.n {
                if i != j {
                    tags[i][j] = dot(&self.tags[i][j], weights);
                    keys[i][j] = dot(&self.keys[i][j], weights);
                }
            }
        }
        AuthBinExt { shares, tags, keys }
    }

    /// Compute both partial evaluations by visiting each authenticated plane
    /// in row order. Apply the same linear maps to shares, tags and keys.
    /// Materialize individual AuthBinExt values only when opening each result.
    fn tensor_partials(&self, row_weights: &[BinExt], col_weights: &[BinExt]) -> (Self, Self) {
        let (nr, nc) = (row_weights.len(), col_weights.len());
        assert_eq!(nr * nc, self.len);
        let mut y = Self::zero(self.n, nr);
        let mut w = Self::zero(self.n, nc);
        let evaluate = |plane: &[BinExt], out_y: &mut [BinExt], out_w: &mut [BinExt]| {
            for (r, row) in plane.chunks_exact(nc).enumerate() {
                out_y[r] = dot(row, col_weights);
                mul_add_slice(row_weights[r], row, out_w);
            }
        };
        for i in 0..self.n {
            evaluate(&self.shares[i], &mut y.shares[i], &mut w.shares[i]);
            for j in 0..self.n {
                if i != j {
                    evaluate(&self.tags[i][j], &mut y.tags[i][j], &mut w.tags[i][j]);
                    evaluate(&self.keys[i][j], &mut y.keys[i][j], &mut w.keys[i][j]);
                }
            }
        }
        (y, w)
    }

    /// Fold `(self[2*k], self[2*k+1]) -> (1 - r) * self[2*k] + r * self[2*k+1]` locally across all
    /// shares, tags, and keys.
    fn fold_var0(&self, r: BinExt) -> Self {
        let half = self.len / 2;
        let shares = (0..self.n).map(|i| fold(&self.shares[i], r)).collect();
        let mut tags = vec![vec![Vec::new(); self.n]; self.n];
        let mut keys = vec![vec![Vec::new(); self.n]; self.n];
        for i in 0..self.n {
            for j in 0..self.n {
                if i != j {
                    tags[i][j] = fold(&self.tags[i][j], r);
                    keys[i][j] = fold(&self.keys[i][j], r);
                }
            }
        }
        Self { n: self.n, len: half, shares, tags, keys }
    }

    /// Linearly combine two `AuthVec`s: `(1 - r) * a ^ r * b` (in char 2: `a ^ r * (a ^ b)`).
    fn fold_pair(a: Option<&Self>, b: Option<&Self>, r: BinExt, n: usize, len: usize) -> Option<Self> {
        let mut out = match (a, b) {
            (None, None) => return None,
            _ => Self::zero(n, len),
        };
        match (a, b) {
            (Some(x), Some(y)) => {
                for ((u, v), dst) in x.planes().zip(y.planes()).zip(out.planes_mut()) {
                    if !dst.is_empty() {
                        crate::ext::fold_pair_slice(u, v, r, dst);
                    }
                }
            }
            (Some(x), None) | (None, Some(x)) => {
                let scale = if a.is_some() { BinExt::ONE ^ r } else { r };
                for (src, dst) in x.planes().zip(out.planes_mut()) {
                    if !dst.is_empty() {
                        scale_slice(scale, src, dst);
                    }
                }
            }
            _ => unreachable!(),
        }
        Some(out)
    }

    fn authenticate_ext_rows(
        net: &PairwiseMacNetwork,
        shares: Vec<Vec<BinExt>>,
        rngs: &mut [SeatRng],
    ) -> Self {
        let n = net.n;
        let len = shares[0].len();
        let mut tags = vec![vec![Vec::new(); n]; n];
        let mut keys = vec![vec![Vec::new(); n]; n];
        for verifier in 0..n {
            for sender in 0..n {
                if verifier == sender {
                    continue;
                }
                let mk = net.mac_keys[verifier][sender];
                let mut k_vec = Vec::with_capacity(len);
                let mut t_vec = Vec::with_capacity(len);
                for &w in &shares[sender] {
                    let k = rngs[verifier].next_ext();
                    let t = k ^ (mk * w);
                    k_vec.push(k);
                    t_vec.push(t);
                }
                keys[verifier][sender] = k_vec;
                tags[sender][verifier] = t_vec;
            }
        }
        Self { n, len, shares, tags, keys }
    }

    /// Overwrite the spent mask with data + rho * mask. Phase 3 still needs
    /// the original data planes. Only a cache-sized strip is copied at a time.
    fn into_masked(mut self, data: &Self, rho: BinExt) -> Self {
        assert_eq!((self.n, self.len), (data.n, data.len));
        const BLOCK: usize = 256;
        let mut tmp = [BinExt::ZERO; BLOCK];
        for (mask, source) in self.planes_mut().zip(data.planes()) {
            for (part, values) in mask.chunks_mut(BLOCK).zip(source.chunks(BLOCK)) {
                let buf = &mut tmp[..part.len()];
                buf.copy_from_slice(values);
                mul_add_slice(rho, part, buf);
                part.copy_from_slice(buf);
            }
        }
        self
    }

    /// Two products per adjacent pair on each populated share, tag and key plane.
    fn sumcheck_round_c0_c2(&self, net: &PairwiseMacNetwork, m_pub: &[BinExt]) -> (AuthBinExt, AuthBinExt) {
        assert_eq!((self.n, self.len), (net.n, m_pub.len()));
        let (mut c0, mut c2) = (net.zero(), net.zero());
        for (plane, (lo, hi)) in self.planes().zip(c0.cells_mut().zip(c2.cells_mut())) {
            if !plane.is_empty() {
                [*lo, *hi] = crate::ext::pair_products_c02(plane, m_pub);
            }
        }
        (c0, c2)
    }
}

// ================================================================================================
// Public Witness Relation Definitions (Linear Constraints & Quadratic GF(2^64) Gate Blocks)
// ================================================================================================

/// A public linear constraint `sum_{(idx, coeff)} coeff * GF2_64(w[idx]) == target` over the
/// logical data words `w` (indices are in the full table coordinate `(row << m) | col` and must
/// point strictly to non-uniform data words).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearWordConstraint {
    pub terms: Vec<(usize, BinExt)>,
    pub target: BinExt,
}

/// Layout of a publicly verifiable quadratic gate block `A[x] * B[x] == C[x]` (`x in 0..2^log_len`)
/// embedded inside the non-uniform data words of a hiding [`PrefixBinPcs`] table.
///
/// * The lower half `0..2^(log_len - 1)` holds the actual witness triples `(A, B, C)` in `GF2_64`
///   (e.g., `Rmfe16_64`-encoded 16-wide parallel boolean `AND` gates).
/// * The upper half `2^(log_len - 1)..2^log_len` is populated collaboratively with fresh OS CSPRNG
///   blinding triples `(A_rnd, B_rnd, C_rnd = A_rnd * B_rnd)` so the final quadratic sumcheck
///   openings `(A~(r), B~(r), C~(r))` reveal zero information about honest witness shares!
/// * `mask_word_offset` reserves `20 * log_len` consecutive data words (`5` `GF2_64` limbs per
///   `BinExt` coefficient across `4 * log_len` degree-3 [`Char2Mask`] coefficients) so the
///   collaborative sumcheck mask is bound into the exact same `Qrom128` `PrefixBinPcs` commitment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoQuadBlock {
    pub a_word_offset: usize,
    pub b_word_offset: usize,
    pub c_word_offset: usize,
    pub mask_word_offset: usize,
    pub log_len: usize,
}

impl CoQuadBlock {
    /// Total words in each of `A`, `B`, `C` (`2^log_len`, half witness + half blinding triples).
    #[inline]
    pub const fn full_len(&self) -> usize {
        1usize << self.log_len
    }

    /// Number of witness triple slots (`2^(log_len - 1)`).
    #[inline]
    pub const fn data_triples(&self) -> usize {
        1usize << (self.log_len - 1)
    }

    /// Number of `GF2_64` words reserved for the degree-3 `Char2Mask` (`log_len * 4 * 5`).
    #[inline]
    pub const fn mask_words(&self) -> usize {
        self.log_len * 4 * 5
    }

    /// Validate that all four regions sit strictly in non-uniform data words and do not overlap.
    pub fn validate(&self, plan: &PrefixBinPcs) -> Result<(), CoSnarkError> {
        if self.log_len < 2 || self.log_len > 12 {
            return Err(CoSnarkError::Shape);
        }
        let n = self.full_len();
        let mw = self.mask_words();
        let total_table_words = 1usize << plan.params().word_vars;
        let regions = [
            (self.a_word_offset, n),
            (self.b_word_offset, n),
            (self.c_word_offset, n),
            (self.mask_word_offset, mw),
        ];
        for &(start, len) in &regions {
            let end = start.checked_add(len).ok_or(CoSnarkError::Shape)?;
            if end > total_table_words {
                return Err(CoSnarkError::Shape);
            }
            for idx in start..end {
                let row = idx >> plan.row_word_vars();
                if plan.data_rows().binary_search(&row).is_err() || plan.is_uniform_word(idx) {
                    return Err(CoSnarkError::Shape);
                }
            }
        }
        for i in 0..regions.len() {
            for j in (i + 1)..regions.len() {
                let (s1, l1) = regions[i];
                let (s2, l2) = regions[j];
                if s1 < s2 + l2 && s2 < s1 + l1 {
                    return Err(CoSnarkError::Shape);
                }
            }
        }
        Ok(())
    }
}

/// Publicly verifiable collaborative quadratic sumcheck sub-proof (`Char2Mask`, degree 3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoQuadSumcheckProof {
    pub sumcheck: ZkSumcheckProof,
    pub a_eval: BinExt,
    pub b_eval: BinExt,
    pub c_eval: BinExt,
}

// ================================================================================================
// Protocol 1: CoPrefixBinPcs (Malicious (t, N) Split-Root Hiding PrefixBinPcs Qrom128)
// ================================================================================================

/// Split-root commitment across `N` collaborative seats (`N * 48 B` addressed Merkle roots).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoPrefixCommitment {
    pub seat_roots: Vec<BinDigest>,
}

/// Per-seat Stage-0 Merkle opening at the shared correlated query positions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoPrefixSeatStage0 {
    pub base_fibers: Vec<GF2_64>,
    pub siblings: Vec<BinDigest>,
}

/// Publicly verifiable `Qrom128` collaborative `PrefixBinPcs` proof.
///
/// Stages `1..S-1` (column sumcheck, BaseFold inner roots, final polynomial, and inner openings)
/// are a single shared [`PrefixBinPcsProof`] whose byte size is independent of `N`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoPrefixProof {
    /// Opened value of the transcript-drawn hiding anchor claim `T~(z_anchor)`.
    pub anchor_value: BinExt,
    /// Optional collaborative quadratic zero-check sumcheck proof.
    pub quad_sumcheck: Option<CoQuadSumcheckProof>,
    /// Shared Stage-1..S-1 [`PrefixBinPcsProof`] (`openings[0]` holds the XOR-combined Stage-0 fibers).
    pub inner: PrefixBinPcsProof,
    /// Per-seat Stage-0 openings verified against `commitment.seat_roots[0..N]`.
    pub seat_stage0: Vec<CoPrefixSeatStage0>,
}

/// Statement proved by `CoPrefixBinPcs` over a hiding `Qrom128` [`PrefixBinPcs`] plan.
#[derive(Clone, Debug)]
pub struct CoPrefixStatement {
    pub plan: PrefixBinPcs,
    pub n_parties: usize,
    pub linear_constraints: Vec<LinearWordConstraint>,
    pub quad_block: Option<CoQuadBlock>,
}

impl CoPrefixStatement {
    pub fn validate(&self) -> Result<(), CoSnarkError> {
        self.plan.validate()?;
        if self.n_parties < 2
            // This collaborative protocol reveals authenticated intermediate
            // messages before the local direct-mode retry decision.
            || self.plan.uniform_rows() < crate::pcs::uniform::MIN_UNIFORM_ROWS_128
            || self.plan.params().target != BinTarget::Qrom128
        {
            return Err(CoSnarkError::Shape);
        }
        let total_table_words = 1usize << self.plan.params().word_vars;
        if let Some(qb) = &self.quad_block {
            qb.validate(&self.plan)?;
        }
        for lc in &self.linear_constraints {
            for &(idx, _) in &lc.terms {
                if idx >= total_table_words {
                    return Err(CoSnarkError::Shape);
                }
                let row = idx >> self.plan.row_word_vars();
                if self.plan.data_rows().binary_search(&row).is_err() || self.plan.is_uniform_word(idx) {
                    return Err(CoSnarkError::Shape);
                }
                if let Some(qb) = &self.quad_block {
                    let half = qb.data_triples();
                    let full = qb.full_len();
                    let mw = qb.mask_words();
                    let in_upper_a = idx >= qb.a_word_offset + half && idx < qb.a_word_offset + full;
                    let in_upper_b = idx >= qb.b_word_offset + half && idx < qb.b_word_offset + full;
                    let in_upper_c = idx >= qb.c_word_offset + half && idx < qb.c_word_offset + full;
                    let in_mask = idx >= qb.mask_word_offset && idx < qb.mask_word_offset + mw;
                    if in_upper_a || in_upper_b || in_upper_c || in_mask {
                        return Err(CoSnarkError::Shape);
                    }
                }
            }
        }
        Ok(())
    }
}

/// Helper: convert `(row, col)` to compact index in `live_data_words` (order of `plan.data_rows()`).
fn table_idx_to_data_slot(plan: &PrefixBinPcs, table_idx: usize) -> Result<usize, CoSnarkError> {
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let row = table_idx >> m;
    let col = table_idx & (rw - 1);
    let data_row_pos = plan
        .data_rows()
        .binary_search(&row)
        .map_err(|_| CoSnarkError::Shape)?;
    if plan.is_uniform_word(table_idx) {
        return Err(CoSnarkError::Shape);
    }
    Ok(data_row_pos * rw + col)
}

fn word_claim_index_mask(wc: &WordClaim) -> usize {
    wc.terms.iter().fold(0usize, |m, &(i, _)| m | i)
}

/// Build the single combined [`WordClaim`] binding all linear constraints (with batching challenge
/// `gamma`) plus the optional quadratic sumcheck `(A, B, C, mask)` evaluation claims.
fn build_batched_word_claim(
    stmt: &CoPrefixStatement,
    gamma: BinExt,
    quad_evals: Option<(&CoQuadBlock, &[BinExt], BinExt, BinExt, BinExt, &[BinExt])>,
) -> Result<Option<WordClaim>, CoSnarkError> {
    let mut map = std::collections::BTreeMap::<usize, BinExt>::new();
    let mut value = BinExt::ZERO;
    let mut cur_gamma = BinExt::ONE;

    for lc in &stmt.linear_constraints {
        for &(idx, coeff) in &lc.terms {
            *map.entry(idx).or_insert(BinExt::ZERO) ^= cur_gamma * coeff;
        }
        value ^= cur_gamma * lc.target;
        cur_gamma *= gamma;
    }

    if let Some((qb, r_sc, a_eval, b_eval, c_eval, mask_evals)) = quad_evals {
        let eq_r = eq_table(r_sc);
        // 1. A~(r_sc) = a_eval
        for (x, &w) in eq_r.iter().enumerate() {
            *map.entry(qb.a_word_offset + x).or_insert(BinExt::ZERO) ^= cur_gamma * w;
        }
        value ^= cur_gamma * a_eval;
        cur_gamma *= gamma;
        // 2. B~(r_sc) = b_eval
        for (x, &w) in eq_r.iter().enumerate() {
            *map.entry(qb.b_word_offset + x).or_insert(BinExt::ZERO) ^= cur_gamma * w;
        }
        value ^= cur_gamma * b_eval;
        cur_gamma *= gamma;
        // 3. C~(r_sc) = c_eval
        for (x, &w) in eq_r.iter().enumerate() {
            *map.entry(qb.c_word_offset + x).or_insert(BinExt::ZERO) ^= cur_gamma * w;
        }
        value ^= cur_gamma * c_eval;
        cur_gamma *= gamma;
        // 4. Mask queries: `g_k(r_sc[k]) = sum_{d=0..=3} coeff_{k,d} * r_sc[k]^d = mask_evals[k]`,
        //    where `coeff_{k,d} = sum_{l=0..5} Y^l * GF2_64(word[offset + (4*k + d)*5 + l])`.
        let y_pows = [
            BinExt::ONE,
            BinExt::Y,
            BinExt::Y * BinExt::Y,
            BinExt::Y * BinExt::Y * BinExt::Y,
            BinExt::Y * BinExt::Y * BinExt::Y * BinExt::Y,
        ];
        for (k, (&rk, &ek)) in r_sc.iter().zip(mask_evals).enumerate() {
            let mut r_pow = BinExt::ONE;
            for d in 0..4usize {
                let base = qb.mask_word_offset + (4 * k + d) * 5;
                let coeff_weight = cur_gamma * r_pow;
                for (l, &yl) in y_pows.iter().enumerate() {
                    *map.entry(base + l).or_insert(BinExt::ZERO) ^= coeff_weight * yl;
                }
                r_pow *= rk;
            }
            value ^= cur_gamma * ek;
            cur_gamma *= gamma;
        }
    }

    let terms: Vec<(usize, BinExt)> = map.into_iter().filter(|&(_, c)| c != BinExt::ZERO).collect();
    if terms.is_empty() && value == BinExt::ZERO {
        return Ok(None);
    }
    let wc = WordClaim { terms, value };
    if word_claim_index_mask(&wc).count_ones() > WORD_CLAIM_INDEX_BITS {
        return Err(CoSnarkError::Shape);
    }
    Ok(Some(wc))
}

fn bind_co_prefix_header(
    stmt: &CoPrefixStatement,
    com: &CoPrefixCommitment,
    t: &mut BinTranscript,
) -> Result<(), CoSnarkError> {
    if com.seat_roots.len() != stmt.n_parties {
        return Err(CoSnarkError::Shape);
    }
    let mut desc = vec![CO_PREFIX_DESCRIPTOR_VERSION, stmt.n_parties as u64];
    desc.extend(stmt.plan.descriptor_words());
    t.absorb_words(b"coprf/plan", &desc);
    t.absorb_count(b"coprf/num_linear", stmt.linear_constraints.len());
    for lc in &stmt.linear_constraints {
        t.absorb_count(b"coprf/lc_len", lc.terms.len());
        let mut words = Vec::with_capacity(lc.terms.len() * 6);
        for &(idx, coeff) in &lc.terms {
            words.push(idx as u64);
            words.extend(coeff.0.iter().map(|c| c.0));
        }
        t.absorb_words(b"coprf/lc_terms", &words);
        t.absorb_ext(b"coprf/lc_target", &[lc.target]);
    }
    if let Some(qb) = &stmt.quad_block {
        t.absorb_words(
            b"coprf/quad",
            &[
                1,
                qb.a_word_offset as u64,
                qb.b_word_offset as u64,
                qb.c_word_offset as u64,
                qb.mask_word_offset as u64,
                qb.log_len as u64,
            ],
        );
    } else {
        t.absorb_word(b"coprf/quad", 0);
    }
    for root in &com.seat_roots {
        t.absorb_digest(b"coprf/seat_root", root);
    }
    Ok(())
}

fn bind_co_prefix_pcs_stage(
    plan: &PrefixBinPcs,
    anchor_point: &[BinExt],
    anchor_value: BinExt,
    words: Option<&WordClaim>,
    t: &mut BinTranscript,
) -> Result<(), CoSnarkError> {
    if anchor_point.len() != plan.params().bit_vars {
        return Err(CoSnarkError::Shape);
    }
    if words.is_some_and(|wc| {
        wc.terms.iter().any(|&(i, _)| plan.is_uniform_word(i))
            || word_claim_index_mask(wc).count_ones() > WORD_CLAIM_INDEX_BITS
    }) {
        return Err(CoSnarkError::Pcs(BinPcsError::Claims));
    }
    t.absorb_ext(b"coprf/anchor_point", anchor_point);
    t.absorb_ext(b"coprf/anchor_value", &[anchor_value]);
    if let Some(wc) = words {
        let mut terms = Vec::with_capacity(wc.terms.len() * 6);
        for &(i, w) in &wc.terms {
            terms.push(i as u64);
            terms.extend(w.0.iter().map(|c| c.0));
        }
        t.absorb_count(b"coprf/word_claim", wc.terms.len());
        t.absorb_words(b"coprf/word_terms", &terms);
        t.absorb_ext(b"coprf/word_value", &[wc.value]);
    }
    Ok(())
}

/// Mandatory `ePrint 2025/1026` pre-opening witness-relation gate over `BinExt` IT-MACs.
///
/// Checks ALL linear constraints and ALL quadratic witness triples `(A[x] * B[x] == C[x])` under
/// pairwise `320`-bit IT-MACs using a coin-tossed batching challenge `chi` and a secret-shared
/// random nonzero mask `[lambda]`: opens ONLY `Z_check = lambda * R_batch`.
///
/// * If any seat tampers with a share or MAC -> `Err(CoSnarkError::IdentifiableAbort { culprit })`.
/// * If `R_batch != 0` -> `Z_check` is uniform in `BinExt \ {0}` (zero leakage of `w_H` or
///   `R_batch`) and returns `Err(CoSnarkError::InvalidWitnessRelation)` BEFORE any commitment or
///   sumcheck round is emitted.
fn run_pre_opening_witness_check(
    stmt: &CoPrefixStatement,
    net: &PairwiseMacNetwork,
    seat_data_shares: &[Vec<u64>],
    rngs: &mut [SeatRng],
    tamper: TamperSpec,
    telemetry: Option<&mut CoSnarkTelemetry>,
) -> Result<(), CoSnarkError> {
    let n = net.n;
    // Authenticate only the touched witness slots so pre-check scales linearly in constraint size.
    let mut auth_cache = std::collections::BTreeMap::<usize, AuthBinExt>::new();
    let mut get_auth = |slot: usize, rngs: &mut [SeatRng]| -> AuthBinExt {
        auth_cache
            .entry(slot)
            .or_insert_with(|| {
                let shares: Vec<GF2_64> = (0..n).map(|i| GF2_64(seat_data_shares[i][slot])).collect();
                net.authenticate_gf64(&shares, rngs)
            })
            .clone()
    };

    let mut residuals: Vec<AuthBinExt> = Vec::new();

    // 1. Linear constraint residuals: `sum coeff * [w[idx]] ^ target == 0`.
    for lc in &stmt.linear_constraints {
        let mut acc = net.zero();
        for &(table_idx, coeff) in &lc.terms {
            let slot = table_idx_to_data_slot(&stmt.plan, table_idx)?;
            let w_auth = get_auth(slot, rngs);
            acc.add_assign(&w_auth.scale(coeff));
        }
        residuals.push(net.add_public(&acc, lc.target));
    }

    // 2. Quadratic gate residuals over witness half `0..data_triples`: `[A[x]] * [B[x]] ^ [C[x]] == 0`.
    if let Some(qb) = &stmt.quad_block {
        for x in 0..qb.data_triples() {
            let sa = table_idx_to_data_slot(&stmt.plan, qb.a_word_offset + x)?;
            let sb = table_idx_to_data_slot(&stmt.plan, qb.b_word_offset + x)?;
            let sc = table_idx_to_data_slot(&stmt.plan, qb.c_word_offset + x)?;
            let a_auth = get_auth(sa, rngs);
            let b_auth = get_auth(sb, rngs);
            let c_auth = get_auth(sc, rngs);
            let prod = net.mul_beaver(&a_auth, &b_auth, rngs, None, None)?;
            residuals.push(prod.add(&c_auth));
        }
    }

    // 3. Coin-toss batching challenge `chi` (commit-then-reveal) and form `[R_batch] = sum chi^k [r_k]`.
    let coin_fault = match tamper {
        TamperSpec::CoinCommitReveal { culprit } => Some(culprit),
        _ => None,
    };
    let chi = net.coin_toss_ext(rngs, coin_fault)?;
    let mut r_batch = net.zero();
    let mut chi_pow = BinExt::ONE;
    for res in &residuals {
        r_batch.add_assign(&res.scale(chi_pow));
        chi_pow *= chi;
    }

    // 4. Mask `[R_batch]` with jointly sampled certified-nonzero `[lambda]` (`XOR_i lambda_i != 0`)
    //    so invalid witnesses open only a uniform nonzero scalar `Z_check = lambda * R_batch`.
    let lambda_auth = net.sample_joint_nonzero_lambda(rngs)?;
    let (pre_sf, pre_mf) = match tamper {
        TamperSpec::PreCheckShare { culprit, delta } => (Some((culprit, delta)), None),
        TamperSpec::PreCheckMac { culprit, delta } => (None, Some((culprit, delta))),
        _ => (None, None),
    };
    let z_auth = net.mul_beaver(&lambda_auth, &r_batch, rngs, None, None)?;
    let z_open = net.open_and_verify(&z_auth, pre_sf, pre_mf)?;
    if let Some(tel) = telemetry {
        tel.precheck_z_value = Some(z_open);
    }
    if z_open != BinExt::ZERO {
        return Err(CoSnarkError::InvalidWitnessRelation);
    }
    Ok(())
}

/// Collaborative per-round IT-MAC-authenticated `Char2Mask` degree-3 zero-check sumcheck for
/// `sum_{x in {0,1}^k} eq(tau, x) * (A(x) * B(x) ^ C(x)) == 0`.
#[allow(clippy::too_many_arguments)]
fn prove_co_quad_sumcheck(
    net: &PairwiseMacNetwork,
    tau: &[BinExt],
    a_shares: &[Vec<GF2_64>],
    b_shares: &[Vec<GF2_64>],
    c_shares: &[Vec<GF2_64>],
    seat_masks: &[Char2Mask],
    rngs: &mut [SeatRng],
    tamper: TamperSpec,
    mut telemetry: Option<&mut CoSnarkTelemetry>,
    t: &mut BinTranscript,
) -> Result<(CoQuadSumcheckProof, Vec<BinExt>), CoSnarkError> {
    let n = net.n;
    let k = tau.len();
    let claim = BinExt::ZERO;

    // Authenticate per-seat mask hypercube sums `G_i` and open `G = XOR_i G_i` under IT-MACs.
    let g_shares: Vec<BinExt> = seat_masks.iter().map(|m| m.hypercube_sum()).collect();
    let g_auth = net.authenticate(g_shares, rngs);
    let mask_sum = net.open_and_verify(&g_auth, None, None)?;

    t.absorb_ext(b"zk-sumcheck/claim", &[claim]);
    t.absorb_ext(b"zk-sumcheck/mask-sum", &[mask_sum]);
    let rho = t.challenge_ext();

    let mut mp_seats: Vec<MaskedProver<'_>> = seat_masks
        .iter()
        .map(|m| MaskedProver::new(m, rho))
        .collect();

    let mut a_cur = AuthVec::authenticate_gf64_rows(net, a_shares, rngs);
    let mut b_cur = AuthVec::authenticate_gf64_rows(net, b_shares, rngs);
    let mut c_cur = AuthVec::authenticate_gf64_rows(net, c_shares, rngs);
    let mut eq_cur = eq_table(tau);

    let mut rounds = Vec::with_capacity(k);
    let mut point = Vec::with_capacity(k);

    for round in 0..k {
        let half = eq_cur.len() / 2;
        // Evaluate degree-3 round polynomial `s_round(node)` at nodes `{0, 1, 2, 3}`:
        // `sum_{u in 0..half} eq(node, u) * (A(node, u) * B(node, u) ^ C(node, u)) ^ rho * g_round(node)`.
        let mut node_auth = [net.zero(), net.zero(), net.zero(), net.zero()];
        for u in 0..half {
            let e0 = eq_cur[2 * u];
            let e1 = eq_cur[2 * u + 1];
            let a0 = a_cur.get(2 * u);
            let a1 = a_cur.get(2 * u + 1);
            let b0 = b_cur.get(2 * u);
            let b1 = b_cur.get(2 * u + 1);
            let c0 = c_cur.get(2 * u);
            let c1 = c_cur.get(2 * u + 1);

            // Compute authenticated `a0*b0`, `a1*b1`, and `(a0^a1)*(b0^b1)` (3 Beaver muls per pair!).
            let p0 = net.mul_beaver(&a0, &b0, rngs, None, None)?;
            let p1 = net.mul_beaver(&a1, &b1, rngs, None, None)?;
            let a_diff = a0.add(&a1);
            let b_diff = b0.add(&b1);
            let p_diff = net.mul_beaver(&a_diff, &b_diff, rngs, None, None)?;
            // `ab(x) = p0 ^ x * (p0 ^ p1 ^ p_diff) ^ x^2 * p_diff` (char 2).
            let ab_lin = p0.add(&p1).add(&p_diff);
            let c_diff = c0.add(&c1);
            let e_diff = e0 ^ e1;

            for node_idx in 0..4usize {
                let x = BinExt::domain_node(node_idx as u64);
                let ex = e0 ^ (x * e_diff);
                let cx = c0.add(&c_diff.scale(x));
                let abx = p0.add(&ab_lin.scale(x)).add(&p_diff.scale(x * x));
                let term = abx.add(&cx).scale(ex);
                node_auth[node_idx].add_assign(&term);
            }
        }

        // Add each seat's authenticated `Char2Mask` round evaluation share `rho * g_round_i(node)`.
        let seat_mask_evals: Vec<Vec<BinExt>> = mp_seats.iter().map(|mp| mp.round_evals()).collect();
        for node_idx in 0..4usize {
            let m_shares: Vec<BinExt> = (0..n).map(|i| seat_mask_evals[i][node_idx]).collect();
            let m_auth = net.authenticate(m_shares, rngs);
            node_auth[node_idx].add_assign(&m_auth);
        }

        // Per-round pairwise `BinExt` IT-MAC verification BEFORE absorbing or drawing `r_k`!
        let (sf, mf) = match tamper {
            TamperSpec::QuadSumcheckRoundShare { round: r, culprit, delta } if r == round => {
                (Some((culprit, delta)), None)
            }
            TamperSpec::QuadSumcheckRoundMac { round: r, culprit, delta } if r == round => {
                (None, Some((culprit, delta)))
            }
            _ => (None, None),
        };
        let mut full = Vec::with_capacity(4);
        for (node_idx, na) in node_auth.iter().enumerate() {
            let (node_sf, node_mf) = if node_idx == 0 { (sf, mf) } else { (None, None) };
            full.push(net.open_and_verify(na, node_sf, node_mf)?);
        }
        let msg = encode_round_evals(&full);
        t.absorb_ext(b"cozoda/quad", &msg);
        if let Some(tel) = telemetry.as_deref_mut() {
            tel.emitted_quad_rounds += 1;
        }
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);

        a_cur = a_cur.fold_var0(r);
        b_cur = b_cur.fold_var0(r);
        c_cur = c_cur.fold_var0(r);
        eq_cur = fold(&eq_cur, r);
        for mp in &mut mp_seats {
            mp.bind(r);
        }
    }

    // Open final `(a_eval, b_eval, c_eval)` and `mask_evals` under pairwise `BinExt` IT-MAC checks.
    let a_eval = net.open_and_verify(&a_cur.get(0), None, None)?;
    let b_eval = net.open_and_verify(&b_cur.get(0), None, None)?;
    let c_eval = net.open_and_verify(&c_cur.get(0), None, None)?;

    let seat_e: Vec<Vec<BinExt>> = mp_seats.into_iter().map(|mp| mp.into_evals()).collect();
    let mut mask_evals = Vec::with_capacity(k);
    for r_idx in 0..k {
        let shares: Vec<BinExt> = (0..n).map(|i| seat_e[i][r_idx]).collect();
        let e_auth = net.authenticate(shares, rngs);
        mask_evals.push(net.open_and_verify(&e_auth, None, None)?);
    }
    t.absorb_ext(b"zk-sumcheck/mask-evals", &mask_evals);

    Ok((
        CoQuadSumcheckProof {
            sumcheck: ZkSumcheckProof { mask_sum, rounds, mask_evals },
            a_eval,
            b_eval,
            c_eval,
        },
        point,
    ))
}

/// Production collaborative prover for `CoPrefixBinPcs` (`Qrom128`, general `(t, N)` up to
/// dishonest majority `t = N - 1`, drawing fresh OS CSPRNG entropy `/dev/urandom` per seat).
///
/// * `seat_data_shares`: `N` additive binary witness shares, each of length
///   `stmt.plan.live_data_words()` (`live_data_rows * row_words`). Words at pad indices
///   (`y < 2^pad_bits`) are overwritten with fresh OS CSPRNG pads per seat; if `stmt.quad_block`
///   is set, its upper blinding half and `Char2Mask` region are populated with fresh OS CSPRNG
///   blinding triples and mask shares per seat.
pub fn prove_co_prefix_binpcs(
    cfg: CoProverConfig,
    stmt: &CoPrefixStatement,
    seat_data_shares: &[Vec<u64>],
    t: &mut BinTranscript,
) -> Result<(CoPrefixCommitment, CoPrefixProof), CoSnarkError> {
    let mut rngs = Vec::with_capacity(cfg.n_parties);
    for _ in 0..cfg.n_parties {
        rngs.push(SeatRng::from_os()?);
    }
    let verifiers: Vec<usize> = (0..cfg.n_parties).collect();
    prove_co_prefix_binpcs_inner(cfg, stmt, seat_data_shares, &mut rngs, verifiers, TamperSpec::None, None, t)
}

/// Fault-injection & telemetry entry point strictly for active-security and zero-leakage tests.
#[allow(clippy::too_many_arguments)]
pub fn prove_co_prefix_binpcs_with_fault_injection_for_testing(
    cfg: CoProverConfig,
    stmt: &CoPrefixStatement,
    seat_data_shares: &[Vec<u64>],
    rngs: &mut [SeatRng],
    honest_verifiers: Vec<usize>,
    tamper: TamperSpec,
    telemetry: Option<&mut CoSnarkTelemetry>,
    t: &mut BinTranscript,
) -> Result<(CoPrefixCommitment, CoPrefixProof), CoSnarkError> {
    prove_co_prefix_binpcs_inner(cfg, stmt, seat_data_shares, rngs, honest_verifiers, tamper, telemetry, t)
}

#[allow(clippy::too_many_arguments)]
fn prove_co_prefix_binpcs_inner(
    cfg: CoProverConfig,
    stmt: &CoPrefixStatement,
    seat_data_shares: &[Vec<u64>],
    rngs: &mut [SeatRng],
    honest_verifiers: Vec<usize>,
    tamper: TamperSpec,
    mut telemetry: Option<&mut CoSnarkTelemetry>,
    t: &mut BinTranscript,
) -> Result<(CoPrefixCommitment, CoPrefixProof), CoSnarkError> {
    stmt.validate()?;
    if cfg.n_parties != stmt.n_parties
        || seat_data_shares.len() != cfg.n_parties
        || rngs.len() != cfg.n_parties
        || honest_verifiers.is_empty()
        || honest_verifiers.iter().any(|&v| v >= cfg.n_parties)
    {
        return Err(CoSnarkError::Shape);
    }
    let live_words = stmt.plan.live_data_words();
    if seat_data_shares.iter().any(|s| s.len() != live_words) {
        return Err(CoSnarkError::Shape);
    }

    let n = cfg.n_parties;
    let plan = &stmt.plan;
    let net = PairwiseMacNetwork::new(n, rngs, honest_verifiers);

    // --------------------------------------------------------------------------------------------
    // Phase 0 (MANDATORY ePrint 2025/1026 GATE): Pre-opening witness-relation consistency check
    // under pairwise 320-bit BinExt IT-MACs BEFORE emitting any commitment or sumcheck round!
    // --------------------------------------------------------------------------------------------
    run_pre_opening_witness_check(
        stmt,
        &net,
        seat_data_shares,
        rngs,
        tamper,
        telemetry.as_deref_mut(),
    )?;

    // --------------------------------------------------------------------------------------------
    // Phase 1: Prepare per-seat padded witness shares (blinding triples + Char2Mask if quadratic
    // block is present) and commit each seat's hiding PrefixBinPcs root locally.
    // --------------------------------------------------------------------------------------------
    let mut seat_words: Vec<Vec<u64>> = seat_data_shares.to_vec();
    let mut seat_masks: Vec<Char2Mask> = Vec::new();
    let mut quad_a_shares: Vec<Vec<GF2_64>> = Vec::new();
    let mut quad_b_shares: Vec<Vec<GF2_64>> = Vec::new();
    let mut quad_c_shares: Vec<Vec<GF2_64>> = Vec::new();

    if let Some(qb) = &stmt.quad_block {
        let half = qb.data_triples();
        let full = qb.full_len();
        // Populate upper half `half..full` with fresh collaborative OS CSPRNG blinding triples
        // `(A_rnd, B_rnd, C_rnd = A_rnd * B_rnd)` so `(a_eval, b_eval, c_eval)` leaks zero!
        for x in half..full {
            let (a_s, b_s, c_s) = net.beaver_triple_gf64(rngs);
            let sa = table_idx_to_data_slot(plan, qb.a_word_offset + x)?;
            let sb = table_idx_to_data_slot(plan, qb.b_word_offset + x)?;
            let sc = table_idx_to_data_slot(plan, qb.c_word_offset + x)?;
            for i in 0..n {
                seat_words[i][sa] = a_s[i].0;
                seat_words[i][sb] = b_s[i].0;
                seat_words[i][sc] = c_s[i].0;
            }
        }
        // Sample each seat's fresh `Char2Mask` (degree 3) and embed its `5`-limb coefficients into
        // the seat's reserved `mask_word_offset` data words.
        let degrees = vec![3usize; qb.log_len];
        for i in 0..n {
            let mask = Char2Mask::random(&degrees, || rngs[i].next_ext());
            for (k, poly) in mask.polys.iter().enumerate() {
                for (d, coeff) in poly.iter().enumerate() {
                    let base_tbl = qb.mask_word_offset + (4 * k + d) * 5;
                    for l in 0..5usize {
                        let slot = table_idx_to_data_slot(plan, base_tbl + l)?;
                        seat_words[i][slot] = coeff.0[l].0;
                    }
                }
            }
            seat_masks.push(mask);
        }
        // Extract `(A, B, C)` full slices (`0..full`) per seat for collaborative quadratic sumcheck.
        for i in 0..n {
            let mut a_v = Vec::with_capacity(full);
            let mut b_v = Vec::with_capacity(full);
            let mut c_v = Vec::with_capacity(full);
            for x in 0..full {
                a_v.push(GF2_64(seat_words[i][table_idx_to_data_slot(plan, qb.a_word_offset + x)?]));
                b_v.push(GF2_64(seat_words[i][table_idx_to_data_slot(plan, qb.b_word_offset + x)?]));
                c_v.push(GF2_64(seat_words[i][table_idx_to_data_slot(plan, qb.c_word_offset + x)?]));
            }
            quad_a_shares.push(a_v);
            quad_b_shares.push(b_v);
            quad_c_shares.push(c_v);
        }
    }

    // Straightline hiding collaborative opening (`0` Gaussian elimination, `0` retries!).
    let mut t_run = t.clone();
    let mut seat_roots = Vec::with_capacity(n);
    let mut seat_states: Vec<PrefixProverState> = Vec::with_capacity(n);
    for i in 0..n {
        let (com_i, st_i) = commit_prefix_hiding(plan, &seat_words[i], || rngs[i].next_u64())?;
        if !st_i.has_cpu_stage0_state() {
            return Err(CoSnarkError::UnsupportedAcceleratedState);
        }
        seat_roots.push(com_i.root);
        seat_states.push(st_i);
    }
    let commitment = CoPrefixCommitment { seat_roots };
    if let Some(tel) = telemetry.as_deref_mut() {
        tel.emitted_commitments += 1;
    }
    bind_co_prefix_header(stmt, &commitment, &mut t_run)?;

    // ----------------------------------------------------------------------------------------
    // Phase 2: Optional per-round authenticated quadratic zero-check sumcheck.
    // ----------------------------------------------------------------------------------------
    let (quad_proof, quad_point) = if let Some(qb) = &stmt.quad_block {
        let tau: Vec<BinExt> = (0..qb.log_len).map(|_| t_run.challenge_ext()).collect();
        let (qp, pt) = prove_co_quad_sumcheck(
            &net,
            &tau,
            &quad_a_shares,
            &quad_b_shares,
            &quad_c_shares,
            &seat_masks,
            rngs,
            tamper,
            telemetry.as_deref_mut(),
            &mut t_run,
        )?;
        (Some(qp), Some(pt))
    } else {
        (None, None)
    };

    // ----------------------------------------------------------------------------------------
    // Phase 3: Batch all data-word constraints + draw hiding anchor point + open Split-Root
    // PrefixBinPcs straightline with per-round pairwise IT-MAC checks!
    // ----------------------------------------------------------------------------------------
    let gamma = t_run.challenge_ext();
    let word_claim = build_batched_word_claim(
        stmt,
        gamma,
        match (&stmt.quad_block, &quad_proof, &quad_point) {
            (Some(qb), Some(qp), Some(pt)) => {
                Some((qb, pt.as_slice(), qp.a_eval, qp.b_eval, qp.c_eval, qp.sumcheck.mask_evals.as_slice()))
            }
            _ => None,
        },
    )?;

    let anchor_point: Vec<BinExt> = (0..plan.params().bit_vars).map(|_| t_run.challenge_ext()).collect();
    let m = plan.row_word_vars();
    let f0 = plan.f0();
    let rw = plan.row_words();
    let total_rows = plan.total_rows();
    let l_active = plan.active_row_count();

    // Sample joint straightline hiding blind by XORing fresh words across all `N` seat CSPRNGs.
    let mut blind = HidingBlindProver::sample(plan, 1, &mut || {
        rngs.iter_mut().fold(0u64, |acc, r| acc ^ r.next_u64())
    });

    // Compute per-seat `lane_evals` at `anchor_point` and authenticate all 64 lanes + `anchor_value`.
    let seat_lanes: Vec<[BinExt; 64]> = seat_states
        .iter()
        .map(|st| prefix_lane_evals(plan, st.row_coeffs(), &anchor_point[6..6 + m], &anchor_point[6 + m..]))
        .collect();
    let eq_lo = eq_table(&anchor_point[..6]);
    let mut combined_lanes = [BinExt::ZERO; 64];
    for lane in 0..64usize {
        let shares: Vec<BinExt> = (0..n).map(|i| seat_lanes[i][lane]).collect();
        let lane_auth = net.authenticate(shares, rngs);
        let (sf, mf) = match tamper {
            TamperSpec::LaneEvalShare { culprit, lane: tl, delta } if tl == lane => {
                (Some((culprit, delta)), None)
            }
            TamperSpec::LaneEvalMac { culprit, lane: tl, delta } if tl == lane => {
                (None, Some((culprit, delta)))
            }
            _ => (None, None),
        };
        combined_lanes[lane] = net.open_and_verify(&lane_auth, sf, mf)?;
    }
    let anchor_value = combined_lanes
        .iter()
        .zip(&eq_lo)
        .fold(BinExt::ZERO, |acc, (&su, &eu)| acc ^ (su * eu));

    let claims = vec![(anchor_point.clone(), anchor_value)];
    bind_co_prefix_pcs_stage(plan, &anchor_point, anchor_value, word_claim.as_ref(), &mut t_run)?;

    let lane_mask = blind.lane_mask(0);
    let mut blinded_lanes = combined_lanes;
    for (dst, &m_u) in blinded_lanes.iter_mut().zip(&lane_mask) {
        *dst ^= m_u;
    }
    blind.absorb_blinded_lanes(&claims, &[blinded_lanes], &mut t_run);
    if let Some(tel) = telemetry.as_deref_mut() {
        tel.emitted_lane_evals += 1;
    }
    let lane_evals = vec![blinded_lanes];

    let eta = t_run.challenge_ext();
    let alpha = t_run.challenge_ext();
    let pows = powers_alpha(alpha);
    let phi = PhiLut::new(&pows);
    let eta_pows = vec![BinExt::ONE];
    let cur_eta = eta;

    let mut sigma = BinExt::ZERO;
    for (k, &pk) in pows.iter().enumerate() {
        let mut ck = 0u64;
        for (u, &su) in blinded_lanes.iter().enumerate() {
            ck |= su.bit(k) << u;
        }
        sigma ^= pk.mul_gf64(GF2_64(ck));
    }
    if let Some(wc) = &word_claim {
        sigma ^= cur_eta * wc.value;
    }

    // Authenticate every active row's `row_coeffs` under pairwise `BinExt` IT-MACs so ALL
    // Stage-0 fold rounds and the Stage-1 hand-off inherit exact linear IT-MACs!
    let mut w_rows = build_stage0_weights(
        plan,
        &claims,
        &eta_pows,
        &phi,
        word_claim.as_ref().map(|wc| (wc, cur_eta)),
    );
    let mut row_slot: Vec<Option<usize>> = vec![None; total_rows];
    for (r_idx, &u) in plan.active_rows().iter().enumerate() {
        row_slot[u] = Some(r_idx);
    }
    let mut p_auth_rows: Vec<Option<AuthVec>> = (0..total_rows)
        .map(|u| {
            row_slot[u].map(|r_idx| {
                let per_seat: Vec<_> = seat_states.iter().map(|st| st.row_coeffs()[r_idx].as_slice()).collect();
                AuthVec::authenticate_gf64_rows(&net, &per_seat, rngs)
            })
        })
        .collect();

    // Collaborative Stage-0 row-binding sumcheck (`f0` rounds) with per-round pairwise IT-MAC checks!
    let mut claim = sigma;
    let mut stage0_sumcheck = Vec::with_capacity(f0);
    let mut r_row = Vec::with_capacity(f0);

    for round in 0..f0 {
        let pairs = 1usize << (f0 - 1 - round);
        let mut c0_auth = net.zero();
        let mut c2_auth = net.zero();
        for u in 0..pairs {
            let w0 = &w_rows[2 * u];
            let w1 = &w_rows[2 * u + 1];
            match (&p_auth_rows[2 * u], &p_auth_rows[2 * u + 1]) {
                (None, None) => {}
                (Some(p0), Some(p1)) => {
                    let dst = c0_auth.cells_mut().zip(c2_auth.cells_mut());
                    for ((a, b), (lo, hi)) in p0.planes().zip(p1.planes()).zip(dst) {
                        if !a.is_empty() {
                            let [x, y] = crate::ext::pair_dot_diff(a, b, w0, w1);
                            *lo ^= x;
                            *hi ^= y;
                        }
                    }
                }
                (Some(p), None) | (None, Some(p)) => {
                    if p_auth_rows[2 * u].is_some() {
                        c0_auth.add_assign(&p.dot_public(w0));
                    }
                    let wd: Vec<_> = w0.iter().zip(w1).map(|(&a, &b)| a ^ b).collect();
                    c2_auth.add_assign(&p.dot_public(&wd));
                }
            }
        }

        let (sf, mf) = match tamper {
            TamperSpec::Stage0FoldRoundShare { round: tr, culprit, delta } if tr == round => {
                (Some((culprit, delta)), None)
            }
            TamperSpec::Stage0FoldRoundMac { round: tr, culprit, delta } if tr == round => {
                (None, Some((culprit, delta)))
            }
            _ => (None, None),
        };
        let c0 = net.open_and_verify(&c0_auth, sf, mf)?;
        let c2 = net.open_and_verify(&c2_auth, None, None)?;

        let [mu0, mu2] = blind.stage0_round_mask(round, &r_row);
        let msg = [c0 ^ mu0, c2 ^ mu2];
        stage0_sumcheck.push(msg);
        // Match `pcs.rs::sumcheck_challenge` bit-for-bit.
        let c1 = claim ^ msg[1];
        t_run.absorb_ext(b"binpcs/sumcheck", &msg);
        if let Some(tel) = telemetry.as_deref_mut() {
            tel.emitted_stage0_rounds += 1;
        }
        let r = t_run.challenge_ext();
        claim = msg[0] ^ (r * (c1 ^ (r * msg[1])));
        r_row.push(r);

        let mut next_p = Vec::with_capacity(pairs);
        let mut next_w = Vec::with_capacity(pairs);
        for u in 0..pairs {
            next_p.push(AuthVec::fold_pair(
                p_auth_rows[2 * u].as_ref(),
                p_auth_rows[2 * u + 1].as_ref(),
                r,
                n,
                rw,
            ));
            let w0 = &w_rows[2 * u];
            let w1 = &w_rows[2 * u + 1];
            let mut out_w = vec![BinExt::ZERO; rw];
            crate::ext::fold_pair_slice(w0, w1, r, &mut out_w);
            next_w.push(out_w);
        }
        p_auth_rows = next_p;
        w_rows = next_w;
    }

    // Stage-1 hand-off: open the folded polynomial `p_cur = XOR_i p_cur_i` with pairwise IT-MAC
    // verification on every coefficient before applying straightline Diamond masking!
    let p_final_auth = p_auth_rows
        .pop()
        .flatten()
        .unwrap_or_else(|| AuthVec::zero(n, rw));
    let w_table = w_rows.pop().expect("single folded weight row");

    let mut p_cur = Vec::with_capacity(rw);
    for col in 0..rw {
        let (sf, mf) = match tamper {
            TamperSpec::Stage1HandOffShare { culprit, delta } if col == 0 => {
                (Some((culprit, delta)), None)
            }
            _ => (None, None),
        };
        p_cur.push(net.open_and_verify(&p_final_auth.get(col), sf, mf)?);
    }
    if let Some(tel) = telemetry.as_deref_mut() {
        tel.emitted_stage1_handoffs += 1;
    }

    // Run straightline Diamond Stage-1..S-1 BaseFold + PoW + correlated queries!
    let mut seat_base_fibers: Vec<Vec<GF2_64>> = (0..n).map(|_| Vec::new()).collect();
    let mut seat_siblings: Vec<Vec<BinDigest>> = (0..n).map(|_| Vec::new()).collect();
    let (inner, coins) = blind.finish_stage1(
        plan,
        eta,
        alpha,
        &eta_pows,
        &pows,
        lane_evals,
        stage0_sumcheck,
        r_row,
        claim,
        p_cur,
        w_table,
        |q, out| {
            let mut combined = vec![GF2_64::ZERO; l_active];
            for (i, st) in seat_states.iter().enumerate() {
                let f = st.stage0_fiber(q);
                seat_base_fibers[i].extend_from_slice(f);
                for (dst, &src) in combined.iter_mut().zip(f) {
                    *dst ^= src;
                }
            }
            out.extend_from_slice(&combined);
        },
        |queries| {
            for (i, st) in seat_states.iter().enumerate() {
                seat_siblings[i] = st.open_stage0_siblings(queries);
            }
            Vec::new()
        },
        &mut t_run,
    )?;
    let seat_stage0: Vec<CoPrefixSeatStage0> = seat_base_fibers
        .into_iter()
        .zip(seat_siblings)
        .map(|(base_fibers, siblings)| CoPrefixSeatStage0 { base_fibers, siblings })
        .collect();
    if let Some(tel) = telemetry.as_deref_mut() {
        tel.emitted_fibers += coins.queries.len();
    }

    *t = t_run;
    Ok((
        commitment,
        CoPrefixProof {
            anchor_value,
            quad_sumcheck: quad_proof,
            inner,
            seat_stage0,
        },
    ))
}

/// Stateless single public verifier for [`CoPrefixProof`] (`0`-of-`N` `Qrom128` soundness).
///
/// Requires zero shares, zero MAC keys, and zero secret state. Verifies:
/// 1. Canonical `Qrom128` hiding `PrefixBinPcs` plan & statement binding,
/// 2. Collaborative quadratic zero-check sumcheck (`zk_sumcheck::verify` + final evaluation gate),
/// 3. All `N` Stage-0 seat Merkle trees against `commitment.seat_roots[0..N]` and exact XOR
///    recombination of Stage-0 fibers,
/// 4. Complete single-source `Qrom128` Stage-1..S-1 BaseFold verification via `verify_prefix_core`.
pub fn verify_co_prefix_binpcs(
    stmt: &CoPrefixStatement,
    com: &CoPrefixCommitment,
    proof: &CoPrefixProof,
    t: &mut BinTranscript,
) -> Result<(), CoSnarkError> {
    stmt.validate()?;
    let n = stmt.n_parties;
    if com.seat_roots.len() != n || proof.seat_stage0.len() != n {
        return Err(CoSnarkError::Shape);
    }

    bind_co_prefix_header(stmt, com, t)?;

    // 1. Verify optional quadratic zero-check sumcheck.
    let quad_binding = match (&stmt.quad_block, &proof.quad_sumcheck) {
        (Some(qb), Some(qp)) => {
            let tau: Vec<BinExt> = (0..qb.log_len).map(|_| t.challenge_ext()).collect();
            let degrees = vec![3usize; qb.log_len];
            let (r_sc, f_final, mask_q) =
                zk_sumcheck::verify(BinExt::ZERO, &qp.sumcheck, &degrees, b"cozoda/quad", t)
                    .ok_or(CoSnarkError::SumcheckVerification)?;
            let expected_final = eq_eval(&tau, &r_sc) * ((qp.a_eval * qp.b_eval) ^ qp.c_eval);
            if f_final != expected_final {
                return Err(CoSnarkError::SumcheckVerification);
            }
            Some((qb, r_sc, qp.a_eval, qp.b_eval, qp.c_eval, mask_q.evals))
        }
        (None, None) => None,
        _ => return Err(CoSnarkError::Shape),
    };

    // 2. Reconstruct the exact batched `WordClaim` and hiding anchor claim.
    let gamma = t.challenge_ext();
    let word_claim = build_batched_word_claim(
        stmt,
        gamma,
        quad_binding
            .as_ref()
            .map(|(qb, r, a, b, c, me)| (*qb, r.as_slice(), *a, *b, *c, me.as_slice())),
    )?;

    let plan = &stmt.plan;
    let anchor_point: Vec<BinExt> = (0..plan.params().bit_vars).map(|_| t.challenge_ext()).collect();
    bind_co_prefix_pcs_stage(plan, &anchor_point, proof.anchor_value, word_claim.as_ref(), t)?;

    let claims = vec![(anchor_point, proof.anchor_value)];
    let l_active = plan.active_row_count();
    let d_row = plan.row_code_bits();

    // 3. Verify all `N` seat Stage-0 Merkle trees + XOR-combine fibers + run single-source
    //    `Qrom128` Stage-1..S-1 `PrefixBinPcs` BaseFold verifier!
    verify_prefix_core(
        plan,
        &claims,
        word_claim.as_ref(),
        &proof.inner,
        t,
        |queries, eq_active, op0| {
            if op0.base_fibers.len() != queries.len() * l_active || !op0.ext_fibers.is_empty() {
                return Err(BinPcsError::Shape);
            }
            let mut combined = vec![GF2_64::ZERO; queries.len() * l_active];
            for (seat_idx, seat_op) in proof.seat_stage0.iter().enumerate() {
                if seat_op.base_fibers.len() != queries.len() * l_active {
                    return Err(BinPcsError::Shape);
                }
                let leaf_digests: Vec<(usize, BinDigest)> = queries
                    .iter()
                    .zip(seat_op.base_fibers.chunks_exact(l_active))
                    .map(|(&q, f)| (q, hash_leaf_gf64(0, q as u64, f)))
                    .collect();
                if bin_root_from_opening(0, d_row, &leaf_digests, &seat_op.siblings).as_ref()
                    != Some(&com.seat_roots[seat_idx])
                {
                    return Err(BinPcsError::Merkle { tree: 0 });
                }
                for (dst, &src) in combined.iter_mut().zip(&seat_op.base_fibers) {
                    *dst ^= src;
                }
            }
            if combined != op0.base_fibers {
                return Err(BinPcsError::Merkle { tree: 0 });
            }
            Ok(combined
                .chunks_exact(l_active)
                .map(|f| dot_gf64(eq_active, f))
                .collect())
        },
    )?;

    Ok(())
}

// ================================================================================================
// Protocol 2: CoZoda (Malicious (t, N) Collaborative Tensor ZODA Qrom128 Prover & Verifier)
// ================================================================================================

/// Split-root Tensor ZODA commitment across `N` seats (`N * 144 B`, plus optional 5-limb
/// `BinExt` blinding mask commitments when `hiding_shape` is active).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoZodaCommitment {
    pub seat_commitments: Vec<ZodaCommitment>,
    pub hiding_mask_commitments: Option<Vec<[ZodaCommitment; 5]>>,
}

/// Optional hiding-margin specification for `t`-ZK Tensor ZODA matrices (`hiding_rows >= sample_rows + 5`
/// and `hiding_cols >= sample_cols + 5` guarantee uniform opened rows, columns, and partial projections).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoZodaHidingShape {
    pub data_rows: usize,
    pub data_cols: usize,
    pub hiding_rows: usize,
    pub hiding_cols: usize,
}

impl CoZodaHidingShape {
    /// Validate exact dimensions and hiding margin against `plan.sample_rows` / `plan.sample_cols`.
    pub fn validate(&self, plan: &TensorZodaPlan) -> Result<(), CoSnarkError> {
        if self.data_rows == 0
            || self.data_cols == 0
            || self.data_rows + self.hiding_rows != plan.rows()
            || self.data_cols + self.hiding_cols != plan.cols()
        {
            return Err(CoSnarkError::Shape);
        }
        if self.hiding_rows < plan.sample_rows + 5 || self.hiding_cols < plan.sample_cols + 5 {
            return Err(CoSnarkError::InsufficientHidingPadding);
        }
        Ok(())
    }
}

/// Canonical public witness statement proven by `CoZoda` and checked by [`verify_co_zoda`].
#[derive(Clone, Debug, PartialEq)]
pub struct CoZodaStatement {
    pub plan: TensorZodaPlan,
    pub n_parties: usize,
    pub r_row: Vec<BinExt>,
    pub r_col: Vec<BinExt>,
    /// Expected multilinear evaluation on the unmasked logical data submatrix
    /// (`0..data_rows x 0..data_cols` when `hiding_shape == Some(hs)`, or full matrix when `None`).
    pub expected_eval: BinExt,
    pub linear_constraints: Vec<LinearWordConstraint>,
    pub hiding_shape: Option<CoZodaHidingShape>,
}

impl CoZodaStatement {
    pub fn validate(&self) -> Result<(), CoSnarkError> {
        if self.plan != self.plan.canonical()? {
            return Err(ZodaError::Params.into());
        }
        if self.n_parties < 2 {
            return Err(CoSnarkError::InvalidPartyParams);
        }
        if self.r_row.len() != self.plan.row_vars || self.r_col.len() != self.plan.col_vars {
            return Err(ZodaError::PointLength.into());
        }
        let nr = self.plan.rows();
        let nc = self.plan.cols();
        let total_words = nr * nc;
        if let Some(hs) = self.hiding_shape {
            hs.validate(&self.plan)?;
        }
        for lc in &self.linear_constraints {
            for &(idx, _) in &lc.terms {
                if idx >= total_words {
                    return Err(CoSnarkError::Shape);
                }
                if let Some(hs) = self.hiding_shape {
                    let r = idx / nc;
                    let c = idx % nc;
                    if r >= hs.data_rows || c >= hs.data_cols {
                        return Err(CoSnarkError::Shape);
                    }
                }
            }
        }
        Ok(())
    }
}

/// Per-limb Tensor ZODA opening for the 5-limb `BinExt` sumcheck blinder when `hiding_shape` is active.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoZodaMaskLimbOpening {
    pub y_r: Vec<BinExt>,
    pub w_r_prime: Vec<BinExt>,
    pub seat_x_rows: Vec<Vec<Vec<GF2_64>>>,
    pub seat_y_cols: Vec<Vec<Vec<GF2_64>>>,
    pub seat_siblings_x: Vec<Vec<BinDigest>>,
    pub seat_siblings_y: Vec<Vec<BinDigest>>,
    pub seat_siblings_z: Vec<Vec<BinDigest>>,
}

/// Collaborative Tensor ZODA opening proof (`Qrom128` / `Das128` / `Das80`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoZodaProof {
    pub relation_sumcheck_rounds: Vec<[BinExt; 2]>,
    pub hiding_mask_sum: Option<BinExt>,
    pub y_r: Vec<BinExt>,
    pub w_r_prime: Vec<BinExt>,
    pub seat_x_rows: Vec<Vec<Vec<GF2_64>>>,
    pub seat_y_cols: Vec<Vec<Vec<GF2_64>>>,
    pub seat_siblings_x: Vec<Vec<BinDigest>>,
    pub seat_siblings_y: Vec<Vec<BinDigest>>,
    pub seat_siblings_z: Vec<Vec<BinDigest>>,
    pub hiding_mask_openings: Option<Box<[CoZodaMaskLimbOpening; 5]>>,
    pub pow_nonce: u64,
}

impl CoZodaProof {
    /// Collapse the per-seat opened rows/columns into a standard [`ZodaSampleProof`] (exact match
    /// with [`crate::zoda::verify_zoda_mle`] when `N == 1`, or XOR-combined rows/cols for auditing).
    pub fn combined_sample_proof(&self) -> Option<ZodaSampleProof> {
        let n = self.seat_x_rows.len();
        if n == 0 || self.seat_y_cols.len() != n {
            return None;
        }
        for paths in [&self.seat_siblings_x, &self.seat_siblings_y, &self.seat_siblings_z] {
            if paths.len() != n || paths.iter().any(|path| path.len() != paths[0].len()) {
                return None;
            }
        }
        for (seats, width) in [(&self.seat_x_rows, self.w_r_prime.len()), (&self.seat_y_cols, self.y_r.len())] {
            if seats.iter().any(|samples| {
                samples.len() != seats[0].len() || samples.iter().any(|fiber| fiber.len() != width)
            }) {
                return None;
            }
        }
        let mut x_rows = self.seat_x_rows[0].clone();
        let mut y_cols = self.seat_y_cols[0].clone();
        for seat in 1..n {
            for (dst, src) in x_rows.iter_mut().zip(&self.seat_x_rows[seat]) {
                for (a, &b) in dst.iter_mut().zip(src) {
                    *a ^= b;
                }
            }
            for (dst, src) in y_cols.iter_mut().zip(&self.seat_y_cols[seat]) {
                for (a, &b) in dst.iter_mut().zip(src) {
                    *a ^= b;
                }
            }
        }
        Some(ZodaSampleProof {
            y_r: self.y_r.clone(),
            w_r_prime: self.w_r_prime.clone(),
            x_rows,
            y_cols,
            siblings_x: self.seat_siblings_x[0].clone(),
            siblings_y: self.seat_siblings_y[0].clone(),
            siblings_z: self.seat_siblings_z[0].clone(),
            pow_nonce: self.pow_nonce,
        })
    }
}

fn absorb_co_zoda_statement_and_header(
    stmt: &CoZodaStatement,
    com: &CoZodaCommitment,
    t: &mut BinTranscript,
) {
    let mut desc = vec![CO_ZODA_DESCRIPTOR_VERSION, stmt.n_parties as u64];
    desc.extend(stmt.plan.descriptor_words());
    t.absorb_words(b"cozod/plan", &desc);
    t.absorb_ext(b"cozod/r_col", &stmt.r_col);
    t.absorb_ext(b"cozod/r_row", &stmt.r_row);
    t.absorb_ext(b"cozod/expected_eval", &[stmt.expected_eval]);
    t.absorb_count(b"cozod/num_linear", stmt.linear_constraints.len());
    for lc in &stmt.linear_constraints {
        t.absorb_count(b"cozod/lc_len", lc.terms.len());
        let mut words = Vec::with_capacity(lc.terms.len() * 6);
        for &(idx, coeff) in &lc.terms {
            words.push(idx as u64);
            words.extend(coeff.0.iter().map(|c| c.0));
        }
        t.absorb_words(b"cozod/lc_terms", &words);
        t.absorb_ext(b"cozod/lc_target", &[lc.target]);
    }
    if let Some(hs) = stmt.hiding_shape {
        t.absorb_words(
            b"cozod/hiding",
            &[
                1,
                hs.data_rows as u64,
                hs.data_cols as u64,
                hs.hiding_rows as u64,
                hs.hiding_cols as u64,
            ],
        );
    } else {
        t.absorb_word(b"cozod/hiding", 0);
    }
    for c in &com.seat_commitments {
        t.absorb_digest(b"cozod/rt_x", &c.rt_x);
        t.absorb_digest(b"cozod/rt_y", &c.rt_y);
        t.absorb_digest(b"cozod/rt_z", &c.rt_z);
    }
    if let Some(ref mask_coms) = com.hiding_mask_commitments {
        for seat_mc in mask_coms {
            for mc in seat_mc {
                t.absorb_digest(b"cozod/mask_rt_x", &mc.rt_x);
                t.absorb_digest(b"cozod/mask_rt_y", &mc.rt_y);
                t.absorb_digest(b"cozod/mask_rt_z", &mc.rt_z);
            }
        }
    }
}

fn draw_unique_zoda_samples(count: usize, domain_bits: usize, t: &mut BinTranscript) -> Vec<usize> {
    let mut idxs: Vec<usize> = (0..count).map(|_| t.challenge_index(domain_bits)).collect();
    idxs.sort_unstable();
    idxs.dedup();
    idxs
}

/// Collaborative Tensor ZODA prover over additive `GF2_64` matrix shares `XOR_i X_i = X` (`Qrom128`
/// default), enforcing `ePrint 2025/1026` pre-opening witness verification (`X~(r_row, r_col) ==
/// expected_eval` + optional linear constraints) and per-seat `BinExt` IT-MAC checks on `y_r` and
/// `w_r_prime` with `IdentifiableAbort { culprit }`.
///
/// If `hiding_shape` is `Some(shape)`, enforces `shape.validate(plan)` (`hiding_rows >= sample_rows`
/// and `hiding_cols >= sample_cols`) and overwrites each seat's hiding rows and hiding columns
/// with fresh OS CSPRNG (`/dev/urandom`) words before committing.
#[allow(clippy::too_many_arguments)]
pub fn prove_co_zoda(
    cfg: CoProverConfig,
    plan: &TensorZodaPlan,
    seat_matrix_shares: &[Vec<u64>],
    r_row: &[BinExt],
    r_col: &[BinExt],
    expected_eval: BinExt,
    linear_constraints: &[LinearWordConstraint],
    hiding_shape: Option<CoZodaHidingShape>,
    t: &mut BinTranscript,
) -> Result<(CoZodaCommitment, CoZodaProof, BinExt), CoSnarkError> {
    let mut rngs = Vec::with_capacity(cfg.n_parties);
    for _ in 0..cfg.n_parties {
        rngs.push(SeatRng::from_os()?);
    }
    let verifiers: Vec<usize> = (0..cfg.n_parties).collect();
    prove_co_zoda_inner(
        cfg,
        plan,
        seat_matrix_shares,
        r_row,
        r_col,
        expected_eval,
        linear_constraints,
        hiding_shape,
        &mut rngs,
        verifiers,
        TamperSpec::None,
        None,
        t,
    )
}

/// Fault-injection & telemetry entry point for `CoZoda` tests.
#[allow(clippy::too_many_arguments)]
pub fn prove_co_zoda_with_fault_injection_for_testing(
    cfg: CoProverConfig,
    plan: &TensorZodaPlan,
    seat_matrix_shares: &[Vec<u64>],
    r_row: &[BinExt],
    r_col: &[BinExt],
    expected_eval: BinExt,
    linear_constraints: &[LinearWordConstraint],
    hiding_shape: Option<CoZodaHidingShape>,
    rngs: &mut [SeatRng],
    honest_verifiers: Vec<usize>,
    tamper: TamperSpec,
    telemetry: Option<&mut CoSnarkTelemetry>,
    t: &mut BinTranscript,
) -> Result<(CoZodaCommitment, CoZodaProof, BinExt), CoSnarkError> {
    prove_co_zoda_inner(
        cfg,
        plan,
        seat_matrix_shares,
        r_row,
        r_col,
        expected_eval,
        linear_constraints,
        hiding_shape,
        rngs,
        honest_verifiers,
        tamper,
        telemetry,
        t,
    )
}

#[allow(clippy::too_many_arguments)]
fn prove_co_zoda_inner(
    cfg: CoProverConfig,
    plan: &TensorZodaPlan,
    seat_matrix_shares: &[Vec<u64>],
    r_row: &[BinExt],
    r_col: &[BinExt],
    expected_eval: BinExt,
    linear_constraints: &[LinearWordConstraint],
    hiding_shape: Option<CoZodaHidingShape>,
    rngs: &mut [SeatRng],
    honest_verifiers: Vec<usize>,
    tamper: TamperSpec,
    mut telemetry: Option<&mut CoSnarkTelemetry>,
    t: &mut BinTranscript,
) -> Result<(CoZodaCommitment, CoZodaProof, BinExt), CoSnarkError> {
    let stmt = CoZodaStatement {
        plan: plan.clone(),
        n_parties: cfg.n_parties,
        r_row: r_row.to_vec(),
        r_col: r_col.to_vec(),
        expected_eval,
        linear_constraints: linear_constraints.to_vec(),
        hiding_shape,
    };
    stmt.validate()?;
    let n = cfg.n_parties;
    let nr = plan.rows();
    let nc = plan.cols();
    let total_words = nr * nc;
    if seat_matrix_shares.len() != n
        || rngs.len() != n
        || seat_matrix_shares.iter().any(|s| s.len() != total_words)
        || honest_verifiers.is_empty()
        || honest_verifiers.iter().any(|&v| v >= n)
    {
        return Err(CoSnarkError::Shape);
    }

    let net = PairwiseMacNetwork::new(n, rngs, honest_verifiers);

    // Prepare per-seat GF2_64 matrices (applying fresh OS CSPRNG hiding rows/cols when configured).
    let mut seat_mats: Vec<Vec<GF2_64>> = seat_matrix_shares
        .iter()
        .map(|s| s.iter().map(|&w| GF2_64(w)).collect())
        .collect();
    if let Some(hs) = hiding_shape {
        for i in 0..n {
            for r in 0..nr {
                for c in 0..nc {
                    if r >= hs.data_rows || c >= hs.data_cols {
                        seat_mats[i][r * nc + c] = rngs[i].next_gf64();
                    }
                }
            }
        }
    }

    let (data_rows, data_cols) = match hiding_shape {
        Some(hs) => (hs.data_rows, hs.data_cols),
        None => (nr, nc),
    };

    // --------------------------------------------------------------------------------------------
    // Phase 0 (MANDATORY ePrint 2025/1026 GATE): Pre-opening witness-relation check under pairwise
    // 320-bit BinExt IT-MACs BEFORE emitting any ZODA commitment or partial evaluation!
    // --------------------------------------------------------------------------------------------
    let mat_auth = AuthVec::authenticate_gf64_rows(&net, &seat_mats, rngs);
    let g_r = eq_table(r_col);
    let g_r_prime = eq_table(r_row);

    let mut residuals: Vec<AuthBinExt> = Vec::new();
    // 1. Check unmasked `X_data~(r_row, r_col) == expected_eval` ALWAYS (even under hiding!).
    let mut eval_weights = vec![BinExt::ZERO; total_words];
    for r in 0..data_rows {
        let er = g_r_prime[r];
        for c in 0..data_cols {
            eval_weights[r * nc + c] = er * g_r[c];
        }
    }
    let eval_auth = mat_auth.dot_public(&eval_weights);
    residuals.push(net.add_public(&eval_auth, expected_eval));

    // 2. Check all public linear constraints on witness words.
    for lc in linear_constraints {
        let mut acc = net.zero();
        for &(idx, coeff) in &lc.terms {
            acc.add_assign(&mat_auth.get(idx).scale(coeff));
        }
        residuals.push(net.add_public(&acc, lc.target));
    }

    let coin_fault = match tamper {
        TamperSpec::CoinCommitReveal { culprit } => Some(culprit),
        _ => None,
    };
    let chi = net.coin_toss_ext(rngs, coin_fault)?;
    let mut r_batch = net.zero();
    let mut chi_pow = BinExt::ONE;
    for res in &residuals {
        r_batch.add_assign(&res.scale(chi_pow));
        chi_pow *= chi;
    }
    let lambda_auth = net.sample_joint_nonzero_lambda(rngs)?;
    let (pre_sf, pre_mf) = match tamper {
        TamperSpec::PreCheckShare { culprit, delta } => (Some((culprit, delta)), None),
        TamperSpec::PreCheckMac { culprit, delta } => (None, Some((culprit, delta))),
        _ => (None, None),
    };
    let z_auth = net.mul_beaver(&lambda_auth, &r_batch, rngs, None, None)?;
    let z_open = net.open_and_verify(&z_auth, pre_sf, pre_mf)?;
    if let Some(tel) = telemetry.as_deref_mut() {
        tel.precheck_z_value = Some(z_open);
    }
    if z_open != BinExt::ZERO {
        return Err(CoSnarkError::InvalidWitnessRelation);
    }

    // --------------------------------------------------------------------------------------------
    // Phase 1: Per-seat local ZODA commitment (+ 5-limb `BinExt` mask matrices when hiding).
    // --------------------------------------------------------------------------------------------
    let mut seat_commitments = Vec::with_capacity(n);
    let mut seat_states = Vec::with_capacity(n);
    let encoder = TensorEncoder::new(plan)?;
    for mat in seat_mats {
        let (com_i, st_i) = encoder.commit(mat.into())?;
        seat_commitments.push(com_i);
        seat_states.push(st_i);
    }

    let mut seat_mask_states: Option<Vec<[crate::zoda::ZodaProverState; 5]>> = None;
    let hiding_mask_commitments = if hiding_shape.is_some() {
        let mut all_coms = Vec::with_capacity(n);
        let mut all_states = Vec::with_capacity(n);
        for i in 0..n {
            let mut com_arr = Vec::with_capacity(5);
            let mut st_arr = Vec::with_capacity(5);
            for _ in 0..5 {
                let mat: Vec<_> = (0..total_words).map(|_| rngs[i].next_gf64()).collect();
                let (c_d, s_d) = encoder.commit(mat.into())?;
                com_arr.push(c_d);
                st_arr.push(s_d);
            }
            all_coms.push(com_arr.try_into().expect("5 ZodaCommitments"));
            all_states.push(
                st_arr
                    .try_into()
                    .map_err(|_| CoSnarkError::Shape)?,
            );
        }
        seat_mask_states = Some(all_states);
        Some(all_coms)
    } else {
        None
    };

    let commitment = CoZodaCommitment {
        seat_commitments,
        hiding_mask_commitments,
    };
    if let Some(tel) = telemetry.as_deref_mut() {
        tel.emitted_commitments += 1;
    }

    absorb_co_zoda_statement_and_header(&stmt, &commitment, t);

    // --------------------------------------------------------------------------------------------
    // Phase 2: Collaborative IT-MAC-authenticated relation sumcheck folding `expected_eval` + all
    // `linear_constraints` into ONE Tensor ZODA evaluation point `(z_row, z_col)`.
    // --------------------------------------------------------------------------------------------
    let gamma = t.challenge_ext();
    let mut m_pub = eval_weights;
    let mut t_pub = expected_eval;
    let mut g_pow = gamma;
    for lc in linear_constraints {
        for &(idx, coeff) in &lc.terms {
            m_pub[idx] ^= g_pow * coeff;
        }
        t_pub ^= g_pow * lc.target;
        g_pow *= gamma;
    }

    let (mut work_auth, hiding_mask_sum, mut running_claim) = if let Some(ref masks) = seat_mask_states {
        let seat_r_ext = masks.iter().map(|seat| {
            let limbs = seat.each_ref().map(|st| st.data());
            (0..total_words).map(|idx| BinExt(limbs.map(|limb| limb[idx]))).collect()
        }).collect();
        let r_auth = AuthVec::authenticate_ext_rows(&net, seat_r_ext, rngs);
        let m_sum = net.open_and_verify(&r_auth.dot_public(&m_pub), None, None)?;
        t.absorb_ext(b"cozod/mask_sum", &[m_sum]);
        let rho = t.challenge_ext();
        let masked_work = r_auth.into_masked(&mat_auth, rho);
        (std::borrow::Cow::Owned(masked_work), Some(m_sum), t_pub ^ (rho * m_sum))
    } else {
        // Phase 3 still needs the original MACs. Borrow through round zero
        // instead of cloning the whole authenticated matrix just to halve it.
        (std::borrow::Cow::Borrowed(&mat_auth), None, t_pub)
    };

    let total_vars = plan.col_vars + plan.row_vars;
    let mut relation_sumcheck_rounds = Vec::with_capacity(total_vars);
    let mut z_star = Vec::with_capacity(total_vars);
    for _round in 0..total_vars {
        let (c0_auth, c2_auth) = work_auth.sumcheck_round_c0_c2(&net, &m_pub);
        let c0 = net.open_and_verify(&c0_auth, None, None)?;
        let c2 = net.open_and_verify(&c2_auth, None, None)?;
        let msg = [c0, c2];
        relation_sumcheck_rounds.push(msg);
        let c1 = running_claim ^ c2;
        t.absorb_ext(b"cozod/rel_sc", &msg);
        let r_chal = t.challenge_ext();
        running_claim = c0 ^ (r_chal * (c1 ^ (r_chal * c2)));
        z_star.push(r_chal);
        m_pub = fold(&m_pub, r_chal);
        work_auth = std::borrow::Cow::Owned(work_auth.fold_var0(r_chal));
    }
    let (z_col, z_row) = z_star.split_at(plan.col_vars);

    // --------------------------------------------------------------------------------------------
    // Phase 3: Authenticated partial evaluations `y_r = X~ * eq(z_col)` and `w_{r'} = X~^T * eq(z_row)`
    // verified under pairwise `BinExt` IT-MACs BEFORE absorbing into Fiat–Shamir!
    // --------------------------------------------------------------------------------------------
    let g_z_col = eq_table(z_col);
    let g_z_row = eq_table(z_row);

    let (auth_y, auth_w) = mat_auth.tensor_partials(&g_z_row, &g_z_col);
    drop(mat_auth);
    let mut y_r = Vec::with_capacity(nr);
    for r in 0..nr {
        let acc = auth_y.get(r);
        let (sf, mf) = match tamper {
            TamperSpec::ZodaPartialYShare { culprit, row, delta } if row == r => {
                (Some((culprit, delta)), None)
            }
            TamperSpec::ZodaPartialMac { culprit, delta } if r == 0 => (None, Some((culprit, delta))),
            _ => (None, None),
        };
        y_r.push(net.open_and_verify(&acc, sf, mf)?);
    }

    let mut w_r_prime = Vec::with_capacity(nc);
    for c in 0..nc {
        let acc = auth_w.get(c);
        let sf = match tamper {
            TamperSpec::ZodaPartialWShare { culprit, col, delta } if col == c => {
                Some((culprit, delta))
            }
            _ => None,
        };
        w_r_prime.push(net.open_and_verify(&acc, sf, None)?);
    }

    t.absorb_ext(b"cozod/y_r", &y_r);
    t.absorb_ext(b"cozod/w_r_prime", &w_r_prime);

    let mask_partials: Option<[(Vec<BinExt>, Vec<BinExt>); 5]> =
        if let Some(ref masks) = seat_mask_states {
            let mut limbs = Vec::with_capacity(5);
            for d in 0..5 {
                let per_seat_d: Vec<_> = masks.iter().map(|seat| seat[d].data()).collect();
                let md_auth = AuthVec::authenticate_gf64_rows(&net, &per_seat_d, rngs);
                let (my_auth, mw_auth) = md_auth.tensor_partials(&g_z_row, &g_z_col);
                let mut my = Vec::with_capacity(nr);
                for r in 0..nr {
                    my.push(net.open_and_verify(&my_auth.get(r), None, None)?);
                }
                let mut mw = Vec::with_capacity(nc);
                for c in 0..nc {
                    mw.push(net.open_and_verify(&mw_auth.get(c), None, None)?);
                }
                t.absorb_ext(b"cozod/mask_y_r", &my);
                t.absorb_ext(b"cozod/mask_w_rp", &mw);
                limbs.push((my, mw));
            }
            Some(limbs.try_into().ok().expect("5 mask limbs"))
        } else {
            None
        };

    if let Some(tel) = telemetry.as_deref_mut() {
        tel.emitted_stage0_rounds += 1;
    }

    let pow_nonce = if plan.pow_bits > 0 {
        let nonce = t.find_pow_nonce(b"cozod/pow", plan.pow_bits, None);
        t.absorb_word(b"cozod/pow", nonce);
        let w = t.draw_word();
        if (w & ((1u64 << plan.pow_bits) - 1)) != 0 {
            return Err(ZodaError::Pow.into());
        }
        nonce
    } else {
        0
    };

    let row_indices = draw_unique_zoda_samples(plan.sample_rows, plan.row_vars + plan.log_inv_rate_r, t);
    let col_indices = draw_unique_zoda_samples(plan.sample_cols, plan.col_vars + plan.log_inv_rate_c, t);

    let mut seat_x_rows = Vec::with_capacity(n);
    let mut seat_y_cols = Vec::with_capacity(n);
    let mut seat_siblings_x = Vec::with_capacity(n);
    let mut seat_siblings_y = Vec::with_capacity(n);
    let mut seat_siblings_z = Vec::with_capacity(n);
    for st in &seat_states {
        seat_x_rows.push(row_indices.iter().map(|&r| st.x_row(r).to_vec()).collect());
        seat_y_cols.push(col_indices.iter().map(|&c| st.y_col(c).to_vec()).collect());
        let (sx, sy, sz) = st.sample_siblings(&row_indices, &col_indices);
        seat_siblings_x.push(sx);
        seat_siblings_y.push(sy);
        seat_siblings_z.push(sz);
    }

    drop(seat_states);
    let hiding_mask_openings = match (seat_mask_states, mask_partials) {
        (Some(m_states), Some(m_parts)) => {
            let mut arr = Vec::with_capacity(5);
            for (d, (my, mw)) in m_parts.into_iter().enumerate() {
                let mut mx_rows = Vec::with_capacity(n);
                let mut my_cols = Vec::with_capacity(n);
                let mut msx = Vec::with_capacity(n);
                let mut msy = Vec::with_capacity(n);
                let mut msz = Vec::with_capacity(n);
                for st_arr in &m_states {
                    let st_d = &st_arr[d];
                    mx_rows.push(row_indices.iter().map(|&r| st_d.x_row(r).to_vec()).collect());
                    my_cols.push(col_indices.iter().map(|&c| st_d.y_col(c).to_vec()).collect());
                    let (sx, sy, sz) = st_d.sample_siblings(&row_indices, &col_indices);
                    msx.push(sx);
                    msy.push(sy);
                    msz.push(sz);
                }
                arr.push(CoZodaMaskLimbOpening {
                    y_r: my,
                    w_r_prime: mw,
                    seat_x_rows: mx_rows,
                    seat_y_cols: my_cols,
                    seat_siblings_x: msx,
                    seat_siblings_y: msy,
                    seat_siblings_z: msz,
                });
            }
            Some(Box::new(arr.try_into().expect("5 mask openings")))
        }
        _ => None,
    };

    if let Some(tel) = telemetry.as_deref_mut() {
        tel.emitted_fibers += row_indices.len() + col_indices.len();
    }

    Ok((
        commitment,
        CoZodaProof {
            relation_sumcheck_rounds,
            hiding_mask_sum,
            y_r,
            w_r_prime,
            seat_x_rows,
            seat_y_cols,
            seat_siblings_x,
            seat_siblings_y,
            seat_siblings_z,
            hiding_mask_openings,
            pow_nonce,
        },
        expected_eval,
    ))
}

/// Recompute addressed Merkle openings for a seat's `(X_enc, Y_enc, Z)` trees at `(row_indices, col_indices)`.
#[cfg(test)]
fn open_zoda_seat_siblings(
    plan: &TensorZodaPlan,
    data: &[GF2_64],
    row_indices: &[usize],
    col_indices: &[usize],
) -> (Vec<BinDigest>, Vec<BinDigest>, Vec<BinDigest>) {
    let nr = plan.rows();
    let nc = plan.cols();
    let mr = plan.encoded_rows();
    let mc = plan.encoded_cols();

    let mut x_enc = vec![GF2_64::ZERO; mr * nc];
    for c in 0..nc {
        let col: Vec<GF2_64> = (0..nr).map(|r| data[r * nc + c]).collect();
        let enc = lch_encode_gf64(&col, plan.log_inv_rate_r);
        for r in 0..mr {
            x_enc[r * nc + c] = enc[r];
        }
    }
    let tree_x = crate::merkle::tree_of_gf64_fibers(TREE_ZODA_X, &x_enc, nc);

    let mut y_enc_cols = vec![GF2_64::ZERO; mc * nr];
    for r in 0..nr {
        let enc = lch_encode_gf64(&data[r * nc..(r + 1) * nc], plan.log_inv_rate_c);
        for c in 0..mc {
            y_enc_cols[c * nr + r] = enc[c];
        }
    }
    let tree_y = crate::merkle::tree_of_gf64_fibers(TREE_ZODA_Y, &y_enc_cols, nr);

    let z_leaves: Vec<BinDigest> = (0..mr)
        .map(|r| {
            let z_row = lch_encode_gf64(&x_enc[r * nc..(r + 1) * nc], plan.log_inv_rate_c);
            hash_leaf_gf64(TREE_ZODA_Z, r as u64, &z_row)
        })
        .collect();
    let tree_z = crate::merkle::BinMerkleTree::new(TREE_ZODA_Z, z_leaves);

    (tree_x.open(row_indices), tree_y.open(col_indices), tree_z.open(row_indices))
}

#[allow(clippy::too_many_arguments)]
fn verify_split_zoda_tensor_opening(
    encoder: &TensorEncoder<'_>,
    n_parties: usize,
    seat_commitments: &[ZodaCommitment],
    g_z_row: &[BinExt],
    g_z_col: &[BinExt],
    row_indices: &[usize],
    col_indices: &[usize],
    y_r: &[BinExt],
    w_r_prime: &[BinExt],
    seat_x_rows: &[Vec<Vec<GF2_64>>],
    seat_y_cols: &[Vec<Vec<GF2_64>>],
    seat_siblings_x: &[Vec<BinDigest>],
    seat_siblings_y: &[Vec<BinDigest>],
    seat_siblings_z: &[Vec<BinDigest>],
) -> Result<BinExt, CoSnarkError> {
    let plan = encoder.plan;
    let nr = plan.rows();
    let nc = plan.cols();
    let hr = plan.row_vars + plan.log_inv_rate_r;
    let hc = plan.col_vars + plan.log_inv_rate_c;
    if y_r.len() != nr
        || w_r_prime.len() != nc
        || seat_commitments.len() != n_parties
        || seat_x_rows.len() != n_parties
        || seat_y_cols.len() != n_parties
        || seat_siblings_x.len() != n_parties
        || seat_siblings_y.len() != n_parties
        || seat_siblings_z.len() != n_parties
    {
        return Err(ZodaError::Shape.into());
    }

    let mut combined_x_rows = vec![vec![GF2_64::ZERO; nc]; row_indices.len()];
    let mut combined_y_cols = vec![vec![GF2_64::ZERO; nr]; col_indices.len()];

    for seat in 0..n_parties {
        let sx_rows = &seat_x_rows[seat];
        let sy_cols = &seat_y_cols[seat];
        if sx_rows.len() != row_indices.len()
            || sy_cols.len() != col_indices.len()
            || sx_rows.iter().any(|r| r.len() != nc)
            || sy_cols.iter().any(|c| c.len() != nr)
        {
            return Err(ZodaError::Shape.into());
        }
        let com_i = &seat_commitments[seat];
        let mut x_leaves = Vec::with_capacity(row_indices.len());
        let mut z_leaves = Vec::with_capacity(row_indices.len());
        let mut z_rows_at_cols = Vec::with_capacity(row_indices.len());
        for (ri, (&r_idx, x_row)) in row_indices.iter().zip(sx_rows).enumerate() {
            x_leaves.push((r_idx, hash_leaf_gf64(TREE_ZODA_X, r_idx as u64, x_row)));
            let z_row = encoder.cols.encode(x_row);
            z_leaves.push((r_idx, hash_leaf_gf64(TREE_ZODA_Z, r_idx as u64, &z_row)));
            z_rows_at_cols.push(col_indices.iter().map(|&c_idx| z_row[c_idx]).collect::<Vec<_>>());
            for (dst, &src) in combined_x_rows[ri].iter_mut().zip(x_row) {
                *dst ^= src;
            }
        }
        if bin_root_from_opening(TREE_ZODA_X, hr, &x_leaves, &seat_siblings_x[seat]).as_ref()
            != Some(&com_i.rt_x)
        {
            return Err(ZodaError::MerkleX.into());
        }
        if bin_root_from_opening(TREE_ZODA_Z, hr, &z_leaves, &seat_siblings_z[seat]).as_ref()
            != Some(&com_i.rt_z)
        {
            return Err(ZodaError::MerkleZ.into());
        }
        let mut y_leaves = Vec::with_capacity(col_indices.len());
        for (ci, (&c_idx, y_col)) in col_indices.iter().zip(sy_cols).enumerate() {
            y_leaves.push((c_idx, hash_leaf_gf64(TREE_ZODA_Y, c_idx as u64, y_col)));
            let z_col = encoder.rows.encode(y_col);
            for (ri, &r_idx) in row_indices.iter().enumerate() {
                if z_col[r_idx] != z_rows_at_cols[ri][ci] {
                    return Err(ZodaError::IntersectionMismatch.into());
                }
            }
            for (dst, &src) in combined_y_cols[ci].iter_mut().zip(y_col) {
                *dst ^= src;
            }
        }
        if bin_root_from_opening(TREE_ZODA_Y, hc, &y_leaves, &seat_siblings_y[seat]).as_ref()
            != Some(&com_i.rt_y)
        {
            return Err(ZodaError::MerkleY.into());
        }
    }

    let g_y_r = encoder.rows.encode_ext(y_r);
    for (&r_idx, x_row) in row_indices.iter().zip(&combined_x_rows) {
        if dot_gf64(g_z_col, x_row) != g_y_r[r_idx] {
            return Err(ZodaError::ColumnCodeConsistency.into());
        }
    }
    let g_w_rp = encoder.cols.encode_ext(w_r_prime);
    for (&c_idx, y_col) in col_indices.iter().zip(&combined_y_cols) {
        if dot_gf64(g_z_row, y_col) != g_w_rp[c_idx] {
            return Err(ZodaError::RowCodeConsistency.into());
        }
    }
    let lhs = dot(g_z_row, y_r);
    let rhs = dot(w_r_prime, g_z_col);
    if lhs != rhs {
        return Err(ZodaError::BilinearConsistency.into());
    }
    Ok(lhs)
}

/// Stateless single public verifier for [`CoZodaProof`] (`0`-of-`N` soundness at `stmt.plan.target`,
/// e.g. `ZodaSecurityTarget::Qrom128`), verifying the full [`CoZodaStatement`] (`expected_eval` on
/// the unmasked data submatrix + all `linear_constraints`) before returning `Ok(stmt.expected_eval)`.
pub fn verify_co_zoda(
    stmt: &CoZodaStatement,
    com: &CoZodaCommitment,
    proof: &CoZodaProof,
    t: &mut BinTranscript,
) -> Result<BinExt, CoSnarkError> {
    stmt.validate()?;
    let plan = &stmt.plan;
    let n_parties = stmt.n_parties;
    let nr = plan.rows();
    let nc = plan.cols();
    let total_vars = plan.col_vars + plan.row_vars;
    if com.seat_commitments.len() != n_parties || proof.relation_sumcheck_rounds.len() != total_vars {
        return Err(CoSnarkError::Shape);
    }
    match (
        stmt.hiding_shape.is_some(),
        &com.hiding_mask_commitments,
        proof.hiding_mask_sum,
        &proof.hiding_mask_openings,
    ) {
        (true, Some(mc), Some(_), Some(_)) if mc.len() == n_parties => {}
        (false, None, None, None) => {}
        _ => return Err(CoSnarkError::Shape),
    }

    absorb_co_zoda_statement_and_header(stmt, com, t);

    let gamma = t.challenge_ext();
    let mut t_pub = stmt.expected_eval;
    let mut g_pow = gamma;
    for lc in &stmt.linear_constraints {
        t_pub ^= g_pow * lc.target;
        g_pow *= gamma;
    }

    let (rho_opt, mut running_claim) = if let Some(m_sum) = proof.hiding_mask_sum {
        t.absorb_ext(b"cozod/mask_sum", &[m_sum]);
        let rho = t.challenge_ext();
        (Some(rho), t_pub ^ (rho * m_sum))
    } else {
        (None, t_pub)
    };

    let mut z_star = Vec::with_capacity(total_vars);
    for &msg in &proof.relation_sumcheck_rounds {
        let c1 = running_claim ^ msg[1];
        t.absorb_ext(b"cozod/rel_sc", &msg);
        let r_chal = t.challenge_ext();
        running_claim = msg[0] ^ (r_chal * (c1 ^ (r_chal * msg[1])));
        z_star.push(r_chal);
    }
    let (z_col, z_row) = z_star.split_at(plan.col_vars);

    t.absorb_ext(b"cozod/y_r", &proof.y_r);
    t.absorb_ext(b"cozod/w_r_prime", &proof.w_r_prime);
    if let Some(ref mask_ops) = proof.hiding_mask_openings {
        for op in mask_ops.iter() {
            if op.y_r.len() != nr || op.w_r_prime.len() != nc {
                return Err(ZodaError::Shape.into());
            }
            t.absorb_ext(b"cozod/mask_y_r", &op.y_r);
            t.absorb_ext(b"cozod/mask_w_rp", &op.w_r_prime);
        }
    }

    if plan.pow_bits > 0 {
        t.absorb_word(b"cozod/pow", proof.pow_nonce);
        let w = t.draw_word();
        if (w & ((1u64 << plan.pow_bits) - 1)) != 0 {
            return Err(ZodaError::Pow.into());
        }
    } else if proof.pow_nonce != 0 {
        return Err(ZodaError::Shape.into());
    }

    let hr = plan.row_vars + plan.log_inv_rate_r;
    let hc = plan.col_vars + plan.log_inv_rate_c;
    let row_indices = draw_unique_zoda_samples(plan.sample_rows, hr, t);
    let col_indices = draw_unique_zoda_samples(plan.sample_cols, hc, t);

    let g_z_col = eq_table(z_col);
    let g_z_row = eq_table(z_row);

    let encoder = TensorEncoder::new(plan)?;
    let x_at_z = verify_split_zoda_tensor_opening(
        &encoder,
        n_parties,
        &com.seat_commitments,
        &g_z_row,
        &g_z_col,
        &row_indices,
        &col_indices,
        &proof.y_r,
        &proof.w_r_prime,
        &proof.seat_x_rows,
        &proof.seat_y_cols,
        &proof.seat_siblings_x,
        &proof.seat_siblings_y,
        &proof.seat_siblings_z,
    )?;

    let work_at_z = match (rho_opt, &com.hiding_mask_commitments, &proof.hiding_mask_openings) {
        (Some(rho), Some(mask_coms), Some(mask_ops)) => {
            let y_pows = [
                BinExt::ONE,
                BinExt::Y,
                BinExt::Y * BinExt::Y,
                BinExt::Y * BinExt::Y * BinExt::Y,
                BinExt::Y * BinExt::Y * BinExt::Y * BinExt::Y,
            ];
            let mut r_at_z = BinExt::ZERO;
            for d in 0..5 {
                let seat_coms_d: Vec<ZodaCommitment> =
                    (0..n_parties).map(|s| mask_coms[s][d].clone()).collect();
                let op = &mask_ops[d];
                let rd_at_z = verify_split_zoda_tensor_opening(
                    &encoder,
                    n_parties,
                    &seat_coms_d,
                    &g_z_row,
                    &g_z_col,
                    &row_indices,
                    &col_indices,
                    &op.y_r,
                    &op.w_r_prime,
                    &op.seat_x_rows,
                    &op.seat_y_cols,
                    &op.seat_siblings_x,
                    &op.seat_siblings_y,
                    &op.seat_siblings_z,
                )?;
                r_at_z ^= y_pows[d] * rd_at_z;
            }
            x_at_z ^ (rho * r_at_z)
        }
        _ => x_at_z,
    };

    // Sublinear `O(nr + nc + |linear_constraints|)` evaluation of `M_pub~(z_col, z_row)`.
    let (data_rows, data_cols) = match stmt.hiding_shape {
        Some(hs) => (hs.data_rows, hs.data_cols),
        None => (nr, nc),
    };
    let g_r = eq_table(&stmt.r_col);
    let g_r_prime = eq_table(&stmt.r_row);
    let row_ip = (0..data_rows).fold(BinExt::ZERO, |acc, r| acc ^ (g_r_prime[r] * g_z_row[r]));
    let col_ip = (0..data_cols).fold(BinExt::ZERO, |acc, c| acc ^ (g_r[c] * g_z_col[c]));
    let mut m_pub_at_z = row_ip * col_ip;
    let mut g_pow = gamma;
    for lc in &stmt.linear_constraints {
        let mut lc_eval = BinExt::ZERO;
        for &(idx, coeff) in &lc.terms {
            let r = idx / nc;
            let c = idx % nc;
            lc_eval ^= coeff * g_z_row[r] * g_z_col[c];
        }
        m_pub_at_z ^= g_pow * lc_eval;
        g_pow *= gamma;
    }

    if running_claim != m_pub_at_z * work_at_z {
        return Err(CoSnarkError::VerificationFailed);
    }
    Ok(stmt.expected_eval)
}

/// Helper: additive XOR secret-sharing of a binary witness `w: &[u64]` into `n_parties` shares
/// using OS CSPRNG (`/dev/urandom`) entropy so any `<= n_parties - 1` shares are uniform.
pub fn split_additive_binary_shares(
    witness: &[u64],
    n_parties: usize,
) -> Result<Vec<Vec<u64>>, CoSnarkError> {
    if n_parties < 2 {
        return Err(CoSnarkError::InvalidPartyParams);
    }
    let mut rng = SeatRng::from_os()?;
    Ok(split_additive_binary_shares_with_rng(witness, n_parties, &mut rng))
}

/// Deterministic share splitting helper (strictly for tests).
pub fn split_additive_binary_shares_with_rng(
    witness: &[u64],
    n_parties: usize,
    rng: &mut SeatRng,
) -> Vec<Vec<u64>> {
    let mut shares: Vec<Vec<u64>> = (0..n_parties - 1)
        .map(|_| (0..witness.len()).map(|_| rng.next_u64()).collect())
        .collect();
    let mut last = witness.to_vec();
    for s in &shares {
        for (dst, &src) in last.iter_mut().zip(s) {
            *dst ^= src;
        }
    }
    shares.push(last);
    shares
}

// Keep unused imports clean (`MAX_CLAIMS`, `Subspaces`, `TreeOpening`, `mobius_gf64`, `mle_eval_gf64`, `ZodaSecurityTarget`).
const _: usize = MAX_CLAIMS;

#[cfg(test)]
mod tests {
    mod prover_kat;

    use super::*;
    use crate::pcs::BinPcsParams;
    use crate::poly::mle_eval_gf64;
    use crate::rmfe::Rmfe16_64;
    use crate::zoda::ZodaSecurityTarget;

    /// Build a canonical `Qrom128` hiding `PrefixBinPcs` plan (`bit_vars = 20`, `live_data_rows = 2`,
    /// `uniform_rows = 16`, `row_words = 512`, `pad_words = 256` -> `256` clean data words per row).
    fn qrom128_hiding_plan() -> PrefixBinPcs {
        let params = BinPcsParams::for_target(20, BinTarget::Qrom128).unwrap();
        PrefixBinPcs::new_hiding(params, 2, 16).unwrap()
    }

    #[test]
    fn co_prefix_requires_legacy_rows_before_any_seat_sends() {
        let params = BinPcsParams::for_target(20, BinTarget::Qrom128).unwrap();
        let plan = PrefixBinPcs::new_direct_hiding(params, 2).unwrap();
        let statement = CoPrefixStatement { plan, n_parties: 3, linear_constraints: vec![], quad_block: None };
        assert!(matches!(statement.validate(), Err(CoSnarkError::Shape)));
    }

    /// Build a valid witness + public statement containing:
    /// * a `LinearWordConstraint` over data words, AND
    /// * a `CoQuadBlock` (`log_len = 4`: `8` witness `Rmfe16_64` 16-wide boolean AND triples +
    ///   `8` collaborative blinding triples + `80` words for `Char2Mask`), all strictly in data row 0 & 1!
    fn make_valid_prefix_instance(
        plan: &PrefixBinPcs,
        n_parties: usize,
        seed: u8,
    ) -> (CoPrefixStatement, Vec<u64>) {
        let mut rng = SeatRng::from_fixed_seed_for_testing([seed; 32]);
        let rw = plan.row_words(); // 512
        let pad = 1usize << plan.pad_bits(); // 256
        let r0 = plan.data_rows()[0];
        let r1 = plan.data_rows()[1];
        let m = plan.row_word_vars();

        // Data row 0 layout (words 256..512):
        //   256..272 -> A (16 words = 8 witness triples + 8 blinding slots)
        //   272..288 -> B (16 words)
        //   288..304 -> C (16 words)
        //   304..384 -> Char2Mask (80 words for log_len = 4)
        // Data row 1 layout (words 256..512):
        //   256..272 -> linear witness vector
        let a_off = (r0 << m) | pad;
        let b_off = (r0 << m) | (pad + 16);
        let c_off = (r0 << m) | (pad + 32);
        let mask_off = (r0 << m) | (pad + 48);
        let quad_block = CoQuadBlock {
            a_word_offset: a_off,
            b_word_offset: b_off,
            c_word_offset: c_off,
            mask_word_offset: mask_off,
            log_len: 4,
        };
        quad_block.validate(plan).unwrap();

        let mut witness = vec![0u64; plan.live_data_words()];
        // Populate 8 Rmfe16_64-encoded 16-wide boolean AND triples in `A, B, C` (A[x]*B[x] == C[x]).
        for x in 0..quad_block.data_triples() {
            let lhs_bits = rng.next_u64() as u16;
            let rhs_bits = rng.next_u64() as u16;
            let a = Rmfe16_64::encode16(lhs_bits);
            let b = Rmfe16_64::encode16(rhs_bits);
            let c = a * b;
            assert_eq!(Rmfe16_64::decode16_product(c), lhs_bits & rhs_bits);
            witness[table_idx_to_data_slot(plan, a_off + x).unwrap()] = a.0;
            witness[table_idx_to_data_slot(plan, b_off + x).unwrap()] = b.0;
            witness[table_idx_to_data_slot(plan, c_off + x).unwrap()] = c.0;
        }

        // Populate 8 data words in row 1 and build a public linear constraint over them.
        let mut lc_terms = Vec::new();
        let mut lc_target = BinExt::ZERO;
        for k in 0..8usize {
            let tbl_idx = (r1 << m) | (pad + k);
            let slot = table_idx_to_data_slot(plan, tbl_idx).unwrap();
            let val = rng.next_u64();
            witness[slot] = val;
            let coeff = rng.next_ext();
            lc_terms.push((tbl_idx, coeff));
            lc_target ^= coeff.mul_gf64(GF2_64(val));
        }

        // Also add a public MLE evaluation check on row 1's 8 data words as a second LinearWordConstraint.
        let z_mle: Vec<BinExt> = (0..3).map(|_| rng.next_ext()).collect();
        let eq_z = eq_table(&z_mle);
        let mut mle_terms = Vec::new();
        let mut mle_target = BinExt::ZERO;
        for (k, &w) in eq_z.iter().enumerate() {
            let tbl_idx = (r1 << m) | (pad + k);
            let slot = table_idx_to_data_slot(plan, tbl_idx).unwrap();
            mle_terms.push((tbl_idx, w));
            mle_target ^= w.mul_gf64(GF2_64(witness[slot]));
        }

        let stmt = CoPrefixStatement {
            plan: plan.clone(),
            n_parties,
            linear_constraints: vec![
                LinearWordConstraint { terms: lc_terms, target: lc_target },
                LinearWordConstraint { terms: mle_terms, target: mle_target },
            ],
            quad_block: Some(quad_block),
        };
        assert_eq!(witness.len(), 2 * rw);
        (stmt, witness)
    }

    #[test]
    fn co_prefix_binpcs_2_3_and_5_party_dishonest_majority_qrom128() {
        let plan = qrom128_hiding_plan();
        for n_parties in [2usize, 3, 5] {
            let cfg = CoProverConfig::dishonest_majority(n_parties).unwrap();
            assert_eq!(cfg.threshold, n_parties - 1);
            let (stmt, witness) = make_valid_prefix_instance(&plan, n_parties, 0x10 + n_parties as u8);
            let shares = split_additive_binary_shares(&witness, n_parties).unwrap();

            // Verify additive XOR recombination is carry-free and exact.
            let mut recombined = vec![0u64; witness.len()];
            for s in &shares {
                for (d, &v) in recombined.iter_mut().zip(s) {
                    *d ^= v;
                }
            }
            assert_eq!(recombined, witness);

            // Production prover using fresh OS CSPRNG (/dev/urandom) per seat!
            let mut tp = BinTranscript::new(b"cozoda-prefix-qrom128");
            let (com, proof) = prove_co_prefix_binpcs(cfg, &stmt, &shares, &mut tp).unwrap();
            assert_eq!(com.seat_roots.len(), n_parties);
            assert_eq!(proof.seat_stage0.len(), n_parties);

            // Stateless single public verifier accepts!
            let mut tv = BinTranscript::new(b"cozoda-prefix-qrom128");
            verify_co_prefix_binpcs(&stmt, &com, &proof, &mut tv).unwrap();

            // Negative verifier checks (0-of-N public soundness):
            // 1. Corrupt a seat commitment root -> rejected.
            let mut bad_com = com.clone();
            bad_com.seat_roots[n_parties - 1][0] ^= 1;
            assert!(
                verify_co_prefix_binpcs(&stmt, &bad_com, &proof, &mut BinTranscript::new(b"cozoda-prefix-qrom128"))
                    .is_err()
            );

            // 2. Corrupt quadratic sumcheck evaluation -> rejected.
            let mut bad_qp = proof.clone();
            bad_qp.quad_sumcheck.as_mut().unwrap().c_eval ^= BinExt::ONE;
            assert!(
                verify_co_prefix_binpcs(&stmt, &com, &bad_qp, &mut BinTranscript::new(b"cozoda-prefix-qrom128"))
                    .is_err()
            );

            // 3. Corrupt a public linear target -> rejected.
            let mut bad_stmt = stmt.clone();
            bad_stmt.linear_constraints[0].target ^= BinExt::ONE;
            assert!(
                verify_co_prefix_binpcs(&bad_stmt, &com, &proof, &mut BinTranscript::new(b"cozoda-prefix-qrom128"))
                    .is_err()
            );

            // 4. Corrupt a Stage-0 fiber -> rejected.
            let mut bad_fiber = proof.clone();
            bad_fiber.seat_stage0[0].base_fibers[0] ^= GF2_64::ONE;
            assert!(
                verify_co_prefix_binpcs(&stmt, &com, &bad_fiber, &mut BinTranscript::new(b"cozoda-prefix-qrom128"))
                    .is_err()
            );
        }
    }

    #[test]
    fn co_prefix_binpcs_share_hiding_independence_and_fresh_os_entropy() {
        let plan = qrom128_hiding_plan();
        let cfg = CoProverConfig::dishonest_majority(3).unwrap();
        let (stmt, witness) = make_valid_prefix_instance(&plan, 3, 0x33);

        // Two completely independent additive sharings of the same witness (and two fresh runs
        // drawing fresh OS CSPRNG `/dev/urandom` entropy per seat).
        let shares_a = split_additive_binary_shares(&witness, 3).unwrap();
        let shares_b = split_additive_binary_shares(&witness, 3).unwrap();
        assert_ne!(shares_a[0], shares_b[0]);

        let (com1, proof1) =
            prove_co_prefix_binpcs(cfg, &stmt, &shares_a, &mut BinTranscript::new(b"co-hide")).unwrap();
        let (com2, proof2) =
            prove_co_prefix_binpcs(cfg, &stmt, &shares_a, &mut BinTranscript::new(b"co-hide")).unwrap();
        let (com3, proof3) =
            prove_co_prefix_binpcs(cfg, &stmt, &shares_b, &mut BinTranscript::new(b"co-hide")).unwrap();

        // All three verify under the exact same stateless single verifier.
        verify_co_prefix_binpcs(&stmt, &com1, &proof1, &mut BinTranscript::new(b"co-hide")).unwrap();
        verify_co_prefix_binpcs(&stmt, &com2, &proof2, &mut BinTranscript::new(b"co-hide")).unwrap();
        verify_co_prefix_binpcs(&stmt, &com3, &proof3, &mut BinTranscript::new(b"co-hide")).unwrap();

        // Fresh `/dev/urandom` entropy randomizes EVERY seat's commitment root, opened fibers,
        // anchor value, and quadratic sumcheck mask even on identical witness shares!
        for seat in 0..3 {
            assert_ne!(com1.seat_roots[seat], com2.seat_roots[seat]);
            assert_ne!(com1.seat_roots[seat], com3.seat_roots[seat]);
            assert_ne!(proof1.seat_stage0[seat].base_fibers, proof2.seat_stage0[seat].base_fibers);
        }
        assert_ne!(proof1.anchor_value, proof2.anchor_value);
        assert_ne!(
            proof1.quad_sumcheck.as_ref().unwrap().a_eval,
            proof2.quad_sumcheck.as_ref().unwrap().a_eval
        );
        assert_ne!(proof1.inner.final_coeffs, proof2.inner.final_coeffs);
    }

    #[test]
    fn co_prefix_binpcs_invalid_witness_precheck_aborts_with_zero_leakage() {
        let plan = qrom128_hiding_plan();
        for n_parties in [2usize, 3, 5] {
            let cfg = CoProverConfig::dishonest_majority(n_parties).unwrap();
            let (stmt, mut witness) = make_valid_prefix_instance(&plan, n_parties, 0x55);

            // Case 1: Invalid linear constraint (flip 1 bit in a constrained word).
            let mut bad_lin_witness = witness.clone();
            let bad_slot = table_idx_to_data_slot(&plan, stmt.linear_constraints[0].terms[0].0).unwrap();
            bad_lin_witness[bad_slot] ^= 1;
            let bad_lin_shares = split_additive_binary_shares(&bad_lin_witness, n_parties).unwrap();

            let mut rngs1: Vec<SeatRng> = (0..n_parties).map(|_| SeatRng::from_os().unwrap()).collect();
            let mut tel1 = CoSnarkTelemetry::default();
            let err1 = prove_co_prefix_binpcs_with_fault_injection_for_testing(
                cfg,
                &stmt,
                &bad_lin_shares,
                &mut rngs1,
                vec![n_parties - 1], // single honest seat detects invalid combined witness!
                TamperSpec::None,
                Some(&mut tel1),
                &mut BinTranscript::new(b"co-invalid-lin"),
            )
            .unwrap_err();
            assert_eq!(err1, CoSnarkError::InvalidWitnessRelation);
            // ZERO commitments, ZERO sumcheck rounds, ZERO lane evals, ZERO fibers emitted!
            assert_eq!(tel1.emitted_commitments, 0);
            assert_eq!(tel1.emitted_quad_rounds, 0);
            assert_eq!(tel1.emitted_lane_evals, 0);
            assert_eq!(tel1.emitted_stage0_rounds, 0);
            assert_eq!(tel1.emitted_stage1_handoffs, 0);
            assert_eq!(tel1.emitted_fibers, 0);
            assert_ne!(tel1.precheck_z_value.unwrap(), BinExt::ZERO);

            // Second run on the exact same invalid witness produces a fresh uniform nonzero `Z_check`,
            // confirming `lambda` masks `R_batch` cleanly with zero residual leakage.
            let mut rngs1b: Vec<SeatRng> = (0..n_parties).map(|_| SeatRng::from_os().unwrap()).collect();
            let mut tel1b = CoSnarkTelemetry::default();
            let _ = prove_co_prefix_binpcs_with_fault_injection_for_testing(
                cfg,
                &stmt,
                &bad_lin_shares,
                &mut rngs1b,
                vec![n_parties - 1],
                TamperSpec::None,
                Some(&mut tel1b),
                &mut BinTranscript::new(b"co-invalid-lin"),
            )
            .unwrap_err();
            assert_ne!(tel1.precheck_z_value, tel1b.precheck_z_value);

            // Case 2: Invalid quadratic gate (`A[0] * B[0] != C[0]`, linear constraints still valid!).
            let qb = stmt.quad_block.unwrap();
            let c0_slot = table_idx_to_data_slot(&plan, qb.c_word_offset).unwrap();
            witness[c0_slot] ^= 1;
            let bad_quad_shares = split_additive_binary_shares(&witness, n_parties).unwrap();
            let mut rngs2: Vec<SeatRng> = (0..n_parties).map(|_| SeatRng::from_os().unwrap()).collect();
            let mut tel2 = CoSnarkTelemetry::default();
            let err2 = prove_co_prefix_binpcs_with_fault_injection_for_testing(
                cfg,
                &stmt,
                &bad_quad_shares,
                &mut rngs2,
                vec![0],
                TamperSpec::None,
                Some(&mut tel2),
                &mut BinTranscript::new(b"co-invalid-quad"),
            )
            .unwrap_err();
            assert_eq!(err2, CoSnarkError::InvalidWitnessRelation);
            assert_eq!(tel2.emitted_commitments, 0);
            assert_eq!(tel2.emitted_quad_rounds, 0);
            assert_eq!(tel2.emitted_stage0_rounds, 0);
            assert_eq!(tel2.emitted_fibers, 0);
        }
    }

    #[test]
    fn co_prefix_binpcs_active_midround_tampering_identifiable_abort() {
        let plan = qrom128_hiding_plan();
        // Test full dishonest majority `(4, 5)` where ONLY seat `3` is honest and seats `{0, 1, 2, 4}`
        // are actively malicious!
        let n_parties = 5usize;
        let honest_seat = 3usize;
        let cfg = CoProverConfig::dishonest_majority(n_parties).unwrap();
        let (stmt, witness) = make_valid_prefix_instance(&plan, n_parties, 0x77);
        let shares = split_additive_binary_shares(&witness, n_parties).unwrap();

        let delta = BinExt::from_gf64(GF2_64(0xdead_beef_cafe_babe));
        let cases: &[(TamperSpec, usize, usize, usize)] = &[
            // (tamper, expected_culprit, max_quad_rounds_emitted, max_stage0_rounds_emitted)
            (TamperSpec::PreCheckShare { culprit: 0, delta }, 0, 0, 0),
            (TamperSpec::PreCheckMac { culprit: 4, delta }, 4, 0, 0),
            (TamperSpec::QuadSumcheckRoundShare { round: 2, culprit: 1, delta }, 1, 2, 0),
            (TamperSpec::QuadSumcheckRoundMac { round: 1, culprit: 2, delta }, 2, 1, 0),
            (TamperSpec::LaneEvalShare { culprit: 4, lane: 17, delta }, 4, 4, 0),
            (TamperSpec::LaneEvalMac { culprit: 0, lane: 63, delta }, 0, 4, 0),
            (TamperSpec::Stage0FoldRoundShare { round: 2, culprit: 2, delta }, 2, 4, 2),
            (TamperSpec::Stage0FoldRoundMac { round: 3, culprit: 1, delta }, 1, 4, 3),
            (TamperSpec::Stage1HandOffShare { culprit: 4, delta }, 4, 4, 5),
        ];

        for &(tamper, expected_culprit, max_q_rounds, max_s0_rounds) in cases {
            let mut rngs: Vec<SeatRng> = (0..n_parties)
                .map(|i| SeatRng::from_fixed_seed_for_testing([0x90 + i as u8; 32]))
                .collect();
            let mut tel = CoSnarkTelemetry::default();
            let res = prove_co_prefix_binpcs_with_fault_injection_for_testing(
                cfg,
                &stmt,
                &shares,
                &mut rngs,
                vec![honest_seat],
                tamper,
                Some(&mut tel),
                &mut BinTranscript::new(b"co-tamper"),
            );
            assert_eq!(
                res.unwrap_err(),
                CoSnarkError::IdentifiableAbort { culprit: expected_culprit },
                "failed culprit attribution for {tamper:?}"
            );
            assert_eq!(
                tel.emitted_quad_rounds, max_q_rounds,
                "mid-round quad abort leaked extra rounds for {tamper:?}"
            );
            assert_eq!(
                tel.emitted_stage0_rounds, max_s0_rounds,
                "mid-round stage0 abort leaked extra rounds for {tamper:?}"
            );
            assert_eq!(tel.emitted_fibers, 0, "aborted run must emit zero Stage-0 fibers");
        }
    }

    #[test]
    fn authenticated_pairs_match_expanded_weights_on_every_plane() {
        let mut rngs: Vec<_> = (1..=3).map(|i| SeatRng::from_fixed_seed_for_testing([i; 32])).collect();
        let net = PairwiseMacNetwork::new(3, &mut rngs, vec![0, 1, 2]);
        let mut rng = SeatRng::from_fixed_seed_for_testing([73; 32]);
        let check = |a: AuthBinExt, b: AuthBinExt| {
            assert_eq!(a.shares, b.shares);
            assert_eq!(a.tags, b.tags);
            assert_eq!(a.keys, b.keys);
        };
        let len = 1 << 16;
        let shares = (0..3).map(|_| (0..len).map(|_| rng.next_ext()).collect()).collect();
        let mut auth = AuthVec::authenticate_ext_rows(&net, shares, &mut rngs);
        let mut w: Vec<_> = (0..len).map(|_| rng.next_ext()).collect();
        while auth.len >= 2 {
            let (c0, c2) = auth.sumcheck_round_c0_c2(&net, &w);
            let mut lo = w.clone();
            let mut diff = w.clone();
            for (a, b) in lo.chunks_exact_mut(2).zip(diff.chunks_exact_mut(2)) {
                a[1] = BinExt::ZERO;
                let delta = b[0] ^ b[1];
                b.fill(delta);
            }
            check(c0, auth.dot_public(&lo));
            check(c2, auth.dot_public(&diff));
            let r = rng.next_ext();
            w = fold(&w, r);
            auth = auth.fold_var0(r);
        }

        // Cross the mask scratch boundary and exercise the short final strip.
        let shares = (0..3).map(|_| (0..513).map(|_| rng.next_ext()).collect()).collect();
        let mask = AuthVec::authenticate_ext_rows(&net, shares, &mut rngs);
        let words: Vec<Vec<_>> = (0..3).map(|_| (0..513).map(|_| rng.next_gf64()).collect()).collect();
        let data = AuthVec::authenticate_gf64_rows(&net, &words, &mut rngs);
        let rho = rng.next_ext();
        let expected: Vec<_> = (0..513).map(|i| data.get(i).add(&mask.get(i).scale(rho))).collect();
        let storage = mask.shares[0].as_ptr();
        let masked = mask.into_masked(&data, rho);
        assert_eq!(storage, masked.shares[0].as_ptr());
        for (i, want) in expected.into_iter().enumerate() {
            check(masked.get(i), want);
        }
    }

    #[test]
    fn co_zoda_qrom128_2_3_5_party_invalid_abort_and_identifiable_abort() {
        // Test Qrom128 collaborative Tensor ZODA across 2-party, 3-party, and (4, 5) dishonest majority!
        let plan = TensorZodaPlan::new(4, 4, 2, 2, ZodaSecurityTarget::Qrom128).unwrap();
        assert!(plan.soundness_bits >= 128.0);
        let mut rng = SeatRng::from_fixed_seed_for_testing([0x44; 32]);
        let witness: Vec<u64> = (0..plan.total_data_words()).map(|_| rng.next_u64()).collect();
        let witness_gf: Vec<GF2_64> = witness.iter().map(|&w| GF2_64(w)).collect();
        let r_row: Vec<BinExt> = (0..plan.row_vars).map(|_| rng.next_ext()).collect();
        let r_col: Vec<BinExt> = (0..plan.col_vars).map(|_| rng.next_ext()).collect();
        let flat_pt = [r_col.as_slice(), r_row.as_slice()].concat();
        let expected_eval = mle_eval_gf64(&witness_gf, &flat_pt);

        let lc = LinearWordConstraint {
            terms: vec![(0, rng.next_ext()), (17, rng.next_ext()), (255, rng.next_ext())],
            target: BinExt::ZERO,
        };
        let lc_target = lc
            .terms
            .iter()
            .fold(BinExt::ZERO, |acc, &(idx, c)| acc ^ c.mul_gf64(GF2_64(witness[idx])));
        let lcs = [LinearWordConstraint { terms: lc.terms, target: lc_target }];

        for n_parties in [2usize, 3, 5] {
            let cfg = CoProverConfig::dishonest_majority(n_parties).unwrap();
            let shares = split_additive_binary_shares(&witness, n_parties).unwrap();

            // 1. Valid collaborative Qrom128 Tensor ZODA proof accepted by single public verifier.
            let (com, proof, open_eval) = prove_co_zoda(
                cfg,
                &plan,
                &shares,
                &r_row,
                &r_col,
                expected_eval,
                &lcs,
                None,
                &mut BinTranscript::new(b"cozoda-qrom"),
            )
            .unwrap();
            assert_eq!(open_eval, expected_eval);
            let zoda_stmt = CoZodaStatement {
                plan: plan.clone(),
                n_parties,
                r_row: r_row.clone(),
                r_col: r_col.clone(),
                expected_eval,
                linear_constraints: lcs.to_vec(),
                hiding_shape: None,
            };
            let verified_eval = verify_co_zoda(
                &zoda_stmt,
                &com,
                &proof,
                &mut BinTranscript::new(b"cozoda-qrom"),
            )
            .unwrap();
            assert_eq!(verified_eval, expected_eval);
            assert!(proof.combined_sample_proof().is_some());
            let mut malformed = proof.clone();
            malformed.seat_y_cols.clear();
            assert!(malformed.combined_sample_proof().is_none());
            let mut malformed = proof.clone();
            malformed.seat_siblings_z.pop();
            assert!(malformed.combined_sample_proof().is_none());
            let mut malformed = proof.clone();
            malformed.seat_x_rows[1][0].pop();
            assert!(malformed.combined_sample_proof().is_none());
            let mut malformed = proof.clone();
            malformed.seat_y_cols[0][0].push(GF2_64::ZERO);
            assert!(malformed.combined_sample_proof().is_none());

            // Public verifier rejects tampered statement fields (expected_eval, linear_constraints, r_row).
            let mut bad_eval_stmt = zoda_stmt.clone();
            bad_eval_stmt.expected_eval ^= BinExt::ONE;
            assert!(
                verify_co_zoda(
                    &bad_eval_stmt,
                    &com,
                    &proof,
                    &mut BinTranscript::new(b"cozoda-qrom"),
                )
                .is_err()
            );
            let mut bad_lc_stmt = zoda_stmt.clone();
            bad_lc_stmt.linear_constraints[0].target ^= BinExt::ONE;
            assert!(
                verify_co_zoda(
                    &bad_lc_stmt,
                    &com,
                    &proof,
                    &mut BinTranscript::new(b"cozoda-qrom"),
                )
                .is_err()
            );
            let mut bad_pt_stmt = zoda_stmt.clone();
            bad_pt_stmt.r_row[0] ^= BinExt::ONE;
            assert!(
                verify_co_zoda(
                    &bad_pt_stmt,
                    &com,
                    &proof,
                    &mut BinTranscript::new(b"cozoda-qrom"),
                )
                .is_err()
            );

            // 2. Insufficient hiding padding explicitly rejected (never mislabeled as t-ZK!).
            let bad_hide = CoZodaHidingShape { data_rows: 8, data_cols: 8, hiding_rows: 8, hiding_cols: 8 };
            assert_eq!(
                prove_co_zoda(
                    cfg,
                    &plan,
                    &shares,
                    &r_row,
                    &r_col,
                    expected_eval,
                    &lcs,
                    Some(bad_hide),
                    &mut BinTranscript::new(b"cozoda-hide-fail"),
                )
                .unwrap_err(),
                CoSnarkError::InsufficientHidingPadding
            );

            // 3. Invalid witness aborts in pre-check with ZERO commitments or partials emitted.
            let mut tel = CoSnarkTelemetry::default();
            let mut seat_rngs: Vec<SeatRng> = (0..n_parties).map(|_| SeatRng::from_os().unwrap()).collect();
            let err = prove_co_zoda_with_fault_injection_for_testing(
                cfg,
                &plan,
                &shares,
                &r_row,
                &r_col,
                expected_eval ^ BinExt::ONE,
                &lcs,
                None,
                &mut seat_rngs,
                vec![0],
                TamperSpec::None,
                Some(&mut tel),
                &mut BinTranscript::new(b"cozoda-inv"),
            )
            .unwrap_err();
            assert_eq!(err, CoSnarkError::InvalidWitnessRelation);
            assert_eq!(tel.emitted_commitments, 0);
            assert_eq!(tel.emitted_stage0_rounds, 0);
            assert_eq!(tel.emitted_fibers, 0);

            // 4. Active tampering on coin commit-reveal, `y_r`, `w_r_prime`, and MACs yields exact `IdentifiableAbort { culprit }`.
            let culprit = n_parties - 1;
            for tamper in [
                TamperSpec::CoinCommitReveal { culprit },
                TamperSpec::ZodaPartialYShare { culprit, row: 3, delta: BinExt::ONE },
                TamperSpec::ZodaPartialWShare { culprit, col: 5, delta: BinExt::Y },
                TamperSpec::ZodaPartialMac { culprit, delta: BinExt::ONE },
            ] {
                let mut seat_rngs: Vec<SeatRng> = (0..n_parties)
                    .map(|i| SeatRng::from_fixed_seed_for_testing([0x60 + i as u8; 32]))
                    .collect();
                let res = prove_co_zoda_with_fault_injection_for_testing(
                    cfg,
                    &plan,
                    &shares,
                    &r_row,
                    &r_col,
                    expected_eval,
                    &lcs,
                    None,
                    &mut seat_rngs,
                    vec![0],
                    tamper,
                    None,
                    &mut BinTranscript::new(b"cozoda-tamper"),
                );
                assert_eq!(res.unwrap_err(), CoSnarkError::IdentifiableAbort { culprit });
            }
        }
    }

    #[test]
    fn co_zoda_0ofn_colluding_committee_bypassing_precheck_rejected_by_verifier() {
        // 0-of-N public-verifier soundness check:
        // All N seats collude (`0`-of-`N`), choose `r_row = 0, r_col = 0` so `X~(0, 0) = X[0]`
        // matches `expected_eval`, set `X[1] = 1` violating `LinearWordConstraint: X[1] == 0`,
        // bypass the Phase-0 MPC precheck, and execute Phases 1..3 to build a proof.
        // `verify_co_zoda` must reject deterministically!
        let plan = TensorZodaPlan::new(3, 3, 2, 2, ZodaSecurityTarget::Das80).unwrap();
        let n_parties = 3usize;
        let nr = plan.rows();
        let nc = plan.cols();
        let mut witness = vec![0u64; nr * nc];
        witness[0] = 0x1234_5678_9abc_def0;
        witness[1] = 1; // violates X[1] == 0 while leaving X~(0, 0) = X[0] untouched!
        let r_row = vec![BinExt::ZERO; plan.row_vars];
        let r_col = vec![BinExt::ZERO; plan.col_vars];
        let expected_eval = BinExt::from_gf64(GF2_64(witness[0]));
        let bad_lc = LinearWordConstraint {
            terms: vec![(1, BinExt::ONE)],
            target: BinExt::ZERO,
        };
        let bad_stmt = CoZodaStatement {
            plan: plan.clone(),
            n_parties,
            r_row: r_row.clone(),
            r_col: r_col.clone(),
            expected_eval,
            linear_constraints: vec![bad_lc],
            hiding_shape: None,
        };

        let mut rng = SeatRng::from_fixed_seed_for_testing([0x81; 32]);
        let shares = split_additive_binary_shares_with_rng(&witness, n_parties, &mut rng);
        let seat_mats: Vec<Vec<GF2_64>> = shares
            .iter()
            .map(|s| s.iter().map(|&w| GF2_64(w)).collect())
            .collect();
        let mut seat_rngs: Vec<SeatRng> = (0..n_parties)
            .map(|i| SeatRng::from_fixed_seed_for_testing([0x82 + i as u8; 32]))
            .collect();
        let net = PairwiseMacNetwork::new(n_parties, &mut seat_rngs, vec![0]);
        let mat_auth = AuthVec::authenticate_gf64_rows(&net, &seat_mats, &mut seat_rngs);

        // Colluding committee skips Phase 0 and runs Phases 1..3 directly against `bad_stmt`.
        let mut seat_commitments = Vec::with_capacity(n_parties);
        let mut seat_states = Vec::with_capacity(n_parties);
        for mat in &seat_mats {
            let (c_i, s_i) = commit_zoda(&plan, mat).unwrap();
            seat_commitments.push(c_i);
            seat_states.push(s_i);
        }
        let com = CoZodaCommitment {
            seat_commitments,
            hiding_mask_commitments: None,
        };
        let mut tp = BinTranscript::new(b"cozoda-0ofn-forge");
        absorb_co_zoda_statement_and_header(&bad_stmt, &com, &mut tp);
        let gamma = tp.challenge_ext();
        let g_r = eq_table(&r_col);
        let g_r_prime = eq_table(&r_row);
        let mut m_pub = vec![BinExt::ZERO; nr * nc];
        for r in 0..nr {
            for c in 0..nc {
                m_pub[r * nc + c] = g_r_prime[r] * g_r[c];
            }
        }
        m_pub[1] ^= gamma; // linear constraint X[1] == 0
        let mut running_claim = expected_eval; // false claim because X[1] = 1 != 0
        let mut work_auth = mat_auth.clone();
        let total_vars = plan.col_vars + plan.row_vars;
        let mut relation_sumcheck_rounds = Vec::with_capacity(total_vars);
        let mut z_star = Vec::with_capacity(total_vars);
        for _ in 0..total_vars {
            let (c0_a, c2_a) = work_auth.sumcheck_round_c0_c2(&net, &m_pub);
            let c0 = net.open_and_verify(&c0_a, None, None).unwrap();
            let c2 = net.open_and_verify(&c2_a, None, None).unwrap();
            let msg = [c0, c2];
            relation_sumcheck_rounds.push(msg);
            let c1 = running_claim ^ c2;
            tp.absorb_ext(b"cozod/rel_sc", &msg);
            let r_chal = tp.challenge_ext();
            running_claim = c0 ^ (r_chal * (c1 ^ (r_chal * c2)));
            z_star.push(r_chal);
            m_pub = fold(&m_pub, r_chal);
            work_auth = work_auth.fold_var0(r_chal);
        }
        let (z_col, z_row) = z_star.split_at(plan.col_vars);
        let g_z_col = eq_table(z_col);
        let g_z_row = eq_table(z_row);
        let (auth_y, auth_w) = mat_auth.tensor_partials(&g_z_row, &g_z_col);
        let check_plane = |expected: &AuthBinExt, actual: AuthBinExt| {
            assert_eq!(expected.shares, actual.shares);
            assert_eq!(expected.tags, actual.tags);
            assert_eq!(expected.keys, actual.keys);
        };
        let mut y_r = Vec::with_capacity(nr);
        for r in 0..nr {
            let mut acc = net.zero();
            for c in 0..nc {
                acc.add_assign(&mat_auth.get(r * nc + c).scale(g_z_col[c]));
            }
            check_plane(&acc, auth_y.get(r));
            y_r.push(net.open_and_verify(&acc, None, None).unwrap());
        }
        let mut w_r_prime = Vec::with_capacity(nc);
        for c in 0..nc {
            let mut acc = net.zero();
            for r in 0..nr {
                acc.add_assign(&mat_auth.get(r * nc + c).scale(g_z_row[r]));
            }
            check_plane(&acc, auth_w.get(c));
            w_r_prime.push(net.open_and_verify(&acc, None, None).unwrap());
        }
        tp.absorb_ext(b"cozod/y_r", &y_r);
        tp.absorb_ext(b"cozod/w_r_prime", &w_r_prime);
        let pow_nonce = if plan.pow_bits > 0 {
            let n_pow = tp.find_pow_nonce(b"cozod/pow", plan.pow_bits, None);
            tp.absorb_word(b"cozod/pow", n_pow);
            let _ = tp.draw_word();
            n_pow
        } else {
            0
        };
        let row_indices = draw_unique_zoda_samples(plan.sample_rows, plan.row_vars + plan.log_inv_rate_r, &mut tp);
        let col_indices = draw_unique_zoda_samples(plan.sample_cols, plan.col_vars + plan.log_inv_rate_c, &mut tp);
        let mut seat_x_rows = Vec::new();
        let mut seat_y_cols = Vec::new();
        let mut seat_siblings_x = Vec::new();
        let mut seat_siblings_y = Vec::new();
        let mut seat_siblings_z = Vec::new();
        for st in &seat_states {
            seat_x_rows.push(row_indices.iter().map(|&r| st.x_row(r).to_vec()).collect());
            seat_y_cols.push(col_indices.iter().map(|&c| st.y_col(c).to_vec()).collect());
            let rebuilt = open_zoda_seat_siblings(&plan, st.data(), &row_indices, &col_indices);
            assert_eq!(st.sample_siblings(&row_indices, &col_indices), rebuilt);
            let (sx, sy, sz) = rebuilt;
            seat_siblings_x.push(sx);
            seat_siblings_y.push(sy);
            seat_siblings_z.push(sz);
        }
        let forged_proof = CoZodaProof {
            relation_sumcheck_rounds,
            hiding_mask_sum: None,
            y_r,
            w_r_prime,
            seat_x_rows,
            seat_y_cols,
            seat_siblings_x,
            seat_siblings_y,
            seat_siblings_z,
            hiding_mask_openings: None,
            pow_nonce,
        };
        assert_eq!(
            verify_co_zoda(
                &bad_stmt,
                &com,
                &forged_proof,
                &mut BinTranscript::new(b"cozoda-0ofn-forge"),
            ),
            Err(CoSnarkError::VerificationFailed)
        );
    }

    #[test]
    fn co_zoda_hiding_mode_enforces_unmasked_eval_and_rejects_blinding_constraints() {
        // GeneralCodeThird at rate 1/4 reserves 196 samples plus five mask rows
        // on each axis. A 256-word side leaves 55 data positions.
        let plan = TensorZodaPlan::new(8, 8, 2, 2, ZodaSecurityTarget::Das80).unwrap();
        let nr = plan.rows();
        let nc = plan.cols();
        let hiding_rows = plan.sample_rows + 5;
        let hiding_cols = plan.sample_cols + 5;
        assert!(hiding_rows < nr && hiding_cols < nc);
        let hs = CoZodaHidingShape {
            data_rows: nr - hiding_rows,
            data_cols: nc - hiding_cols,
            hiding_rows,
            hiding_cols,
        };
        hs.validate(&plan).unwrap();

        let mut rng = SeatRng::from_fixed_seed_for_testing([0x73; 32]);
        let mut witness = vec![0u64; nr * nc];
        for r in 0..hs.data_rows {
            for c in 0..hs.data_cols {
                witness[r * nc + c] = rng.next_u64();
            }
        }
        // Even if caller puts garbage in the blinding region of input shares, `expected_eval` is
        // defined strictly over the unmasked `0..data_rows x 0..data_cols` logical submatrix.
        let r_row: Vec<BinExt> = (0..plan.row_vars).map(|_| rng.next_ext()).collect();
        let r_col: Vec<BinExt> = (0..plan.col_vars).map(|_| rng.next_ext()).collect();
        let g_r = eq_table(&r_col);
        let g_rp = eq_table(&r_row);
        let mut expected_eval = BinExt::ZERO;
        for r in 0..hs.data_rows {
            for c in 0..hs.data_cols {
                expected_eval ^= (g_rp[r] * g_r[c]).mul_gf64(GF2_64(witness[r * nc + c]));
            }
        }
        let c0 = rng.next_ext();
        let c1 = rng.next_ext();
        let idx1 = nc + 1; // (row = 1, col = 1), strictly inside data submatrix
        let lc = LinearWordConstraint {
            terms: vec![(0, c0), (idx1, c1)],
            target: c0.mul_gf64(GF2_64(witness[0])) ^ c1.mul_gf64(GF2_64(witness[idx1])),
        };

        let cfg = CoProverConfig::dishonest_majority(3).unwrap();
        let shares = split_additive_binary_shares_with_rng(&witness, 3, &mut rng);
        let (com, proof, open_eval) = prove_co_zoda(
            cfg,
            &plan,
            &shares,
            &r_row,
            &r_col,
            expected_eval,
            core::slice::from_ref(&lc),
            Some(hs),
            &mut BinTranscript::new(b"cozoda-hiding-e2e"),
        )
        .unwrap();
        assert_eq!(open_eval, expected_eval);
        assert!(com.hiding_mask_commitments.is_some());
        assert!(proof.hiding_mask_sum.is_some());
        assert!(proof.hiding_mask_openings.is_some());

        let stmt = CoZodaStatement {
            plan: plan.clone(),
            n_parties: 3,
            r_row: r_row.clone(),
            r_col: r_col.clone(),
            expected_eval,
            linear_constraints: vec![lc.clone()],
            hiding_shape: Some(hs),
        };
        let verified = verify_co_zoda(
            &stmt,
            &com,
            &proof,
            &mut BinTranscript::new(b"cozoda-hiding-e2e"),
        )
        .unwrap();
        assert_eq!(verified, expected_eval);

        // Wrong `expected_eval` under `hiding_shape = Some(hs)` is rejected in Phase 0 AND by verifier!
        assert_eq!(
            prove_co_zoda(
                cfg,
                &plan,
                &shares,
                &r_row,
                &r_col,
                expected_eval ^ BinExt::ONE,
                core::slice::from_ref(&lc),
                Some(hs),
                &mut BinTranscript::new(b"cozoda-hiding-bad-eval"),
            )
            .unwrap_err(),
            CoSnarkError::InvalidWitnessRelation
        );
        let mut bad_stmt = stmt.clone();
        bad_stmt.expected_eval ^= BinExt::ONE;
        assert!(
            verify_co_zoda(
                &bad_stmt,
                &com,
                &proof,
                &mut BinTranscript::new(b"cozoda-hiding-e2e"),
            )
            .is_err()
        );

        // Linear constraint touching hiding row or hiding column is rejected (`CoSnarkError::Shape`).
        for bad_idx in [hs.data_rows * nc, hs.data_cols] {
            let mut touch_hide = stmt.clone();
            touch_hide.linear_constraints.push(LinearWordConstraint {
                terms: vec![(bad_idx, BinExt::ONE)],
                target: BinExt::ZERO,
            });
            assert_eq!(touch_hide.validate(), Err(CoSnarkError::Shape));
        }
    }

    #[test]
    fn co_prefix_rejects_mutable_blinding_constraints_zero_lambda_and_device_only_state() {
        use crate::pcs::BinCommitment;
        use crate::pcs::prefix::{
            AcceleratedPrefixProverState, PrefixBinPcsAccelerator, PrefixOpeningCoins,
            with_prefix_accelerator,
        };

        let plan = qrom128_hiding_plan();
        let (stmt, witness) = make_valid_prefix_instance(&plan, 3, 0x99);
        let qb = stmt.quad_block.unwrap();
        let dt = qb.data_triples();

        // 1. LinearWordConstraint touching mutable upper halves of A/B/C or Char2Mask is rejected!
        for mutable_idx in [
            qb.a_word_offset + dt,
            qb.b_word_offset + dt,
            qb.c_word_offset + dt,
            qb.mask_word_offset,
        ] {
            let mut bad_stmt = stmt.clone();
            bad_stmt.linear_constraints.push(LinearWordConstraint {
                terms: vec![(mutable_idx, BinExt::ONE)],
                target: BinExt::ZERO,
            });
            assert_eq!(bad_stmt.validate(), Err(CoSnarkError::Shape));
        }

        // 2. Forced `lambda = 0` is deterministically rejected by Bar-Ilan-Beaver check,
        //    and `TamperSpec::CoinCommitReveal` triggers runtime `IdentifiableAbort`.
        let mut rngs: Vec<SeatRng> = (0..3)
            .map(|i| SeatRng::from_fixed_seed_for_testing([0xA0 + i as u8; 32]))
            .collect();
        let net = PairwiseMacNetwork::new(3, &mut rngs, vec![0]);
        let zero_lambda = net.zero();
        assert!(!net.verify_nonzero_lambda_candidate(&zero_lambda, &mut rngs).unwrap());
        let valid_lambda = net.sample_joint_nonzero_lambda(&mut rngs).unwrap();
        assert_ne!(net.open_and_verify(&valid_lambda, None, None).unwrap(), BinExt::ZERO);

        let shares = split_additive_binary_shares(&witness, 3).unwrap();
        let cfg = CoProverConfig::dishonest_majority(3).unwrap();
        let mut rngs_coin: Vec<SeatRng> = (0..3)
            .map(|i| SeatRng::from_fixed_seed_for_testing([0xB0 + i as u8; 32]))
            .collect();
        let coin_err = prove_co_prefix_binpcs_with_fault_injection_for_testing(
            cfg,
            &stmt,
            &shares,
            &mut rngs_coin,
            vec![0],
            TamperSpec::CoinCommitReveal { culprit: 2 },
            None,
            &mut BinTranscript::new(b"coin-fault"),
        )
        .unwrap_err();
        assert_eq!(coin_err, CoSnarkError::IdentifiableAbort { culprit: 2 });

        // 3. Device-only `PrefixProverState` without CPU Stage-0 rows returns clean `Err`, never panics!
        struct DummyAccelState;
        impl AcceleratedPrefixProverState for DummyAccelState {
            fn open_after_bind(
                &self,
                _plan: &PrefixBinPcs,
                _claims: &[(Vec<BinExt>, BinExt)],
                _words: Option<&WordClaim>,
                _t: &mut BinTranscript,
            ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
                Err(BinPcsError::Shape)
            }

            fn open_hiding_after_bind(
                &self,
                _plan: &PrefixBinPcs,
                _claims: &[(Vec<BinExt>, BinExt)],
                _words: Option<&WordClaim>,
                _t: &mut BinTranscript,
            ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
                Err(BinPcsError::Shape)
            }
        }
        struct DummyAccel;
        impl PrefixBinPcsAccelerator for DummyAccel {
            fn commit_active_rows(
                &self,
                _plan: &PrefixBinPcs,
                _active_words: &[u64],
            ) -> Result<(BinCommitment, Box<dyn AcceleratedPrefixProverState>), BinPcsError> {
                Ok((BinCommitment { root: [0x42; BIN_DIGEST_BYTES] }, Box::new(DummyAccelState)))
            }
        }
        let accel_res = with_prefix_accelerator(std::rc::Rc::new(DummyAccel), || {
            prove_co_prefix_binpcs(cfg, &stmt, &shares, &mut BinTranscript::new(b"co-accel"))
        });
        assert_eq!(accel_res.unwrap_err(), CoSnarkError::UnsupportedAcceleratedState);
    }
}

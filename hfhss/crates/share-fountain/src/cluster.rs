// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `(d, N)` packed Shamir cluster rounds with hedged, failover Kings.
//!
//! Every communication round of the native cluster path goes through [`ClusterSession::open_round`], which
//! opens a whole batch of sharings (every block / channel of a layer step) in ONE round:
//!
//! 1. **Signed contributions, straggler hedging.** Every live holder signs (Ed448) one message carrying its
//!    share of every sharing in the batch and sends it to each King of the round's hedge set. A King starts
//!    decoding as soon as the fastest `max_deg + 1 + 2 e_rem` contributions arrived (`e_rem` = Byzantine budget
//!    not yet spent on convicted holders), so up to `N - (deg_budget + 2e + 1)` dead or slow holders never stall a
//!    round.
//! 2. **In-band correction.** Each King runs the `SCRAPE` dual-codeword check over its arrival set and falls back
//!    to Berlekamp-Welch, so up to `e_rem` lying holders are corrected without a retry. The output of a correct
//!    decode is unique, so every honest King computes the same canonical broadcast and the same Merkle root over
//!    the per-holder payloads.
//! 3. **Hedged Kings, zero aborts.** Holders accept a root only when every King of the hedge set (`hedge >= 2`
//!    Kings, pairwise distinct vendors) signed it; the primary King delivers the payload with a Merkle path.
//!    - A withholding King is replaced by the next King of the deterministic schedule and leaves the rotation.
//!    - Disagreeing roots open a dispute. The Kings publish their signed arrival sets, anyone decodes a valid set
//!      to the canonical root, and every King that signed a different root is convicted with a
//!      [`SlashReceipt::KingForgedRoot`] (evidence: its signed root plus any valid arrival set). It leaves the
//!      rotation and its shares become erasures.
//!    - A King that hands one holder a payload off its own signed root only costs that holder a re-fetch from
//!      the next hedge King. Unsigned delivery complaints never evict anyone, so holders cannot frame Kings.
//! 4. **Exact blame.** Kings publish a [`SlashReceipt::HolderOffCodeword`] for every holder their decode
//!    corrected, and hedge Kings cross-check per-holder contribution digests, so a holder that signs two different
//!    contributions for one round is convicted by [`SlashReceipt::HolderEquivocation`]. A King that publishes a
//!    receipt that does not verify is itself convicted ([`SlashReceipt::KingFalseAccusation`]). Convicted holders
//!    become erasures: they stop consuming decoding radius.
//!
//! Soundness of step 3 needs at least one honest King per hedge set: the hedge set spans `hedge` distinct
//! vendors, so it holds whenever fewer than `hedge` vendors (or colluding Kings) are corrupt. `hedge = e + 1`
//! makes it unconditional at `hedge`x upload.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, SECRET_KEY_LEN, SIGNATURE_LEN};
use dregg_id::node::{EpochDirectory, ROLE_FOUNTAIN_HOLDER, ROLE_FOUNTAIN_KING};
use dregg_id::slash::{FraudKind, FraudProofEnvelope, FraudStatement};
use dreggference_wire::ed448_slash::AttestedCompFaultProof;

use crate::packed_pss::{
    berlekamp_welch_decode_mod, lagrange_matrix_mod, m61_add, m61_batch_inv, m61_sqrt, mod_dot, poly_eval_mod,
    DecodeError, FountainRng, PssContext, M61,
};
use crate::roster::{
    FraudStatementPqKey, HolderRoster, PqAttestation, SignedScrapeShareCommitment,
    SimulatedCommittee,
};

const DOMAIN: &[u8] = b"DRG-SF-CLUSTER-v1";

/// Domain-separated session id used by [`ClusterSession::deal_signed_scrape_sharing`] and
/// [`ClusterSession::sign_king_evals_scrape`] so `DRGCFLT1/M61/PAYLOAD/v1` commitments never
/// share a `(kind, epoch, session_id, round, operator)` slot with `open_round` messages.
pub fn scrape_dealing_session_id(session_id: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN);
    h.update(b"/scrape-dealing/v1");
    h.update(session_id);
    *h.finalize().as_bytes()
}

// =========================================================================================================
// Geometry, vendor diversity, errors
// =========================================================================================================

/// Cluster parameters: `N` holders, `l` slots, privacy threshold `t` (`d = t + l - 1`), Byzantine budget `e`
/// (lying or convicted holders), the King hedge width, and the degree budget: the highest polynomial degree
/// any round opens (`>= 2d`). Raising the budget to `2 (d + l - 1)` lets truncations skip their degree
/// reduction and lets `SwiGLU` keep `u` secret (see [`crate::cluster_layer`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClusterGeometry {
    pub n: usize,
    pub l: usize,
    pub t: usize,
    pub e: usize,
    pub hedge: usize,
    pub deg_budget: usize,
}

impl ClusterGeometry {
    pub fn d(&self) -> usize {
        self.t + self.l - 1
    }

    /// Degree of a sharing multiplied by one public degree-`(l - 1)` polynomial: `d + l - 1`.
    pub fn deg_high(&self) -> usize {
        self.d() + self.l - 1
    }

    /// Holders needed to open a degree-`deg_budget` sharing while correcting `e` liars.
    pub fn min_holders(&self) -> usize {
        self.deg_budget + 2 * self.e + 1
    }

    /// Dead or slow holders every round tolerates without waiting: `N - (deg_budget + 2e + 1)`.
    pub fn straggler_slack(&self) -> usize {
        self.n.saturating_sub(self.min_holders())
    }

    /// Smallest cluster with `stragglers` slack and degree budget `2d`: `N = 2d + 2e + stragglers + 1`.
    pub fn with_slack(t: usize, l: usize, e: usize, stragglers: usize, hedge: usize) -> Self {
        let d = t + l - 1;
        Self::with_budget(t, l, e, stragglers, hedge, 2 * d)
    }

    /// Smallest cluster with degree budget `2 (d + l - 1)`: `N = 2d + 2l - 2 + 2e + stragglers + 1`.
    pub fn with_slack_high(t: usize, l: usize, e: usize, stragglers: usize, hedge: usize) -> Self {
        let d = t + l - 1;
        Self::with_budget(t, l, e, stragglers, hedge, 2 * (d + l - 1))
    }

    pub fn with_budget(t: usize, l: usize, e: usize, stragglers: usize, hedge: usize, deg_budget: usize) -> Self {
        Self {
            n: deg_budget + 2 * e + stragglers + 1,
            l,
            t,
            e,
            hedge,
            deg_budget,
        }
    }

    pub fn validate(&self) -> Result<(), ClusterError> {
        if self.l == 0 || self.t == 0 || self.e == 0 {
            return Err(ClusterError::Geometry("l, t and e must be >= 1".into()));
        }
        if self.deg_budget < 2 * self.d() {
            return Err(ClusterError::Geometry(format!(
                "degree budget {} below 2d = {}",
                self.deg_budget,
                2 * self.d()
            )));
        }
        if self.n < self.min_holders() {
            return Err(ClusterError::Geometry(format!(
                "N = {} < deg_budget + 2e + 1 = {}: degree-{} openings could not correct e = {} liars",
                self.n,
                self.min_holders(),
                self.deg_budget,
                self.e
            )));
        }
        if self.hedge < 2 || self.hedge > self.n {
            return Err(ClusterError::Geometry(format!("hedge width {} must be in 2..=N", self.hedge)));
        }
        Ok(())
    }
}

/// Silicon / operator diversity of the holder set. No vendor may host more than `floor(t * num / den)`
/// holders, and that cap must stay `<= min(t, e)`: one compromised vendor then learns nothing (`<= t` shares)
/// and its lies stay inside the decoding radius (`<= e`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VendorDiversity {
    pub vendor_of: Vec<u32>,
    pub cap_num: usize,
    pub cap_den: usize,
}

impl VendorDiversity {
    /// Holders assigned round-robin to `vendors` vendors, capped at `t * num / den` per vendor.
    pub fn round_robin(n: usize, vendors: u32, cap_num: usize, cap_den: usize) -> Self {
        Self {
            vendor_of: (0..n).map(|i| (i as u32) % vendors).collect(),
            cap_num,
            cap_den,
        }
    }

    pub fn max_per_vendor(&self, t: usize) -> usize {
        t * self.cap_num / self.cap_den.max(1)
    }

    pub fn check(&self, geo: &ClusterGeometry) -> Result<(), ClusterError> {
        if self.vendor_of.len() != geo.n {
            return Err(ClusterError::Geometry("vendor map length != N".into()));
        }
        let cap = self.max_per_vendor(geo.t);
        if cap == 0 || cap > geo.t.min(geo.e) {
            return Err(ClusterError::Geometry(format!(
                "max_per_vendor = floor(t * {}/{}) = {cap} must be in 1..=min(t, e) = {}",
                self.cap_num,
                self.cap_den,
                geo.t.min(geo.e)
            )));
        }
        let mut count: BTreeMap<u32, usize> = BTreeMap::new();
        for &v in &self.vendor_of {
            *count.entry(v).or_default() += 1;
        }
        if count.len() < geo.hedge {
            return Err(ClusterError::Geometry(format!(
                "{} vendors cannot staff a hedge of {} distinct-vendor Kings",
                count.len(),
                geo.hedge
            )));
        }
        if let Some((&vendor, &c)) = count.iter().find(|(_, &c)| c > cap) {
            return Err(ClusterError::VendorCap { vendor, count: c, cap });
        }
        Ok(())
    }
}

/// Errors of the cluster path. None of them is caused by a bounded number of faults: they mean the fault
/// budget itself was exceeded or the parameters are invalid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClusterError {
    Geometry(String),
    VendorCap { vendor: u32, count: usize, cap: usize },
    /// Fewer live, unconvicted holders than a degree-`deg` opening needs to detect anything.
    InsufficientLiveHolders { live: usize, need: usize },
    /// More liars than the decoding radius of the live arrival set.
    BudgetExceeded(DecodeError),
    /// Every remaining King failed (more corrupt Kings than holders left in the rotation).
    KingsExhausted,
    /// A protocol step was called with inconsistent inputs (lengths, degrees, empty preprocessing pool).
    Usage(String),
    /// Slash evidence is malformed or does not match the roster.
    Evidence(String),
}

impl fmt::Display for ClusterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Geometry(s) => write!(f, "invalid cluster geometry: {s}"),
            Self::VendorCap { vendor, count, cap } => {
                write!(f, "vendor {vendor} hosts {count} holders, above max_per_vendor = {cap}")
            }
            Self::InsufficientLiveHolders { live, need } => {
                write!(f, "only {live} live holders, a verified opening needs {need}")
            }
            Self::BudgetExceeded(e) => write!(f, "Byzantine budget exceeded: {e}"),
            Self::KingsExhausted => write!(f, "no King left in the rotation"),
            Self::Usage(s) => write!(f, "cluster usage error: {s}"),
            Self::Evidence(s) => write!(f, "invalid slash evidence: {s}"),
        }
    }
}

impl std::error::Error for ClusterError {}

// =========================================================================================================
// Faults (test and simulation hooks)
// =========================================================================================================

/// What a node does in its holder role.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HolderBehavior {
    #[default]
    Honest,
    /// Never sends anything.
    Dead,
    /// Arrives `extra_ms` later than its honest latency.
    Slow { extra_ms: u32 },
    /// Adds `delta` to every share it contributes.
    Lie { delta: u64 },
    /// Honest to the first hedge King, adds `delta` in what it signs for every other King.
    Equivocate { delta: u64 },
    /// Deals malformed (wrong-degree) preprocessing sharings.
    BadDealer,
}

/// What a node does when it is King.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum KingBehavior {
    #[default]
    Honest,
    /// Never signs a root, never delivers, never publishes its arrival set.
    Withhold,
    /// Adds `delta` to slot 0 of the first sharing, signs the root of that forged broadcast and delivers it
    /// consistently. Refuses to publish its arrival set in a dispute.
    Forge { delta: u64 },
    /// Signs the canonical root but hands `victim` a corrupted payload.
    EquivocateDelivery { victim: usize },
    /// Signs the canonical root and accuses honest `victim` of lying.
    FalseBlame { victim: usize },
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NodeFault {
    pub holder: HolderBehavior,
    pub king: KingBehavior,
}

// =========================================================================================================
// Signed messages and slash receipts
// =========================================================================================================

/// What is opened for one sharing and how the King ships it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delivery {
    /// Every holder needs the public slot vector (`l` words down).
    Slots,
    /// Every holder needs only its own evaluations of the public degree-`(l - 1)` polynomials `derive(slots)`.
    Evals(Derive),
}

/// Public post-processing of opened slots into degree-`(l - 1)` polynomials evaluated per holder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Derive {
    /// `C(X)` itself (DIK degree reduction).
    Identity,
    /// `(c >> f, 1 - c_msb)` for dense `C_msb` truncation over `M61`.
    TruncCmsb { shift_f: u32 },
    /// `1 / sqrt(c)` (canonical root, `0` for `c = 0`) for Damgard random bits over `M61`.
    DamgardInvSqrt,
}

impl Derive {
    pub fn width(self) -> usize {
        match self {
            Self::Identity => 1,
            Self::TruncCmsb { .. } => 2,
            Self::DamgardInvSqrt => 1,
        }
    }

    pub fn apply(self, slots: &[u64]) -> Vec<Vec<u64>> {
        match self {
            Self::Identity => vec![slots.to_vec()],
            Self::TruncCmsb { shift_f } => vec![
                slots.iter().map(|&c| c >> shift_f).collect(),
                slots.iter().map(|&c| 1 - ((c >> 60) & 1)).collect(),
            ],
            Self::DamgardInvSqrt => {
                let roots: Vec<u64> = slots.iter().map(|&c| m61_sqrt(c).filter(|&r| r != 0).unwrap_or(1)).collect();
                let inv = m61_batch_inv(&roots);
                vec![slots.iter().zip(inv).map(|(&c, v)| if c == 0 { 0 } else { v }).collect()]
            }
        }
    }
}

/// Public description of one sharing in a round (part of the protocol schedule, bound into every root).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JobSpec {
    pub deg: usize,
    pub delivery: Delivery,
}

/// One sharing to open: the `N` holder shares, their degree bound and the delivery mode.
#[derive(Clone, Copy, Debug)]
pub struct OpenJob<'a> {
    pub shares: &'a [u64],
    pub deg: usize,
    pub delivery: Delivery,
}

/// A holder's signed contribution to one round: its share of every sharing in the batch.
///
/// `sig` is the holder's Ed448 signature over [`Self::statement`]: a `FraudKind::OffCodewordShare` statement for
/// `round` whose payload digest commits to `(session, round, holder, specs_digest, values)`. One honest holder
/// signs one contribution per round, so two signed contributions with different digests are an equivocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedContribution {
    pub holder: usize,
    pub round: u64,
    /// [`specs_digest`] of the round's job list: a receipt cannot re-interpret the values under other degrees.
    pub specs_digest: [u8; 32],
    pub values: Vec<u64>,
    pub sig: Ed448Signature,
}

impl SignedContribution {
    /// The canonical statement `sig` signs (`None` if `holder` is not in `roster`).
    pub fn statement(&self, session_id: &[u8; 32], roster: &HolderRoster) -> Option<FraudStatement> {
        let digest = contribution_digest(session_id, self.round, self.holder, &self.specs_digest, &self.values);
        roster.statement(self.holder, FraudKind::OffCodewordShare, session_id, self.round, digest)
    }

    fn verify(&self, session_id: &[u8; 32], roster: &HolderRoster) -> bool {
        self.statement(session_id, roster)
            .is_some_and(|st| roster.verify_member(self.holder, ROLE_FOUNTAIN_HOLDER, &st, &self.sig))
    }
}

/// A King's signed Merkle root over its broadcast for one round.
///
/// `sig` signs [`Self::statement`]: a `FraudKind::ForgedKingRoot` statement for `round` over
/// `(session, round, king, specs_digest, root)`. A King signs one root per round.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedRoot {
    pub king: usize,
    pub round: u64,
    /// [`specs_digest`] of the job list the King decoded under.
    pub specs_digest: [u8; 32],
    pub root: [u8; 32],
    pub sig: Ed448Signature,
}

impl SignedRoot {
    /// The canonical statement `sig` signs (`None` if `king` is not in `roster`).
    pub fn statement(&self, session_id: &[u8; 32], roster: &HolderRoster) -> Option<FraudStatement> {
        let digest = root_digest(session_id, self.round, self.king, &self.specs_digest, &self.root);
        roster.statement(self.king, FraudKind::ForgedKingRoot, session_id, self.round, digest)
    }

    fn verify(&self, session_id: &[u8; 32], roster: &HolderRoster) -> bool {
        self.statement(session_id, roster)
            .is_some_and(|st| roster.verify_member(self.king, ROLE_FOUNTAIN_KING, &st, &self.sig))
    }
}

/// A King's signed accusation against a holder.
///
/// `sig` signs [`Self::statement`]: a `FraudKind::FalseAccusation` statement over the canonical receipt bytes.
/// A King may sign many accusations per round, so the statement's `round_or_step` is the first 8 bytes (LE) of
/// the payload digest: distinct accusations never share an equivocation context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedAccusation {
    pub king: usize,
    pub receipt: Box<SlashReceipt>,
    pub sig: Ed448Signature,
}

impl SignedAccusation {
    /// The canonical statement `sig` signs (`None` if `king` is not in `roster`).
    pub fn statement(&self, session_id: &[u8; 32], roster: &HolderRoster) -> Option<FraudStatement> {
        accusation_statement(session_id, roster, self.king, &self.receipt)
    }

    fn verify(&self, session_id: &[u8; 32], roster: &HolderRoster) -> bool {
        self.statement(session_id, roster)
            .is_some_and(|st| roster.verify_member(self.king, ROLE_FOUNTAIN_KING, &st, &self.sig))
    }
}

/// Publicly verifiable conviction. [`Self::verify`] needs only the session id, the context, the roster and the
/// Byzantine budget; it never trusts the party that produced the receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlashReceipt {
    /// `contribution` is off the codeword fixed by the signed `arrivals` for sharing `job`.
    HolderOffCodeword {
        job: usize,
        specs: Vec<JobSpec>,
        contribution: SignedContribution,
        arrivals: Vec<SignedContribution>,
    },
    /// Two different contributions signed by one holder for one round.
    HolderEquivocation { a: SignedContribution, b: SignedContribution },
    /// `root` differs from the canonical root that the signed `arrivals` decode to.
    KingForgedRoot {
        root: SignedRoot,
        specs: Vec<JobSpec>,
        arrivals: Vec<SignedContribution>,
    },
    /// A King signed an accusation whose receipt does not verify.
    KingFalseAccusation { accusation: SignedAccusation },
    /// A dealer or King signed a `DRGCFLT1/M61/PAYLOAD/v1` (`FOUNTAIN_SCRAPE_PARITY`) share
    /// commitment whose evaluations violate the degree-`d` Reed-Solomon codeword mod `M61`.
    ScrapeParityFault {
        commitment: SignedScrapeShareCommitment,
    },
}

impl SlashReceipt {
    /// Magic header of [`Self::to_bytes`].
    pub const MAGIC: [u8; 8] = *b"DRGSFRC1";

    pub fn offender(&self) -> usize {
        match self {
            Self::HolderOffCodeword { contribution, .. } => contribution.holder,
            Self::HolderEquivocation { a, .. } => a.holder,
            Self::KingForgedRoot { root, .. } => root.king,
            Self::KingFalseAccusation { accusation } => accusation.king,
            Self::ScrapeParityFault { commitment } => commitment.signer,
        }
    }

    /// Maximum supported nesting depth for [`SlashReceipt::KingFalseAccusation`] (prevents stack-exhaustion DoS).
    pub const MAX_VERIFY_DEPTH: usize = 4;

    /// Verify the conviction from public data. `e_budget` bounds the liars any arrival set may contain.
    pub fn verify(&self, ctx: &PssContext, session_id: &[u8; 32], roster: &HolderRoster, e_budget: usize) -> bool {
        self.verify_with_depth(ctx, session_id, roster, e_budget, 0)
    }

    fn verify_with_depth(
        &self,
        ctx: &PssContext,
        session_id: &[u8; 32],
        roster: &HolderRoster,
        e_budget: usize,
        depth: usize,
    ) -> bool {
        if depth > Self::MAX_VERIFY_DEPTH {
            return false;
        }
        match self {
            Self::HolderOffCodeword {
                job,
                specs,
                contribution,
                arrivals,
            } => {
                if *job >= specs.len()
                    || contribution.holder >= ctx.n
                    || !verify_contribution(session_id, roster, contribution, Some(specs))
                {
                    return false;
                }
                // Bind the accused contribution to the exact same round as the arrival set (prevents cross-round framing!).
                if arrivals.is_empty() || contribution.round != arrivals[0].round {
                    return false;
                }
                if !verify_arrivals_set(ctx, session_id, roster, specs, arrivals, e_budget) {
                    return false;
                }
                let Some(poly) = decode_job_poly(ctx, specs[*job].deg, arrivals, *job) else {
                    return false;
                };
                // Any non-canonical value >= ctx.q is strictly off the canonical codeword (< ctx.q).
                let val = contribution.values[*job];
                val >= ctx.q || poly_eval_mod(&poly, ctx.alphas[contribution.holder], ctx.q) != val
            }
            Self::HolderEquivocation { a, b } => {
                a.holder < ctx.n
                    && a.holder == b.holder
                    && a.round == b.round
                    && (a.values != b.values || a.specs_digest != b.specs_digest)
                    && verify_contribution(session_id, roster, a, None)
                    && verify_contribution(session_id, roster, b, None)
            }
            Self::KingForgedRoot { root, specs, arrivals } => {
                if root.king >= ctx.n
                    || !root.verify(session_id, roster)
                    || root.specs_digest != specs_digest(session_id, root.round, specs)
                {
                    return false;
                }
                if arrivals.is_empty() || arrivals.iter().any(|c| c.round != root.round) {
                    return false;
                }
                let Some(slots) = decode_valid_arrivals(ctx, session_id, roster, specs, arrivals, e_budget) else {
                    return false;
                };
                Broadcast::build(ctx, session_id, root.round, specs, &slots).root != root.root
            }
            Self::KingFalseAccusation { accusation } => {
                if accusation.king >= ctx.n {
                    return false;
                }
                if receipt_depth(&accusation.receipt) + depth + 1 > Self::MAX_VERIFY_DEPTH {
                    return false;
                }
                accusation.verify(session_id, roster)
                    && !accusation.receipt.verify_with_depth(ctx, session_id, roster, e_budget, depth + 1)
            }
            Self::ScrapeParityFault { commitment } => {
                commitment.signer < ctx.n
                    && (commitment.session_id == *session_id
                        || commitment.session_id == scrape_dealing_session_id(session_id))
                    && commitment.verify_signature(roster)
                    && commitment.find_fault_subset().is_some()
            }
        }
    }

    /// Export a compact (`<= 600 B`), self-verifying `DRGCFLT1` (`FOUNTAIN_SCRAPE_PARITY`)
    /// witness for on-chain `OPEN_ED448_FRAUD_SLASH` (`purpose::COMPUTATIONAL_FAULT`) when this
    /// receipt is a [`Self::ScrapeParityFault`]. Returns `None` for other variants or honest codewords.
    pub fn to_onchain_comp_fault_witness(
        &self,
        roster: &HolderRoster,
    ) -> Option<AttestedCompFaultProof> {
        match self {
            Self::ScrapeParityFault { commitment } => commitment.to_onchain_comp_fault_witness(roster),
            _ => None,
        }
    }

    /// Export as a `dregg_id` [`FraudProofEnvelope`] whose `aux_evidence` is [`Self::to_bytes`].
    ///
    /// `stmt_a` / `sig_a` is the offender's own signed statement: the accused contribution (`OffCodewordShare`),
    /// the forged root (`ForgedKingRoot`) or the accusation (`FalseAccusation`); for
    /// [`Self::HolderEquivocation`] `equivocation_b` carries the second contribution. `FraudProofEnvelope::verify`
    /// therefore proves attribution only (the directory key signed that exact payload), and honest members sign
    /// statements of these kinds every round. Equivocation is the one self-contained conviction
    /// (`verify_equivocation`); every other variant convicts only through [`Self::from_fraud_envelope`] followed
    /// by [`Self::verify`] against the session context, the roster and the Byzantine budget.
    pub fn to_fraud_envelope(
        &self,
        session_id: &[u8; 32],
        roster: &HolderRoster,
    ) -> Result<FraudProofEnvelope, ClusterError> {
        let offender = self.offender();
        let missing = || ClusterError::Evidence(format!("offender {offender} is not in the roster"));
        let (stmt_a, sig_a, b) = match self {
            Self::HolderOffCodeword { contribution: c, .. } => (c.statement(session_id, roster), c.sig, None),
            Self::HolderEquivocation { a, b } => {
                if a.holder != b.holder {
                    return Err(ClusterError::Evidence("equivocation pair from two holders".into()));
                }
                let stmt_b = b.statement(session_id, roster).ok_or_else(missing)?;
                (a.statement(session_id, roster), a.sig, Some((stmt_b, b.sig)))
            }
            Self::KingForgedRoot { root, .. } => (root.statement(session_id, roster), root.sig, None),
            Self::KingFalseAccusation { accusation } => (accusation.statement(session_id, roster), accusation.sig, None),
            Self::ScrapeParityFault { commitment } => (commitment.statement(roster), commitment.sig, None),
        };
        let stmt_a = stmt_a.ok_or_else(missing)?;
        roster.envelope(offender, stmt_a, sig_a, b, self.to_bytes()).ok_or_else(missing)
    }

    /// Recover the receipt from `env.aux_evidence`, requiring `env` to be exactly the envelope
    /// [`Self::to_fraud_envelope`] produces for it. The caller still runs [`Self::verify`] to convict.
    pub fn from_fraud_envelope(
        env: &FraudProofEnvelope,
        session_id: &[u8; 32],
        roster: &HolderRoster,
    ) -> Result<Self, ClusterError> {
        let receipt = Self::from_bytes(&env.aux_evidence)?;
        if receipt.to_fraud_envelope(session_id, roster)? != *env {
            return Err(ClusterError::Evidence("envelope statements do not match its aux_evidence".into()));
        }
        Ok(receipt)
    }

    /// Canonical, injective byte encoding (also the preimage of every accusation digest).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Self::MAGIC.to_vec();
        self.encode(&mut out);
        out
    }

    /// Strict inverse of [`Self::to_bytes`]: rejects trailing bytes, unknown tags and nesting deeper than
    /// [`Self::MAX_VERIFY_DEPTH`] + 1.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ClusterError> {
        let mut r = Reader { bytes, pos: 0 };
        if r.take(8)? != Self::MAGIC {
            return Err(ClusterError::Evidence("bad slash receipt magic".into()));
        }
        let receipt = Self::decode(&mut r, 0)?;
        if r.pos != bytes.len() {
            return Err(ClusterError::Evidence("trailing bytes after slash receipt".into()));
        }
        Ok(receipt)
    }

    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::HolderOffCodeword {
                job,
                specs,
                contribution,
                arrivals,
            } => {
                out.push(1);
                out.extend_from_slice(&(*job as u64).to_le_bytes());
                encode_specs(out, specs);
                encode_contribution(out, contribution);
                encode_arrivals(out, arrivals);
            }
            Self::HolderEquivocation { a, b } => {
                out.push(2);
                encode_contribution(out, a);
                encode_contribution(out, b);
            }
            Self::KingForgedRoot { root, specs, arrivals } => {
                out.push(3);
                out.extend_from_slice(&(root.king as u64).to_le_bytes());
                out.extend_from_slice(&root.round.to_le_bytes());
                out.extend_from_slice(&root.specs_digest);
                out.extend_from_slice(&root.root);
                out.extend_from_slice(&root.sig.0);
                encode_specs(out, specs);
                encode_arrivals(out, arrivals);
            }
            Self::KingFalseAccusation { accusation } => {
                out.push(4);
                out.extend_from_slice(&(accusation.king as u64).to_le_bytes());
                out.extend_from_slice(&accusation.sig.0);
                accusation.receipt.encode(out);
            }
            Self::ScrapeParityFault { commitment } => {
                out.push(5);
                out.push(commitment.kind as u8);
                out.extend_from_slice(&(commitment.signer as u64).to_le_bytes());
                out.extend_from_slice(&commitment.session_id);
                out.extend_from_slice(&commitment.round.to_le_bytes());
                out.push(commitment.degree_d);
                out.push(commitment.depth);
                out.extend_from_slice(&commitment.specs_digest);
                out.extend_from_slice(&(commitment.shares.len() as u32).to_le_bytes());
                for &(x, y) in &commitment.shares {
                    out.extend_from_slice(&x.to_le_bytes());
                    out.extend_from_slice(&y.to_le_bytes());
                }
                out.extend_from_slice(&commitment.shares_root);
                out.extend_from_slice(&commitment.sig.0);
                out.extend_from_slice(&commitment.pq.pk);
                out.extend_from_slice(&commitment.pq.signature);
            }
        }
    }

    fn decode(r: &mut Reader<'_>, depth: usize) -> Result<Self, ClusterError> {
        if depth > Self::MAX_VERIFY_DEPTH + 1 {
            return Err(ClusterError::Evidence("slash receipt nesting too deep".into()));
        }
        match r.u8()? {
            1 => {
                let job = r.usize()?;
                let specs = r.specs()?;
                let contribution = r.contribution()?;
                let arrivals = r.arrivals()?;
                Ok(Self::HolderOffCodeword {
                    job,
                    specs,
                    contribution,
                    arrivals,
                })
            }
            2 => Ok(Self::HolderEquivocation {
                a: r.contribution()?,
                b: r.contribution()?,
            }),
            3 => {
                let root = SignedRoot {
                    king: r.usize()?,
                    round: r.u64()?,
                    specs_digest: r.arr32()?,
                    root: r.arr32()?,
                    sig: r.sig()?,
                };
                Ok(Self::KingForgedRoot {
                    root,
                    specs: r.specs()?,
                    arrivals: r.arrivals()?,
                })
            }
            4 => {
                let king = r.usize()?;
                let sig = r.sig()?;
                let receipt = Box::new(Self::decode(r, depth + 1)?);
                Ok(Self::KingFalseAccusation {
                    accusation: SignedAccusation { king, receipt, sig },
                })
            }
            5 => {
                let kind_byte = r.u8()?;
                let kind = match FraudKind::from_u8(kind_byte) {
                    Ok(k @ (FraudKind::OffCodewordShare | FraudKind::ForgedKingRoot)) => k,
                    _ => return Err(ClusterError::Evidence("invalid SCRAPE fraud kind".into())),
                };
                let signer = r.usize()?;
                let session_id = r.arr32()?;
                let round = r.u64()?;
                let degree_d = r.u8()?;
                let tree_depth = r.u8()?;
                let specs_digest = r.arr32()?;
                let n = r.count(16)?;
                let mut shares = Vec::with_capacity(n);
                for _ in 0..n {
                    let x = r.u64()?;
                    let y = r.u64()?;
                    shares.push((x, y));
                }
                let shares_root = r.arr32()?;
                let sig = r.sig()?;
                let pq = PqAttestation::read(r.take(PqAttestation::LEN)?)
                    .ok_or_else(|| ClusterError::Evidence("truncated SCRAPE PQ attestation".into()))?;
                Ok(Self::ScrapeParityFault {
                    commitment: SignedScrapeShareCommitment {
                        kind,
                        signer,
                        session_id,
                        round,
                        degree_d,
                        depth: tree_depth,
                        specs_digest,
                        shares,
                        shares_root,
                        sig,
                        pq,
                    },
                })
            }
            _ => Err(ClusterError::Evidence("unknown slash receipt tag".into())),
        }
    }
}

fn encode_specs(out: &mut Vec<u8>, specs: &[JobSpec]) {
    out.extend_from_slice(&(specs.len() as u32).to_le_bytes());
    for spec in specs {
        out.extend_from_slice(&(spec.deg as u64).to_le_bytes());
        match spec.delivery {
            Delivery::Slots => out.push(0),
            Delivery::Evals(Derive::Identity) => out.push(1),
            Delivery::Evals(Derive::TruncCmsb { shift_f }) => {
                out.push(2);
                out.extend_from_slice(&shift_f.to_le_bytes());
            }
            Delivery::Evals(Derive::DamgardInvSqrt) => out.push(3),
        }
    }
}

fn encode_contribution(out: &mut Vec<u8>, c: &SignedContribution) {
    out.extend_from_slice(&(c.holder as u64).to_le_bytes());
    out.extend_from_slice(&c.round.to_le_bytes());
    out.extend_from_slice(&c.specs_digest);
    out.extend_from_slice(&(c.values.len() as u32).to_le_bytes());
    for v in &c.values {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&c.sig.0);
}

fn encode_arrivals(out: &mut Vec<u8>, arrivals: &[SignedContribution]) {
    out.extend_from_slice(&(arrivals.len() as u32).to_le_bytes());
    for c in arrivals {
        encode_contribution(out, c);
    }
}

/// Bounds-checked cursor for [`SlashReceipt::from_bytes`].
struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], ClusterError> {
        let end = self.pos.checked_add(n).filter(|&e| e <= self.bytes.len());
        let end = end.ok_or_else(|| ClusterError::Evidence("truncated slash receipt".into()))?;
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn u8(&mut self) -> Result<u8, ClusterError> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32, ClusterError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u64(&mut self) -> Result<u64, ClusterError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn usize(&mut self) -> Result<usize, ClusterError> {
        usize::try_from(self.u64()?).map_err(|_| ClusterError::Evidence("index exceeds usize".into()))
    }

    fn arr32(&mut self) -> Result<[u8; 32], ClusterError> {
        Ok(self.take(32)?.try_into().unwrap())
    }

    fn sig(&mut self) -> Result<Ed448Signature, ClusterError> {
        Ok(Ed448Signature(self.take(SIGNATURE_LEN)?.try_into().unwrap()))
    }

    /// Length prefix of a list whose elements take at least `min_len` bytes each (caps allocation by input size).
    fn count(&mut self, min_len: usize) -> Result<usize, ClusterError> {
        let n = self.u32()? as usize;
        if n.saturating_mul(min_len) > self.bytes.len() - self.pos {
            return Err(ClusterError::Evidence("slash receipt list longer than its input".into()));
        }
        Ok(n)
    }

    fn specs(&mut self) -> Result<Vec<JobSpec>, ClusterError> {
        let n = self.count(9)?;
        (0..n)
            .map(|_| {
                let deg = self.usize()?;
                let delivery = match self.u8()? {
                    0 => Delivery::Slots,
                    1 => Delivery::Evals(Derive::Identity),
                    2 => Delivery::Evals(Derive::TruncCmsb { shift_f: self.u32()? }),
                    3 => Delivery::Evals(Derive::DamgardInvSqrt),
                    _ => return Err(ClusterError::Evidence("unknown delivery tag".into())),
                };
                Ok(JobSpec { deg, delivery })
            })
            .collect()
    }

    fn contribution(&mut self) -> Result<SignedContribution, ClusterError> {
        let holder = self.usize()?;
        let round = self.u64()?;
        let specs_digest = self.arr32()?;
        let n = self.count(8)?;
        let values = (0..n).map(|_| self.u64()).collect::<Result<_, _>>()?;
        Ok(SignedContribution {
            holder,
            round,
            specs_digest,
            values,
            sig: self.sig()?,
        })
    }

    fn arrivals(&mut self) -> Result<Vec<SignedContribution>, ClusterError> {
        let n = self.count(8 + 8 + 32 + 4 + SIGNATURE_LEN)?;
        (0..n).map(|_| self.contribution()).collect()
    }
}

/// Third-party sequential verification of an ordered conviction transcript against the session's initial
/// Byzantine budget `initial_e`, decrementing the remaining liar budget after each newly convicted offender.
pub fn verify_slash_sequence(
    ctx: &PssContext,
    session_id: &[u8; 32],
    roster: &HolderRoster,
    initial_e: usize,
    receipts: &[SlashReceipt],
) -> bool {
    let mut convicted: BTreeSet<usize> = BTreeSet::new();
    for receipt in receipts {
        let e_rem = initial_e.saturating_sub(convicted.len());
        if !receipt.verify(ctx, session_id, roster, e_rem) {
            return false;
        }
        convicted.insert(receipt.offender());
    }
    true
}

/// Digest of a round's public job list (degrees and delivery modes), bound into every signed message.
pub fn specs_digest(session_id: &[u8; 32], round: u64, specs: &[JobSpec]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN);
    h.update(b"/specs");
    h.update(session_id);
    h.update(&round.to_le_bytes());
    h.update(&(specs.len() as u64).to_le_bytes());
    for spec in specs {
        h.update(&(spec.deg as u64).to_le_bytes());
        match spec.delivery {
            Delivery::Slots => h.update(&[0]),
            Delivery::Evals(Derive::Identity) => h.update(&[1]),
            Delivery::Evals(Derive::TruncCmsb { shift_f }) => h.update(&[2]).update(&shift_f.to_le_bytes()),
            Delivery::Evals(Derive::DamgardInvSqrt) => h.update(&[3]),
        };
    }
    *h.finalize().as_bytes()
}

fn contribution_digest(session_id: &[u8; 32], round: u64, holder: usize, specs: &[u8; 32], values: &[u64]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN);
    h.update(b"/contribution");
    h.update(session_id);
    h.update(&round.to_le_bytes());
    h.update(&(holder as u64).to_le_bytes());
    h.update(specs);
    h.update(&(values.len() as u64).to_le_bytes());
    for v in values {
        h.update(&v.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

fn root_digest(session_id: &[u8; 32], round: u64, king: usize, specs: &[u8; 32], root: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN);
    h.update(b"/root");
    h.update(session_id);
    h.update(&round.to_le_bytes());
    h.update(&(king as u64).to_le_bytes());
    h.update(specs);
    h.update(root);
    *h.finalize().as_bytes()
}

fn receipt_depth(receipt: &SlashReceipt) -> usize {
    match receipt {
        SlashReceipt::KingFalseAccusation { accusation } => 1 + receipt_depth(&accusation.receipt),
        _ => 0,
    }
}

fn accusation_statement(
    session_id: &[u8; 32],
    roster: &HolderRoster,
    king: usize,
    receipt: &SlashReceipt,
) -> Option<FraudStatement> {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN);
    h.update(b"/accusation/v3");
    h.update(session_id);
    h.update(&(king as u64).to_le_bytes());
    h.update(&receipt.to_bytes());
    let digest = *h.finalize().as_bytes();
    let step = u64::from_le_bytes(digest[..8].try_into().unwrap());
    roster.statement(king, FraudKind::FalseAccusation, session_id, step, digest)
}

fn verify_contribution(
    session_id: &[u8; 32],
    roster: &HolderRoster,
    c: &SignedContribution,
    specs: Option<&[JobSpec]>,
) -> bool {
    if let Some(specs) = specs {
        if c.values.len() != specs.len() || c.specs_digest != specs_digest(session_id, c.round, specs) {
            return false;
        }
    }
    c.verify(session_id, roster)
}

/// Fast SIMD-accelerated canonical dot product mod `q`.
#[inline]
fn fast_dot_mod(a: &[u64], b: &[u64], q: u64) -> u64 {
    if q == M61 {
        crate::simd_m61::m61_dot_simd(a, b)
    } else if q == crate::packed_pss::Q_STREAM {
        crate::simd_m61::qstream_dot_simd(a, b)
    } else {
        mod_dot(a, b, q)
    }
}

/// Verify arrival set header invariants: non-empty, large enough for `max_deg + 1 + 2 * e_budget`,
/// single round, distinct in-bounds holders `< ctx.n`, and valid Ed448 contribution signatures binding `specs`.
fn verify_arrivals_set(
    ctx: &PssContext,
    session_id: &[u8; 32],
    roster: &HolderRoster,
    specs: &[JobSpec],
    arrivals: &[SignedContribution],
    e_budget: usize,
) -> bool {
    let Some(max_deg) = specs.iter().map(|s| s.deg).max() else {
        return false;
    };
    if arrivals.len() < max_deg + 1 + 2 * e_budget {
        return false;
    }
    let round = arrivals[0].round;
    let sd = specs_digest(session_id, round, specs);
    let mut seen = BTreeSet::new();
    for c in arrivals {
        if c.round != round
            || c.holder >= ctx.n
            || c.values.len() != specs.len()
            || c.specs_digest != sd
            || !seen.insert(c.holder)
            || !c.verify(session_id, roster)
        {
            return false;
        }
    }
    true
}

/// Arrival sets used as evidence must be signed, duplicate-free, from one round, and large enough that
/// `e_budget` liars inside them cannot move the decode: `max_deg + 1 + 2 e_budget` contributions.
fn decode_valid_arrivals(
    ctx: &PssContext,
    session_id: &[u8; 32],
    roster: &HolderRoster,
    specs: &[JobSpec],
    arrivals: &[SignedContribution],
    e_budget: usize,
) -> Option<Vec<Vec<u64>>> {
    if !verify_arrivals_set(ctx, session_id, roster, specs, arrivals, e_budget) {
        return None;
    }
    let (slots, _) = king_decode(ctx, arrivals[0].round, specs, arrivals).ok()?;
    Some(slots)
}

/// Decode a single job's polynomial over canonical (`< ctx.q`) arrivals; any out-of-range (`>= ctx.q`)
/// arrival is treated as an erasure/liar rather than corrupting modular field arithmetic.
fn decode_job_poly(ctx: &PssContext, deg: usize, arrivals: &[SignedContribution], job: usize) -> Option<Vec<u64>> {
    let mut xs = Vec::with_capacity(arrivals.len());
    let mut ys = Vec::with_capacity(arrivals.len());
    for c in arrivals {
        if c.holder >= ctx.n {
            return None;
        }
        let v = c.values[job];
        if v < ctx.q {
            xs.push(ctx.alphas[c.holder]);
            ys.push(v);
        }
    }
    if xs.len() < deg + 1 {
        return None;
    }
    berlekamp_welch_decode_mod(&xs, &ys, deg, ctx.q).ok().map(|bw| bw.poly)
}

/// Derive one Fiat-Shamir `SCRAPE` challenge `rho` binding all canonical jobs sharing degree `deg`,
/// then precompute the single dual-codeword vector `v_perp` shared across all those jobs (`O(m)` once per `deg`).
fn batch_scrape_weights(
    round: u64,
    q: u64,
    deg: usize,
    l: usize,
    xs: &[u64],
    bary: &[u64],
    arrivals: &[SignedContribution],
    job_indices: &[usize],
) -> Vec<u64> {
    let m = xs.len();
    let mut h = blake3::Hasher::new();
    h.update(b"DRG-SCRAPE-FS-v1/cluster-king-batch");
    h.update(&round.to_le_bytes());
    h.update(&q.to_le_bytes());
    h.update(&(deg as u64).to_le_bytes());
    h.update(&(l as u64).to_le_bytes());
    h.update(&(m as u64).to_le_bytes());
    for &x in xs {
        h.update(&x.to_le_bytes());
    }
    h.update(&(job_indices.len() as u64).to_le_bytes());
    for &j in job_indices {
        for c in arrivals {
            h.update(&c.values[j].to_le_bytes());
        }
    }
    let mut xof = h.finalize_xof();
    let mask = q.next_power_of_two() - 1;
    let mut word = [0u8; 8];
    let rho = loop {
        xof.fill(&mut word);
        let v = u64::from_le_bytes(word) & mask;
        if v != 0 && v < q {
            break v;
        }
    };
    crate::packed_pss::scrape_dual_weights(xs, bary, deg, rho, q)
}

/// Canonical slots of every sharing, and the sharings each corrected holder lied in.
type KingDecode = (Vec<Vec<u64>>, BTreeMap<usize, Vec<usize>>);

/// Deterministic King decode of every sharing from one arrival set: batched `SCRAPE` per distinct degree
/// (one `v_perp` dual vector per degree instead of per job), fast interpolation of the first `deg + 1`,
/// or Berlekamp-Welch with out-of-range (`>= q`) and off-codeword holders returned in `blamed`.
fn king_decode(
    ctx: &PssContext,
    round: u64,
    specs: &[JobSpec],
    arrivals: &[SignedContribution],
) -> Result<KingDecode, DecodeError> {
    let m = arrivals.len();
    let ids: Vec<usize> = arrivals.iter().map(|c| c.holder).collect();
    let xs: Vec<u64> = ids.iter().map(|&h| ctx.alphas[h]).collect();
    let bary = ctx.subset_barycentric_weights(&ids, &xs);
    let mut deg_jobs: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut job_has_oob = vec![false; specs.len()];
    for (j, spec) in specs.iter().enumerate() {
        if m < spec.deg + 2 {
            return Err(DecodeError::NoRedundancy { deg: spec.deg, received: m });
        }
        if arrivals.iter().any(|c| c.values[j] >= ctx.q) {
            job_has_oob[j] = true;
        } else {
            deg_jobs.entry(spec.deg).or_default().push(j);
        }
    }

    let mut dual_by_deg: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
    for (&deg, indices) in &deg_jobs {
        dual_by_deg.insert(deg, batch_scrape_weights(round, ctx.q, deg, ctx.l, &xs, &bary, arrivals, indices));
    }

    let mut interp: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
    let mut slots_out = Vec::with_capacity(specs.len());
    let mut blamed: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut ys = vec![0u64; m];
    for (j, spec) in specs.iter().enumerate() {
        let deg = spec.deg;
        if job_has_oob[j] {
            let mut valid_xs = Vec::with_capacity(m);
            let mut valid_ys = Vec::with_capacity(m);
            let mut valid_holders = Vec::with_capacity(m);
            for c in arrivals {
                let v = c.values[j];
                if v < ctx.q {
                    valid_xs.push(ctx.alphas[c.holder]);
                    valid_ys.push(v);
                    valid_holders.push(c.holder);
                } else {
                    blamed.entry(c.holder).or_default().push(j);
                }
            }
            if valid_xs.len() < deg + 1 {
                return Err(DecodeError::NoRedundancy { deg, received: valid_xs.len() });
            }
            let bw = berlekamp_welch_decode_mod(&valid_xs, &valid_ys, deg, ctx.q)?;
            let mut sl = vec![0u64; ctx.l];
            if ctx.q == M61 {
                crate::simd_m61::m61_horner_eval_multi(&bw.poly, &ctx.betas, None, &mut sl);
            } else {
                for s in 0..ctx.l {
                    sl[s] = poly_eval_mod(&bw.poly, ctx.betas[s], ctx.q);
                }
            }
            slots_out.push(sl);
            for pos in bw.liar_positions {
                blamed.entry(valid_holders[pos]).or_default().push(j);
            }
            continue;
        }
        for (y, c) in ys.iter_mut().zip(arrivals) {
            *y = c.values[j];
        }
        let weights = &dual_by_deg[&deg];
        if fast_dot_mod(weights, &ys, ctx.q) == 0 {
            let k = deg + 1;
            let flat_mat = interp.entry(deg).or_insert_with(|| {
                let mat = lagrange_matrix_mod(&xs[..k], &ctx.betas, ctx.q);
                let mut flat = Vec::with_capacity(ctx.l * k);
                for row in &mat {
                    flat.extend_from_slice(row);
                }
                flat
            });
            let mut sl = vec![0u64; ctx.l];
            if ctx.q == M61 {
                crate::simd_m61::m61_matvec_flat(flat_mat, ctx.l, k, &ys[..k], &mut sl);
            } else if ctx.q == crate::packed_pss::Q_STREAM {
                crate::simd_m61::qstream_matvec_flat(flat_mat, ctx.l, k, &ys[..k], &mut sl);
            } else {
                for s in 0..ctx.l {
                    sl[s] = fast_dot_mod(&flat_mat[s * k..(s + 1) * k], &ys[..k], ctx.q);
                }
            }
            slots_out.push(sl);
        } else {
            let bw = berlekamp_welch_decode_mod(&xs, &ys, deg, ctx.q)?;
            let mut sl = vec![0u64; ctx.l];
            if ctx.q == M61 {
                crate::simd_m61::m61_horner_eval_multi(&bw.poly, &ctx.betas, None, &mut sl);
            } else {
                for s in 0..ctx.l {
                    sl[s] = poly_eval_mod(&bw.poly, ctx.betas[s], ctx.q);
                }
            }
            slots_out.push(sl);
            for pos in bw.liar_positions {
                blamed.entry(arrivals[pos].holder).or_default().push(j);
            }
        }
    }
    Ok((slots_out, blamed))
}

// =========================================================================================================
// Broadcast payloads and Merkle commitments
// =========================================================================================================

fn hash_leaf(session_id: &[u8; 32], round: u64, holder: usize, evals: &[u64]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN);
    h.update(b"/leaf");
    h.update(session_id);
    h.update(&round.to_le_bytes());
    h.update(&(holder as u64).to_le_bytes());
    for v in evals {
        h.update(&v.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

fn hash_node(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN);
    h.update(b"/node");
    h.update(a);
    h.update(b);
    *h.finalize().as_bytes()
}

fn merkle_levels(leaves: Vec<[u8; 32]>) -> Vec<Vec<[u8; 32]>> {
    let mut levels = vec![leaves];
    while levels.last().map_or(0, Vec::len) > 1 {
        let prev = levels.last().unwrap();
        let next: Vec<[u8; 32]> = prev
            .chunks(2)
            .map(|c| hash_node(&c[0], c.get(1).unwrap_or(&c[0])))
            .collect();
        levels.push(next);
    }
    levels
}

fn merkle_path(levels: &[Vec<[u8; 32]>], mut idx: usize) -> Vec<[u8; 32]> {
    let mut path = Vec::with_capacity(levels.len());
    for level in &levels[..levels.len() - 1] {
        let sib = idx ^ 1;
        path.push(*level.get(sib).unwrap_or(&level[idx]));
        idx >>= 1;
    }
    path
}

/// The canonical broadcast of one round: public slots of every [`Delivery::Slots`] sharing, per-holder
/// evaluations of every [`Delivery::Evals`] sharing, and the Merkle commitment to both.
#[derive(Clone, Debug)]
struct Broadcast {
    slots: Vec<Vec<u64>>,
    /// `holder_evals[i]` = holder `i`'s payload (concatenated over `Evals` sharings and derived polynomials).
    holder_evals: Vec<Vec<u64>>,
    levels: Vec<Vec<[u8; 32]>>,
    root: [u8; 32],
}

impl Broadcast {
    fn build(ctx: &PssContext, session_id: &[u8; 32], round: u64, specs: &[JobSpec], slots: &[Vec<u64>]) -> Self {
        let mut common = blake3::Hasher::new();
        common.update(DOMAIN);
        common.update(b"/common");
        common.update(session_id);
        common.update(&round.to_le_bytes());
        for (spec, s) in specs.iter().zip(slots) {
            common.update(&(spec.deg as u64).to_le_bytes());
            match spec.delivery {
                Delivery::Slots => {
                    common.update(b"S");
                    for v in s {
                        common.update(&v.to_le_bytes());
                    }
                }
                Delivery::Evals(Derive::Identity) => {
                    common.update(b"I");
                }
                Delivery::Evals(Derive::TruncCmsb { shift_f }) => {
                    common.update(b"T");
                    common.update(&shift_f.to_le_bytes());
                }
                Delivery::Evals(Derive::DamgardInvSqrt) => {
                    common.update(b"D");
                }
            }
        }
        let common_hash = *common.finalize().as_bytes();
        let eval_polys_total: usize = specs
            .iter()
            .map(|spec| match spec.delivery {
                Delivery::Slots => 0,
                Delivery::Evals(Derive::TruncCmsb { .. }) => 2,
                Delivery::Evals(_) => 1,
            })
            .sum();
        let mut holder_evals: Vec<Vec<u64>> = (0..ctx.n).map(|_| Vec::with_capacity(eval_polys_total)).collect();
        let mut evals_buf = vec![0u64; ctx.n];
        for (spec, s) in specs.iter().zip(slots) {
            if let Delivery::Evals(derive) = spec.delivery {
                for poly in derive.apply(s) {
                    ctx.encode_public_into(&poly, &mut evals_buf);
                    for i in 0..ctx.n {
                        holder_evals[i].push(evals_buf[i]);
                    }
                }
            }
        }
        let leaves: Vec<[u8; 32]> = (0..ctx.n)
            .map(|i| hash_leaf(session_id, round, i, &holder_evals[i]))
            .collect();
        let levels = merkle_levels(leaves);
        let top = levels.last().unwrap()[0];
        let root = hash_node(&common_hash, &top);
        Self {
            slots: slots.to_vec(),
            holder_evals,
            levels,
            root,
        }
    }

    fn deliver(&self, specs: &[JobSpec], holder: usize) -> HolderDelivery {
        HolderDelivery {
            slots: specs
                .iter()
                .zip(&self.slots)
                .filter(|(s, _)| s.delivery == Delivery::Slots)
                .map(|(_, v)| v.clone())
                .collect(),
            evals: self.holder_evals[holder].clone(),
            path: merkle_path(&self.levels, holder),
        }
    }
}

/// What one holder downloads from a King: the public slots, its own evaluations and its Merkle path.
#[derive(Clone, Debug)]
struct HolderDelivery {
    slots: Vec<Vec<u64>>,
    evals: Vec<u64>,
    path: Vec<[u8; 32]>,
}

impl HolderDelivery {
    fn verify(&self, session_id: &[u8; 32], round: u64, specs: &[JobSpec], holder: usize, root: &[u8; 32]) -> bool {
        let mut common = blake3::Hasher::new();
        common.update(DOMAIN);
        common.update(b"/common");
        common.update(session_id);
        common.update(&round.to_le_bytes());
        let mut it = self.slots.iter();
        for spec in specs {
            common.update(&(spec.deg as u64).to_le_bytes());
            match spec.delivery {
                Delivery::Slots => {
                    common.update(b"S");
                    let Some(s) = it.next() else { return false };
                    for v in s {
                        common.update(&v.to_le_bytes());
                    }
                }
                Delivery::Evals(Derive::Identity) => {
                    common.update(b"I");
                }
                Delivery::Evals(Derive::TruncCmsb { shift_f }) => {
                    common.update(b"T");
                    common.update(&shift_f.to_le_bytes());
                }
                Delivery::Evals(Derive::DamgardInvSqrt) => {
                    common.update(b"D");
                }
            }
        }
        if it.next().is_some() {
            return false;
        }
        let common_hash = *common.finalize().as_bytes();
        let leaf = hash_leaf(session_id, round, holder, &self.evals);
        // Recompute the Merkle top from the path, then the root.
        let mut acc = leaf;
        let mut idx = holder;
        for sib in &self.path {
            acc = if idx & 1 == 0 { hash_node(&acc, sib) } else { hash_node(sib, &acc) };
            idx >>= 1;
        }
        hash_node(&common_hash, &acc) == *root
    }
}

// =========================================================================================================
// King schedule
// =========================================================================================================

/// Deterministic King rotation: a session-seeded permutation of the holders. Each round's hedge set walks the
/// permutation from `round mod N`, skipping evicted Kings and vendors already in the set.
#[derive(Clone, Debug)]
pub struct KingSchedule {
    order: Vec<usize>,
    evicted: BTreeSet<usize>,
}

impl KingSchedule {
    pub fn new(session_id: &[u8; 32], n: usize) -> Self {
        let mut keyed: Vec<([u8; 32], usize)> = (0..n)
            .map(|i| {
                let mut h = blake3::Hasher::new();
                h.update(DOMAIN);
                h.update(b"/king-order");
                h.update(session_id);
                h.update(&(i as u64).to_le_bytes());
                (*h.finalize().as_bytes(), i)
            })
            .collect();
        keyed.sort();
        Self {
            order: keyed.into_iter().map(|(_, i)| i).collect(),
            evicted: BTreeSet::new(),
        }
    }

    pub fn evict(&mut self, king: usize) -> bool {
        self.evicted.insert(king)
    }

    pub fn evicted(&self) -> &BTreeSet<usize> {
        &self.evicted
    }

    /// The next `width` Kings for `round`, from pairwise distinct vendors, skipping `skip`.
    pub fn hedge_set(&self, round: u64, width: usize, vendors: &VendorDiversity, skip: &BTreeSet<usize>) -> Vec<usize> {
        let n = self.order.len();
        let start = (round % n as u64) as usize;
        let mut out = Vec::with_capacity(width);
        let mut used_vendor = BTreeSet::new();
        for off in 0..n {
            let k = self.order[(start + off) % n];
            if self.evicted.contains(&k) || skip.contains(&k) || !used_vendor.insert(vendors.vendor_of[k]) {
                continue;
            }
            out.push(k);
            if out.len() == width {
                break;
            }
        }
        out
    }
}

// =========================================================================================================
// Round log
// =========================================================================================================

/// Per-holder communication accounting and every fault handled, for a whole session.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClusterLog {
    /// Sequential rounds, including the extra rounds failovers and disputes cost.
    pub rounds: usize,
    /// Extra sequential rounds spent replacing Kings, re-fetching deliveries or resolving disputes.
    pub failover_rounds: usize,
    /// Sharings opened.
    pub openings: usize,
    /// Field words uploaded per holder (one per sharing per hedge King).
    pub words_up_per_holder: usize,
    /// Field words downloaded per holder on the normal path.
    pub words_down_per_holder: usize,
    /// Signature, root and Merkle-path bytes per holder.
    pub overhead_bytes_per_holder: usize,
    /// Field words a holder downloads to check published arrival sets during disputes.
    pub dispute_words_per_holder: usize,
    /// Sum over rounds of the King's wait (ms) for the fastest sufficient arrival set.
    pub hedged_wait_ms: u64,
    /// Sum over rounds of the wait for the slowest live holder (what waiting for everyone would cost).
    pub wait_all_ms: u64,
    /// Rounds in which fewer than `need` holders were live, so the King waited for every live holder.
    pub short_rounds: usize,
    /// Holder deliveries re-fetched from a backup King.
    pub delivery_failovers: usize,
    /// Accusations rejected because their receipt did not verify.
    pub rejected_accusations: usize,
    /// Sorted holders corrected by Berlekamp-Welch at least once.
    pub blamed_holders: Vec<usize>,
    /// Kings removed from the rotation (convicted or unresponsive), in order.
    pub evicted_kings: Vec<usize>,
    /// Dealers whose preprocessing contributions failed verification.
    pub rejected_dealers: Vec<usize>,
    /// Every verified conviction.
    pub slashes: Vec<SlashReceipt>,
}

impl ClusterLog {
    fn blame(&mut self, id: usize) {
        if let Err(pos) = self.blamed_holders.binary_search(&id) {
            self.blamed_holders.insert(pos, id);
        }
    }

    /// Holders and Kings convicted by a verified receipt (sorted, deduplicated).
    pub fn convicted(&self) -> Vec<usize> {
        let set: BTreeSet<usize> = self.slashes.iter().map(SlashReceipt::offender).collect();
        set.into_iter().collect()
    }
}

/// Opened values of one round as every honest holder accepted them.
#[derive(Clone, Debug)]
pub struct RoundOutput {
    /// Canonical slots of every sharing (public for [`Delivery::Slots`]; for [`Delivery::Evals`] only the
    /// derived per-holder evaluations below leave the King, the slots are kept for tests and audit).
    pub slots: Vec<Vec<u64>>,
    /// `evals[job][k][i]`: holder `i`'s evaluation of the `k`-th derived polynomial of sharing `job`
    /// (empty for [`Delivery::Slots`] sharings).
    pub evals: Vec<Vec<Vec<u64>>>,
}

// =========================================================================================================
// Session
// =========================================================================================================

struct KingView {
    king: usize,
    arrivals: Vec<SignedContribution>,
    blamed: BTreeMap<usize, Vec<usize>>,
    broadcast: Option<Broadcast>,
    signed: Option<SignedRoot>,
}

/// A cluster session: the Ed448 committee and its directory, King rotation, fault model, and the log.
pub struct ClusterSession {
    pub ctx: PssContext,
    pub geo: ClusterGeometry,
    pub vendors: VendorDiversity,
    pub faults: Vec<NodeFault>,
    /// Online log (or the offline log while [`Self::offline`] runs).
    pub log: ClusterLog,
    /// Preprocessing rounds, traffic and convictions.
    pub offline_log: ClusterLog,
    session_id: [u8; 32],
    keys: Vec<Ed448SigningKey>,
    pq_keys: Vec<FraudStatementPqKey>,
    directory: EpochDirectory,
    roster: HolderRoster,
    schedule: KingSchedule,
    /// Convicted nodes: their shares are erasures and they are never King again.
    convicted: BTreeSet<usize>,
    round: u64,
    in_offline: bool,
}

impl fmt::Debug for ClusterSession {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClusterSession")
            .field("geo", &self.geo)
            .field("round", &self.round)
            .field("convicted", &self.convicted)
            .field("log", &self.log)
            .finish_non_exhaustive()
    }
}

impl ClusterSession {
    /// New `M61` session. Member `i`'s 57-byte Ed448 seed is derived from `session_seed` for simulation and
    /// bound into an [`EpochDirectory`] (epoch `0`, ASN = vendor) whose descriptors carry both
    /// `ROLE_FOUNTAIN_HOLDER` and `ROLE_FOUNTAIN_KING`; a deployment draws the roster from the live directory
    /// instead.
    pub fn new_m61(geo: ClusterGeometry, vendors: VendorDiversity, session_seed: [u8; 32]) -> Result<Self, ClusterError> {
        geo.validate()?;
        vendors.check(&geo)?;
        let ctx = PssContext::new_m61(geo.n, geo.l, geo.t);
        let session_id = *blake3::keyed_hash(&session_seed, b"DRG-SF-CLUSTER-session-id").as_bytes();
        let seeds = (0..geo.n)
            .map(|i| {
                let mut h = blake3::Hasher::new_keyed(&session_seed);
                h.update(b"DRG-SF-CLUSTER-holder-key");
                h.update(&(i as u64).to_le_bytes());
                let mut seed = [0u8; SECRET_KEY_LEN];
                h.finalize_xof().fill(&mut seed);
                seed
            })
            .collect();
        let committee = SimulatedCommittee::derive(
            0,
            seeds,
            |i| vendors.vendor_of[i],
            ROLE_FOUNTAIN_HOLDER | ROLE_FOUNTAIN_KING,
        )
        .map_err(|e| ClusterError::Geometry(format!("committee directory: {e}")))?;
        let pq_keys = committee.keys.iter().map(FraudStatementPqKey::from_ed448).collect();
        Ok(Self {
            ctx,
            geo,
            vendors,
            faults: vec![NodeFault::default(); geo.n],
            log: ClusterLog::default(),
            offline_log: ClusterLog::default(),
            session_id,
            keys: committee.keys,
            pq_keys,
            directory: committee.directory,
            roster: committee.roster,
            schedule: KingSchedule::new(&session_id, geo.n),
            convicted: BTreeSet::new(),
            round: 0,
            in_offline: false,
        })
    }

    /// Build an `M61` session bound directly to an externally registered [`EpochDirectory`],
    /// [`HolderRoster`], and signing keys (e.g. operators registered on-chain via
    /// `REGISTER_OPERATOR_NODE_ID`).
    pub fn new_m61_with_committee(
        geo: ClusterGeometry,
        vendors: VendorDiversity,
        session_id: [u8; 32],
        keys: Vec<Ed448SigningKey>,
        directory: EpochDirectory,
        roster: HolderRoster,
    ) -> Result<Self, ClusterError> {
        geo.validate()?;
        vendors.check(&geo)?;
        if keys.len() != geo.n || roster.len() != geo.n {
            return Err(ClusterError::Geometry(format!(
                "committee size mismatch: keys={}, roster={}, N={}",
                keys.len(),
                roster.len(),
                geo.n
            )));
        }
        for (i, sk) in keys.iter().enumerate() {
            let member = roster
                .member(i)
                .ok_or_else(|| ClusterError::Geometry("missing roster member".into()))?;
            if member.pk != sk.verifying_key() {
                return Err(ClusterError::Geometry(format!(
                    "signing key {i} does not match roster public key"
                )));
            }
        }
        let ctx = PssContext::new_m61(geo.n, geo.l, geo.t);
        let pq_keys = keys.iter().map(FraudStatementPqKey::from_ed448).collect();
        Ok(Self {
            ctx,
            geo,
            vendors,
            faults: vec![NodeFault::default(); geo.n],
            log: ClusterLog::default(),
            offline_log: ClusterLog::default(),
            session_id,
            keys,
            pq_keys,
            directory,
            roster,
            schedule: KingSchedule::new(&session_id, geo.n),
            convicted: BTreeSet::new(),
            round: 0,
            in_offline: false,
        })
    }

    /// Domain-separated session id used for `DRGCFLT1/M61/PAYLOAD/v1` SCRAPE share commitments.
    pub fn dealing_session_id(&self) -> [u8; 32] {
        scrape_dealing_session_id(&self.session_id)
    }

    /// Have committee holder `dealer` deal a packed Shamir sharing of `slots` at degree `degree_d`
    /// and sign a `DRGCFLT1/M61/PAYLOAD/v1` (`OffCodewordShare`) commitment over `F_{M61}`.
    ///
    /// Respects `self.faults[dealer].holder`:
    /// - `HolderBehavior::BadDealer`: deals an off-codeword degree-`(degree_d + 1)` sharing
    ///   (guaranteed non-zero SCRAPE dual-parity syndrome, directly slashable on-chain!).
    /// - `HolderBehavior::Lie { delta }`: corrupts share `0` by `+delta mod M61`.
    /// - Honest dealers produce an exact degree-`<= degree_d` codeword (zero framing risk).
    pub fn deal_signed_scrape_sharing(
        &mut self,
        dealer: usize,
        slots: &[u64],
        degree_d: usize,
        depth: u8,
        rng: &mut FountainRng,
    ) -> Result<SignedScrapeShareCommitment, ClusterError> {
        if dealer >= self.geo.n {
            return Err(ClusterError::Usage("dealer out of range".into()));
        }
        if slots.len() != self.ctx.l {
            return Err(ClusterError::Usage("slot count != ctx.l".into()));
        }
        if degree_d == 0 || degree_d > u8::MAX as usize || degree_d + 2 > self.ctx.n {
            return Err(ClusterError::Usage("degree_d out of SCRAPE commitment bounds".into()));
        }
        let round = self.round;
        self.round += 1;
        let sid = self.dealing_session_id();
        let mut sd_h = blake3::Hasher::new();
        sd_h.update(DOMAIN);
        sd_h.update(b"/scrape-dealing-specs/v1");
        sd_h.update(&sid);
        sd_h.update(&round.to_le_bytes());
        sd_h.update(&(degree_d as u64).to_le_bytes());
        let sd = *sd_h.finalize().as_bytes();

        let mut ys = match self.faults[dealer].holder {
            HolderBehavior::BadDealer => {
                let mut v = self.ctx.share_deg(slots, degree_d, rng);
                v[degree_d + 1] = m61_add(v[degree_d + 1], 1);
                v
            }
            HolderBehavior::Lie { delta } => {
                let mut v = self.ctx.share_deg(slots, degree_d, rng);
                let d_mod = delta % M61;
                v[0] = m61_add(v[0], if d_mod == 0 { 1 } else { d_mod });
                v
            }
            _ => self.ctx.share_deg(slots, degree_d, rng),
        };
        for y in &mut ys {
            *y %= M61;
        }
        let pts: Vec<(u64, u64)> = self
            .ctx
            .alphas
            .iter()
            .copied()
            .zip(ys)
            .collect();
        SignedScrapeShareCommitment::sign(
            FraudKind::OffCodewordShare,
            dealer,
            sid,
            round,
            degree_d as u8,
            depth,
            sd,
            pts,
            &self.roster,
            &self.pq_keys[dealer],
            &self.keys[dealer],
        )
        .ok_or_else(|| ClusterError::Usage("failed to sign SCRAPE dealing commitment".into()))
    }

    /// Have committee King `king` sign a `DRGCFLT1/M61/PAYLOAD/v1` (`ForgedKingRoot`) commitment
    /// over degree-`degree_d` per-holder evaluations (`honest_evals.len() == self.ctx.n`).
    /// Respects `self.faults[king].king == KingBehavior::Forge { delta }`.
    pub fn sign_king_evals_scrape(
        &mut self,
        king: usize,
        degree_d: usize,
        depth: u8,
        specs_digest: [u8; 32],
        honest_evals: &[u64],
    ) -> Result<SignedScrapeShareCommitment, ClusterError> {
        if king >= self.geo.n || honest_evals.len() != self.ctx.n {
            return Err(ClusterError::Usage("king or eval length out of range".into()));
        }
        if degree_d == 0 || degree_d > u8::MAX as usize || degree_d + 2 > self.ctx.n {
            return Err(ClusterError::Usage("degree_d out of SCRAPE commitment bounds".into()));
        }
        let round = self.round;
        self.round += 1;
        let sid = self.dealing_session_id();
        let mut ys: Vec<u64> = honest_evals.iter().map(|&v| v % M61).collect();
        if let KingBehavior::Forge { delta } = self.faults[king].king {
            let d_mod = delta % M61;
            ys[0] = m61_add(ys[0], if d_mod == 0 { 1 } else { d_mod });
        }
        let pts: Vec<(u64, u64)> = self.ctx.alphas.iter().copied().zip(ys).collect();
        SignedScrapeShareCommitment::sign(
            FraudKind::ForgedKingRoot,
            king,
            sid,
            round,
            degree_d as u8,
            depth,
            specs_digest,
            pts,
            &self.roster,
            &self.pq_keys[king],
            &self.keys[king],
        )
        .ok_or_else(|| ClusterError::Usage("failed to sign King SCRAPE eval commitment".into()))
    }

    /// Verify a [`SignedScrapeShareCommitment`]. Returns `Ok(())` for a valid degree-`<= d`
    /// codeword; on an authenticated off-codeword fault, convicts the signer, records
    /// [`SlashReceipt::ScrapeParityFault`] in `self.log.slashes`, and returns `Err(receipt)`.
    pub fn verify_scrape_commitment(
        &mut self,
        commitment: &SignedScrapeShareCommitment,
    ) -> Result<(), SlashReceipt> {
        let receipt = SlashReceipt::ScrapeParityFault {
            commitment: commitment.clone(),
        };
        if receipt.verify(&self.ctx, &self.session_id, &self.roster, self.e_remaining()) {
            let offender = commitment.signer;
            self.convicted.insert(offender);
            if let Err(pos) = self.log.rejected_dealers.binary_search(&offender) {
                self.log.rejected_dealers.insert(pos, offender);
            }
            self.log.slashes.push(receipt.clone());
            return Err(receipt);
        }
        Ok(())
    }

    /// Run `f` with every round, byte and conviction accounted to [`Self::offline_log`].
    pub fn offline<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        if self.in_offline {
            return f(self);
        }
        self.in_offline = true;
        std::mem::swap(&mut self.log, &mut self.offline_log);
        let r = f(self);
        std::mem::swap(&mut self.log, &mut self.offline_log);
        self.in_offline = false;
        r
    }

    pub fn session_id(&self) -> &[u8; 32] {
        &self.session_id
    }

    /// Index-ordered Ed448 roster every receipt verifies against.
    pub fn roster(&self) -> &HolderRoster {
        &self.roster
    }

    /// The epoch directory the roster is drawn from.
    pub fn directory(&self) -> &EpochDirectory {
        &self.directory
    }

    pub fn convicted(&self) -> &BTreeSet<usize> {
        &self.convicted
    }

    pub fn evicted_kings(&self) -> &BTreeSet<usize> {
        self.schedule.evicted()
    }

    /// Byzantine budget not yet spent on convicted holders.
    pub fn e_remaining(&self) -> usize {
        self.geo.e.saturating_sub(self.convicted.len())
    }

    fn latency_ms(&self, round: u64, holder: usize) -> Option<u64> {
        let base = {
            let mut h = blake3::Hasher::new();
            h.update(DOMAIN);
            h.update(b"/latency");
            h.update(&self.session_id);
            h.update(&round.to_le_bytes());
            h.update(&(holder as u64).to_le_bytes());
            5 + u64::from_le_bytes(h.finalize().as_bytes()[..8].try_into().unwrap()) % 20
        };
        match self.faults[holder].holder {
            HolderBehavior::Dead => None,
            HolderBehavior::Slow { extra_ms } => Some(base + u64::from(extra_ms)),
            _ => Some(base),
        }
    }

    fn sign_accusation(&self, king: usize, receipt: SlashReceipt) -> SignedAccusation {
        let stmt = accusation_statement(&self.session_id, &self.roster, king, &receipt).expect("King in roster");
        SignedAccusation {
            king,
            sig: stmt.sign(&self.keys[king]),
            receipt: Box::new(receipt),
        }
    }

    fn sign_contribution(&self, round: u64, holder: usize, specs: [u8; 32], values: Vec<u64>) -> SignedContribution {
        let mut c = SignedContribution {
            holder,
            round,
            specs_digest: specs,
            values,
            sig: Ed448Signature([0; SIGNATURE_LEN]),
        };
        c.sig = c.statement(&self.session_id, &self.roster).expect("holder in roster").sign(&self.keys[holder]);
        c
    }

    /// What holder `i` signs for the King at hedge position `pos`.
    fn contribution_for(
        &self,
        round: u64,
        holder: usize,
        specs: [u8; 32],
        honest: &[u64],
        pos: usize,
    ) -> SignedContribution {
        let q = self.ctx.q;
        let values: Vec<u64> = match self.faults[holder].holder {
            HolderBehavior::Lie { delta } => honest.iter().map(|&v| (v + delta % q) % q).collect(),
            HolderBehavior::Equivocate { delta } if pos > 0 => honest.iter().map(|&v| (v + delta % q) % q).collect(),
            _ => honest.to_vec(),
        };
        self.sign_contribution(round, holder, specs, values)
    }

    fn convict(&mut self, receipt: SlashReceipt) {
        let who = receipt.offender();
        if self.convicted.insert(who) && self.schedule.evict(who) {
            self.log.evicted_kings.push(who);
        }
        self.log.slashes.push(receipt);
    }

    fn evict_unresponsive(&mut self, king: usize) {
        if self.schedule.evict(king) {
            self.log.evicted_kings.push(king);
        }
    }

    /// Run King `king` (hedge position `pos`) on its fastest sufficient arrival set, reusing `base_contribs`
    /// for all non-equivocating holders so Ed448 signing runs once per live holder per round instead of `hedge` times.
    #[allow(clippy::too_many_arguments)]
    fn run_king(
        &self,
        round: u64,
        king: usize,
        pos: usize,
        sd: [u8; 32],
        specs: &[JobSpec],
        honest: &[Vec<u64>],
        base_contribs: &[Option<SignedContribution>],
        need: usize,
    ) -> Result<KingView, ClusterError> {
        let mut timed: Vec<(u64, usize)> = (0..self.geo.n)
            .filter(|i| !self.convicted.contains(i))
            .filter_map(|i| self.latency_ms(round, i).map(|ms| (if i == king { 0 } else { ms }, i)))
            .collect();
        timed.sort();
        timed.truncate(need);
        let arrivals: Vec<SignedContribution> = timed
            .iter()
            .map(|&(_, i)| {
                if pos > 0 && matches!(self.faults[i].holder, HolderBehavior::Equivocate { .. }) {
                    self.contribution_for(round, i, sd, &honest[i], pos)
                } else if let Some(cached) = &base_contribs[i] {
                    cached.clone()
                } else {
                    self.contribution_for(round, i, sd, &honest[i], pos)
                }
            })
            .collect();
        if self.faults[king].king == KingBehavior::Withhold {
            return Ok(KingView {
                king,
                arrivals,
                blamed: BTreeMap::new(),
                broadcast: None,
                signed: None,
            });
        }
        let (mut slots, blamed) = king_decode(&self.ctx, round, specs, &arrivals).map_err(ClusterError::BudgetExceeded)?;
        if let KingBehavior::Forge { delta } = self.faults[king].king {
            slots[0][0] = (slots[0][0] + delta % self.ctx.q) % self.ctx.q;
        }
        let broadcast = Broadcast::build(&self.ctx, &self.session_id, round, specs, &slots);
        let mut signed = SignedRoot {
            king,
            round,
            specs_digest: sd,
            root: broadcast.root,
            sig: Ed448Signature([0; SIGNATURE_LEN]),
        };
        signed.sig = signed.statement(&self.session_id, &self.roster).expect("King in roster").sign(&self.keys[king]);
        Ok(KingView {
            king,
            arrivals,
            blamed,
            broadcast: Some(broadcast),
            signed: Some(signed),
        })
    }

    /// Open every sharing in `jobs` in ONE round (plus failover rounds only if a King misbehaves).
    pub fn open_round(&mut self, jobs: &[OpenJob<'_>]) -> Result<RoundOutput, ClusterError> {
        let n = self.geo.n;
        if jobs.is_empty() {
            return Ok(RoundOutput {
                slots: Vec::new(),
                evals: Vec::new(),
            });
        }
        for job in jobs {
            if job.shares.len() != n {
                return Err(ClusterError::Usage(format!("sharing has {} shares, N = {n}", job.shares.len())));
            }
            if job.deg > self.geo.deg_budget {
                return Err(ClusterError::Usage(format!(
                    "degree {} above the degree budget {}",
                    job.deg, self.geo.deg_budget
                )));
            }
        }
        let specs: Vec<JobSpec> = jobs
            .iter()
            .map(|j| JobSpec {
                deg: j.deg,
                delivery: j.delivery,
            })
            .collect();
        let round = self.round;
        self.round += 1;
        let honest: Vec<Vec<u64>> = (0..n).map(|i| jobs.iter().map(|j| j.shares[i]).collect()).collect();

        // Straggler hedging: wait only for the fastest `need` live, unconvicted holders.
        let max_deg = specs.iter().map(|s| s.deg).max().unwrap();
        let e_rem = self.e_remaining();
        // Correcting `e_rem` liars needs `deg + 1 + 2 e_rem`; detecting any needs `deg + 2`.
        let need = (max_deg + 1 + 2 * e_rem).max(max_deg + 2);
        let mut live: Vec<u64> = (0..n)
            .filter(|i| !self.convicted.contains(i))
            .filter_map(|i| self.latency_ms(round, i))
            .collect();
        live.sort_unstable();
        if live.len() < max_deg + 2 {
            return Err(ClusterError::InsufficientLiveHolders {
                live: live.len(),
                need: max_deg + 2,
            });
        }
        if live.len() < need {
            self.log.short_rounds += 1;
        }
        let wait_idx = need.min(live.len()) - 1;
        self.log.hedged_wait_ms += live[wait_idx];
        self.log.wait_all_ms += *live.last().unwrap();
        let need = need.min(live.len());

        // Pre-sign each live holder's canonical (pos == 0) contribution ONCE per round (reused across hedge Kings).
        let sd = specs_digest(&self.session_id, round, &specs);
        let base_contribs: Vec<Option<SignedContribution>> = (0..n)
            .map(|i| {
                if !self.convicted.contains(&i) && self.latency_ms(round, i).is_some() {
                    Some(self.contribution_for(round, i, sd, &honest[i], 0))
                } else {
                    None
                }
            })
            .collect();

        // Hedge set: `hedge` Kings from distinct vendors.
        let mut tried: BTreeSet<usize> = BTreeSet::new();
        let mut kings = self.schedule.hedge_set(round, self.geo.hedge, &self.vendors, &self.convicted);
        if kings.len() < self.geo.hedge {
            return Err(ClusterError::KingsExhausted);
        }
        let mut views: Vec<KingView> = Vec::new();
        for (pos, &k) in kings.iter().enumerate() {
            views.push(self.run_king(round, k, pos, sd, &specs, &honest, &base_contribs, need)?);
            tried.insert(k);
        }
        let words_per_round = jobs.len();
        self.log.rounds += 1;
        self.log.openings += jobs.len();
        self.log.words_up_per_holder += words_per_round * self.geo.hedge;
        self.log.overhead_bytes_per_holder += SIGNATURE_LEN * self.geo.hedge;

        // Agreement loop: replace unresponsive Kings, resolve disagreements by public recomputation.
        let accepted: Broadcast = loop {
            let roots: Vec<Option<[u8; 32]>> = views.iter().map(|v| v.signed.as_ref().map(|s| s.root)).collect();
            let distinct: BTreeSet<[u8; 32]> = roots.iter().flatten().copied().collect();
            if distinct.len() == 1 && roots.iter().all(Option::is_some) {
                break views[0].broadcast.clone().unwrap();
            }
            if distinct.len() > 1 {
                // Dispute: every responsive King publishes its signed arrival set; decode any valid one.
                let canonical = views
                    .iter()
                    .filter(|v| matches!(self.faults[v.king].king, KingBehavior::Honest
                        | KingBehavior::EquivocateDelivery { .. }
                        | KingBehavior::FalseBlame { .. }))
                    .find_map(|v| {
                        decode_valid_arrivals(&self.ctx, &self.session_id, &self.roster, &specs, &v.arrivals, e_rem)
                            .map(|slots| (slots, v.arrivals.clone()))
                    });
                self.log.rounds += 1;
                self.log.failover_rounds += 1;
                if let Some((slots, evidence)) = canonical {
                    self.log.dispute_words_per_holder += evidence.len() * words_per_round;
                    let canon = Broadcast::build(&self.ctx, &self.session_id, round, &specs, &slots);
                    let mut forgers = Vec::new();
                    for v in &views {
                        if let Some(sr) = &v.signed {
                            if sr.root != canon.root {
                                forgers.push(SlashReceipt::KingForgedRoot {
                                    root: sr.clone(),
                                    specs: specs.clone(),
                                    arrivals: evidence.clone(),
                                });
                            }
                        }
                    }
                    for receipt in forgers {
                        debug_assert!(receipt.verify(&self.ctx, &self.session_id, &self.roster, e_rem));
                        self.convict(receipt);
                    }
                    views.retain(|v| v.signed.as_ref().is_some_and(|s| s.root == canon.root));
                    if views.is_empty() {
                        // No honest King delivers: holders already hold a valid arrival set and finish locally.
                        break canon;
                    }
                    break views[0].broadcast.clone().unwrap();
                }
            }
            // Missing roots (or a dispute with no publishable arrival set): replace silent Kings.
            let silent: Vec<usize> = views.iter().filter(|v| v.signed.is_none()).map(|v| v.king).collect();
            for &k in &silent {
                self.evict_unresponsive(k);
            }
            let disputed_without_evidence = distinct.len() > 1;
            if disputed_without_evidence {
                for v in &views {
                    self.evict_unresponsive(v.king);
                }
                views.clear();
            } else {
                views.retain(|v| v.signed.is_some());
            }
            let mut skip = tried.clone();
            skip.extend(self.convicted.iter().copied());
            let missing = self.geo.hedge - views.len();
            let fresh = self.schedule.hedge_set(round, self.geo.hedge, &self.vendors, &skip);
            let used: BTreeSet<u32> = views.iter().map(|v| self.vendors.vendor_of[v.king]).collect();
            let fresh: Vec<usize> = fresh
                .into_iter()
                .filter(|k| !used.contains(&self.vendors.vendor_of[*k]))
                .take(missing)
                .collect();
            if fresh.len() < missing {
                return Err(ClusterError::KingsExhausted);
            }
            self.log.rounds += 1;
            self.log.failover_rounds += 1;
            self.log.words_up_per_holder += words_per_round * fresh.len();
            self.log.overhead_bytes_per_holder += SIGNATURE_LEN * fresh.len();
            for k in fresh {
                let pos = views.len();
                views.push(self.run_king(round, k, pos, sd, &specs, &honest, &base_contribs, need)?);
                tried.insert(k);
                kings.push(k);
            }
        };

        // Deliveries: each holder takes its payload from the first agreeing King that hands it a valid one.
        let words_down = accepted.holder_evals[0].len()
            + specs.iter().filter(|s| s.delivery == Delivery::Slots).count() * self.ctx.l;
        self.log.words_down_per_holder += words_down;
        self.log.overhead_bytes_per_holder += 32 * self.geo.hedge + 32 * accepted.levels.len();
        let mut refetch = false;
        for i in 0..n {
            if self.convicted.contains(&i) || self.faults[i].holder != HolderBehavior::Honest {
                continue;
            }
            let mut ok = views.iter().any(|v| {
                let Some(b) = &v.broadcast else { return false };
                let mut d = b.deliver(&specs, i);
                if self.faults[v.king].king == (KingBehavior::EquivocateDelivery { victim: i }) {
                    if let Some(x) = d.evals.first_mut() {
                        *x = (*x + 1) % self.ctx.q;
                    } else if let Some(s) = d.slots.first_mut() {
                        s[0] = (s[0] + 1) % self.ctx.q;
                    }
                }
                let good = d.verify(&self.session_id, round, &specs, i, &accepted.root);
                if !good {
                    self.log.delivery_failovers += 1;
                    refetch = true;
                }
                good
            });
            // If every currently agreeing King equivocated delivery (e.g. sole survivor after a dispute),
            // recruit a fresh failover King from the remaining schedule (unsigned complaints never evict Kings).
            if !ok {
                let mut skip = tried.clone();
                skip.extend(self.convicted.iter().copied());
                let backup = self.schedule.hedge_set(round, 1, &self.vendors, &skip);
                if let Some(&bk) = backup.first() {
                    tried.insert(bk);
                    let bview = self.run_king(round, bk, views.len(), sd, &specs, &honest, &base_contribs, need)?;
                    if let Some(b) = &bview.broadcast {
                        let mut d = b.deliver(&specs, i);
                        if self.faults[bk].king == (KingBehavior::EquivocateDelivery { victim: i }) {
                            if let Some(x) = d.evals.first_mut() {
                                *x = (*x + 1) % self.ctx.q;
                            } else if let Some(s) = d.slots.first_mut() {
                                s[0] = (s[0] + 1) % self.ctx.q;
                            }
                        }
                        if d.verify(&self.session_id, round, &specs, i, &accepted.root) {
                            ok = true;
                            refetch = true;
                        }
                    }
                    views.push(bview);
                }
            }
            if !ok {
                return Err(ClusterError::KingsExhausted);
            }
        }
        if refetch {
            self.log.rounds += 1;
            self.log.failover_rounds += 1;
        }

        // Blame: receipts for corrected holders, equivocation cross-check, accusation verification.
        let mut receipts: Vec<(usize, SlashReceipt)> = Vec::new();
        for v in &views {
            if v.signed.is_none() {
                continue;
            }
            for (&holder, jobs_hit) in &v.blamed {
                self.log.blame(holder);
                let contribution = v.arrivals.iter().find(|c| c.holder == holder).unwrap().clone();
                receipts.push((
                    v.king,
                    SlashReceipt::HolderOffCodeword {
                        job: jobs_hit[0],
                        specs: specs.clone(),
                        contribution,
                        arrivals: v.arrivals.clone(),
                    },
                ));
            }
            if let KingBehavior::FalseBlame { victim } = self.faults[v.king].king {
                if let Some(contribution) = v.arrivals.iter().find(|c| c.holder == victim) {
                    receipts.push((
                        v.king,
                        SlashReceipt::HolderOffCodeword {
                            job: 0,
                            specs: specs.clone(),
                            contribution: contribution.clone(),
                            arrivals: v.arrivals.clone(),
                        },
                    ));
                }
            }
        }
        // Hedge Kings exchange per-holder contribution digests: two signed values for one round convict.
        for a in 0..views.len() {
            for b in a + 1..views.len() {
                for ca in &views[a].arrivals {
                    if let Some(cb) = views[b].arrivals.iter().find(|c| c.holder == ca.holder) {
                        if ca.values != cb.values {
                            receipts.push((
                                views[a].king,
                                SlashReceipt::HolderEquivocation {
                                    a: ca.clone(),
                                    b: cb.clone(),
                                },
                            ));
                        }
                    }
                }
            }
        }
        let mut seen_offenders: BTreeSet<usize> = BTreeSet::new();
        for (king, receipt) in receipts {
            if self.convicted.contains(&receipt.offender()) && seen_offenders.contains(&receipt.offender()) {
                continue;
            }
            if receipt.verify(&self.ctx, &self.session_id, &self.roster, e_rem) {
                seen_offenders.insert(receipt.offender());
                if !self.convicted.contains(&receipt.offender()) {
                    self.convict(receipt);
                }
            } else {
                self.log.rejected_accusations += 1;
                let accusation = self.sign_accusation(king, receipt);
                let counter = SlashReceipt::KingFalseAccusation { accusation };
                if counter.verify(&self.ctx, &self.session_id, &self.roster, e_rem) && !self.convicted.contains(&king) {
                    self.convict(counter);
                }
            }
        }

        // Reuse per-holder evaluations already computed inside `accepted.holder_evals` (zero redundant encode_public!).
        let mut eval_col = 0usize;
        let evals = specs
            .iter()
            .map(|spec| match spec.delivery {
                Delivery::Slots => Vec::new(),
                Delivery::Evals(derive) => {
                    let count = match derive {
                        Derive::TruncCmsb { .. } => 2,
                        _ => 1,
                    };
                    let mut job_evals = Vec::with_capacity(count);
                    for _ in 0..count {
                        let col = eval_col;
                        eval_col += 1;
                        job_evals.push((0..n).map(|i| accepted.holder_evals[i][col]).collect());
                    }
                    job_evals
                }
            })
            .collect();
        Ok(RoundOutput {
            slots: accepted.slots,
            evals,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::packed_pss::{FountainRng, M61};

    fn session(geo: ClusterGeometry, vendors: u32, seed: u8) -> ClusterSession {
        let cap_den = 1;
        let v = VendorDiversity {
            vendor_of: (0..geo.n).map(|i| (i as u32) % vendors).collect(),
            cap_num: 1,
            cap_den,
        };
        let mut s = ClusterSession::new_m61(geo, v, [seed; 32]).unwrap();
        // The cap is a fraction of t; this helper uses fraction 1 and relies on many vendors.
        s.vendors.cap_num = 1;
        s
    }

    fn geo() -> ClusterGeometry {
        // t = 3, l = 4 -> d = 6, e = 3, 3 stragglers: N = 12 + 6 + 3 + 1 = 22.
        ClusterGeometry::with_slack(3, 4, 3, 3, 2)
    }

    fn random_jobs(ctx: &PssContext, count: usize, rng: &mut FountainRng) -> (Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<usize>) {
        let mut secrets = Vec::new();
        let mut shares = Vec::new();
        let mut degs = Vec::new();
        for j in 0..count {
            let slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
            let deg = if j % 2 == 0 { ctx.d } else { 2 * ctx.d };
            shares.push(ctx.share_deg(&slots, deg, rng));
            secrets.push(slots);
            degs.push(deg);
        }
        (secrets, shares, degs)
    }

    fn open_all(s: &mut ClusterSession, shares: &[Vec<u64>], degs: &[usize]) -> Result<RoundOutput, ClusterError> {
        let jobs: Vec<OpenJob<'_>> = shares
            .iter()
            .zip(degs)
            .enumerate()
            .map(|(j, (sh, &deg))| OpenJob {
                shares: sh,
                deg,
                delivery: if j % 3 == 0 { Delivery::Slots } else { Delivery::Evals(Derive::Identity) },
            })
            .collect();
        s.open_round(&jobs)
    }

    #[test]
    fn cluster_open_round_survives_stragglers_liars_and_every_king_fault() {
        let g = geo();
        assert_eq!(g.n, 22);
        let mut rng = FountainRng::new(7);
        let mut s = session(g, 11, 1);
        let (secrets, shares, degs) = random_jobs(&s.ctx, 6, &mut rng);

        // Happy path: one round, no blame.
        let out = open_all(&mut s, &shares, &degs).unwrap();
        assert_eq!(out.slots, secrets);
        assert_eq!(s.log.rounds, 1);
        assert!(s.log.slashes.is_empty());

        // 3 dead stragglers + 3 liars (one equivocating) at once.
        for i in [2, 9, 17] {
            s.faults[i].holder = HolderBehavior::Dead;
        }
        s.faults[4].holder = HolderBehavior::Lie { delta: 99 };
        s.faults[11].holder = HolderBehavior::Lie { delta: 7 };
        s.faults[20].holder = HolderBehavior::Equivocate { delta: 5 };
        let out = open_all(&mut s, &shares, &degs).unwrap();
        assert_eq!(out.slots, secrets);
        for j in 0..shares.len() {
            if j % 3 != 0 {
                assert_eq!(out.evals[j][0], s.ctx.encode_public(&secrets[j]));
            }
        }
        let convicted = s.log.convicted();
        assert!(convicted.contains(&4) && convicted.contains(&11), "liars convicted: {convicted:?}");
        assert!(convicted.contains(&20), "equivocator convicted: {convicted:?}");
        for r in &s.log.slashes {
            assert!(r.verify(&s.ctx, s.session_id(), s.roster(), g.e));
        }
        assert_eq!(s.log.failover_rounds, 0);

        // Convicted liars are erasures now: the budget is spent, later rounds still open exactly.
        assert_eq!(s.e_remaining(), 0);
        let out = open_all(&mut s, &shares, &degs).unwrap();
        assert_eq!(out.slots, secrets);
    }

    #[test]
    fn cluster_forging_withholding_and_equivocating_kings_never_abort() {
        let g = geo();
        let mut rng = FountainRng::new(8);
        let (secrets, shares, degs) = {
            let ctx = PssContext::new_m61(g.n, g.l, g.t);
            random_jobs(&ctx, 4, &mut rng)
        };
        for behavior in [
            KingBehavior::Withhold,
            KingBehavior::Forge { delta: 1 << 40 },
            KingBehavior::EquivocateDelivery { victim: usize::MAX },
            KingBehavior::FalseBlame { victim: usize::MAX },
        ] {
            for pos in 0..2 {
                let mut s = session(g, 11, 3);
                let kings = s.schedule.hedge_set(0, 2, &s.vendors, &BTreeSet::new());
                let bad = kings[pos];
                let other = kings[1 - pos];
                let b = match behavior {
                    KingBehavior::EquivocateDelivery { .. } => KingBehavior::EquivocateDelivery { victim: other },
                    KingBehavior::FalseBlame { .. } => KingBehavior::FalseBlame { victim: other },
                    b => b,
                };
                s.faults[bad].king = b;
                let out = open_all(&mut s, &shares, &degs).unwrap_or_else(|e| panic!("{b:?} at {pos}: {e}"));
                assert_eq!(out.slots, secrets, "{b:?} at hedge position {pos}");
                match b {
                    KingBehavior::Forge { .. } => {
                        assert_eq!(s.log.convicted(), vec![bad], "forger convicted");
                        assert!(matches!(s.log.slashes[0], SlashReceipt::KingForgedRoot { .. }));
                        assert!(s.log.slashes[0].verify(&s.ctx, s.session_id(), s.roster(), g.e));
                        assert!(s.evicted_kings().contains(&bad));
                        // Re-interpreting the round under another job list does not verify: the signed root
                        // binds the specs digest.
                        if let SlashReceipt::KingForgedRoot { root, specs, arrivals } = &s.log.slashes[0] {
                            let mut fake = specs.clone();
                            fake[0].delivery = Delivery::Evals(Derive::Identity);
                            let framed = SlashReceipt::KingForgedRoot {
                                root: root.clone(),
                                specs: fake.clone(),
                                arrivals: arrivals.clone(),
                            };
                            assert!(!framed.verify(&s.ctx, s.session_id(), s.roster(), g.e));
                            let honest_holder = arrivals[0].clone();
                            let framed_holder = SlashReceipt::HolderOffCodeword {
                                job: 0,
                                specs: fake,
                                contribution: honest_holder.clone(),
                                arrivals: arrivals.clone(),
                            };
                            assert!(!framed_holder.verify(&s.ctx, s.session_id(), s.roster(), g.e));
                            let honest_specs = SlashReceipt::HolderOffCodeword {
                                job: 0,
                                specs: specs.clone(),
                                contribution: honest_holder,
                                arrivals: arrivals.clone(),
                            };
                            assert!(!honest_specs.verify(&s.ctx, s.session_id(), s.roster(), g.e), "honest holder");
                        }
                    }
                    KingBehavior::Withhold => {
                        assert!(s.log.slashes.is_empty(), "silence is not provable");
                        assert!(s.evicted_kings().contains(&bad), "silent King leaves the rotation");
                        assert_eq!(s.log.failover_rounds, 1);
                    }
                    KingBehavior::EquivocateDelivery { .. } => {
                        assert!(s.log.slashes.is_empty() && s.evicted_kings().is_empty(), "no framing by complaint");
                        if pos == 0 {
                            assert!(s.log.delivery_failovers >= 1);
                        }
                    }
                    KingBehavior::FalseBlame { .. } => {
                        assert_eq!(s.log.convicted(), vec![bad], "false accuser convicted, victim untouched");
                        assert!(matches!(s.log.slashes[0], SlashReceipt::KingFalseAccusation { .. }));
                        assert_eq!(s.log.rejected_accusations, 1);
                    }
                    KingBehavior::Honest => unreachable!(),
                }
                // The next round runs without the evicted King and without extra rounds.
                let before = s.log.failover_rounds;
                let out = open_all(&mut s, &shares, &degs).unwrap();
                assert_eq!(out.slots, secrets);
                if !matches!(b, KingBehavior::EquivocateDelivery { .. }) {
                    assert_eq!(s.log.failover_rounds, before);
                }
            }
        }
    }

    #[test]
    fn cluster_two_colluding_forgers_with_hedge_three_are_both_convicted() {
        let mut g = geo();
        g.hedge = 3;
        let mut rng = FountainRng::new(9);
        let mut s = session(g, 11, 4);
        let (secrets, shares, degs) = random_jobs(&s.ctx, 3, &mut rng);
        let kings = s.schedule.hedge_set(0, 3, &s.vendors, &BTreeSet::new());
        s.faults[kings[0]].king = KingBehavior::Forge { delta: 3 };
        s.faults[kings[1]].king = KingBehavior::Forge { delta: 3 };
        let out = open_all(&mut s, &shares, &degs).unwrap();
        assert_eq!(out.slots, secrets);
        let mut both = vec![kings[0], kings[1]];
        both.sort();
        assert_eq!(s.log.convicted(), both);
    }

    #[test]
    fn cluster_geometry_and_vendor_caps_are_fractions_of_t() {
        let g = ClusterGeometry::with_slack(4, 4, 2, 0, 2);
        assert_eq!(g.n, 2 * 7 + 4 + 1);
        assert!(ClusterGeometry { n: g.n - 1, ..g }.validate().is_err());
        // cap = floor(4 * 1/2) = 2 <= min(t, e) = 2
        let ok = VendorDiversity::round_robin(g.n, 10, 1, 2);
        assert!(ok.check(&g).is_ok());
        // 5 vendors -> 4 holders on vendor 0 > cap 2
        let crowded = VendorDiversity::round_robin(g.n, 5, 1, 2);
        assert!(matches!(crowded.check(&g), Err(ClusterError::VendorCap { cap: 2, .. })));
        // cap fraction 1 -> 4 > e = 2 rejected
        assert!(VendorDiversity::round_robin(g.n, 19, 1, 1).check(&g).is_err());
        let _ = M61;
    }

    #[test]
    fn cluster_too_many_dead_is_a_budget_error_not_a_wrong_answer() {
        let g = geo();
        let mut rng = FountainRng::new(10);
        let mut s = session(g, 11, 5);
        let (_, shares, degs) = random_jobs(&s.ctx, 2, &mut rng);
        // Kill all slack plus all e: the King waits for everyone left (short round) and still opens.
        for i in 0..(g.straggler_slack() + g.e) {
            s.faults[i].holder = HolderBehavior::Dead;
        }
        assert!(open_all(&mut s, &shares, &degs).is_ok());
        assert_eq!(s.log.short_rounds, 1);
        // Below 2d + 2 live holders nothing can be verified.
        for i in 0..g.n - (2 * g.d() + 1) {
            s.faults[i].holder = HolderBehavior::Dead;
        }
        assert!(matches!(open_all(&mut s, &shares, &degs), Err(ClusterError::InsufficientLiveHolders { .. })));
    }

    #[test]
    fn cross_round_framing_and_oob_values_are_rejected_and_caught() {
        let g = geo();
        let s = session(g, g.n as u32, 0xA1);
        let mut rng = FountainRng::new(0xC105_520D);

        // Two honest rounds with identical specs (same degree, same delivery).
        let (sec0, sh0, deg0) = random_jobs(&s.ctx, 2, &mut rng);
        let (sec1, sh1, deg1) = random_jobs(&s.ctx, 2, &mut rng);
        let specs: Vec<JobSpec> = deg0
            .iter()
            .map(|&deg| JobSpec {
                deg,
                delivery: Delivery::Slots,
            })
            .collect();
        let need = deg0.iter().copied().max().unwrap() + 1 + 2 * g.e;
        let sd0 = specs_digest(&s.session_id, 0, &specs);
        let sd1 = specs_digest(&s.session_id, 1, &specs);

        let r0_contribs: Vec<SignedContribution> = (0..need)
            .map(|i| s.sign_contribution(0, i, sd0, vec![sh0[0][i], sh0[1][i]]))
            .collect();
        let r1_contribs: Vec<SignedContribution> = (0..need)
            .map(|i| s.sign_contribution(1, i, sd1, vec![sh1[0][i], sh1[1][i]]))
            .collect();

        // Cross-round framing attack: pair honest holder 0's round-0 contribution with round-1 arrivals.
        let forged_cross_round = SlashReceipt::HolderOffCodeword {
            job: 0,
            specs: specs.clone(),
            contribution: r0_contribs[0].clone(),
            arrivals: r1_contribs.clone(),
        };
        assert!(
            !forged_cross_round.verify(&s.ctx, &s.session_id, &s.roster, g.e),
            "cross-round framing receipt MUST NOT verify!"
        );
        let honest_same_round = SlashReceipt::HolderOffCodeword {
            job: 0,
            specs: specs.clone(),
            contribution: r1_contribs[0].clone(),
            arrivals: r1_contribs.clone(),
        };
        assert!(!honest_same_round.verify(&s.ctx, &s.session_id, &s.roster, g.e));

        // Out-of-range (>= M61) Byzantine contribution in round 1 MUST be blamed cleanly without corrupting decode.
        let mut oob_arrivals = r1_contribs.clone();
        let bad_val = sh1[0][0] + M61; // congruent to honest share mod M61, but non-canonical >= M61!
        oob_arrivals[0] = s.sign_contribution(1, 0, sd1, vec![bad_val, sh1[1][0]]);
        let (decoded_slots, blamed) = king_decode(&s.ctx, 1, &specs, &oob_arrivals).expect("decode must survive OOB liar");
        assert_eq!(decoded_slots, sec1, "OOB liar must not corrupt decoded slots");
        assert!(blamed.contains_key(&0), "holder sending >= M61 must be blamed");
        let oob_receipt = SlashReceipt::HolderOffCodeword {
            job: 0,
            specs: specs.clone(),
            contribution: oob_arrivals[0].clone(),
            arrivals: oob_arrivals.clone(),
        };
        assert!(
            oob_receipt.verify(&s.ctx, &s.session_id, &s.roster, g.e),
            "OOB >= M61 contribution must verify as a valid HolderOffCodeword slash receipt"
        );

        // Verify KingFalseAccusation with canonical binary accusation digest catches the cross-round framer.
        let bad_king = 1usize;
        let acc = s.sign_accusation(bad_king, forged_cross_round);
        let counter = SlashReceipt::KingFalseAccusation { accusation: acc };
        assert!(counter.verify(&s.ctx, &s.session_id, &s.roster, g.e));
        assert!(verify_slash_sequence(&s.ctx, &s.session_id, &s.roster, g.e, &[oob_receipt, counter]));
        let _ = (sec0, deg1);
    }

    /// Round-trip `receipt` through its `FraudProofEnvelope` wire bytes and check that every tamper fails.
    fn check_envelope(s: &ClusterSession, receipt: &SlashReceipt, kind: FraudKind, e: usize) {
        let (sid, roster) = (s.session_id(), s.roster());
        assert!(receipt.verify(&s.ctx, sid, roster, e), "{receipt:?}");
        let env = receipt.to_fraud_envelope(sid, roster).unwrap();
        let env = FraudProofEnvelope::from_bytes(&env.to_bytes()).unwrap();
        env.verify().unwrap_or_else(|err| panic!("{kind:?} envelope: {err}"));
        assert_eq!(env.stmt_a.kind, kind);
        assert_eq!(env.stmt_a.session_id, *sid);
        assert_eq!(env.stmt_a.epoch, roster.epoch());
        assert_eq!(env.stmt_a.accused_operator, roster.member(receipt.offender()).unwrap().operator);
        let back = SlashReceipt::from_fraud_envelope(&env, sid, roster).unwrap();
        assert_eq!(&back, receipt);
        assert!(back.verify(&s.ctx, sid, roster, e));

        let mut t = env.clone();
        t.stmt_a.payload_digest[3] ^= 1;
        assert!(t.verify().is_err(), "payload digest tamper");
        assert!(SlashReceipt::from_fraud_envelope(&t, sid, roster).is_err());
        let mut t = env.clone();
        t.sig_a.0[60] ^= 1;
        assert!(t.verify().is_err(), "signature tamper");
        let other = (receipt.offender() + 1) % roster.len();
        let t = FraudProofEnvelope {
            accused_pk: roster.member(other).unwrap().pk,
            ..env.clone()
        };
        assert!(t.verify().is_err(), "accused pk swap");
        let t = FraudProofEnvelope {
            pq_root: roster.member(other).unwrap().pq_root,
            ..env.clone()
        };
        assert!(t.verify().is_err(), "pq root swap");
        // Every sampled aux byte flip either breaks the envelope binding or the in-protocol conviction.
        let len = env.aux_evidence.len();
        for pos in (0..len).step_by(len / 48 + 1).chain([len - 1]) {
            let mut t = env.clone();
            t.aux_evidence[pos] ^= 0x10;
            let r = SlashReceipt::from_fraud_envelope(&t, sid, roster);
            assert!(r.map_or(true, |r| !r.verify(&s.ctx, sid, roster, e)), "aux flip at {pos} of {len}");
        }
    }

    #[test]
    fn cluster_slash_receipts_export_verifying_ed448_fraud_envelopes() {
        let g = geo();
        let s = session(g, g.n as u32, 0xE4);
        let mut rng = FountainRng::new(0xE448);
        let (_, sh, degs) = random_jobs(&s.ctx, 2, &mut rng);
        let specs: Vec<JobSpec> = degs.iter().map(|&deg| JobSpec { deg, delivery: Delivery::Slots }).collect();
        let need = degs.iter().copied().max().unwrap() + 1 + 2 * g.e;
        let sd = specs_digest(&s.session_id, 3, &specs);
        let honest = |i: usize| vec![sh[0][i], sh[1][i]];
        let mut arrivals: Vec<SignedContribution> = (0..need).map(|i| s.sign_contribution(3, i, sd, honest(i))).collect();
        let lie = s.sign_contribution(3, 0, sd, vec![m61_add(sh[0][0], 1), sh[1][0]]);
        let truthful = arrivals[0].clone();
        arrivals[0] = lie.clone();

        // HolderOffCodeword: attribution in the envelope, conviction from aux_evidence.
        let off = SlashReceipt::HolderOffCodeword {
            job: 0,
            specs: specs.clone(),
            contribution: lie.clone(),
            arrivals: arrivals.clone(),
        };
        check_envelope(&s, &off, FraudKind::OffCodewordShare, g.e);

        // HolderEquivocation: self-contained `verify_equivocation` over the two signed contributions.
        let eq = SlashReceipt::HolderEquivocation { a: truthful.clone(), b: lie.clone() };
        check_envelope(&s, &eq, FraudKind::OffCodewordShare, g.e);
        let env = eq.to_fraud_envelope(&s.session_id, &s.roster).unwrap();
        let (stmt_b, sig_b) = env.equivocation_b.unwrap();
        let m0 = s.roster.member(0).unwrap();
        assert!(dregg_id::slash::verify_equivocation(&m0.pk, &m0.pq_root, &env.stmt_a, &env.sig_a, &stmt_b, &sig_b).is_ok());
        let mut t = env.clone();
        t.equivocation_b = Some((env.stmt_a, env.sig_a));
        assert!(t.verify().is_err(), "same digest is not an equivocation");
        let mut t = env.clone();
        t.equivocation_b.as_mut().unwrap().1 .0[7] ^= 1;
        assert!(t.verify().is_err(), "second signature tamper");
        let mut t = env.clone();
        t.equivocation_b = None;
        assert!(t.verify().is_ok(), "one statement alone is only attribution");
        assert!(SlashReceipt::from_fraud_envelope(&t, &s.session_id, &s.roster).is_err());
        // An honest holder's contributions to two rounds never pair up as an equivocation.
        let sd4 = specs_digest(&s.session_id, 4, &specs);
        let next = s.sign_contribution(4, 0, sd4, honest(0));
        let cross = SlashReceipt::HolderEquivocation { a: truthful.clone(), b: next.clone() };
        assert!(!cross.verify(&s.ctx, &s.session_id, &s.roster, g.e));
        let cross_env = cross.to_fraud_envelope(&s.session_id, &s.roster).unwrap();
        assert_eq!(cross_env.verify(), Err(dregg_id::IdError::EquivocationContextMismatch));

        // KingFalseAccusation over a framing receipt against honest holder 1.
        let framed = SlashReceipt::HolderOffCodeword {
            job: 0,
            specs: specs.clone(),
            contribution: arrivals[1].clone(),
            arrivals: arrivals.clone(),
        };
        assert!(!framed.verify(&s.ctx, &s.session_id, &s.roster, g.e));
        let false_acc = SlashReceipt::KingFalseAccusation { accusation: s.sign_accusation(5, framed) };
        check_envelope(&s, &false_acc, FraudKind::FalseAccusation, g.e);
        // Two honest accusations by one King in one round are distinct statements, never an equivocation.
        let a1 = s.sign_accusation(5, off.clone());
        let a2 = s.sign_accusation(5, eq.clone());
        let (st1, st2) = (a1.statement(&s.session_id, &s.roster).unwrap(), a2.statement(&s.session_id, &s.roster).unwrap());
        let m5 = s.roster.member(5).unwrap();
        assert!(dregg_id::slash::verify_equivocation(&m5.pk, &m5.pq_root, &st1, &a1.sig, &st2, &a2.sig).is_err());

        // KingForgedRoot from a live forging King.
        let mut s2 = session(g, 11, 3);
        let kings = s2.schedule.hedge_set(0, 2, &s2.vendors, &BTreeSet::new());
        s2.faults[kings[0]].king = KingBehavior::Forge { delta: 1 << 40 };
        let (_, shares, degs2) = random_jobs(&s2.ctx, 3, &mut rng);
        open_all(&mut s2, &shares, &degs2).unwrap();
        let forged = s2.log.slashes.iter().find(|r| matches!(r, SlashReceipt::KingForgedRoot { .. })).unwrap().clone();
        check_envelope(&s2, &forged, FraudKind::ForgedKingRoot, g.e);
        // A receipt exported under one session does not decode against another session's roster.
        let env = forged.to_fraud_envelope(s2.session_id(), s2.roster()).unwrap();
        assert!(SlashReceipt::from_fraud_envelope(&env, s.session_id(), s.roster()).is_err());

        // Codec rejects truncation and trailing bytes.
        let bytes = off.to_bytes();
        assert_eq!(SlashReceipt::from_bytes(&bytes).unwrap(), off);
        assert!(SlashReceipt::from_bytes(&bytes[..bytes.len() - 1]).is_err());
        let mut long = bytes.clone();
        long.push(0);
        assert!(SlashReceipt::from_bytes(&long).is_err());
    }

    #[test]
    fn scrape_dealing_convicts_bad_dealer_and_exports_onchain_witness() {
        let g = ClusterGeometry::with_slack(1, 2, 1, 0, 2);
        let v = VendorDiversity::round_robin(g.n, g.n as u32, 1, 1);
        let seeds = (0..g.n).map(|i| [(i + 1) as u8; SECRET_KEY_LEN]).collect();
        let committee = SimulatedCommittee::derive(
            5,
            seeds,
            |i| v.vendor_of[i],
            ROLE_FOUNTAIN_HOLDER | ROLE_FOUNTAIN_KING,
        )
        .unwrap();
        let mut s = ClusterSession::new_m61_with_committee(
            g,
            v,
            [0x55; 32],
            committee.keys,
            committee.directory,
            committee.roster,
        )
        .unwrap();
        s.faults[0].holder = HolderBehavior::BadDealer;
        let mut rng = FountainRng::new(0xBEEF);
        let slots = vec![123u64, 456u64];

        // Honest dealer 1 produces a degree-d codeword -> verify_scrape_commitment accepts, 0 witness.
        let honest = s.deal_signed_scrape_sharing(1, &slots, g.d(), 3, &mut rng).unwrap();
        assert!(honest.verify_codeword());
        assert!(honest.to_onchain_comp_fault_witness(s.roster()).is_none());
        assert!(s.verify_scrape_commitment(&honest).is_ok());

        // BadDealer 0 produces an off-codeword commitment -> convicted with ScrapeParityFault
        // whose wire bytes, FraudProofEnvelope, and DRGCFLT1 witness all verify.
        let bad = s.deal_signed_scrape_sharing(0, &slots, g.d(), 3, &mut rng).unwrap();
        assert!(!bad.verify_codeword());
        let receipt = s.verify_scrape_commitment(&bad).unwrap_err();
        assert_eq!(receipt.offender(), 0);
        assert!(s.convicted().contains(&0));
        assert!(receipt.verify(&s.ctx, s.session_id(), s.roster(), g.e));
        let wire = receipt.to_bytes();
        assert_eq!(SlashReceipt::from_bytes(&wire).unwrap(), receipt);
        let env = receipt.to_fraud_envelope(s.session_id(), s.roster()).unwrap();
        env.verify().unwrap();
        assert_eq!(
            SlashReceipt::from_fraud_envelope(&env, s.session_id(), s.roster()).unwrap(),
            receipt
        );
        let proof = receipt.to_onchain_comp_fault_witness(s.roster()).unwrap();
        assert_eq!(proof.stmt.kind, FraudKind::OffCodewordShare);
        assert_eq!(&proof.witness[..9], b"DRGCFLT1\x03");
        let member = s.roster().member(0).unwrap();
        proof.verify(&member.pk, &member.pq_root).unwrap();
    }
}

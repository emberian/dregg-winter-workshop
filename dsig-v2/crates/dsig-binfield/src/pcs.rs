//! Packed 1-bit-per-bit Binary Polynomial Commitment Scheme (`BinPcs`) over `(GF2_64, BinExt)`
//! with 50-byte `TurboSHAKE256` Octopus-deduplicated Merkle openings.
//!
//! **Zero-knowledge boundary**: `BinPcs` is a **non-ZK** public/coprocessor commitment scheme (opened
//! `GF2_64` code fibers are deterministic Reed–Solomon evaluations of the packed bit table). Private
//! witness tables that require honest-verifier zero knowledge use `dsig-whir` (`zk = true`) paired
//! with `dsig-piop::prove_zk`.
//!
//! # Protocol ([LCH14] + [ZCF23] BaseFold + [DP24] Ring-Switching)
//!
//! 1. **Bit-level packing (1 bit = 1 bit)**: A Boolean hypercube table `m : {0, 1}^n -> F_2`
//!    (`n >= 13`) is stored natively as `2^(n - 6)` `u64` words (`P : {0, 1}^(n - 6) -> GF2_64`,
//!    where `P(y) = sum_{u=0..63} m(u, y) X^u`).
//! 2. **Lin–Chung–Han Additive Reed–Solomon BaseFold Commitment**: `P`'s multilinear monomial
//!    coefficients (via [`mobius_gf64`]) are evaluated on the standard `F_2`-linear subspace
//!    `U^(0) = span(1, X, ..., X^(d-1))` (`d = (n - 6) + log_inv_rate`) in the Novel Polynomial
//!    Basis, yielding a genuine `[2^d, 2^(n-6), 2^d - 2^(n-6) + 1]` MDS Reed–Solomon codeword over
//!    `GF2_64`. Contiguous fibers of `2^fold` symbols are committed into a 50-byte `TurboSHAKE256`
//!    Merkle tree.
//! 3. **Ring-Switching ([DP24] §4)**: To open `K` multilinear bit claims `m~(z^(i)_lo, z^(i)_hi) = v^(i)`,
//!    the prover sends `s^(i) in E^64` (`s^(i)_u = m~(u, z^(i)_hi)`). The verifier checks
//!    `<s^(i), eq(z^(i)_lo, .)> = v^(i)`, draws `eta, alpha in E`, and reduces the 320 `GF2_64` basis
//!    projections to one claim `sum_y P(y) W(y) = sigma`, where
//!    `W(y) = phi_alpha(sum_i eta^i eq(z^(i)_hi, y))`.
//! 4. **One sum-check, lockstep BaseFold**: a degree-2 sum-check on `sum_y P(y) W(y) = sigma` over the
//!    `n - 6` word variables, lowest first. Its first `n - 6 - final_vars` challenges also fold the
//!    code (BaseFold at rate `rho = 2^-log_inv_rate`, a Merkle tree after each stage of the fold
//!    schedule but the last); the prover then sends `P(r_fold, .)` as `2^final_vars` coefficients, and
//!    the sum-check's last `final_vars` rounds run on that polynomial. The verifier ends with
//!    `P~(r') W~(r')`, evaluating `W~(r')` in `O(n)` steps through the factored rank-1 tensor in
//!    `E (x)_{F_2} E`, then runs one correlated Octopus-deduplicated query phase of `queries`
//!    trajectories. An opened fiber after stage 0 omits the symbols the verifier folds from the
//!    stage before.

use dsig_field::keccak::Digest;
use dsig_field::par;

use crate::accounting;
use crate::ext::{BIN_EXT_BYTES, BinExt, dot, dot_gf64, pair_products_c02, pair_products_c02_gf64, scale_slice};
use crate::gf64::GF2_64;
use crate::merkle::{
    MerkleTree, hash_leaf_ext, hash_leaf_gf64, root_from_opening,
};
use crate::poly::{StreamingEq, eq_table, fold, fold_gf64, mobius_gf64};
use crate::transcript::BinTranscript;

pub const FINAL_VARS: usize = 6;

/// `DSIG_PCS_TRACE=1` prints the wall time of each phase of [`commit`] and [`open`] to stderr.
fn trace_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("DSIG_PCS_TRACE").is_some_and(|v| v != "0"))
}

/// The phase timer [`trace_enabled`] reports through: `lap(what)` prints the time since the last lap.
struct PhaseTrace(Option<std::time::Instant>);

impl PhaseTrace {
    fn start() -> Self {
        Self(trace_enabled().then(std::time::Instant::now))
    }

    fn lap(&mut self, what: core::fmt::Arguments<'_>) {
        if let Some(t) = &mut self.0 {
            eprintln!("[pcs] {:>9.3} ms  {what}", t.elapsed().as_secs_f64() * 1e3);
            *t = std::time::Instant::now();
        }
    }
}
/// Merkle digest bits of every `BinPcs` tree (`50`-byte `TurboSHAKE256`).
const DIGEST_BITS: f64 = 400.0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum BinTarget {
    /// 128-bit `[CDHZ25]` multi-round QROM soundness at `t = 2^64` queries (unique decoding).
    Qrom128,
    /// 128-bit classical ROM soundness at `t = 2^64` queries (unique decoding): `192` bits of
    /// round-by-round soundness.
    Classical128,
    /// **For comparison only. Not a security target of this crate; never deploy it.**
    ///
    /// The accounting most hash-based proof systems quote as "128-bit": round-by-round
    /// soundness of `128` bits with no query budget charged against it, and proximity counted at
    /// the Johnson radius `1 - sqrt(rho)` (`log_inv_rate / 2` bits per query, `128` queries at
    /// rate `1/4`, against `284` for [`BinTarget::Classical128`]). This crate does not accept
    /// that analysis for its own code: its domains are additive and lie in a proper subfield of
    /// the challenge field, where the Johnson threshold itself has exceptional challenges
    /// (see [`proximity_radius`]). By this crate's accounting the same parameters give about
    /// `87` bits of round-by-round soundness and about `23` bits at `2^64` queries
    /// ([`BinPcsParams::rbr_bits`], [`BinPcsParams::classical_bits`]).
    ///
    /// It exists so that proof sizes and prover times can be set beside systems that use the
    /// conventional accounting. The comparison is still not like for like: the challenge field
    /// stays `GF(2^320)` (40-byte symbols) and Merkle digests stay 50 bytes. No Lean statement
    /// covers it. It has no settlement wire code ([`BinTarget::is_deployable`]).
    #[cfg(feature = "comparison-params")]
    Conventional128,
}

impl BinTarget {
    /// The byte that binds the target into transcripts and parameter descriptors: `0` for
    /// [`BinTarget::Classical128`] and `1` for [`BinTarget::Qrom128`] (the flag those always
    /// absorbed), `2` for the comparison-only target.
    pub const fn transcript_tag(self) -> u8 {
        match self {
            BinTarget::Classical128 => 0,
            BinTarget::Qrom128 => 1,
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => 2,
        }
    }

    /// Whether proofs at this target may be settled, relayed or accepted by a verifier that
    /// stands for a security claim. `false` only for the comparison-only target.
    pub const fn is_deployable(self) -> bool {
        match self {
            BinTarget::Classical128 | BinTarget::Qrom128 => true,
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => false,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct BinPcsParams {
    pub bit_vars: usize,
    pub word_vars: usize,
    pub log_inv_rate: usize,
    pub fold: usize,
    pub fold_schedule: Vec<usize>,
    pub final_vars: usize,
    pub queries: usize,
    pub target: BinTarget,
    pub pow_bits: u32,
    pub rbr_bits: f64,
    pub qrom_bits: f64,
    pub classical_bits: f64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BinPcsError {
    Size,
    Claims,
    RingSwitch,
    /// The sum-check's last claim is not `P~(r') W~(r')` at the final polynomial.
    Sumcheck,
    BaseFoldSumcheck,
    FinalPoly,
    Pow,
    Merkle { tree: usize },
    FoldConsistency { tree: usize },
    Shape,
}

fn qrom_bits_at(rbr: f64, k: usize) -> f64 {
    accounting::qrom_bits(rbr, k, accounting::CLASSICAL_LOG_QUERY_BUDGET, DIGEST_BITS)
}

fn classical_bits_at(rbr: f64) -> f64 {
    accounting::classical_bits(rbr, DIGEST_BITS)
}

pub use crate::accounting::proximity_radius;

/// Bits per query at the Johnson radius `1 - sqrt(rho)`: `-log2(sqrt(rho))`. Used only to size
/// [`BinTarget::Conventional128`]; this crate's own analysis stays at [`proximity_radius`].
#[cfg(feature = "comparison-params")]
fn conventional_bits_per_query(log_inv_rate: usize) -> f64 {
    log_inv_rate as f64 / 2.0
}

impl BinPcsParams {
    /// An explicit uniform shape: folds of `fold` down to `2^6` final coefficients (the last
    /// stage takes the remainder), no grinding. For callers that need that shape on purpose; an
    /// opening at a target uses [`Self::for_target`].
    pub fn new(bit_vars: usize, log_inv_rate: usize, fold: usize, target: BinTarget) -> Result<Self, BinPcsError> {
        Self::new_with_pow(bit_vars, log_inv_rate, fold, target, 0)
    }

    /// [`Self::new`] with `[HKKTW26]` pre-query proof-of-work grinding (`pow_bits` in `0..=63`).
    pub fn new_with_pow(
        bit_vars: usize,
        log_inv_rate: usize,
        fold: usize,
        target: BinTarget,
        pow_bits: u32,
    ) -> Result<Self, BinPcsError> {
        if !(1..=4).contains(&log_inv_rate)
            || !(2..=6).contains(&fold)
            || !(6 + FINAL_VARS + 1..=66 - log_inv_rate).contains(&bit_vars)
        {
            return Err(BinPcsError::Size);
        }
        let word_vars = bit_vars - 6;
        let total_folds = word_vars - FINAL_VARS;
        let num_trees = total_folds.div_ceil(fold);
        let mut fold_schedule = vec![fold; num_trees];
        fold_schedule[num_trees - 1] = total_folds - fold * (num_trees - 1);
        Self::build_params(bit_vars, log_inv_rate, fold, fold_schedule, FINAL_VARS, target, pow_bits, None)
    }

    /// Build parameters with an explicit folding schedule, `final_vars` (`FINAL_VARS..=12`), and
    /// pre-query PoW grinding (`pow_bits` in `0..=63`).
    pub fn new_with_schedule(
        bit_vars: usize,
        log_inv_rate: usize,
        fold_schedule: Vec<usize>,
        final_vars: usize,
        target: BinTarget,
        pow_bits: u32,
    ) -> Result<Self, BinPcsError> {
        Self::check_schedule(bit_vars, log_inv_rate, &fold_schedule, final_vars)?;
        let fold = fold_schedule[0];
        Self::build_params(bit_vars, log_inv_rate, fold, fold_schedule, final_vars, target, pow_bits, None)
    }

    /// Parameters with an explicit schedule and an explicit query count, which is taken as given
    /// (a table row's, [`crate::pcs_plan`]); the `f64` levels are computed for reporting only.
    pub(crate) fn with_queries(
        bit_vars: usize,
        log_inv_rate: usize,
        fold_schedule: Vec<usize>,
        final_vars: usize,
        target: BinTarget,
        pow_bits: u32,
        queries: usize,
    ) -> Result<Self, BinPcsError> {
        Self::check_schedule(bit_vars, log_inv_rate, &fold_schedule, final_vars)?;
        if queries == 0 {
            return Err(BinPcsError::Size);
        }
        let fold = fold_schedule[0];
        Self::build_params(bit_vars, log_inv_rate, fold, fold_schedule, final_vars, target, pow_bits, Some(queries))
    }

    /// The shape limits of [`Self::new_with_schedule`].
    fn check_schedule(bit_vars: usize, log_inv_rate: usize, fold_schedule: &[usize], final_vars: usize) -> Result<(), BinPcsError> {
        if !(1..=4).contains(&log_inv_rate)
            || !(FINAL_VARS..=12).contains(&final_vars)
            || !(6 + final_vars + 1..=66 - log_inv_rate).contains(&bit_vars)
            || fold_schedule.is_empty()
            || fold_schedule.len() > 64
            || fold_schedule.iter().any(|&k| !(1..=8).contains(&k))
            || fold_schedule.iter().sum::<usize>() != bit_vars - 6 - final_vars
        {
            return Err(BinPcsError::Size);
        }
        Ok(())
    }

    /// The accounting: the least query count meeting `target`, unless `queries` gives one.
    #[allow(clippy::too_many_arguments)]
    fn build_params(
        bit_vars: usize,
        log_inv_rate: usize,
        fold: usize,
        fold_schedule: Vec<usize>,
        final_vars: usize,
        target: BinTarget,
        pow_bits: u32,
        queries: Option<usize>,
    ) -> Result<Self, BinPcsError> {
        if pow_bits > 63 {
            return Err(BinPcsError::Size);
        }
        let word_vars = bit_vars - 6;
        let d0 = word_vars + log_inv_rate;
        let challenge_rounds = Self::challenge_rounds_of(word_vars, fold_schedule.len(), pow_bits);
        // Under QROM, Grover halves PoW security using integer floor division (`pow_bits / 2`) matching
        // the formal reduction, whereas classical ROM credits full `pow_bits`.
        let (pow_qrom, pow_classical) = ((pow_bits / 2) as f64, pow_bits as f64);
        let rbr_qrom = |q: usize| accounting::rbr_bits(q, log_inv_rate, pow_qrom, d0);
        let rbr_classical = |q: usize| accounting::rbr_bits(q, log_inv_rate, pow_classical, d0);
        let search = || match target {
            BinTarget::Qrom128 => accounting::least_queries(log_inv_rate, d0, |q| qrom_bits_at(rbr_qrom(q), challenge_rounds) >= 128.0),
            BinTarget::Classical128 => accounting::least_queries(log_inv_rate, d0, |q| classical_bits_at(rbr_classical(q)) >= 128.0),
            // Comparison only: `128` round-by-round bits at the Johnson radius, no query budget.
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => accounting::least_queries(log_inv_rate, d0, |q| {
                accounting::sum_bits(q as f64 * conventional_bits_per_query(log_inv_rate) + pow_classical, accounting::mca_bits(d0)) >= 128.0
            }),
        };
        let queries = match queries {
            Some(q) => q,
            None => search().ok_or(BinPcsError::Size)?,
        };
        let (rbr_qrom, rbr_classical) = (rbr_qrom(queries), rbr_classical(queries));
        // For the comparison-only target these stay this crate's own (unique-decoding) figures.
        let rbr_bits = match target {
            BinTarget::Qrom128 => rbr_qrom,
            BinTarget::Classical128 => rbr_classical,
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => rbr_classical,
        };
        let qrom_bits = qrom_bits_at(rbr_qrom, challenge_rounds);
        let classical_bits = classical_bits_at(rbr_classical);
        Ok(Self {
            bit_vars,
            word_vars,
            log_inv_rate,
            fold,
            fold_schedule,
            final_vars,
            queries,
            target,
            pow_bits,
            rbr_bits,
            qrom_bits,
            classical_bits,
        })
    }

    /// The parameters an opening of a `2^bit_vars`-bit table uses at `target`: the one place
    /// that choice is made. Every caller that is handed a [`BinTarget`] (the slab, the Keccak
    /// GKR, Twist, the batch and bridge openings) goes through here.
    ///
    /// For the security targets it is the plan table's row ([`crate::pcs_plan`],
    /// [`Self::from_row`]): the rate, the fold per stage, the final size, the grinding bits and
    /// the query count the measurements chose (`notes/explore-pcs.md`, section 9), pinned in Lean
    /// (`Dsig.ConcreteSecurity.BinPcsShipped`). Sizes the table does not cover are
    /// [`BinPcsError::Size`]. The comparison-only [`BinTarget::Conventional128`] takes the
    /// `Classical128` row's shape and sizes its queries by the conventional accounting.
    pub fn for_target(bit_vars: usize, target: BinTarget) -> Result<Self, BinPcsError> {
        match target {
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => {
                let row = crate::pcs_plan::plan(bit_vars, BinTarget::Classical128).ok_or(BinPcsError::Size)?;
                Self::new_with_schedule(bit_vars, row.log_inv_rate, row.folds.to_vec(), row.final_vars, target, row.pow_bits)
            }
            _ => Self::from_row(crate::pcs_plan::plan(bit_vars, target).ok_or(BinPcsError::Size)?),
        }
    }

    pub fn qrom_128(bit_vars: usize) -> Result<Self, BinPcsError> {
        Self::for_target(bit_vars, BinTarget::Qrom128)
    }

    pub fn classical_128(bit_vars: usize) -> Result<Self, BinPcsError> {
        Self::for_target(bit_vars, BinTarget::Classical128)
    }

    /// Comparison only; see [`BinTarget::Conventional128`].
    #[cfg(feature = "comparison-params")]
    pub fn conventional_128(bit_vars: usize) -> Result<Self, BinPcsError> {
        Self::for_target(bit_vars, BinTarget::Conventional128)
    }

    /// Round-by-round bits of these parameters under the conventional accounting (Johnson
    /// radius, grinding credited in full, no query budget): the figure
    /// [`BinTarget::Conventional128`] is sized by. Not a claim of this crate.
    #[cfg(feature = "comparison-params")]
    pub fn conventional_rbr_bits(&self) -> f64 {
        let mca_bits = accounting::mca_bits(self.word_vars + self.log_inv_rate);
        accounting::sum_bits(self.queries as f64 * conventional_bits_per_query(self.log_inv_rate) + self.pow_bits as f64, mca_bits)
    }

    /// Recompute canonical parameters matching `self`'s `(bit_vars, log_inv_rate, schedule,
    /// final_vars, target, pow_bits)` for verifier validation. A shape that is the plan table's
    /// row for its size and target ([`crate::pcs_plan`]) takes the row's query count; any other
    /// shape is sized by the accounting.
    pub fn canonical(&self) -> Result<Self, BinPcsError> {
        if let Some(row) = crate::pcs_plan::plan(self.bit_vars, self.target)
            && (row.log_inv_rate, row.folds, row.final_vars, row.pow_bits)
                == (self.log_inv_rate, self.fold_schedule.as_slice(), self.final_vars, self.pow_bits)
        {
            return Self::from_row(row);
        }
        Self::new_with_schedule(
            self.bit_vars,
            self.log_inv_rate,
            self.fold_schedule.clone(),
            self.final_vars,
            self.target,
            self.pow_bits,
        )
    }

    /// The challenge rounds `k` the QROM envelope charges (`qrom_bits_at`): the two challenges
    /// `eta, alpha`, one per round of the sum-check (`word_vars`), one per inner tree root and the
    /// final message, the query challenge, one more, and the grinding challenge when there is one.
    /// `Dsig.Spine.BinPcsShape.challengeRounds` is the same function of the shape.
    pub const fn challenge_rounds_of(word_vars: usize, num_trees: usize, pow_bits: u32) -> usize {
        4 + word_vars + num_trees + (pow_bits > 0) as usize
    }

    /// [`Self::challenge_rounds_of`] for these parameters.
    pub fn challenge_rounds(&self) -> usize {
        Self::challenge_rounds_of(self.word_vars, self.fold_schedule.len(), self.pow_bits)
    }

    /// `log2` of the number of leaves of each stage's Merkle tree: stage `i` commits the code on
    /// `2^(d0 - f_0 - ... - f_(i-1))` points in fibers of `2^f_i` symbols.
    pub fn stage_leaf_bits(&self) -> Vec<usize> {
        let mut d = self.word_vars + self.log_inv_rate;
        self.fold_schedule
            .iter()
            .map(|&k| {
                d -= k;
                d
            })
            .collect()
    }

    /// The bytes of [`BinPcsProof::to_bytes`] for `claims` claims, given what the query phase
    /// opened in each stage (`opened[i]`: distinct fibers and Merkle siblings of tree `i`) and
    /// whether the grinding nonce is nonzero (the trailer is omitted for a zero nonce).
    pub fn proof_bytes(&self, claims: usize, opened: &[OpenedCounts], nonzero_nonce: bool) -> ProofBytes {
        assert_eq!(opened.len(), self.fold_schedule.len(), "one count per stage");
        let fibers = opened.iter().map(|o| o.fibers as f64).collect();
        let siblings = opened.iter().map(|o| o.siblings as f64).collect();
        self.bytes_with(claims, fibers, siblings, if nonzero_nonce { 1.0 } else { 0.0 })
    }

    /// The expected bytes of a proof for `claims` claims: [`Self::proof_bytes`] at the expected
    /// distinct fibers and Merkle siblings of `queries` uniform samples (with replacement) of the
    /// stage-0 fiber index, which land uniformly in every later stage
    /// ([`accounting::expected_distinct`], [`accounting::expected_siblings`]). The trailer is counted whenever the
    /// opening grinds (a zero nonce has probability `2^-pow_bits`).
    pub fn expected_proof_bytes(&self, claims: usize) -> ProofBytes {
        let q = self.queries as f64;
        let bits = self.stage_leaf_bits();
        let fibers = bits.iter().map(|&h| accounting::expected_distinct(1 << h, q)).collect();
        let siblings = bits.iter().map(|&h| accounting::expected_siblings(1 << h, q)).collect();
        self.bytes_with(claims, fibers, siblings, if self.pow_bits > 0 { 1.0 } else { 0.0 })
    }

    fn bytes_with(&self, claims: usize, fibers: Vec<f64>, siblings: Vec<f64>, trailer: f64) -> ProofBytes {
        const DIGEST: f64 = 50.0;
        let ext = BIN_EXT_BYTES as f64;
        let stages = self.fold_schedule.len();
        let fiber_bytes = (0..stages)
            .map(|i| {
                let symbols = fibers[i] * (1usize << self.fold_schedule[i]) as f64;
                if i == 0 { symbols * 8.0 } else { (symbols - fibers[i - 1]) * ext }
            })
            .collect();
        ProofBytes {
            framing: 4.0 * (5 + 3 * stages) as f64,
            lane_evals: (claims * 64) as f64 * ext,
            sumcheck: (2 * self.word_vars) as f64 * ext,
            inner_roots: (stages - 1) as f64 * DIGEST,
            final_coeffs: (1usize << self.final_vars) as f64 * ext,
            fibers: fiber_bytes,
            siblings: siblings.iter().map(|s| s * DIGEST).collect(),
            pow_trailer: 12.0 * trailer,
        }
    }

    /// Every integer of the shape, for binding into a transcript: size, rate, first fold, query
    /// count, target, grinding bits, final size and the schedule.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-binpcs/v2".to_vec();
        for x in [self.bit_vars, self.log_inv_rate, self.fold, self.queries, self.target.transcript_tag() as usize] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out.extend_from_slice(&(self.pow_bits as u64).to_le_bytes());
        out.extend_from_slice(&(self.final_vars as u64).to_le_bytes());
        out.extend_from_slice(&(self.fold_schedule.len() as u64).to_le_bytes());
        for &k in &self.fold_schedule {
            out.extend_from_slice(&(k as u64).to_le_bytes());
        }
        out
    }
}

/// Precomputed subspace bases `b^(s)` and normalized twiddle bases `tw^(s)_i = b^(s)_{i+1} / b^(s)_0`
/// for `s = 0..word_vars` on `U^(0) = span(1, X, ..., X^(d-1))`.
pub struct Subspaces {
    twiddle_basis: Vec<Vec<GF2_64>>,
}

impl Subspaces {
    pub fn new(d: usize, max_steps: usize) -> Self {
        let mut basis: Vec<GF2_64> = (0..d).map(|i| GF2_64(1u64 << i)).collect();
        let mut twiddle_basis = Vec::with_capacity(max_steps);
        for _ in 0..max_steps {
            let g0_inv = basis[0].inverse();
            let tw: Vec<GF2_64> = basis[1..].iter().map(|&b| b * g0_inv).collect();
            let next: Vec<GF2_64> = tw.iter().map(|&w| w.square() ^ w).collect();
            twiddle_basis.push(tw);
            basis = next;
        }
        Self { twiddle_basis }
    }

    #[inline(always)]
    pub fn step_basis(&self, step: usize) -> &[GF2_64] {
        &self.twiddle_basis[step]
    }

    #[inline(always)]
    pub fn twiddle(&self, step: usize, mut j: usize) -> GF2_64 {
        let tw = &self.twiddle_basis[step];
        let mut acc = GF2_64::ZERO;
        while j != 0 {
            let i = j.trailing_zeros() as usize;
            acc ^= tw[i];
            j &= j - 1;
        }
        acc
    }

    /// Four 256-entry byte lookup tables for `twiddle(step, j)` (`j < 2^32`).
    fn byte_luts(&self, step: usize) -> [[GF2_64; 256]; 4] {
        let tw = &self.twiddle_basis[step];
        let mut lut = [[GF2_64::ZERO; 256]; 4];
        for b in 0..4 {
            for m in 1usize..256 {
                let bit = m.trailing_zeros() as usize;
                let idx = 8 * b + bit;
                lut[b][m] = lut[b][m & (m - 1)] ^ if idx < tw.len() { tw[idx] } else { GF2_64::ZERO };
            }
        }
        lut
    }
}

#[inline(always)]
fn bit_reverse(x: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { x.reverse_bits() >> (usize::BITS as usize - bits) }
}

/// `log2` of the words of a block [`additive_fft`] transforms in cache before it goes out to
/// memory: two blocks of `2^14` words are `256 KiB`.
const FFT_CACHE_BITS: usize = 14;

/// `out[i] = src[bit_reverse(i, m)]` (`src.len() = 2^m`), a tile of `2^5 x 2^5` words at a time so
/// that both sides are read and written along cache lines.
fn bit_reversed(src: &[GF2_64]) -> Vec<GF2_64> {
    const B: usize = 5;
    const T: usize = 1 << B;
    let n = src.len();
    assert!(n.is_power_of_two());
    let m = n.trailing_zeros() as usize;
    if m < 2 * B {
        return (0..n).map(|i| src[bit_reverse(i, m)]).collect();
    }
    // `i = (a, y, c)`: `B` top bits, `m - 2B` middle bits, `B` low bits; `bit_reverse(i)` is
    // `(rev c, rev y, rev a)`, so the tile of `src` at middle `rev y` lands, transposed, at `y`.
    let mid_bits = m - 2 * B;
    let mut out = vec![GF2_64::ZERO; n];
    struct Dst(*mut GF2_64);
    // SAFETY: the workers write disjoint rows of `out` (one middle value `y` each), and `out`
    // outlives them.
    unsafe impl Sync for Dst {}
    let dst = Dst(out.as_mut_ptr());
    let tiles = 1usize << mid_bits;
    let workers = par::threads().min(tiles);
    par::for_each_worker(workers, |w| {
        let dst = &dst;
        let mut tile = [[GF2_64::ZERO; T]; T];
        for y in w * tiles / workers..(w + 1) * tiles / workers {
            let ry = bit_reverse(y, mid_bits);
            for a in 0..T {
                let row = &src[(a << (m - B)) | (ry << B)..][..T];
                for (c, &v) in row.iter().enumerate() {
                    tile[bit_reverse(c, B)][bit_reverse(a, B)] = v;
                }
            }
            for (x, row) in tile.iter().enumerate() {
                // SAFETY: row `(x, y)` of `out` is `T` words at `(x << (m - B)) | (y << B)`, inside `out`,
                // and only this worker writes it.
                unsafe { core::ptr::copy_nonoverlapping(row.as_ptr(), dst.0.add((x << (m - B)) | (y << B)), T) };
            }
        }
    });
    out
}

/// Lin–Chung–Han Additive FFT evaluating `2^m` Novel-Basis coefficients on `U^(0)` of size `2^d`,
/// given in bit-reversed order (`coeffs_rev[i]` is coefficient `bit_reverse(i, m)`).
///
/// The transform is `m` layers, the one with half `2^(d - s - 1)` for `s = m - 1` down to `0`; a layer
/// works inside blocks of twice its half ([`crate::clmul::additive_fft_chunk`]). The layers whose
/// blocks fit in `2^FFT_CACHE_BITS` words run on one such block at a time, from the coefficients to
/// the block's words in memory; the rest run three at a time
/// ([`crate::clmul::additive_fft_group`]), one pass over the codeword per three layers.
fn additive_fft(coeffs_rev: &[GF2_64], d: usize, subs: &Subspaces) -> Vec<GF2_64> {
    let m = coeffs_rev.len().trailing_zeros() as usize;
    assert_eq!(coeffs_rev.len(), 1 << m);
    assert!(d >= m);
    let n = 1usize << d;
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();
    let spread = |off: usize, out: &mut [GF2_64]| {
        for (k, slot) in out.iter_mut().enumerate() {
            *slot = coeffs_rev[(off + k) >> (d - m)];
        }
    };
    let c = d.min(FFT_CACHE_BITS);
    // Layers `s >= s_cache` have blocks of at most `2^c` words.
    let s_cache = (d - c).min(m);
    let mut trace = PhaseTrace::start();
    let mut cur = vec![GF2_64::ZERO; n];
    par::for_each_aligned_chunk_mut(&mut cur, 1 << c, 1, |off, part| {
        let (mut a, mut b) = (vec![GF2_64::ZERO; 1 << c], vec![GF2_64::ZERO; 1 << c]);
        for (i, out) in part.chunks_exact_mut(1 << c).enumerate() {
            spread(off + (i << c), &mut a);
            let mut s = m;
            while s > s_cache {
                let g = fft_layers_in_one_pass(d, s, s_cache);
                fft_pass(&a, &mut b, 0, d, s, g, &luts);
                core::mem::swap(&mut a, &mut b);
                s -= g;
            }
            out.copy_from_slice(&a);
        }
    });
    trace.lap(format_args!("fft: spread and layers {s_cache}..{m} in cache"));
    let mut next = vec![GF2_64::ZERO; n];
    let mut s = s_cache;
    while s > 0 {
        let g = fft_layers_in_one_pass(d, s, 0);
        let src = &cur[..];
        par::for_each_aligned_chunk_mut(&mut next, 1 << 6, 1 << 7, |off, out| fft_pass(src, out, off, d, s, g, &luts));
        core::mem::swap(&mut cur, &mut next);
        trace.lap(format_args!("fft: layers {}..{s}", s - g));
        s -= g;
    }
    cur
}

/// How many of the layers `s - 1, s - 2, ..` (down to `s_lo`) one pass runs: three when their halves
/// hold a run of [`crate::clmul::additive_fft_group_lanes`] words, else one.
fn fft_layers_in_one_pass(d: usize, s: usize, s_lo: usize) -> usize {
    let half = 1usize << (d - s);
    if half >= crate::clmul::additive_fft_group_lanes() { (s - s_lo).min(3) } else { 1 }
}

/// Layers `s - 1` down to `s - g` of the transform from `src` to `out`, the part of the output at
/// `out_off`; `src` starts at a block boundary of layer `s - g`.
fn fft_pass(src: &[GF2_64], out: &mut [GF2_64], out_off: usize, d: usize, s: usize, g: usize, luts: &[[[GF2_64; 256]; 4]]) {
    let half_bits = d - s;
    let half = 1usize << half_bits;
    let lanes = crate::clmul::additive_fft_group_lanes();
    if half >= lanes && out.len().is_multiple_of(lanes << g) {
        let layer_luts: Vec<&[[GF2_64; 256]; 4]> = (0..g).map(|t| &luts[s - 1 - t]).collect();
        crate::clmul::additive_fft_group(src, out, out_off, half, &layer_luts);
    } else {
        assert_eq!(g, 1, "a pass of one layer");
        let pairs: &mut [[GF2_64; 2]] = out.as_chunks_mut::<2>().0;
        let flat: &mut [GF2_64] = pairs.as_flattened_mut();
        crate::clmul::additive_fft_chunk(src, flat, out_off / 2, half_bits, half, half - 1, half << 1, &luts[s - 1]);
    }
}

fn fold_code_gf64(code: &[GF2_64], step: usize, r: BinExt, subs: &Subspaces) -> Vec<BinExt> {
    let lut = subs.byte_luts(step);
    par::map_range(code.len() / 2, 1 << 13, |j| {
        let (lo, hi) = (code[2 * j], code[2 * j + 1]);
        let jb = (j as u32).to_le_bytes();
        let tw = lut[0][jb[0] as usize] ^ lut[1][jb[1] as usize] ^ lut[2][jb[2] as usize] ^ lut[3][jb[3] as usize];
        let odd = lo ^ hi;
        BinExt::from_gf64(lo) ^ (BinExt::from_gf64(tw) ^ r).mul_gf64(odd)
    })
}

fn fold_code_ext(code: &[BinExt], step: usize, r: BinExt, subs: &Subspaces) -> Vec<BinExt> {
    let lut = subs.byte_luts(step);
    par::map_range(code.len() / 2, 1 << 13, |j| {
        let (lo, hi) = (code[2 * j], code[2 * j + 1]);
        let jb = (j as u32).to_le_bytes();
        let tw = lut[0][jb[0] as usize] ^ lut[1][jb[1] as usize] ^ lut[2][jb[2] as usize] ^ lut[3][jb[3] as usize];
        let odd = lo ^ hi;
        lo ^ ((BinExt::from_gf64(tw) ^ r) * odd)
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinCommitment {
    pub root: Digest,
}

pub struct BinProverState {
    params: BinPcsParams,
    commitment: BinCommitment,
    words: Vec<GF2_64>,
    code0: Vec<GF2_64>,
    tree0: MerkleTree,
}

impl BinProverState {
    pub fn commitment(&self) -> &BinCommitment {
        &self.commitment
    }

    /// The `2^min(depth, height_0)` depth-`depth` Merkle canopy nodes for stage 0.
    pub fn stage0_canopy(&self, depth: usize) -> Vec<Digest> {
        self.tree0.level(depth).to_vec()
    }
}

/// What the query phase opened in one stage: distinct fibers and Merkle siblings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenedCounts {
    pub fibers: usize,
    pub siblings: usize,
}

impl OpenedCounts {
    /// The counts of each stage of `proof`, opened under `params`.
    pub fn of(params: &BinPcsParams, proof: &BinPcsProof) -> Vec<Self> {
        let mut out: Vec<Self> = Vec::with_capacity(proof.openings.len());
        for (op, &k) in proof.openings.iter().zip(&params.fold_schedule) {
            let elided = out.last().map_or(0, |prev| prev.fibers);
            out.push(Self { fibers: (op.base_fibers.len() + op.ext_fibers.len() + elided) >> k, siblings: op.siblings.len() });
        }
        out
    }

    /// The counts of each stage when the stage-0 fiber indices `sampled` (with repeats, in any
    /// order) are queried: the opening's own sort, dedup and shift per stage, and the siblings
    /// [`MerkleTree::open`] sends (a node's sibling, unless that sibling is itself on a path).
    pub fn of_queries(params: &BinPcsParams, sampled: &[usize]) -> Vec<Self> {
        let mut q: Vec<usize> = sampled.to_vec();
        let mut out = Vec::with_capacity(params.fold_schedule.len());
        for (i, &h) in params.stage_leaf_bits().iter().enumerate() {
            if i > 0 {
                let k = params.fold_schedule[i];
                q.iter_mut().for_each(|x| *x >>= k);
            }
            q.sort_unstable();
            q.dedup();
            let mut siblings = 0;
            let mut level = q.clone();
            for _ in 0..h {
                let mut k = 0;
                let mut next = Vec::with_capacity(level.len());
                while k < level.len() {
                    if k + 1 < level.len() && level[k + 1] == level[k] ^ 1 {
                        k += 2;
                    } else {
                        siblings += 1;
                        k += 1;
                    }
                    next.push(level[k - 1] >> 1);
                }
                next.dedup();
                level = next;
            }
            out.push(Self { fibers: q.len(), siblings });
        }
        out
    }
}

/// The bytes of a [`BinPcsProof`], itemized as [`BinPcsProof::to_bytes`] writes them; exact for
/// [`BinPcsParams::proof_bytes`], expected values for [`BinPcsParams::expected_proof_bytes`].
#[derive(Clone, Debug, PartialEq)]
pub struct ProofBytes {
    /// The `u32` lengths: five vectors, and three per stage opening (`20 + 12 stages`).
    pub framing: f64,
    /// `64` lane values per claim (`2560 K`).
    pub lane_evals: f64,
    /// `(c0, c2)` per round of the sum-check (`80 word_vars`).
    pub sumcheck: f64,
    /// One `50`-byte root per inner tree.
    pub inner_roots: f64,
    /// `2^final_vars` coefficients of `40` bytes.
    pub final_coeffs: f64,
    /// Per stage, the opened fibers: `2^f_0` symbols of `8` bytes in stage 0; in stage `i > 0`,
    /// `2^f_i` symbols of `40` bytes per fiber less one per fiber opened in stage `i - 1`.
    pub fibers: Vec<f64>,
    /// Per stage, `50` bytes per Merkle sibling.
    pub siblings: Vec<f64>,
    /// `12` bytes when the grinding nonce is nonzero.
    pub pow_trailer: f64,
}

impl ProofBytes {
    pub fn total(&self) -> f64 {
        self.framing
            + self.lane_evals
            + self.sumcheck
            + self.inner_roots
            + self.final_coeffs
            + self.fibers.iter().sum::<f64>()
            + self.siblings.iter().sum::<f64>()
            + self.pow_trailer
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeOpening {
    pub base_fibers: Vec<GF2_64>,
    pub ext_fibers: Vec<BinExt>,
    pub siblings: Vec<Digest>,
}

const POW_TRAILER_MAGIC: &[u8; 4] = b"BPOW";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinPcsProof {
    /// Per claim, the 64 Ring-Switching lane evaluations `s_u = m~(u, z_hi)`.
    pub lane_evals: Vec<[BinExt; 64]>,
    /// `(c0, c2)` per round of the `word_vars`-round sum-check `sum_y P(y) W(y) = sigma`, whose first
    /// `word_vars - final_vars` challenges fold the code.
    pub sumcheck: Vec<[BinExt; 2]>,
    pub inner_roots: Vec<Digest>,
    /// `P(r_fold, .)` as `2^final_vars` multilinear monomial coefficients.
    pub final_coeffs: Vec<BinExt>,
    /// Per stage, the opened fibers and their Merkle siblings; a fiber of stage `i > 0` without the
    /// symbols the verifier folds from stage `i - 1`.
    pub openings: Vec<TreeOpening>,
    /// Pre-query PoW grinding nonce (`0` when `params.pow_bits == 0` or external consensus PoW is used).
    pub pow_nonce: u64,
}

impl BinPcsProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let put_u32 = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u32).to_le_bytes());
        put_u32(&mut out, self.lane_evals.len());
        for s in &self.lane_evals {
            for e in s {
                out.extend_from_slice(&e.to_bytes());
            }
        }
        put_u32(&mut out, self.sumcheck.len());
        for [c0, c2] in &self.sumcheck {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        put_u32(&mut out, self.inner_roots.len());
        for r in &self.inner_roots {
            out.extend_from_slice(r);
        }
        put_u32(&mut out, self.final_coeffs.len());
        for c in &self.final_coeffs {
            out.extend_from_slice(&c.to_bytes());
        }
        put_u32(&mut out, self.openings.len());
        for op in &self.openings {
            put_u32(&mut out, op.base_fibers.len());
            for v in &op.base_fibers {
                out.extend_from_slice(&v.to_bytes());
            }
            put_u32(&mut out, op.ext_fibers.len());
            for v in &op.ext_fibers {
                out.extend_from_slice(&v.to_bytes());
            }
            put_u32(&mut out, op.siblings.len());
            for s in &op.siblings {
                out.extend_from_slice(s);
            }
        }
        if self.pow_nonce != 0 {
            out.extend_from_slice(POW_TRAILER_MAGIC);
            out.extend_from_slice(&self.pow_nonce.to_le_bytes());
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut at = 0usize;
        let take = |n: usize, at: &mut usize| -> Option<&[u8]> {
            let end = at.checked_add(n)?;
            if end > bytes.len() {
                return None;
            }
            let s = &bytes[*at..end];
            *at = end;
            Some(s)
        };
        let u32_le = |at: &mut usize| -> Option<usize> {
            Some(u32::from_le_bytes(take(4, at)?.try_into().ok()?) as usize)
        };
        let ext = |at: &mut usize| -> Option<BinExt> {
            Some(BinExt::from_bytes(take(BIN_EXT_BYTES, at)?.try_into().ok()?))
        };

        // Every vector must fit both its protocol limit and its remaining wire footprint.
        let count = |at: &mut usize, limit: usize, item_bytes: usize| {
            let n = u32_le(at)?;
            (n <= limit && n <= (bytes.len() - *at) / item_bytes).then_some(n)
        };
        let k_claims = count(&mut at, 1024, 64 * BIN_EXT_BYTES)?;
        let mut lane_evals = Vec::with_capacity(k_claims);
        for _ in 0..k_claims {
            let mut s = [BinExt::ZERO; 64];
            for slot in &mut s {
                *slot = ext(&mut at)?;
            }
            lane_evals.push(s);
        }
        let n_rounds = count(&mut at, 64, 2 * BIN_EXT_BYTES)?;
        let mut sumcheck = Vec::with_capacity(n_rounds);
        for _ in 0..n_rounds {
            sumcheck.push([ext(&mut at)?, ext(&mut at)?]);
        }
        let n_roots = count(&mut at, 64, 50)?;
        let mut inner_roots = Vec::with_capacity(n_roots);
        for _ in 0..n_roots {
            inner_roots.push(take(50, &mut at)?.try_into().ok()?);
        }
        let n_final = count(&mut at, 4096, BIN_EXT_BYTES)?;
        let mut final_coeffs = Vec::with_capacity(n_final);
        for _ in 0..n_final {
            final_coeffs.push(ext(&mut at)?);
        }
        let n_open = count(&mut at, 64, 3 * 4)?;
        let mut openings = Vec::with_capacity(n_open);
        for _ in 0..n_open {
            let nb = count(&mut at, 1 << 20, 8)?;
            let mut base_fibers = Vec::with_capacity(nb);
            for _ in 0..nb {
                base_fibers.push(GF2_64::from_bytes(take(8, &mut at)?.try_into().ok()?));
            }
            let ne = count(&mut at, 1 << 20, BIN_EXT_BYTES)?;
            let mut ext_fibers = Vec::with_capacity(ne);
            for _ in 0..ne {
                ext_fibers.push(ext(&mut at)?);
            }
            let ns = count(&mut at, 1 << 20, 50)?;
            let mut siblings = Vec::with_capacity(ns);
            for _ in 0..ns {
                siblings.push(take(50, &mut at)?.try_into().ok()?);
            }
            openings.push(TreeOpening { base_fibers, ext_fibers, siblings });
        }
        let pow_nonce = if at == bytes.len() {
            0
        } else if bytes.len() - at == 12 && &bytes[at..at + 4] == POW_TRAILER_MAGIC {
            let nonce = u64::from_le_bytes(bytes[at + 4..at + 12].try_into().ok()?);
            if nonce == 0 {
                return None;
            }
            at += 12;
            nonce
        } else {
            return None;
        };
        (at == bytes.len()).then_some(Self { lane_evals, sumcheck, inner_roots, final_coeffs, openings, pow_nonce })
    }
}

/// Commit a packed bit-table (`words.len() == 1 << (bit_vars - 6)`).
pub fn commit(params: &BinPcsParams, bit_words: &[u64]) -> (BinCommitment, BinProverState) {
    assert_eq!(bit_words.len(), 1 << params.word_vars, "packed bit word count");
    let mut trace = PhaseTrace::start();
    let words: Vec<GF2_64> = bit_words.iter().map(|&w| GF2_64(w)).collect();
    // The Möbius transform acts on every index bit alike, so it commutes with reversing the bits.
    let mut coeffs = bit_reversed(&words);
    trace.lap(format_args!("commit: copy 2^{} words, and bit-reversed", params.word_vars));
    mobius_gf64(&mut coeffs);
    trace.lap(format_args!("commit: mobius"));
    let d0 = params.word_vars + params.log_inv_rate;
    let subs = Subspaces::new(d0, params.word_vars);
    let code0 = additive_fft(&coeffs, d0, &subs);
    trace.lap(format_args!("commit: additive fft to 2^{d0}"));
    let f0 = 1usize << params.fold_schedule[0];
    let tree0 = crate::merkle::tree_of_gf64_fibers(&code0, f0);
    trace.lap(format_args!("commit: merkle tree of 2^{} leaves of {f0} words", d0 - params.fold_schedule[0]));
    let commitment = BinCommitment { root: tree0.root() };
    (
        commitment.clone(),
        BinProverState { params: params.clone(), commitment, words, code0, tree0 },
    )
}

pub fn powers_alpha(alpha: BinExt) -> [BinExt; 320] {
    let mut out = [BinExt::ZERO; 320];
    let mut cur = BinExt::ONE;
    for slot in &mut out {
        *slot = cur;
        cur *= alpha;
    }
    out
}

/// Apply an `F_2`-linear map `phi : BinExt -> BinExt` (`gamma_k -> pows[k]`) via five limb
/// [`crate::poly::WordBitMap`]s (`12.8 KiB` GFNI+VBMI bit-matrix on AVX-512+GFNI CPUs, or
/// sparse-aware byte LUTs on fallback targets).
pub(crate) struct PhiLut([crate::poly::WordBitMap; 5]);

impl PhiLut {
    pub(crate) fn new(pows: &[BinExt; 320]) -> Self {
        let maps = core::array::from_fn(|limb| {
            let slice: &[BinExt; 64] = pows[64 * limb..64 * (limb + 1)].try_into().expect("64 entries");
            crate::poly::WordBitMap::new(slice)
        });
        Self(maps)
    }

    #[inline(always)]
    pub(crate) fn apply(&self, x: BinExt) -> BinExt {
        self.0[0].eval(x.0[0].0)
            ^ self.0[1].eval(x.0[1].0)
            ^ self.0[2].eval(x.0[2].0)
            ^ self.0[3].eval(x.0[3].0)
            ^ self.0[4].eval(x.0[4].0)
    }

    /// Evaluate `dst[i] ^= self.apply(src[i])` across slices in 8-wide GFNI batches.
    pub(crate) fn apply_xor_slice(&self, src: &[BinExt], dst: &mut [BinExt]) {
        debug_assert_eq!(src.len(), dst.len());
        let n = src.len();
        let mut i = 0usize;
        while i + 8 <= n {
            for limb in 0..5 {
                let words: [u64; 8] = core::array::from_fn(|k| src[i + k].0[limb].0);
                let out = self.0[limb].eval8(&words);
                for k in 0..8 {
                    dst[i + k] ^= out[k];
                }
            }
            i += 8;
        }
        while i < n {
            dst[i] ^= self.apply(src[i]);
            i += 1;
        }
    }
}

/// Precomputed Frobenius tables for the trace-dual basis of `GF(2^64)[Y]/(Y^5 + Y^2 + 1)` over `F_2`:
/// - `dual_x_frob[a][u] = dual_X(u)^{2^a}` (`0 <= a, u < 64`) in `GF(2^64)`.
/// - `dual_y_frob[b][v] = dual_Y(v)^{2^b}` (`0 <= b, v < 5`) in `F_2[Y]/(Y^5 + Y^2 + 1)`, stored as 5-bit masks.
struct DualFrobTables {
    dual_x_frob: [[GF2_64; 64]; 64],
    dual_y_frob: [[u8; 5]; 5],
}

fn dual_frob_tables() -> &'static DualFrobTables {
    static TAB: std::sync::OnceLock<DualFrobTables> = std::sync::OnceLock::new();
    TAB.get_or_init(|| {
        let mut dual_x_frob = [[GF2_64::ZERO; 64]; 64];
        dual_x_frob[0] = *crate::gf64::dual_basis();
        for a in 1..64 {
            for u in 0..64 {
                dual_x_frob[a][u] = dual_x_frob[a - 1][u].square();
            }
        }
        // Trace-dual basis of `{1, Y, Y^2, Y^3, Y^4}` in `F_2[Y]/(Y^5 + Y^2 + 1)`:
        // dual_Y(0) = 1 + Y + Y^2 + Y^4, dual_Y(1) = 1 + Y^3 + Y^4, dual_Y(2) = 1 + Y^3,
        // dual_Y(3) = Y + Y^2 + Y^4, dual_Y(4) = 1 + Y + Y^3.
        let sq_f32 = |m: u8| -> u8 {
            let mut out = 0u8;
            for bit in 0..5 {
                if (m >> bit) & 1 == 1 {
                    out ^= match 2 * bit {
                        0 => 0b00001,
                        2 => 0b00100,
                        4 => 0b10000,
                        6 => 0b01010, // Y^6 = Y^3 + Y
                        8 => 0b01101, // Y^8 = Y^3 + Y^2 + 1
                        _ => unreachable!(),
                    };
                }
            }
            out
        };
        let mut dual_y_frob = [[0u8; 5]; 5];
        dual_y_frob[0] = [0b10111, 0b11001, 0b01001, 0b10110, 0b01011];
        for b in 1..5 {
            for v in 0..5 {
                dual_y_frob[b][v] = sq_f32(dual_y_frob[b - 1][v]);
            }
        }
        DualFrobTables { dual_x_frob, dual_y_frob }
    })
}

/// Read-only access to `dual_x_frob[a][u] = dual_X(u)^{2^a}` (`0 <= a, u < 64`) in `GF(2^64)`.
pub fn dual_x_frob_tables() -> &'static [[GF2_64; 64]; 64] {
    &dual_frob_tables().dual_x_frob
}

/// Read-only access to `dual_y_frob[b][v] = dual_Y(v)^{2^b}` (`0 <= b, v < 5`) as 5-bit masks.
pub fn dual_y_frob_tables() -> &'static [[u8; 5]; 5] {
    &dual_frob_tables().dual_y_frob
}

/// Linearized-polynomial coefficients `c[0..320]` of `phi_alpha(x) = sum_{i=0}^{319} c[i] * x^{2^i}`
/// where `phi_alpha(gamma_k) = alpha^k`. Evaluates the Ring-Switching weight polynomial in
/// `O(320 * word_vars)` field operations instead of the `O(320 * 160 * word_vars)` tensor expansion.
pub struct RingFrobCoeffs([BinExt; 320]);

impl RingFrobCoeffs {
    pub fn new(pows: &[BinExt; 320]) -> Self {
        let tab = dual_frob_tables();
        let mut s_tab = [BinExt::ZERO; 64];
        for a in 0..64 {
            s_tab[a] = dot_gf64(&pows[..64], &tab.dual_x_frob[a]);
        }
        let a64 = [pows[0], pows[64], pows[128], pows[192], pows[256]];
        let mut a64_y = [[BinExt::ZERO; 5]; 5];
        for v in 0..5 {
            let mut cur = a64[v];
            for d in 0..5 {
                a64_y[v][d] = cur;
                cur = cur.mul_y();
            }
        }
        let mut t_tab = [BinExt::ZERO; 5];
        for b in 0..5 {
            let mut acc = BinExt::ZERO;
            for v in 0..5 {
                let mask = tab.dual_y_frob[b][v];
                for d in 0..5 {
                    if (mask >> d) & 1 == 1 {
                        acc ^= a64_y[v][d];
                    }
                }
            }
            t_tab[b] = acc;
        }
        let mut coeffs = [BinExt::ZERO; 320];
        for i in 0..320 {
            coeffs[i] = t_tab[i % 5] * s_tab[i % 64];
        }
        Self(coeffs)
    }

    #[inline]
    pub fn coeffs(&self) -> &[BinExt; 320] {
        &self.0
    }

    /// Evaluate `sum_y eq(r_prime, y) * phi_alpha(eq(z_hi, y) * weight)` in characteristic 2:
    /// `= sum_{i=0}^{319} c[i] * weight^{2^i} * prod_t (1 + r_prime[t] + z_hi[t]^{2^i})`.
    pub fn eval(&self, r_prime: &[BinExt], z_hi: &[BinExt], weight: BinExt) -> BinExt {
        assert_eq!(r_prime.len(), z_hi.len());
        if weight == BinExt::ZERO {
            return BinExt::ZERO;
        }
        let one_plus_r: Vec<BinExt> = r_prime.iter().map(|&r| BinExt::ONE ^ r).collect();
        let mut z_cur = z_hi.to_vec();
        let mut w_cur = weight;
        let mut prods = [BinExt::ZERO; 320];
        for slot in &mut prods {
            let mut p = w_cur;
            for (&or, &zc) in one_plus_r.iter().zip(&z_cur) {
                p *= or ^ zc;
            }
            *slot = p;
            w_cur = w_cur.square();
            for zc in &mut z_cur {
                *zc = zc.square();
            }
        }
        dot(&self.0, &prods)
    }
}

/// `sum_y eq(r_prime, y) (x) (eq(z_hi, y) * weight)` in `E (x)_{F_2} E`, as its left coefficients
/// `acc[k]` in the right basis `{1 (x) gamma_k}`: the tensor is `sum_k acc[k] (x) gamma_k`, and
/// `(id (x) phi_alpha)` of it is `sum_k acc[k] alpha^k`.
pub(crate) fn ring_tensor(r_prime: &[BinExt], z_hi: &[BinExt], weight: BinExt) -> [BinExt; 320] {
    assert_eq!(r_prime.len(), z_hi.len());
    let mut acc = [BinExt::ZERO; 320];
    for k in 0..320 {
        if weight.bit(k) == 1 {
            acc[k] = BinExt::ONE;
        }
    }
    for (&rp, &zh) in r_prime.iter().zip(z_hi) {
        // One factor `(1 + r) (x) (1 + z) + r (x) z`. Since `gamma_k (1 + z) = gamma_k + gamma_k z` and
        // `(1 + r) + r = 1`, the product with `sum_k acc[k] (x) gamma_k` is
        // `sum_k ((1 + r) acc[k]) (x) gamma_k + acc[k] (x) (gamma_k z)`.
        let a0 = BinExt::ONE ^ rp;
        let mut next = [BinExt::ZERO; 320];
        scale_slice(a0, &acc, &mut next);
        let mut base_y = zh;
        for d in 0..5 {
            let mut gz = base_y;
            let off = 64 * d;
            for b in 0..64 {
                let left = acc[off + b];
                if left != BinExt::ZERO {
                    for (limb_idx, limb) in gz.0.iter().enumerate() {
                        let mut bits = limb.0;
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            next[64 * limb_idx + bit] ^= left;
                            bits &= bits - 1;
                        }
                    }
                }
                gz = gz.mul_x();
            }
            base_y = base_y.mul_y();
        }
        acc = next;
    }
    acc
}

fn bind_pcs_statement(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    if claims.is_empty() || claims.len() > 1024 || claims.iter().any(|(z, _)| z.len() != params.bit_vars) {
        return Err(BinPcsError::Claims);
    }
    t.absorb(b"binpcs/params", &params.descriptor());
    t.absorb_digest(b"binpcs/root0", &commitment.root);
    t.absorb(b"binpcs/num_claims", &(claims.len() as u64).to_le_bytes());
    for (z, v) in claims {
        t.absorb_ext(b"binpcs/point", z);
        t.absorb_ext(b"binpcs/value", &[*v]);
    }
    Ok(())
}

/// One round of the degree-2 sum-check `sum_y P(y) W(y) = claim` in characteristic 2, over its
/// lowest variable: `[c0, c2]` of `q(X) = c0 + c1 X + c2 X^2`, `q(X) = sum_y P(X, y) W(X, y)`. The verifier
/// derives `c1 = claim + c2` (`q(0) + q(1) = c1 + c2`).
fn sumcheck_round(p: &[BinExt], w: &[BinExt]) -> [BinExt; 2] {
    const SC_PAIRS: usize = 1 << 11;
    par::fold_range(
        (p.len() / 2).div_ceil(SC_PAIRS),
        2,
        || [BinExt::ZERO; 2],
        |[a0, a2], b| {
            let lo = 2 * SC_PAIRS * b;
            let hi = (lo + 2 * SC_PAIRS).min(p.len());
            let [p0, p2] = pair_products_c02(&p[lo..hi], &w[lo..hi]);
            [a0 ^ p0, a2 ^ p2]
        },
        |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
    )
}

/// [`sumcheck_round`] for `GF2_64` values of `P` (its first round, on the committed words).
fn sumcheck_round_gf64(p: &[GF2_64], w: &[BinExt]) -> [BinExt; 2] {
    const SC_PAIRS: usize = 1 << 11;
    par::fold_range(
        (p.len() / 2).div_ceil(SC_PAIRS),
        2,
        || [BinExt::ZERO; 2],
        |[a0, a2], b| {
            let lo = 2 * SC_PAIRS * b;
            let hi = (lo + 2 * SC_PAIRS).min(p.len());
            let [p0, p2] = pair_products_c02_gf64(&w[lo..hi], &p[lo..hi]);
            [a0 ^ p0, a2 ^ p2]
        },
        |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
    )
}

/// Bind a sum-check message and draw its challenge `r`: the claim becomes `q(r)`.
fn sumcheck_challenge(t: &mut BinTranscript, claim: &mut BinExt, [c0, c2]: [BinExt; 2]) -> BinExt {
    let c1 = *claim ^ c2;
    t.absorb_ext(b"binpcs/sumcheck", &[c0, c2]);
    let r = t.challenge_ext();
    *claim = c0 ^ (r * (c1 ^ (r * c2)));
    r
}

/// Hypercube values `P(y)` (`y in {0, 1}^k`) to the multilinear monomial coefficients, and back:
/// the transform is its own inverse over `GF(2)`.
fn hypercube_monomial_transform(v: &mut [BinExt]) {
    let mut half = 1usize;
    while half < v.len() {
        for blk in v.chunks_exact_mut(half << 1) {
            let (lo, hi) = blk.split_at_mut(half);
            for (a, b) in lo.iter().zip(hi.iter_mut()) {
                *b ^= *a;
            }
        }
        half <<= 1;
    }
}

/// The positions of the code of stage `i + 1` inside the fibers `fibers` (sorted) of `2^k` symbols that
/// the verifier computes itself, by folding the fibers `known` (sorted) it checked in stage `i`: an opened
/// fiber of stage `i + 1` is sent without them. Calls `f(fiber_index, offset, Some(rank in known))` for an
/// elided symbol and `f(fiber_index, offset, None)` for a sent one, in wire order.
fn for_each_inner_symbol(fibers: &[usize], k: usize, known: &[usize], mut f: impl FnMut(usize, usize, Option<usize>)) {
    let width = 1usize << k;
    let mut at = 0usize;
    for (idx, &q) in fibers.iter().enumerate() {
        for off in 0..width {
            let pos = (q << k) | off;
            while at < known.len() && known[at] < pos {
                at += 1;
            }
            let elided = at < known.len() && known[at] == pos;
            f(idx, off, elided.then_some(at));
        }
    }
}

/// The 64 lane evaluations `s_u = m~(u, z_hi) = sum_y eq(z_hi, y) bit_u(word(y))` of a packed bit
/// table of `n_words = 2^z_hi.len()` words. A table point `z` has `m~(z) = sum_u eq(z[..6], u) s_u`.
/// The one-word-per-row case of [`lane_evals_strided`].
pub fn lane_evals(n_words: usize, word: impl Fn(usize) -> u64 + Sync, z_hi: &[BinExt]) -> [BinExt; 64] {
    lane_evals_strided(n_words, 1, word, z_hi)[0]
}

/// For each `q < stride`, the 64 lane evaluations `s_qu = sum_y eq(z_hi, y) bit_u(word(y stride + q))`
/// over `n_rows = 2^z_hi.len()` rows of `stride` words: the lane values of `stride` interleaved
/// bit tables at one point (the words of a record slot, of a host lane), read in one pass.
///
/// One pass over the blocks of `lo_len` rows on which `eq(z_hi, .)` does not vanish
/// ([`StreamingEq`]: `eq(z_hi, y) = lo(y mod lo_len) scale(y / lo_len)`). Within a block the
/// rows are read 4 at a time through a 16-entry subset table of `lo` per group position, built
/// once; all-zero groups are skipped, and each block's sums are multiplied by its scale once.
pub fn lane_evals_strided(
    n_rows: usize,
    stride: usize,
    word: impl Fn(usize) -> u64 + Sync,
    z_hi: &[BinExt],
) -> Vec<[BinExt; 64]> {
    const G: usize = 4;
    assert_eq!(n_rows, 1usize << z_hi.len(), "one row per point of the high cube");
    assert!(stride >= 1, "at least one word per row");
    let eq_hi = StreamingEq::new(z_hi);
    let lo = eq_hi.lo_table();
    let lo_len = lo.len();
    if lo_len < G {
        let mut acc = vec![[BinExt::ZERO; 64]; stride];
        for y in 0..n_rows {
            let e = eq_hi.eval_at(y);
            for (q, a) in acc.iter_mut().enumerate() {
                let mut w = word(y * stride + q);
                while w != 0 {
                    a[w.trailing_zeros() as usize] ^= e;
                    w &= w - 1;
                }
            }
        }
        return acc;
    }
    let groups = lo_len / G;
    let mut tabs = vec![[BinExt::ZERO; 1 << G]; groups];
    for (g, tab) in tabs.iter_mut().enumerate() {
        for m in 1usize..1 << G {
            tab[m] = tab[m & (m - 1)] ^ lo[G * g + m.trailing_zeros() as usize];
        }
    }
    // Per worker: the running sums, and one block's partial sums with their nonzero flags.
    let fresh = || (vec![[BinExt::ZERO; 64]; stride], vec![[BinExt::ZERO; 64]; stride], vec![false; stride]);
    let (acc, _, _) = par::fold_range(
        n_rows / lo_len,
        1,
        fresh,
        |(mut acc, mut part, mut any), blk| {
            let scale = eq_hi.block_scale(blk);
            if scale == BinExt::ZERO {
                return (acc, part, any);
            }
            let base = blk * lo_len;
            part.iter_mut().for_each(|p| *p = [BinExt::ZERO; 64]);
            any.iter_mut().for_each(|a| *a = false);
            for (g, tab) in tabs.iter().enumerate() {
                let row = base + G * g;
                for q in 0..stride {
                    let w: [u64; G] = core::array::from_fn(|k| word((row + k) * stride + q));
                    if w.iter().all(|&x| x == 0) {
                        continue;
                    }
                    any[q] = true;
                    for (u, slot) in part[q].iter_mut().enumerate() {
                        let m = ((w[0] >> u) & 1) | (((w[1] >> u) & 1) << 1) | (((w[2] >> u) & 1) << 2) | (((w[3] >> u) & 1) << 3);
                        *slot ^= tab[m as usize];
                    }
                }
            }
            for q in 0..stride {
                if any[q] {
                    for (a, p) in acc[q].iter_mut().zip(&part[q]) {
                        *a ^= scale * *p;
                    }
                }
            }
            (acc, part, any)
        },
        |(mut a, p, f), (b, _, _)| {
            for (x, y) in a.iter_mut().zip(&b) {
                for u in 0..64 {
                    x[u] ^= y[u];
                }
            }
            (a, p, f)
        },
    );
    acc
}

enum OpenPow<'a> {
    Internal,
    External(&'a [u8]),
}

/// Open `claims` `(z, m~(z))` against `state`.
pub fn open(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
) -> Result<BinPcsProof, BinPcsError> {
    open_inner(params, state, claims, OpenPow::Internal, None, t).map(|(p, _)| p)
}

/// Open `claims` against `state`, also extracting each stage's `2^min(canopy_depth, height)`
/// depth-`canopy_depth` Merkle canopy nodes as prover hints for recursive verification.
pub fn open_with_canopy(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    canopy_depth: usize,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof, Vec<Vec<Digest>>), BinPcsError> {
    open_inner(params, state, claims, OpenPow::Internal, Some(canopy_depth), t)
}

/// Open `claims` against `state` using an external consensus PoW header/nonce (`external_pow`)
/// bound before query sampling (`b"binpcs/ext_pow"`). Returns [`BinPcsError::Pow`] if `params.pow_bits > 0`
/// and the squeezed word's low `pow_bits` bits are nonzero.
pub fn open_with_external_pow(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    external_pow: &[u8],
    t: &mut BinTranscript,
) -> Result<BinPcsProof, BinPcsError> {
    open_inner(params, state, claims, OpenPow::External(external_pow), None, t).map(|(p, _)| p)
}

/// Open `claims` with an external consensus-PoW mining callback invoked on the exact pre-query
/// transcript (right after absorbing `b"binpcs/final"`). Returns `(proof, external_pow_bytes)`.
pub fn open_with_external_pow_miner(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
    mine: impl FnOnce(&BinTranscript) -> Vec<u8>,
) -> Result<(BinPcsProof, Vec<u8>), BinPcsError> {
    open_inner_with_miner(params, state, claims, None, t, mine).map(|(p, ext, _)| (p, ext))
}

fn open_inner(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    pow_mode: OpenPow<'_>,
    canopy_depth: Option<usize>,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof, Vec<Vec<Digest>>), BinPcsError> {
    let mut fixed = match pow_mode {
        OpenPow::Internal => None,
        OpenPow::External(bytes) => Some(bytes.to_vec()),
    };
    let use_external = fixed.is_some();
    if use_external {
        let ext = fixed.take().unwrap();
        open_inner_with_miner(params, state, claims, canopy_depth, t, |_| ext).map(|(p, _, c)| (p, c))
    } else {
        open_inner_internal(params, state, claims, canopy_depth, t)
    }
}

fn open_inner_internal(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    canopy_depth: Option<usize>,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof, Vec<Vec<Digest>>), BinPcsError> {
    open_pre_and_post(params, state, claims, canopy_depth, t, |t_pre, pow_bits| {
        if pow_bits > 0 {
            let nonce = t_pre.inner().find_pow_nonce(b"binpcs/pow", pow_bits, None);
            t_pre.absorb(b"binpcs/pow", &nonce.to_le_bytes());
            let w = t_pre.next_u64();
            if (w & ((1u64 << pow_bits) - 1)) != 0 {
                return Err(BinPcsError::Pow);
            }
            Ok((nonce, Vec::new()))
        } else {
            Ok((0, Vec::new()))
        }
    })
    .map(|(p, _, c)| (p, c))
}

fn open_inner_with_miner(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    canopy_depth: Option<usize>,
    t: &mut BinTranscript,
    mine: impl FnOnce(&BinTranscript) -> Vec<u8>,
) -> Result<(BinPcsProof, Vec<u8>, Vec<Vec<Digest>>), BinPcsError> {
    let mut mine_opt = Some(mine);
    open_pre_and_post(params, state, claims, canopy_depth, t, |t_pre, pow_bits| {
        if pow_bits == 0 {
            return Err(BinPcsError::Shape);
        }
        let ext = (mine_opt.take().expect("called once"))(t_pre);
        t_pre.absorb(b"binpcs/ext_pow", &ext);
        let w = t_pre.next_u64();
        if (w & ((1u64 << pow_bits) - 1)) != 0 {
            return Err(BinPcsError::Pow);
        }
        Ok((0, ext))
    })
}

fn open_pre_and_post(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    canopy_depth: Option<usize>,
    t: &mut BinTranscript,
    mut apply_pow: impl FnMut(&mut BinTranscript, u32) -> Result<(u64, Vec<u8>), BinPcsError>,
) -> Result<(BinPcsProof, Vec<u8>, Vec<Vec<Digest>>), BinPcsError> {
    if *params != state.params {
        return Err(BinPcsError::Shape);
    }
    let mut trace = PhaseTrace::start();
    bind_pcs_statement(params, &state.commitment, claims, t)?;
    let n_words = 1usize << params.word_vars;

    // 1. Compute `s^(i)_u = m~(u, z^(i)_hi)` for each claim `i` ([`lane_evals`]).
    let mut lane_evals = Vec::with_capacity(claims.len());
    for (z, _) in claims {
        let s_vec = self::lane_evals(n_words, |w| state.words[w].0, &z[6..]);
        t.absorb_ext(b"binpcs/lanes", &s_vec);
        lane_evals.push(s_vec);
    }

    let eta = t.challenge_ext();
    let alpha = t.challenge_ext();
    let pows = powers_alpha(alpha);
    let phi = PhiLut::new(&pows);

    // Combine claims by powers of `eta`: `combined_s[u] = sum_i eta^i s^(i)_u`.
    let mut eta_pows = Vec::with_capacity(claims.len());
    let mut cur_eta = BinExt::ONE;
    for _ in 0..claims.len() {
        eta_pows.push(cur_eta);
        cur_eta *= eta;
    }
    let mut combined_s = [BinExt::ZERO; 64];
    for (s, &ep) in lane_evals.iter().zip(&eta_pows) {
        for u in 0..64 {
            combined_s[u] ^= ep * s[u];
        }
    }
    // `c_k = sum_{u=0..63} bit(combined_s[u], k) * X^u in GF2_64`, `sigma = sum_{k=0..319} c_k * alpha^k`.
    let mut sigma = BinExt::ZERO;
    for k in 0..320 {
        let mut ck = 0u64;
        for u in 0..64 {
            ck |= combined_s[u].bit(k) << u;
        }
        sigma ^= pows[k].mul_gf64(GF2_64(ck));
    }

    // `W(y) = phi_alpha(sum_i eta^i eq(z^(i)_hi, y))` for `y in 0..n_words`.
    // Stream each claim's factored `eq` table (`<= 80 KiB`) directly into the single combined
    // `w_table`, so peak storage is strictly one `2^(n - 6)` table regardless of claim count.
    let mut w_table = vec![BinExt::ZERO; n_words];
    for ((z, _), &power) in claims.iter().zip(&eta_pows) {
        StreamingEq::new(&z[6..]).accumulate_scaled(&mut w_table, power);
    }
    par::for_each_chunk_mut(&mut w_table, 4096, |_, chunk| {
        for slot in chunk {
            *slot = phi.apply(*slot);
        }
    });
    trace.lap(format_args!("open: {} claims' lanes and the ring-switching weight", claims.len()));

    // 2. One sum-check `sum_y P(y) W(y) = sigma` over the `word_vars` variables, lowest first. Its first
    //    `total_folds` challenges also fold the code (lockstep BaseFold), with a tree after every stage
    //    but the last; then the prover sends `P(r_fold, .)` as `2^final_vars` monomial coefficients and
    //    the last `final_vars` rounds run on it.
    let d0 = params.word_vars + params.log_inv_rate;
    let subs = Subspaces::new(d0, params.word_vars);
    let mut claim = sigma;
    let mut sumcheck = Vec::with_capacity(params.word_vars);
    let mut inner_roots = Vec::with_capacity(params.fold_schedule.len() - 1);
    let mut inner_trees: Vec<(Vec<BinExt>, MerkleTree, usize)> = Vec::with_capacity(params.fold_schedule.len() - 1);
    let mut canopies: Vec<Vec<Digest>> = Vec::with_capacity(if canopy_depth.is_some() { params.fold_schedule.len() } else { 0 });
    if let Some(depth) = canopy_depth {
        canopies.push(state.stage0_canopy(depth));
    }
    let mut p_cur: Vec<BinExt> = Vec::new();
    let mut code_ext: Vec<BinExt> = Vec::new();
    let mut step = 0usize;
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            let msg = if step == 0 { sumcheck_round_gf64(&state.words, &w_table) } else { sumcheck_round(&p_cur, &w_table) };
            sumcheck.push(msg);
            let r = sumcheck_challenge(t, &mut claim, msg);
            if step == 0 {
                p_cur = fold_gf64(&state.words, r);
                code_ext = fold_code_gf64(&state.code0, 0, r, &subs);
            } else {
                p_cur = fold(&p_cur, r);
                let src = if code_ext.is_empty() { &inner_trees.last().expect("a stage was committed").0 } else { &code_ext };
                code_ext = fold_code_ext(src, step, r, &subs);
            }
            w_table = fold(&w_table, r);
            step += 1;
        }
        trace.lap(format_args!("open: stage {stage_idx}, {k_fold} rounds and folds"));
        if stage_idx + 1 < params.fold_schedule.len() {
            let next_fold = params.fold_schedule[stage_idx + 1];
            let tree = crate::merkle::tree_of_ext_fibers(&code_ext, 1 << next_fold);
            if let Some(depth) = canopy_depth {
                canopies.push(tree.level(depth).to_vec());
            }
            let root = tree.root();
            t.absorb_digest(b"binpcs/inner_root", &root);
            inner_roots.push(root);
            inner_trees.push((core::mem::take(&mut code_ext), tree, next_fold));
            trace.lap(format_args!("open: tree {}", stage_idx + 1));
        }
    }
    let mut final_coeffs = p_cur.clone();
    hypercube_monomial_transform(&mut final_coeffs);
    t.absorb_ext(b"binpcs/final", &final_coeffs);
    for _ in 0..params.final_vars {
        let msg = sumcheck_round(&p_cur, &w_table);
        sumcheck.push(msg);
        let r = sumcheck_challenge(t, &mut claim, msg);
        p_cur = fold(&p_cur, r);
        w_table = fold(&w_table, r);
    }
    drop((p_cur, w_table, code_ext));

    // Optional pre-query `[HKKTW26]` PoW grinding or external consensus PoW binding.
    let (pow_nonce, ext_pow) = apply_pow(t, params.pow_bits)?;
    trace.lap(format_args!("open: final rounds and grinding ({} bits)", params.pow_bits));

    // 4. Sample correlated query trajectories on Tree 0's fiber index space `0 .. 2^(d0 - fold0)`.
    let top_fiber_bits = d0 - params.fold_schedule[0];
    let mut queries: Vec<usize> = (0..params.queries).map(|_| t.challenge_index(top_fiber_bits)).collect();
    queries.sort_unstable();
    queries.dedup();

    let mut openings = Vec::with_capacity(params.fold_schedule.len());
    // Stage 0 opening (`GF2_64` fibers).
    {
        let f0 = 1usize << params.fold_schedule[0];
        let mut base_fibers = Vec::with_capacity(queries.len() * f0);
        for &q in &queries {
            base_fibers.extend_from_slice(&state.code0[q * f0..(q + 1) * f0]);
        }
        openings.push(TreeOpening { base_fibers, ext_fibers: Vec::new(), siblings: state.tree0.open(&queries) });
    }
    // Later stage openings (`BinExt` fibers): after folding stage `i`, fiber index `q` lands at codeword
    // index `q` of stage `i + 1`, inside fiber `q >> fold_{i+1}`. The verifier folds those symbols itself,
    // so each opened fiber goes without them ([`for_each_inner_symbol`]).
    let mut stage_queries = queries;
    for (fibers_code, tree, k_fold) in &inner_trees {
        let mut next_q: Vec<usize> = stage_queries.iter().map(|&q| q >> *k_fold).collect();
        next_q.dedup();
        let width = 1usize << *k_fold;
        let mut ext_fibers = Vec::with_capacity(next_q.len() * width - stage_queries.len());
        for_each_inner_symbol(&next_q, *k_fold, &stage_queries, |idx, off, elided| {
            if elided.is_none() {
                ext_fibers.push(fibers_code[next_q[idx] * width + off]);
            }
        });
        openings.push(TreeOpening { base_fibers: Vec::new(), ext_fibers, siblings: tree.open(&next_q) });
        stage_queries = next_q;
    }
    trace.lap(format_args!("open: queries"));

    Ok((
        BinPcsProof { lane_evals, sumcheck, inner_roots, final_coeffs, openings, pow_nonce },
        ext_pow,
        canopies,
    ))
}

/// Verify `proof` for `claims` against `commitment`.
pub fn verify(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &BinPcsProof,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    verify_inner(params, commitment, claims, proof, None, t)
}

/// Verify `proof` for `claims` against `commitment` with an external consensus PoW header/nonce
/// (`external_pow`) bound under `b"binpcs/ext_pow"` before query sampling.
pub fn verify_with_external_pow(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &BinPcsProof,
    external_pow: &[u8],
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    verify_inner(params, commitment, claims, proof, Some(external_pow), t)
}

fn verify_inner(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &BinPcsProof,
    external_pow: Option<&[u8]>,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    let canonical = params.canonical()?;
    if *params != canonical {
        return Err(BinPcsError::Shape);
    }
    bind_pcs_statement(params, commitment, claims, t)?;
    let total_folds = params.word_vars - params.final_vars;
    let n_stages = params.fold_schedule.len();
    if proof.lane_evals.len() != claims.len()
        || proof.sumcheck.len() != params.word_vars
        || proof.inner_roots.len() != n_stages - 1
        || proof.final_coeffs.len() != (1 << params.final_vars)
        || proof.openings.len() != n_stages
    {
        return Err(BinPcsError::Shape);
    }

    for (s, (z, expected)) in proof.lane_evals.iter().zip(claims) {
        t.absorb_ext(b"binpcs/lanes", s);
        let eq_lo = eq_table(&z[..6]);
        let got = s.iter().zip(&eq_lo).fold(BinExt::ZERO, |acc, (&su, &eu)| acc ^ (su * eu));
        if got != *expected {
            return Err(BinPcsError::RingSwitch);
        }
    }

    let eta = t.challenge_ext();
    let alpha = t.challenge_ext();
    let pows = powers_alpha(alpha);
    let mut eta_pows = Vec::with_capacity(claims.len());
    let mut cur_eta = BinExt::ONE;
    for _ in 0..claims.len() {
        eta_pows.push(cur_eta);
        cur_eta *= eta;
    }
    let mut combined_s = [BinExt::ZERO; 64];
    for (s, &ep) in proof.lane_evals.iter().zip(&eta_pows) {
        for u in 0..64 {
            combined_s[u] ^= ep * s[u];
        }
    }
    let mut sigma = BinExt::ZERO;
    for k in 0..320 {
        let mut ck = 0u64;
        for u in 0..64 {
            ck |= combined_s[u].bit(k) << u;
        }
        sigma ^= pows[k].mul_gf64(GF2_64(ck));
    }

    // Replay the sum-check: its first `total_folds` challenges are the fold challenges, an inner root
    // after every stage but the last, then the final coefficients and the last `final_vars` rounds.
    let mut claim = sigma;
    let mut r_prime = Vec::with_capacity(params.word_vars);
    let mut rounds = proof.sumcheck.iter();
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            r_prime.push(sumcheck_challenge(t, &mut claim, *rounds.next().expect("word_vars rounds")));
        }
        if stage_idx + 1 < n_stages {
            t.absorb_digest(b"binpcs/inner_root", &proof.inner_roots[stage_idx]);
        }
    }
    t.absorb_ext(b"binpcs/final", &proof.final_coeffs);
    for msg in rounds {
        r_prime.push(sumcheck_challenge(t, &mut claim, *msg));
    }
    let fold_challenges = &r_prime[..total_folds];

    // The sum-check ends in `P~(r') W~(r')`, `r' = (r_fold, r_tail)`, with `P~(r_fold, .)` the final
    // polynomial and `W~(r') = sum_i phi_alpha`-weighted `eq` evaluated by the verifier.
    let mut final_hyp = proof.final_coeffs.clone();
    hypercube_monomial_transform(&mut final_hyp);
    let final_mle = crate::poly::mle_eval(&final_hyp, &r_prime[total_folds..]);
    let frob = RingFrobCoeffs::new(&pows);
    let mut w_eval = BinExt::ZERO;
    for ((z, _), &ep) in claims.iter().zip(&eta_pows) {
        w_eval ^= frob.eval(&r_prime, &z[6..], ep);
    }
    if claim != final_mle * w_eval {
        return Err(BinPcsError::Sumcheck);
    }

    // Verify optional pre-query `[HKKTW26]` PoW grinding or external consensus PoW before sampling queries.
    match external_pow {
        None => {
            if params.pow_bits > 0 {
                t.absorb(b"binpcs/pow", &proof.pow_nonce.to_le_bytes());
                let w = t.next_u64();
                if (w & ((1u64 << params.pow_bits) - 1)) != 0 {
                    return Err(BinPcsError::Pow);
                }
            } else if proof.pow_nonce != 0 {
                return Err(BinPcsError::Shape);
            }
        }
        Some(ext) => {
            if proof.pow_nonce != 0 || params.pow_bits == 0 {
                return Err(BinPcsError::Shape);
            }
            t.absorb(b"binpcs/ext_pow", ext);
            let w = t.next_u64();
            if (w & ((1u64 << params.pow_bits) - 1)) != 0 {
                return Err(BinPcsError::Pow);
            }
        }
    }

    // Evaluate `final_coeffs` on its `2^(final_vars + log_inv_rate)` subspace `U^(total_folds)` to check final queries.
    let d0 = params.word_vars + params.log_inv_rate;
    let subs = Subspaces::new(d0, params.word_vars);
    let d_final = params.final_vars + params.log_inv_rate;
    let final_codeword = {
        let rep = 1usize << params.log_inv_rate;
        let mut cur = vec![BinExt::ZERO; 1 << d_final];
        for blk in 0..(1usize << params.final_vars) {
            let c = proof.final_coeffs[bit_reverse(blk, params.final_vars)];
            cur[blk * rep..(blk + 1) * rep].fill(c);
        }
        let mut next = vec![BinExt::ZERO; 1 << d_final];
        for s_local in (0..params.final_vars).rev() {
            let step_global = total_folds + s_local;
            let half = 1usize << (d_final - s_local - 1);
            let block = half << 1;
            for b in 0..(1 << s_local) {
                let base = b * block;
                for j in 0..half {
                    let tw = subs.twiddle(step_global, j);
                    let o = cur[base + half + j];
                    let lo = cur[base + j] ^ o.mul_gf64(tw);
                    next[base + 2 * j] = lo;
                    next[base + 2 * j + 1] = lo ^ o;
                }
            }
            core::mem::swap(&mut cur, &mut next);
        }
        cur
    };

    // Sample and verify query chains across all Merkle trees.
    let top_fiber_bits = d0 - params.fold_schedule[0];
    let mut queries: Vec<usize> = (0..params.queries).map(|_| t.challenge_index(top_fiber_bits)).collect();
    queries.sort_unstable();
    queries.dedup();

    let fibers = OpenedFibers::rebuild(params, proof, queries, fold_challenges, &subs)?;
    let mut d_cur = d0;
    for (stage_idx, stage) in fibers.stages.iter().enumerate() {
        let k_fold = params.fold_schedule[stage_idx];
        let width = 1usize << k_fold;
        let leaf_digests: Vec<(usize, Digest)> = if stage_idx == 0 {
            stage.queries.iter().zip(proof.openings[0].base_fibers.chunks_exact(width)).map(|(&q, f)| (q, hash_leaf_gf64(f))).collect()
        } else {
            stage.queries.iter().zip(stage.fibers.chunks_exact(width)).map(|(&q, f)| (q, hash_leaf_ext(f))).collect()
        };
        let expected_root = if stage_idx == 0 { commitment.root } else { proof.inner_roots[stage_idx - 1] };
        if root_from_opening(d_cur - k_fold, &leaf_digests, &proof.openings[stage_idx].siblings).as_ref() != Some(&expected_root) {
            return Err(BinPcsError::Merkle { tree: stage_idx });
        }
        d_cur -= k_fold;
    }
    for &(pos, folded) in &fibers.last_folds {
        if final_codeword[pos] != folded {
            return Err(BinPcsError::FinalPoly);
        }
    }
    Ok(())
}

/// One stage of [`OpenedFibers`]: the queried fiber indices (sorted, distinct) and, after stage 0,
/// their `2^f_i` symbols each in that order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageFibers {
    pub queries: Vec<usize>,
    pub fibers: Vec<BinExt>,
}

/// The query phase's fibers as the verifier sees them: per stage the queried fibers, those after
/// stage 0 with the symbols it folds from the stage before put back into them, and the folded
/// values of the last stage, which the final codeword must have at those positions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedFibers {
    pub stages: Vec<StageFibers>,
    pub last_folds: Vec<(usize, BinExt)>,
}

impl OpenedFibers {
    /// Rebuild the fibers of `proof` at the stage-0 fiber indices `queries` (sorted, distinct) and the
    /// fold challenges, checking only the lengths of what the proof sends ([`BinPcsError::Shape`]).
    pub fn rebuild(
        params: &BinPcsParams,
        proof: &BinPcsProof,
        queries: Vec<usize>,
        fold_challenges: &[BinExt],
        subs: &Subspaces,
    ) -> Result<Self, BinPcsError> {
        let n_stages = params.fold_schedule.len();
        if proof.openings.len() != n_stages || fold_challenges.len() != params.word_vars - params.final_vars {
            return Err(BinPcsError::Shape);
        }
        let f0 = params.fold_schedule[0];
        let op0 = &proof.openings[0];
        if op0.base_fibers.len() != queries.len() << f0 || !op0.ext_fibers.is_empty() {
            return Err(BinPcsError::Shape);
        }
        // Fold each fiber of `2^k` symbols at fiber index `q` with the stage's challenges.
        let fold_fiber = |fiber: Vec<BinExt>, q: usize, k: usize, step: usize| {
            let mut cur = fiber;
            for local in 0..k {
                let r = fold_challenges[step + local];
                let base_j = q << (k - 1 - local);
                cur = (0..cur.len() / 2)
                    .map(|u| {
                        let (lo, hi) = (cur[2 * u], cur[2 * u + 1]);
                        lo ^ ((BinExt::from_gf64(subs.twiddle(step + local, base_j + u)) ^ r) * (lo ^ hi))
                    })
                    .collect();
            }
            cur[0]
        };
        let mut folds: Vec<BinExt> = queries
            .iter()
            .zip(op0.base_fibers.chunks_exact(1 << f0))
            .map(|(&q, f)| fold_fiber(f.iter().map(|&x| BinExt::from_gf64(x)).collect(), q, f0, 0))
            .collect();
        let mut stages = vec![StageFibers { queries, fibers: Vec::new() }];
        let mut step = f0;
        for stage_idx in 1..n_stages {
            let k = params.fold_schedule[stage_idx];
            let prev = &stages[stage_idx - 1].queries;
            let mut next_q: Vec<usize> = prev.iter().map(|&q| q >> k).collect();
            next_q.dedup();
            let op = &proof.openings[stage_idx];
            if !op.base_fibers.is_empty() || op.ext_fibers.len() != (next_q.len() << k) - prev.len() {
                return Err(BinPcsError::Shape);
            }
            let mut fibers = Vec::with_capacity(next_q.len() << k);
            let mut sent = op.ext_fibers.iter();
            for_each_inner_symbol(&next_q, k, prev, |_, _, elided| {
                fibers.push(match elided {
                    Some(rank) => folds[rank],
                    None => *sent.next().expect("length checked"),
                });
            });
            folds = next_q.iter().zip(fibers.chunks_exact(1 << k)).map(|(&q, f)| fold_fiber(f.to_vec(), q, k, step)).collect();
            stages.push(StageFibers { queries: next_q, fibers });
            step += k;
        }
        let last_folds = stages[n_stages - 1].queries.iter().copied().zip(folds).collect();
        Ok(Self { stages, last_folds })
    }
}

#[cfg(test)]
mod tests {
    /// Every rate `BinPcs` accepts is analysed at the unique-decoding radius: `proximity_radius`
    /// is exactly `(1 - rho)/2`, strictly inside Johnson, and `BinPcsParams::new` asks for the
    /// queries that radius needs under both targets; at the Johnson radius it would ask for fewer.
    /// (A move of the radius too small to change a query count is not detected by the count.)
    #[test]
    fn radius_is_unique_decoding_inside_johnson() {
        for log_inv_rate in 1..=4usize {
            let rho = 0.5f64.powi(log_inv_rate as i32);
            let delta = proximity_radius(log_inv_rate);
            assert_eq!(delta, (1.0 - rho) / 2.0);
            assert!(delta < 1.0 - rho.sqrt(), "rate 2^-{log_inv_rate}");
            for target in [BinTarget::Qrom128, BinTarget::Classical128] {
                let p = BinPcsParams::new(20, log_inv_rate, 4, target).unwrap();
                let mca = accounting::mca_bits(p.word_vars + log_inv_rate);
                let rounds = p.challenge_rounds();
                let level = |rbr: f64| match target {
                    BinTarget::Qrom128 => qrom_bits_at(rbr, rounds),
                    _ => classical_bits_at(rbr),
                };
                let need = |per_query: f64| (1..).find(|&q| level(accounting::sum_bits(q as f64 * per_query, mca)) >= 128.0).unwrap();
                assert_eq!(p.queries, need(-(1.0 - delta).log2()), "{target:?}");
                assert!(need(-rho.sqrt().log2()) < p.queries, "{target:?}: Johnson would claim fewer queries");
            }
        }
    }

    use super::*;
    use crate::poly::mle_eval_bits;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn additive_fft_folds_to_multilinear_evaluation() {
        let mut rng = SplitMix64::new(606);
        let evals: Vec<GF2_64> = (0..128).map(|_| GF2_64(rng.next_u64())).collect();
        let mut coeffs = bit_reversed(&evals);
        mobius_gf64(&mut coeffs);
        let subs = Subspaces::new(9, 7);
        let code0 = additive_fft(&coeffs, 9, &subs);
        let r: Vec<BinExt> = (0..7).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let mut cur = fold_code_gf64(&code0, 0, r[0], &subs);
        for step in 1..7 {
            cur = fold_code_ext(&cur, step, r[step], &subs);
        }
        assert_eq!(cur.len(), 4);
        let expected = crate::poly::mle_eval_gf64(&evals, &r);
        for v in cur {
            assert_eq!(v, expected);
        }
    }

    /// The cache-blocked transform equals the transform one layer per pass, at every rate and
    /// across the cache block boundary (`d` past `FFT_CACHE_BITS`).
    #[test]
    fn blocked_additive_fft_matches_one_layer_per_pass() {
        fn one_layer_per_pass(coeffs: &[GF2_64], d: usize, subs: &Subspaces) -> Vec<GF2_64> {
            let m = coeffs.len().trailing_zeros() as usize;
            let mut cur: Vec<GF2_64> = (0..1usize << d).map(|k| coeffs[bit_reverse(k >> (d - m), m)]).collect();
            let mut next = cur.clone();
            for s in (0..m).rev() {
                let half_bits = d - s - 1;
                let half = 1usize << half_bits;
                crate::clmul::additive_fft_chunk(&cur, &mut next, 0, half_bits, half, half - 1, half << 1, &subs.byte_luts(s));
                core::mem::swap(&mut cur, &mut next);
            }
            cur
        }
        let mut rng = SplitMix64::new(0xFF7_B10C);
        for m in [0usize, 3, 9, 10, 11, 17] {
            let v: Vec<GF2_64> = (0..1u64 << m).map(GF2_64).collect();
            let want: Vec<GF2_64> = (0..1usize << m).map(|i| GF2_64(bit_reverse(i, m) as u64)).collect();
            assert_eq!(bit_reversed(&v), want, "bit reversal of 2^{m}");
        }
        for (m, r) in [(0, 1), (1, 1), (3, 2), (6, 1), (9, 4), (12, 2), (13, 1), (14, 3), (15, 2), (16, 1), (13, 4)] {
            let d = m + r;
            let coeffs: Vec<GF2_64> = (0..1usize << m).map(|_| GF2_64(rng.next_u64())).collect();
            let subs = Subspaces::new(d, m);
            assert_eq!(additive_fft(&bit_reversed(&coeffs), d, &subs), one_layer_per_pass(&coeffs, d, &subs), "m = {m}, rate 2^-{r}");
        }
    }

    /// The factored ring weight equals its dense definition
    /// `sum_y eq(r, y) phi_alpha(eq(z, y) * weight)`.
    #[test]
    fn ring_weight_matches_its_dense_sum() {
        let mut rng = SplitMix64::new(808);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        for k in 0..5usize {
            let (r, z): (Vec<BinExt>, Vec<BinExt>) = ((0..k).map(|_| ext()).collect(), (0..k).map(|_| ext()).collect());
            let (alpha, weight) = (ext(), ext());
            let pows = powers_alpha(alpha);
            let phi = PhiLut::new(&pows);
            let (er, ez) = (crate::poly::eq_table(&r), crate::poly::eq_table(&z));
            let dense = er.iter().zip(&ez).fold(BinExt::ZERO, |a, (&x, &y)| a ^ (x * phi.apply(y * weight)));
            let frob = RingFrobCoeffs::new(&pows);
            assert_eq!(frob.eval(&r, &z, weight), dense, "frob k = {k}");
            let tensor_eval = dot(&ring_tensor(&r, &z, weight), &pows);
            assert_eq!(tensor_eval, dense, "tensor k = {k}");
        }
    }

    #[test]
    fn binpcs_round_trips_multi_claim_and_rejects_corruption() {
        let mut rng = SplitMix64::new(707);
        for target in [BinTarget::Classical128, BinTarget::Qrom128] {
            let params = BinPcsParams::new(15, 2, 3, target).unwrap();
            let words: Vec<u64> = (0..1 << 9).map(|_| rng.next_u64()).collect();
            let (comm, state) = commit(&params, &words);
            let z0: Vec<BinExt> = (0..15).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            let z1: Vec<BinExt> = (0..15).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            let claims = vec![
                (z0.clone(), mle_eval_bits(&words, &z0)),
                (z1.clone(), mle_eval_bits(&words, &z1)),
            ];
            let proof = open(&params, &state, &claims, &mut BinTranscript::new(b"pcs-test")).unwrap();
            let encoded = proof.to_bytes();
            let decoded = BinPcsProof::from_bytes(&encoded).expect("canonical decode");
            assert_eq!(decoded, proof);
            verify(&params, &comm, &claims, &decoded, &mut BinTranscript::new(b"pcs-test")).unwrap();

            // Tampered claim value rejected.
            let mut bad_claims = claims.clone();
            bad_claims[0].1 ^= BinExt::ONE;
            assert!(verify(&params, &comm, &bad_claims, &proof, &mut BinTranscript::new(b"pcs-test")).is_err());

            // Tampered proof byte rejected.
            let mut bad_bytes = encoded.clone();
            let mid = bad_bytes.len() / 2;
            bad_bytes[mid] ^= 1;
            if let Some(p) = BinPcsProof::from_bytes(&bad_bytes) {
                assert!(verify(&params, &comm, &claims, &p, &mut BinTranscript::new(b"pcs-test")).is_err());
            }
        }
    }

    /// The fused opening refuses, each at its own check: a final polynomial that is not the folded
    /// one, a changed round message of the folding part or of the last `final_vars` rounds, a sent
    /// symbol of an inner fiber, a fiber with a symbol too few, and the other target's parameters.
    #[test]
    fn fused_opening_refuses_forged_rounds_final_and_inner_fibers() {
        let mut rng = SplitMix64::new(0xF05E);
        let params = BinPcsParams::new_with_schedule(19, 2, vec![4, 2], 7, BinTarget::Classical128, 0).unwrap();
        let words: Vec<u64> = (0..1 << 13).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let z: Vec<BinExt> = (0..19).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let proof = open(&params, &state, &claims, &mut BinTranscript::new(b"fused")).unwrap();
        let check = |p: &BinPcsProof| verify(&params, &comm, &claims, p, &mut BinTranscript::new(b"fused"));
        check(&proof).unwrap();
        assert_eq!(proof.sumcheck.len(), params.word_vars);
        let total_folds = params.word_vars - params.final_vars;

        // The final polynomial changed in one coefficient: the sum-check's last claim no longer holds.
        let mut bad = proof.clone();
        bad.final_coeffs[3] ^= BinExt::ONE;
        assert_eq!(check(&bad), Err(BinPcsError::Sumcheck));
        // A round message of the folding rounds, and of the last rounds.
        for k in [0, total_folds - 1, total_folds, params.word_vars - 1] {
            let mut bad = proof.clone();
            bad.sumcheck[k][1] ^= BinExt::ONE;
            assert!(check(&bad).is_err(), "round {k}");
        }
        // A sent symbol of a stage-1 fiber fails that tree's Merkle check.
        let mut bad = proof.clone();
        bad.openings[1].ext_fibers[0] ^= BinExt::ONE;
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 1 }));
        // The folded symbols are not sent: one more or one fewer symbol is a shape error.
        let mut bad = proof.clone();
        bad.openings[1].ext_fibers.pop();
        assert_eq!(check(&bad), Err(BinPcsError::Shape));
        let mut bad = proof.clone();
        bad.openings[1].ext_fibers.push(BinExt::ZERO);
        assert_eq!(check(&bad), Err(BinPcsError::Shape));
        // The same shape at the other target is other parameters, and they refuse the proof.
        let qrom = BinPcsParams::new_with_schedule(19, 2, vec![4, 2], 7, BinTarget::Qrom128, 0).unwrap();
        assert!(verify(&qrom, &comm, &claims, &proof, &mut BinTranscript::new(b"fused")).is_err());
    }

    /// The explicit uniform shape `new(_, 2, 3, _)` (rate `1/4`, folds of `3`, final `2^6`, no
    /// grinding) keeps the query counts `Dsig.Spine.Batch` proves for it (`legacy_binPcs_*`):
    /// 390/391/392 under QROM, 284 classically. When `d0 = word_vars + log_inv_rate >= 56`,
    /// `[BCIKS20]` correlated-agreement bits `320 - d0 <= 264` cannot reach 128-bit QROM soundness
    /// at `t = 2^64` queries regardless of `queries`, and the constructor returns
    /// `BinPcsError::Size` rather than searching forever.
    #[test]
    fn extreme_input_dimensions_return_size_errors() {
        for (bits, rate) in [(13, usize::MAX), (usize::MAX, 4), (usize::MAX, usize::MAX)] {
            assert_eq!(BinPcsParams::new(bits, rate, 2, BinTarget::Classical128), Err(BinPcsError::Size));
        }
    }

    #[test]
    fn infeasible_mca_domain_returns_size_error_and_uniform_query_counts_are_pinned() {
        for bit_vars in 13..=59 {
            let p = BinPcsParams::new(bit_vars, 2, 3, BinTarget::Qrom128).unwrap();
            let expected = match bit_vars {
                13..=55 => 390,
                56..=58 => 391,
                59 => 392,
                _ => unreachable!(),
            };
            assert_eq!(p.queries, expected, "uniform qrom({bit_vars})");
            assert!(p.qrom_bits >= 128.0);
        }
        for bit_vars in 60..=66 {
            assert_eq!(BinPcsParams::new(bit_vars, 2, 3, BinTarget::Qrom128), Err(BinPcsError::Size), "uniform qrom({bit_vars})");
            assert_eq!(BinPcsParams::qrom_128(bit_vars), Err(BinPcsError::Size), "qrom_128({bit_vars})");
        }
        for bit_vars in 13..=64 {
            let p = BinPcsParams::new(bit_vars, 2, 3, BinTarget::Classical128).unwrap();
            assert_eq!(p.queries, 284, "uniform classical({bit_vars})");
            assert!(p.classical_bits >= 128.0);
        }
        assert_eq!(BinPcsParams::classical_128(65), Err(BinPcsError::Size));
    }

    #[test]
    fn the_security_targets_keep_their_transcript_bytes() {
        // The tag replaced `(target == Qrom128) as u8` at every site that binds a target.
        assert_eq!(BinTarget::Classical128.transcript_tag(), 0);
        assert_eq!(BinTarget::Qrom128.transcript_tag(), 1);
        assert!(BinTarget::Classical128.is_deployable() && BinTarget::Qrom128.is_deployable());
    }

    /// The comparison-only target: sized by the conventional accounting, far below this crate's
    /// own, bound apart from the security targets, and refused by their verifier.
    #[cfg(feature = "comparison-params")]
    #[test]
    fn the_comparison_target_is_128_conventional_bits_and_no_security_target() {
        assert!(!BinTarget::Conventional128.is_deployable());
        assert_eq!(BinTarget::Conventional128.transcript_tag(), 2);
        for bit_vars in [13usize, 25, 40] {
            let p = BinPcsParams::conventional_128(bit_vars).unwrap();
            let c = BinPcsParams::classical_128(bit_vars).unwrap();
            // The `Classical128` row's shape, fewer queries.
            assert_eq!(
                (p.log_inv_rate, &p.fold_schedule, p.final_vars, p.pow_bits),
                (c.log_inv_rate, &c.fold_schedule, c.final_vars, c.pow_bits)
            );
            assert!(p.queries < c.queries, "conventional_128({bit_vars})");
            assert!(p.conventional_rbr_bits() >= 128.0);
            // This crate's accounting of the same parameters misses its own target by far.
            assert!(p.classical_bits < 100.0, "{}", p.classical_bits);
            assert_ne!(p.descriptor(), c.descriptor());
            assert_eq!(p.canonical().unwrap(), p);
        }

        let n = 14usize;
        let conv = BinPcsParams::conventional_128(n).unwrap();
        let words: Vec<u64> = (0..1u64 << (n - 6)).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i << 17)).collect();
        let (commitment, state) = commit(&conv, &words);
        let z: Vec<BinExt> = (0..n).map(|i| BinExt::basis(3 * i + 1)).collect();
        let v = lane_evals(words.len(), |w| words[w], &z[6..]).iter().zip(eq_table(&z[..6])).fold(BinExt::ZERO, |a, (s, e)| a ^ (*s * e));
        let claims = vec![(z, v)];
        let proof = open(&conv, &state, &claims, &mut BinTranscript::new(b"conv")).unwrap();
        assert!(proof.openings[0].base_fibers.len() <= conv.queries << conv.fold_schedule[0]);
        verify(&conv, &commitment, &claims, &proof, &mut BinTranscript::new(b"conv")).unwrap();
        // A verifier that stands for a security claim uses its own parameters and refuses it.
        let classical = BinPcsParams::classical_128(n).unwrap();
        assert!(verify(&classical, &commitment, &claims, &proof, &mut BinTranscript::new(b"conv")).is_err());
    }

    #[test]
    fn pow_grinding_and_external_consensus_pow_work_and_reject_forgeries() {
        // Verify exact `[HKKTW26]` Classical128 query reduction with PoW grinding.
        let p20 = BinPcsParams::new_with_pow(24, 4, 4, BinTarget::Classical128, 20).unwrap();
        assert_eq!(p20.queries, 189);
        assert!(p20.classical_bits >= 128.0);
        let p20_f5 = BinPcsParams::new_with_pow(24, 4, 5, BinTarget::Classical128, 20).unwrap();
        assert_eq!(p20_f5.queries, 189);
        let p0 = BinPcsParams::new(24, 4, 4, BinTarget::Classical128).unwrap();
        assert_eq!(p0.pow_bits, 0);
        assert!(p20.queries < p0.queries);
        assert_eq!(BinPcsParams::new_with_pow(24, 4, 4, BinTarget::Classical128, 64), Err(BinPcsError::Size));

        // Internal SIMD PoW grinding round-trip + bad-nonce rejection.
        let mut rng = SplitMix64::new(919);
        let params = BinPcsParams::new_with_pow(15, 4, 3, BinTarget::Classical128, 12).unwrap();
        let words: Vec<u64> = (0..1 << 9).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let z0: Vec<BinExt> = (0..15).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let claims = vec![(z0.clone(), mle_eval_bits(&words, &z0))];

        let (proof, canopies) = open_with_canopy(&params, &state, &claims, 4, &mut BinTranscript::new(b"pow-int")).unwrap();
        assert_eq!(canopies.len(), params.fold_schedule.len());
        // Verify canopy roots equal commitment.root and inner_roots.
        for (stage, can) in canopies.iter().enumerate() {
            let expected_root = if stage == 0 { comm.root } else { proof.inner_roots[stage - 1] };
            let tree = MerkleTree::new(can.clone());
            assert_eq!(tree.root(), expected_root, "canopy root stage {stage}");
        }
        let wire = proof.to_bytes();
        assert_eq!(BinPcsProof::from_bytes(&wire).unwrap(), proof);
        verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(b"pow-int")).unwrap();

        // Tampered pow_nonce must fail with BinPcsError::Pow.
        let mut bad_pow = proof.clone();
        bad_pow.pow_nonce ^= 1;
        assert_eq!(
            verify(&params, &comm, &claims, &bad_pow, &mut BinTranscript::new(b"pow-int")),
            Err(BinPcsError::Pow)
        );

        // External "Prove-Your-Parent" consensus PoW round-trip + bad-header rejection.
        let header_prefix = b"block-header-v1:parent-hash-0123456789abcdef";
        let (ext_proof, ext_pow) = open_with_external_pow_miner(
            &params,
            &state,
            &claims,
            &mut BinTranscript::new(b"pow-ext"),
            |t_pre| {
                let mask = (1u64 << params.pow_bits) - 1;
                for nonce in 0u64.. {
                    let mut cand = header_prefix.to_vec();
                    cand.extend_from_slice(&nonce.to_le_bytes());
                    let mut tc = t_pre.clone();
                    tc.absorb(b"binpcs/ext_pow", &cand);
                    if (tc.next_u64() & mask) == 0 {
                        return cand;
                    }
                }
                unreachable!()
            },
        )
        .unwrap();
        assert_eq!(ext_proof.pow_nonce, 0);
        // Deterministic replay via `open_with_external_pow` matches bit-for-bit.
        let ext_proof2 = open_with_external_pow(
            &params,
            &state,
            &claims,
            &ext_pow,
            &mut BinTranscript::new(b"pow-ext"),
        )
        .unwrap();
        assert_eq!(ext_proof2, ext_proof);
        verify_with_external_pow(&params, &comm, &claims, &ext_proof, &ext_pow, &mut BinTranscript::new(b"pow-ext")).unwrap();

        // Corrupting the external PoW header/nonce fails with BinPcsError::Pow.
        let mut bad_ext = ext_pow.clone();
        *bad_ext.last_mut().unwrap() ^= 1;
        assert_eq!(
            verify_with_external_pow(&params, &comm, &claims, &ext_proof, &bad_ext, &mut BinTranscript::new(b"pow-ext")),
            Err(BinPcsError::Pow)
        );
        assert_eq!(
            open_with_external_pow(&params, &state, &claims, &bad_ext, &mut BinTranscript::new(b"pow-ext")),
            Err(BinPcsError::Pow)
        );

        // Custom heterogeneous schedule + larger final_vars round-trip.
        let sched_params = BinPcsParams::new_with_schedule(16, 3, vec![2, 1], 7, BinTarget::Classical128, 10).unwrap();
        let w16: Vec<u64> = (0..1 << 10).map(|_| rng.next_u64()).collect();
        let (c16, s16) = commit(&sched_params, &w16);
        let z16: Vec<BinExt> = (0..16).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let cl16 = vec![(z16.clone(), mle_eval_bits(&w16, &z16))];
        let p16 = open(&sched_params, &s16, &cl16, &mut BinTranscript::new(b"sched")).unwrap();
        assert_eq!(p16.final_coeffs.len(), 1 << 7);
        verify(&sched_params, &c16, &cl16, &p16, &mut BinTranscript::new(b"sched")).unwrap();

        // External PoW with `pow_bits == 0` must be rejected (never silently ignored).
        let zero_pow = BinPcsParams::new(15, 3, 2, BinTarget::Classical128).unwrap();
        let (cz, sz) = commit(&zero_pow, &words);
        let pz = open(&zero_pow, &sz, &claims, &mut BinTranscript::new(b"zpow")).unwrap();
        assert_eq!(
            open_with_external_pow(&zero_pow, &sz, &claims, b"hdr", &mut BinTranscript::new(b"zpow")),
            Err(BinPcsError::Shape)
        );
        assert_eq!(
            verify_with_external_pow(&zero_pow, &cz, &claims, &pz, b"hdr", &mut BinTranscript::new(b"zpow")),
            Err(BinPcsError::Shape)
        );

        // Under QROM, Grover halves PoW security (`0.5 * pow_bits`), so Qrom128 with pow_bits=20
        // saves half as many bits as Classical128 and still satisfies qrom_bits >= 128.0.
        let q0 = BinPcsParams::new_with_pow(20, 4, 4, BinTarget::Qrom128, 0).unwrap();
        let q20 = BinPcsParams::new_with_pow(20, 4, 4, BinTarget::Qrom128, 20).unwrap();
        assert!(q20.qrom_bits >= 128.0);
        // 10 bits / 0.9125 bits per query = ~11 queries saved (NOT 22!).
        assert!(q0.queries - q20.queries <= 12 && q0.queries - q20.queries >= 10);
    }

    #[test]
    fn phi_lut_batch_matches_direct_bit_sum() {
        let mut rng = SplitMix64::new(0x9A1_7070);
        let alpha = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        let pows = powers_alpha(alpha);
        let lut = PhiLut::new(&pows);
        let xs: Vec<BinExt> = (0..37)
            .map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))))
            .collect();
        let want: Vec<BinExt> = xs
            .iter()
            .map(|&x| {
                let mut acc = BinExt::ZERO;
                for k in 0..320 {
                    if x.bit(k) == 1 {
                        acc ^= pows[k];
                    }
                }
                acc
            })
            .collect();
        for (&x, &w) in xs.iter().zip(&want) {
            assert_eq!(lut.apply(x), w);
        }
        let mut got = vec![BinExt::ONE; xs.len()];
        lut.apply_xor_slice(&xs, &mut got);
        for (g, w) in got.iter().zip(&want) {
            assert_eq!(*g, BinExt::ONE ^ *w);
        }
    }
}

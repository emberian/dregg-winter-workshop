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
//!    `<s^(i), eq(z^(i)_lo, .)> = v^(i)`, draws `eta, alpha in E`, and checks the 320 `GF2_64`
//!    basis projections via one `(n - 6)`-round degree-2 sumcheck on `sum_y P(y) * W(y) = sigma`,
//!    where `W(y) = phi_alpha(sum_i eta^i eq(z^(i)_hi, y))` is evaluated at the final point `r''`
//!    by the verifier in `O(n)` steps via the factored rank-1 tensor in `E (x)_{F_2} E`.
//! 4. **Lockstep BaseFold**: Opening `P~(r'') = p_eval` runs BaseFold at rate `rho = 2^-log_inv_rate`
//!    with Merkle trees every `fold` steps down to `FINAL_VARS = 6` (`64` final `BinExt` coeffs)
//!    and one correlated Octopus-deduplicated query phase of `queries` trajectories.

use dsig_field::keccak::Digest;
use dsig_field::par;

use crate::accounting;
use crate::ext::{BIN_EXT_BYTES, BinExt, dot, dot_gf64, pair_products_c02, pair_products_c02_gf64, scale_slice};
use crate::gf64::GF2_64;
use crate::merkle::{
    MerkleTree, hash_leaf_ext, hash_leaf_gf64, hash_leaves_ext_batch, hash_leaves_gf64_batch,
    root_from_opening,
};
use crate::poly::{StreamingEq, eq_table, fold, fold_gf64, mobius_gf64};
use crate::transcript::BinTranscript;

pub const FINAL_VARS: usize = 6;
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
    RingSumcheck,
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
    pub fn new(bit_vars: usize, log_inv_rate: usize, fold: usize, target: BinTarget) -> Result<Self, BinPcsError> {
        Self::new_with_pow(bit_vars, log_inv_rate, fold, target, 0)
    }

    /// Build parameters with optional `[HKKTW26]` pre-query proof-of-work grinding (`pow_bits` in `0..=63`).
    /// When `pow_bits == 0`, this is identical to [`Self::new`] and preserves legacy wire bytes.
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

    /// The parameters a default opening of a `2^bit_vars`-bit table uses at `target`: the one
    /// place that choice is made. Every caller that is handed a [`BinTarget`] (the slab, the
    /// Keccak GKR, Twist) goes through here.
    ///
    /// Today it is still the legacy shape at every size and target: rate `1/4`, a uniform fold
    /// of `3`, `2^6` final coefficients, no grinding ([`Self::DEFAULT_LOG_INV_RATE`],
    /// [`Self::DEFAULT_FOLD`]). The chosen shapes are in the plan table beside it
    /// ([`crate::pcs_plan`], [`Self::from_plan`]), generated with their Lean rows
    /// (`Dsig.ConcreteSecurity.BinPcsShipped`); reading the table here changes proof bytes and
    /// every digest pinned to them, and is a separate step (`notes/explore-pcs.md`, section 9).
    pub fn for_target(bit_vars: usize, target: BinTarget) -> Result<Self, BinPcsError> {
        Self::new(bit_vars, Self::DEFAULT_LOG_INV_RATE, Self::DEFAULT_FOLD, target)
    }

    /// `log2` of the inverse rate of [`Self::for_target`].
    pub const DEFAULT_LOG_INV_RATE: usize = 2;
    /// The uniform fold arity (`log2`) of [`Self::for_target`].
    pub const DEFAULT_FOLD: usize = 3;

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

    /// Recompute canonical parameters matching `self`'s `(bit_vars, log_inv_rate, fold/schedule,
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
        if self.final_vars == FINAL_VARS && (2..=6).contains(&self.fold) {
            if let Ok(cand) = Self::new_with_pow(self.bit_vars, self.log_inv_rate, self.fold, self.target, self.pow_bits) {
                if cand == *self {
                    return Ok(cand);
                }
            }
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

    pub fn is_legacy_uniform(&self) -> bool {
        if self.pow_bits != 0 || self.final_vars != FINAL_VARS || !(2..=6).contains(&self.fold) {
            return false;
        }
        let total_folds = self.word_vars - FINAL_VARS;
        let num_trees = total_folds.div_ceil(self.fold);
        if self.fold_schedule.len() != num_trees {
            return false;
        }
        let mut expected = vec![self.fold; num_trees];
        expected[num_trees - 1] = total_folds - self.fold * (num_trees - 1);
        self.fold_schedule == expected
    }

    /// The challenge rounds `k` the QROM envelope charges (`qrom_bits_at`): the two challenges
    /// `eta, alpha`, one per round of the ring-switching and BaseFold sum-checks (`2 word_vars`),
    /// one per inner tree root and the final message, the query challenge, and the grinding
    /// challenge when there is one. `Dsig.ConcreteSecurity.BinPcsShipped.challengeRounds` is the
    /// same function of the shape.
    pub const fn challenge_rounds_of(word_vars: usize, num_trees: usize, pow_bits: u32) -> usize {
        4 + 2 * word_vars + num_trees + (pow_bits > 0) as usize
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
        let fiber_bytes = fibers
            .iter()
            .zip(&self.fold_schedule)
            .enumerate()
            .map(|(i, (&u, &k))| u * (1usize << k) as f64 * if i == 0 { 8.0 } else { ext })
            .collect();
        ProofBytes {
            framing: 4.0 * (6 + 3 * stages) as f64,
            lane_evals: (claims * 64) as f64 * ext,
            ring_sumcheck: (2 * self.word_vars) as f64 * ext,
            p_eval: ext,
            fold_sumcheck: (2 * (self.word_vars - self.final_vars)) as f64 * ext,
            inner_roots: (stages - 1) as f64 * DIGEST,
            final_coeffs: (1usize << self.final_vars) as f64 * ext,
            fibers: fiber_bytes,
            siblings: siblings.iter().map(|s| s * DIGEST).collect(),
            pow_trailer: 12.0 * trailer,
        }
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-binpcs/v1".to_vec();
        for x in [self.bit_vars, self.log_inv_rate, self.fold, self.queries, self.target.transcript_tag() as usize] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        if !self.is_legacy_uniform() {
            out.extend_from_slice(&(self.pow_bits as u64).to_le_bytes());
            out.extend_from_slice(&(self.final_vars as u64).to_le_bytes());
            out.extend_from_slice(&(self.fold_schedule.len() as u64).to_le_bytes());
            for &k in &self.fold_schedule {
                out.extend_from_slice(&(k as u64).to_le_bytes());
            }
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

/// Lin–Chung–Han Additive FFT evaluating `2^m` Novel-Basis coefficients on `U^(0)` of size `2^d`.
fn additive_fft(coeffs: &[GF2_64], d: usize, subs: &Subspaces) -> Vec<GF2_64> {
    let m = coeffs.len().trailing_zeros() as usize;
    assert_eq!(coeffs.len(), 1 << m);
    assert!(d >= m);
    let n = 1usize << d;
    let mut cur = vec![GF2_64::ZERO; n];
    par::for_each_chunk_mut(&mut cur, 1 << 14, |off, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            *slot = coeffs[bit_reverse((off + k) >> (d - m), m)];
        }
    });
    if m == 0 {
        return cur;
    }
    let mut next = vec![GF2_64::ZERO; n];
    for s in (0..m).rev() {
        let half_bits = d - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let block = half << 1;
        let lut = subs.byte_luts(s);
        let src = &cur[..];
        let next_pairs: &mut [[GF2_64; 2]] = next.as_chunks_mut::<2>().0;
        par::for_each_chunk_mut(next_pairs, 1 << 13, |p_start, pair_chunk| {
            let flat: &mut [GF2_64] = pair_chunk.as_flattened_mut();
            crate::clmul::additive_fft_chunk(src, flat, p_start, half_bits, half, half_mask, block, &lut);
        });
        core::mem::swap(&mut cur, &mut next);
    }
    cur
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

    /// Recompute the `2^min(depth, height_0)` depth-`depth` Merkle canopy nodes for stage 0.
    pub fn stage0_canopy(&self, depth: usize) -> Vec<Digest> {
        let f0 = 1usize << self.params.fold_schedule[0];
        let digests = hash_leaves_gf64_batch(&self.code0, f0);
        canopy_from_leaves(&digests, depth)
    }
}

/// Reduce `leaves` (power-of-two length `L`) bottom-up to the `2^min(depth, log2 L)` nodes at `depth`
/// below the root, matching [`MerkleTree`] internal hashing (`hash_nodes_batch`).
pub fn canopy_from_leaves(leaves: &[Digest], depth: usize) -> Vec<Digest> {
    assert!(leaves.len().is_power_of_two() && !leaves.is_empty());
    let target = (1usize << depth).min(leaves.len());
    let mut cur = leaves.to_vec();
    while cur.len() > target {
        let half = cur.len() / 2;
        let mut next = vec![[0u8; 50]; half];
        par::for_each_chunk_mut(&mut next, 512, |off, chunk| {
            dsig_field::keccak::hash_nodes_batch(&cur[2 * off..2 * (off + chunk.len())], chunk);
        });
        cur = next;
    }
    cur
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
        proof
            .openings
            .iter()
            .zip(&params.fold_schedule)
            .map(|(op, &k)| Self { fibers: (op.base_fibers.len() + op.ext_fibers.len()) >> k, siblings: op.siblings.len() })
            .collect()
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
    /// The `u32` lengths: six vectors, and three per stage opening (`24 + 12 stages`).
    pub framing: f64,
    /// `64` lane values per claim (`2560 K`).
    pub lane_evals: f64,
    /// `(c0, c2)` per round of the ring-switching sum-check (`80 word_vars`).
    pub ring_sumcheck: f64,
    /// The claimed `P~(r')` that sum-check ends in (`40`).
    pub p_eval: f64,
    /// `(c0, c2)` per round of the BaseFold sum-check (`80 (word_vars - final_vars)`).
    pub fold_sumcheck: f64,
    /// One `50`-byte root per inner tree.
    pub inner_roots: f64,
    /// `2^final_vars` coefficients of `40` bytes.
    pub final_coeffs: f64,
    /// Per stage, the opened fibers: `2^f_0` symbols of `8` bytes in stage 0, `2^f_i` of `40`
    /// bytes later.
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
            + self.ring_sumcheck
            + self.p_eval
            + self.fold_sumcheck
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
    /// `(c0, c2)` per round of the `(n - 6)`-round Ring-Switching sumcheck `sum_y P(y) W(y) = sigma`.
    pub ring_sumcheck: Vec<[BinExt; 2]>,
    pub p_eval: BinExt,
    /// `(c0, c2)` per round of the BaseFold sumcheck `sum_y P(y) eq(r'', y) = p_eval`.
    pub fold_sumcheck: Vec<[BinExt; 2]>,
    pub inner_roots: Vec<Digest>,
    pub final_coeffs: Vec<BinExt>,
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
        put_u32(&mut out, self.ring_sumcheck.len());
        for [c0, c2] in &self.ring_sumcheck {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        out.extend_from_slice(&self.p_eval.to_bytes());
        put_u32(&mut out, self.fold_sumcheck.len());
        for [c0, c2] in &self.fold_sumcheck {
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
        let n_ring = count(&mut at, 64, 2 * BIN_EXT_BYTES)?;
        let mut ring_sumcheck = Vec::with_capacity(n_ring);
        for _ in 0..n_ring {
            ring_sumcheck.push([ext(&mut at)?, ext(&mut at)?]);
        }
        let p_eval = ext(&mut at)?;
        let n_fold = count(&mut at, 64, 2 * BIN_EXT_BYTES)?;
        let mut fold_sumcheck = Vec::with_capacity(n_fold);
        for _ in 0..n_fold {
            fold_sumcheck.push([ext(&mut at)?, ext(&mut at)?]);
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
        (at == bytes.len()).then_some(Self {
            lane_evals,
            ring_sumcheck,
            p_eval,
            fold_sumcheck,
            inner_roots,
            final_coeffs,
            openings,
            pow_nonce,
        })
    }
}

/// Commit a packed bit-table (`words.len() == 1 << (bit_vars - 6)`).
pub fn commit(params: &BinPcsParams, bit_words: &[u64]) -> (BinCommitment, BinProverState) {
    assert_eq!(bit_words.len(), 1 << params.word_vars, "packed bit word count");
    let words: Vec<GF2_64> = bit_words.iter().map(|&w| GF2_64(w)).collect();
    let mut coeffs = words.clone();
    mobius_gf64(&mut coeffs);
    let d0 = params.word_vars + params.log_inv_rate;
    let subs = Subspaces::new(d0, params.word_vars);
    let code0 = additive_fft(&coeffs, d0, &subs);
    let f0 = 1usize << params.fold_schedule[0];
    let digests = hash_leaves_gf64_batch(&code0, f0);
    let tree0 = MerkleTree::new(digests);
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

/// Prove degree-2 sumcheck `sum_y A(y) * B(y) = claim` in characteristic 2.
///
/// For `q(X) = c0 + c1 X + c2 X^2`, `q(0) = c0` and `q(1) = c0 ^ c1 ^ c2`, so
/// `q(0) ^ q(1) = c1 ^ c2 = claim`. The prover sends `[c0, c2]` and the verifier derives
/// `c1 = claim ^ c2`.
fn prove_product_sumcheck_gf64(
    p_words: &[GF2_64],
    mut w_table: Vec<BinExt>,
    mut claim: BinExt,
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let rounds = p_words.len().trailing_zeros() as usize;
    let mut msgs = Vec::with_capacity(rounds);
    let mut point = Vec::with_capacity(rounds);

    // Round 0: `p_words` is in `GF2_64` (lazy SIMD `pair_products_c02_gf64`).
    const SC_PAIRS: usize = 1 << 11;
    let [c0_0, c2_0] = {
        let blocks = (p_words.len() / 2).div_ceil(SC_PAIRS);
        par::fold_range(
            blocks,
            2,
            || [BinExt::ZERO; 2],
            |[a0, a2], b| {
                let lo = 2 * SC_PAIRS * b;
                let hi = (lo + 2 * SC_PAIRS).min(p_words.len());
                let [p0, p2] = pair_products_c02_gf64(&w_table[lo..hi], &p_words[lo..hi]);
                [a0 ^ p0, a2 ^ p2]
            },
            |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
        )
    };
    let c1_0 = claim ^ c2_0;
    t.absorb_ext(b"binpcs/sumcheck", &[c0_0, c2_0]);
    let r0 = t.challenge_ext();
    claim = c0_0 ^ (r0 * (c1_0 ^ (r0 * c2_0)));
    msgs.push([c0_0, c2_0]);
    point.push(r0);
    let mut p_cur = fold_gf64(p_words, r0);
    w_table = fold(&w_table, r0);

    for _ in 1..rounds {
        let [c0, c2] = {
            let blocks = (p_cur.len() / 2).div_ceil(SC_PAIRS);
            par::fold_range(
                blocks,
                2,
                || [BinExt::ZERO; 2],
                |[a0, a2], b| {
                    let lo = 2 * SC_PAIRS * b;
                    let hi = (lo + 2 * SC_PAIRS).min(p_cur.len());
                    let [p0, p2] = pair_products_c02(&p_cur[lo..hi], &w_table[lo..hi]);
                    [a0 ^ p0, a2 ^ p2]
                },
                |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
            )
        };
        let c1 = claim ^ c2;
        t.absorb_ext(b"binpcs/sumcheck", &[c0, c2]);
        let r = t.challenge_ext();
        claim = c0 ^ (r * (c1 ^ (r * c2)));
        msgs.push([c0, c2]);
        point.push(r);
        p_cur = fold(&p_cur, r);
        w_table = fold(&w_table, r);
    }
    (msgs, point, p_cur[0])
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

    // 2. Ring-Switching `(n - 6)`-round sumcheck `sum_y P(y) * W(y) = sigma`.
    let (ring_sumcheck, r_prime, p_eval) = prove_product_sumcheck_gf64(&state.words, w_table, sigma, t);
    t.absorb_ext(b"binpcs/p_eval", &[p_eval]);

    // 3. Lockstep BaseFold for `P~(r_prime) = p_eval`.
    //    Round 0 streams `eq(r_prime[0], b) * eq(r_prime[1..], j)` from a half-sized `eq_hi`
    //    (`2^(word_vars - 1)` entries) so we never allocate a full `2^word_vars` `eq_r` table.
    let d0 = params.word_vars + params.log_inv_rate;
    let subs = Subspaces::new(d0, params.word_vars);
    let r_prime_0 = r_prime[0];
    let one_plus_rp0 = BinExt::ONE ^ r_prime_0;
    let mut e_hyp = eq_table(&r_prime[1..]);
    let mut p_hyp: Vec<BinExt> = Vec::new();
    let mut code_ext: Vec<BinExt> = Vec::new();
    let mut cur_claim = p_eval;

    let total_folds = params.word_vars - params.final_vars;
    let mut fold_sumcheck = Vec::with_capacity(total_folds);
    let mut inner_roots = Vec::with_capacity(params.fold_schedule.len() - 1);
    let mut inner_trees: Vec<(Vec<BinExt>, MerkleTree, usize)> = Vec::with_capacity(params.fold_schedule.len() - 1);
    let mut canopies: Vec<Vec<Digest>> = Vec::with_capacity(if canopy_depth.is_some() { params.fold_schedule.len() } else { 0 });
    if let Some(depth) = canopy_depth {
        canopies.push(state.stage0_canopy(depth));
    }

    let mut step = 0usize;
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            let (c0, c2) = if step == 0 {
                // `e0 = (1 ^ r_prime_0) * e_hi[j]`, `e1 = r_prime_0 * e_hi[j]`, so
                // `sum e0 * p0 = (1 ^ r_prime_0) * sum e_hi[j] * p0` and `sum (e0 ^ e1) * (p0 ^ p1) = sum e_hi[j] * (p0 ^ p1)`.
                const CHUNK: usize = 1 << 11;
                let half = state.words.len() / 2;
                let blocks = half.div_ceil(CHUNK);
                let (s0, c2) = par::fold_range(
                    blocks,
                    2,
                    || (BinExt::ZERO, BinExt::ZERO),
                    |(a0, a2), b| {
                        let lo = b * CHUNK;
                        let hi = (lo + CHUNK).min(half);
                        let mut p0_buf = [GF2_64::ZERO; CHUNK];
                        let mut pd_buf = [GF2_64::ZERO; CHUNK];
                        for (k, j) in (lo..hi).enumerate() {
                            let w0 = state.words[2 * j];
                            let w1 = state.words[2 * j + 1];
                            p0_buf[k] = w0;
                            pd_buf[k] = w0 ^ w1;
                        }
                        let len = hi - lo;
                        (
                            a0 ^ dot_gf64(&e_hyp[lo..hi], &p0_buf[..len]),
                            a2 ^ dot_gf64(&e_hyp[lo..hi], &pd_buf[..len]),
                        )
                    },
                    |(x0, x2), (y0, y2)| (x0 ^ y0, x2 ^ y2),
                );
                (one_plus_rp0 * s0, c2)
            } else {
                const SC_PAIRS: usize = 1 << 11;
                let blocks = (p_hyp.len() / 2).div_ceil(SC_PAIRS);
                let [c0, c2] = par::fold_range(
                    blocks,
                    2,
                    || [BinExt::ZERO; 2],
                    |[a0, a2], b| {
                        let lo = 2 * SC_PAIRS * b;
                        let hi = (lo + 2 * SC_PAIRS).min(p_hyp.len());
                        let [p0, p2] = pair_products_c02(&p_hyp[lo..hi], &e_hyp[lo..hi]);
                        [a0 ^ p0, a2 ^ p2]
                    },
                    |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
                );
                (c0, c2)
            };
            let c1 = cur_claim ^ c2;
            t.absorb_ext(b"binpcs/fold_sc", &[c0, c2]);
            let r = t.challenge_ext();
            cur_claim = c0 ^ (r * (c1 ^ (r * c2)));
            fold_sumcheck.push([c0, c2]);

            if step == 0 {
                p_hyp = fold_gf64(&state.words, r);
                code_ext = fold_code_gf64(&state.code0, 0, r, &subs);
                let scale0 = one_plus_rp0 ^ r;
                par::for_each_chunk_mut(&mut e_hyp, 4096, |_, chunk| {
                    for slot in chunk {
                        *slot *= scale0;
                    }
                });
            } else {
                p_hyp = fold(&p_hyp, r);
                code_ext = fold_code_ext(&code_ext, step, r, &subs);
                e_hyp = fold(&e_hyp, r);
            }
            step += 1;
        }
        if stage_idx + 1 < params.fold_schedule.len() {
            let next_fold = params.fold_schedule[stage_idx + 1];
            let f_width = 1usize << next_fold;
            let leaf_digests = hash_leaves_ext_batch(&code_ext, f_width);
            if let Some(depth) = canopy_depth {
                canopies.push(canopy_from_leaves(&leaf_digests, depth));
            }
            let tree = MerkleTree::new(leaf_digests);
            let root = tree.root();
            t.absorb_digest(b"binpcs/inner_root", &root);
            inner_roots.push(root);
            inner_trees.push((code_ext.clone(), tree, next_fold));
        }
    }

    // `p_hyp` now has `2^final_vars` hypercube evaluations; convert to Novel-Basis (= multilinear monomial) coeffs.
    let mut final_coeffs = p_hyp;
    for half_log in 0..params.final_vars {
        let half = 1usize << half_log;
        let step_sz = half << 1;
        for blk in final_coeffs.chunks_exact_mut(step_sz) {
            let (lo, hi) = blk.split_at_mut(half);
            for (a, b) in lo.iter().zip(hi.iter_mut()) {
                *b ^= *a;
            }
        }
    }
    t.absorb_ext(b"binpcs/final", &final_coeffs);

    // Optional pre-query `[HKKTW26]` PoW grinding or external consensus PoW binding.
    let (pow_nonce, ext_pow) = apply_pow(t, params.pow_bits)?;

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
    // Later stage openings (`BinExt` fibers); after folding stage `i`, fiber index `q` lands at
    // codeword index `q` of stage `i+1`, which sits inside fiber `q >> fold_{i+1}`.
    let mut stage_queries = queries;
    for (fibers_code, tree, k_fold) in &inner_trees {
        let mut next_q: Vec<usize> = stage_queries.iter().map(|&q| q >> *k_fold).collect();
        next_q.sort_unstable();
        next_q.dedup();
        let width = 1usize << *k_fold;
        let mut ext_fibers = Vec::with_capacity(next_q.len() * width);
        for &q in &next_q {
            ext_fibers.extend_from_slice(&fibers_code[q * width..(q + 1) * width]);
        }
        openings.push(TreeOpening { base_fibers: Vec::new(), ext_fibers, siblings: tree.open(&next_q) });
        stage_queries = next_q;
    }

    Ok((
        BinPcsProof {
            lane_evals,
            ring_sumcheck,
            p_eval,
            fold_sumcheck,
            inner_roots,
            final_coeffs,
            openings,
            pow_nonce,
        },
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
        || proof.ring_sumcheck.len() != params.word_vars
        || proof.fold_sumcheck.len() != total_folds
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

    // Replay Ring-Switching sumcheck.
    let mut r_prime = Vec::with_capacity(params.word_vars);
    for &[c0, c2] in &proof.ring_sumcheck {
        let c1 = sigma ^ c2;
        t.absorb_ext(b"binpcs/sumcheck", &[c0, c2]);
        let r = t.challenge_ext();
        sigma = c0 ^ (r * (c1 ^ (r * c2)));
        r_prime.push(r);
    }
    t.absorb_ext(b"binpcs/p_eval", &[proof.p_eval]);
    let frob = RingFrobCoeffs::new(&pows);
    let mut w_eval = BinExt::ZERO;
    for ((z, _), &ep) in claims.iter().zip(&eta_pows) {
        w_eval ^= frob.eval(&r_prime, &z[6..], ep);
    }
    if sigma != proof.p_eval * w_eval {
        return Err(BinPcsError::RingSumcheck);
    }

    // Replay BaseFold sumcheck and inner commitments.
    let mut fold_challenges = Vec::with_capacity(total_folds);
    let mut cur_claim = proof.p_eval;
    let mut sc_iter = proof.fold_sumcheck.iter();
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            let &[c0, c2] = sc_iter.next().unwrap();
            let c1 = cur_claim ^ c2;
            t.absorb_ext(b"binpcs/fold_sc", &[c0, c2]);
            let r = t.challenge_ext();
            cur_claim = c0 ^ (r * (c1 ^ (r * c2)));
            fold_challenges.push(r);
        }
        if stage_idx + 1 < n_stages {
            t.absorb_digest(b"binpcs/inner_root", &proof.inner_roots[stage_idx]);
        }
    }
    t.absorb_ext(b"binpcs/final", &proof.final_coeffs);

    // Check final BaseFold sumcheck claim against `final_coeffs` and `eq(r_prime, (fold_challenges, .))`.
    let eq_prefix = crate::poly::eq_eval(&r_prime[..total_folds], &fold_challenges);
    let mut final_hyp = proof.final_coeffs.clone();
    for half_log in 0..params.final_vars {
        let half = 1usize << half_log;
        let step_sz = half << 1;
        for blk in final_hyp.chunks_exact_mut(step_sz) {
            let (lo, hi) = blk.split_at_mut(half);
            for (a, b) in lo.iter().zip(hi.iter_mut()) {
                *b ^= *a;
            }
        }
    }
    let final_mle = crate::poly::mle_eval(&final_hyp, &r_prime[total_folds..]);
    if cur_claim != eq_prefix * final_mle {
        return Err(BinPcsError::BaseFoldSumcheck);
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

    let mut step_offset = 0usize;
    let mut d_cur = d0;
    let mut stage_queries = queries;
    let mut folded_targets: Vec<(usize, BinExt)>;

    for stage_idx in 0..n_stages {
        let k_fold = params.fold_schedule[stage_idx];
        let width = 1usize << k_fold;
        let height = d_cur - k_fold;
        let op = &proof.openings[stage_idx];
        let expected_root = if stage_idx == 0 { commitment.root } else { proof.inner_roots[stage_idx - 1] };

        let mut leaf_digests = Vec::with_capacity(stage_queries.len());
        folded_targets = Vec::with_capacity(stage_queries.len());

        if stage_idx == 0 {
            if op.base_fibers.len() != stage_queries.len() * width || !op.ext_fibers.is_empty() {
                return Err(BinPcsError::Shape);
            }
            for (idx, &q) in stage_queries.iter().enumerate() {
                let slice = &op.base_fibers[idx * width..(idx + 1) * width];
                leaf_digests.push((q, hash_leaf_gf64(slice)));
                let mut cur: Vec<BinExt> = slice.iter().map(|&x| BinExt::from_gf64(x)).collect();
                for local in 0..k_fold {
                    let r = fold_challenges[step_offset + local];
                    let base_j = q << (k_fold - 1 - local);
                    cur = (0..cur.len() / 2)
                        .map(|u| {
                            let (lo, hi) = (cur[2 * u], cur[2 * u + 1]);
                            let tw = subs.twiddle(step_offset + local, base_j + u);
                            lo ^ ((BinExt::from_gf64(tw) ^ r) * (lo ^ hi))
                        })
                        .collect();
                }
                folded_targets.push((q, cur[0]));
            }
        } else {
            if !op.base_fibers.is_empty() || op.ext_fibers.len() != stage_queries.len() * width {
                return Err(BinPcsError::Shape);
            }
            for (idx, &q) in stage_queries.iter().enumerate() {
                let slice = &op.ext_fibers[idx * width..(idx + 1) * width];
                leaf_digests.push((q, hash_leaf_ext(slice)));
                let mut cur = slice.to_vec();
                for local in 0..k_fold {
                    let r = fold_challenges[step_offset + local];
                    let base_j = q << (k_fold - 1 - local);
                    cur = (0..cur.len() / 2)
                        .map(|u| {
                            let (lo, hi) = (cur[2 * u], cur[2 * u + 1]);
                            let tw = subs.twiddle(step_offset + local, base_j + u);
                            lo ^ ((BinExt::from_gf64(tw) ^ r) * (lo ^ hi))
                        })
                        .collect();
                }
                folded_targets.push((q, cur[0]));
            }
        }

        if root_from_opening(height, &leaf_digests, &op.siblings).as_ref() != Some(&expected_root) {
            return Err(BinPcsError::Merkle { tree: stage_idx });
        }

        if stage_idx + 1 < n_stages {
            let next_fold = params.fold_schedule[stage_idx + 1];
            let next_width = 1usize << next_fold;
            let mut next_q: Vec<usize> = stage_queries.iter().map(|&q| q >> next_fold).collect();
            next_q.sort_unstable();
            next_q.dedup();
            let next_op = &proof.openings[stage_idx + 1];
            if next_op.ext_fibers.len() != next_q.len() * next_width {
                return Err(BinPcsError::Shape);
            }
            for &(pos, expected_val) in &folded_targets {
                let fib = pos >> next_fold;
                let off = pos & (next_width - 1);
                let fib_idx = next_q.binary_search(&fib).map_err(|_| BinPcsError::Shape)?;
                if next_op.ext_fibers[fib_idx * next_width + off] != expected_val {
                    return Err(BinPcsError::FoldConsistency { tree: stage_idx + 1 });
                }
            }
            stage_queries = next_q;
        } else {
            for &(pos, expected_val) in &folded_targets {
                if final_codeword[pos] != expected_val {
                    return Err(BinPcsError::FinalPoly);
                }
            }
        }
        step_offset += k_fold;
        d_cur -= k_fold;
    }
    Ok(())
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
        let mut coeffs = evals.clone();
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

    /// When `d0 = word_vars + log_inv_rate >= 56`, `[BCIKS20]` correlated-agreement bits
    /// `320 - d0 <= 264` cannot reach 128-bit QROM soundness at `t = 2^64` queries regardless of
    /// `queries`; `BinPcsParams::new` must reject immediately with `BinPcsError::Size` rather than
    /// spinning forever, and the feasible deployed schedules (`13..=59` for QROM, `13..=64` for
    /// classical) match the query counts certified in `Dsig.Spine.Batch`.
    #[test]
    fn extreme_input_dimensions_return_size_errors() {
        for (bits, rate) in [(13, usize::MAX), (usize::MAX, 4), (usize::MAX, usize::MAX)] {
            assert_eq!(BinPcsParams::new(bits, rate, 2, BinTarget::Classical128), Err(BinPcsError::Size));
        }
    }

    #[test]
    fn infeasible_mca_domain_returns_size_error_and_default_query_counts_are_pinned() {
        for bit_vars in 13..=59 {
            let p = BinPcsParams::qrom_128(bit_vars).unwrap();
            let expected = match bit_vars {
                13..=55 => 390,
                56..=58 => 391,
                59 => 392,
                _ => unreachable!(),
            };
            assert_eq!(p.queries, expected, "qrom_128({bit_vars})");
            assert!(p.qrom_bits >= 128.0);
        }
        for bit_vars in 60..=66 {
            assert_eq!(BinPcsParams::qrom_128(bit_vars), Err(BinPcsError::Size), "qrom_128({bit_vars})");
        }
        for bit_vars in 13..=64 {
            let p = BinPcsParams::classical_128(bit_vars).unwrap();
            assert_eq!(p.queries, 284, "classical_128({bit_vars})");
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
            assert_eq!(p.queries, 128, "conventional_128({bit_vars})");
            assert!(p.conventional_rbr_bits() >= 128.0);
            // This crate's accounting of the same parameters.
            assert!((86.0..88.0).contains(&p.rbr_bits), "{}", p.rbr_bits);
            assert!((22.0..24.0).contains(&p.classical_bits), "{}", p.classical_bits);
            let c = BinPcsParams::classical_128(bit_vars).unwrap();
            assert_eq!(c.queries, 284);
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
        assert_eq!(proof.openings[0].base_fibers.len() <= 128 << conv.fold_schedule[0], true);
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

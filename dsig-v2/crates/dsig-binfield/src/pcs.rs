//! Packed 1-bit-per-bit Binary Polynomial Commitment Scheme (`BinPcs`) over `(GF2_64, BinExt)`
//! with 48-byte Octopus-deduplicated Merkle openings. TurboSHAKE256 is
//! the default. The Keccak-256 pair is what a chain computes natively.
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
//!    `GF2_64`. Contiguous fibers of `2^fold` symbols are committed into a 48-byte addressed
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

use crate::merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleHash, DigestWidth, MerkleKind};
use crate::wire::{COUNT_BYTES, Reader, Writer};
use dsig_field::arena::{self, Buf};
use dsig_field::{par, tile};

use crate::accounting;
use crate::ext::{
    BIN_EXT_BYTES, BinExt, BinExt192, ChallengeField, FiberFold, dot, dot2_shared_lhs, dot_gf64, fold_fibers, mul_add_slice,
    mul_gf64_add_slice, scale_slice,
};
use crate::gf64::GF2_64;
use crate::merkle::BinMerkleTree;
use crate::poly::{BitSums, StreamingEq, WordBitMap, eq_table, mobius_gf64, mobius_layers, transpose64};
use crate::transcript::BinTranscript;

#[path = "pcs_merkle.rs"]
mod pcs_merkle;
mod merged_budget;
mod streamed;
pub use streamed::commit_repackable;
pub mod first_stage;
mod code_device;
pub use code_device::{BinCodeDevice, CodeJob, with_code_device};
pub use merged_budget::merged_sibling_max;
use pcs_merkle::MerkleOpeningCheck;
pub use pcs_merkle::{KeccakMerkleWitness, with_keccak_merkle_witness};
pub(crate) use pcs_merkle::keccak_merkle_witness_active;

#[cfg(feature = "row-lab")]
#[path = "row_lab.rs"]
pub mod row_lab;
#[path = "pcs_reduced.rs"]
mod reduced;
#[path = "pcs_tiled.rs"]
mod tiled;
pub use reduced::FiberWire;

pub const FINAL_VARS: usize = 6;
/// The opening descriptor's format word (`"binpcs/4"` little-endian, `notes/wire.md` 2.3 item 3).
pub const DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"binpcs/4");

/// `DSIG_PCS_TRACE=1` prints the wall time of each phase of [`commit`], [`open`] and the verifier
/// (`verify_inner`: before the query phase, then the query phase's parts) to stderr.
#[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
fn trace_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("DSIG_PCS_TRACE").is_some_and(|v| v != "0"))
}

/// The phase timer [`trace_enabled`] reports through: `lap(what)` prints the time and the bytes
/// streamed ([`dsig_field::traffic`]) since the last lap.
#[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
pub(crate) struct PhaseTrace(Option<(std::time::Instant, dsig_field::traffic::Traffic)>);

#[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
impl PhaseTrace {
    pub(crate) fn start() -> Self {
        Self(trace_enabled().then(|| (std::time::Instant::now(), dsig_field::traffic::snapshot())))
    }

    pub(crate) fn lap(&mut self, what: core::fmt::Arguments<'_>) {
        if let Some((t, traffic)) = &mut self.0 {
            let now = dsig_field::traffic::snapshot();
            eprintln!("[pcs] {:>9.3} ms  {what}  ({})", t.elapsed().as_secs_f64() * 1e3, now.since(*traffic));
            *t = std::time::Instant::now();
            *traffic = now;
        }
    }
}

/// Zero-overhead phase timer on `wasm32-unknown-unknown` (no stderr/env; avoids linking `fmt::float`).
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
#[inline(always)]
fn trace_enabled() -> bool {
    false
}

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
pub(crate) struct PhaseTrace;

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
impl PhaseTrace {
    #[inline(always)]
    pub(crate) fn start() -> Self {
        Self
    }

    #[inline(always)]
    pub(crate) fn lap(&mut self, _what: core::fmt::Arguments<'_>) {}
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum BinTarget {
    /// 128-bit `[CDHZ25]` multi-round QROM soundness at `t = 2^64` queries: `264` bits of
    /// round-by-round soundness ([`accounting::meets`]).
    Qrom128,
    /// 128-bit classical ROM soundness at `t = 2^64` queries: `192` bits of round-by-round
    /// soundness.
    Classical128,
    /// 148-bit `[CDHZ25]` multi-round QROM soundness at `t = 2^64` queries: 20 bits more than
    /// `Qrom128`, so that the errors of up to `2^20` proofs of a recursion add up to at most `2^-128`
    /// (Lean `DagPcdQromUnionBound.dag_pcd_error_sum_le`, which is that sum and no theorem about
    /// extraction across the recursion; [`accounting::meets_qrom_bits`]).
    Qrom148,
    /// The level deployed hash-based proof systems report and the Ethereum Foundation's zkEVM
    /// requirement asks (128-bit provable security as `soundcalc` counts it): every round's
    /// round-by-round error at most `2^-128` at the Johnson radius with the `[CWYZ26]` affine fold,
    /// grinding credited in full, no adversary query budget ([`accounting::meets_common`]; Lean
    /// `Target.common128`). Its rows depend on where the proof goes
    /// ([`crate::pcs_plan::Destination`], [`BinPcsParams::for_destination`]). Comparison profile.
    Common128,
    /// The default hiding tier: `[CDHZ25]` QROM soundness `2^-80` at `2^40` quantum queries and
    /// classical ROM soundness `2^-104` at `2^64` (`168` bits round by round, grinding credited at
    /// half), 32-byte digests ([`accounting::meets_everyday80`]; Lean `Target.everyday80`). Its rows
    /// depend on where the proof goes, as [`BinTarget::Common128`]'s.
    Everyday80,
    /// **For comparison only. Not a security target of this crate; never deploy it.**
    ///
    /// The accounting most hash-based proof systems quote as "128-bit": round-by-round
    /// soundness of `128` bits with no query budget charged against it, at `-log2(sqrt(rho))`
    /// bits a query (`log_inv_rate / 2`). This crate's own accounting of the same opening is
    /// [`BinTarget::Classical128`]'s: the Johnson radius with the affine fold's agreement loss and
    /// a `2^64` query budget ([`BinPcsParams::rbr_bits`], [`BinPcsParams::classical_bits`]).
    ///
    /// It exists so that proof sizes and prover times can be set beside systems that use the
    /// conventional accounting. The comparison is still not like for like: the challenge field
    /// stays `GF(2^320)` (40-byte symbols) and Merkle digests stay 48 bytes. No Lean statement
    /// covers it. It has no settlement wire code ([`BinTarget::is_deployable`]).
    #[cfg(feature = "comparison-params")]
    Conventional128,
}

impl BinTarget {
    /// The byte that binds the target into transcripts and parameter descriptors: `0` for
    /// [`BinTarget::Classical128`], `1` for [`BinTarget::Qrom128`], `2` for the comparison-only
    /// target, `3` for [`BinTarget::Qrom148`] and `4` for [`BinTarget::Common128`] (Lean
    /// `Dsig.Spine.BinPcsVerify.tag`).
    pub const fn transcript_tag(self) -> u8 {
        match self {
            BinTarget::Classical128 => 0,
            BinTarget::Qrom128 => 1,
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => 2,
            BinTarget::Qrom148 => 3,
            BinTarget::Common128 => 4,
            BinTarget::Everyday80 => 5,
        }
    }

    /// The deployable target whose [`Self::transcript_tag`] is `tag`; `None` for any other byte,
    /// the comparison-only target's included.
    pub const fn from_transcript_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(BinTarget::Classical128),
            1 => Some(BinTarget::Qrom128),
            3 => Some(BinTarget::Qrom148),
            4 => Some(BinTarget::Common128),
            5 => Some(BinTarget::Everyday80),
            _ => None,
        }
    }

    /// The least `log2 |E|` of a challenge field the tier's openings may run in (Lean
    /// `Target.fieldBits`): 192 ([`crate::BinExt192`]) at `Everyday80` and `Common128`, 320
    /// ([`crate::BinExt`]) at the others, where the claim batch alone keeps 192 and 256 bits from the
    /// level (Lean `Dsig.Cost.FieldWidth.narrow_fields_fail`). The accounting
    /// ([`accounting::FoldShape::log_field`]) checks the rows at this width; a wider field only
    /// lowers every term (Lean `rbrAt_antitone`), so an opening over `BinExt` is sound at every
    /// target, and one over a narrower field than this is refused ([`BinPcsError::Field`]).
    pub const fn field_bits(self) -> u64 {
        match self {
            BinTarget::Everyday80 | BinTarget::Common128 => 192,
            BinTarget::Classical128 | BinTarget::Qrom128 | BinTarget::Qrom148 => 320,
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => 320,
        }
    }

    /// Whether the tier's rows depend on where the proof goes ([`crate::pcs_plan::Destination`]):
    /// `Everyday80` and `Common128`. The other targets have one row a size.
    pub const fn rows_by_destination(self) -> bool {
        matches!(self, BinTarget::Everyday80 | BinTarget::Common128)
    }

    /// The Merkle digest width of the tier's openings: 32 bytes at [`BinTarget::Everyday80`] and
    /// [`BinTarget::Common128`], whose collision terms leave `2^-123` at their query budgets or
    /// charge none; 48 bytes at the targets that hold `2^64` queries to `2^-128` or more (Lean
    /// `Target.digestBytes`).
    pub const fn digest_width(self) -> DigestWidth {
        match self {
            BinTarget::Everyday80 | BinTarget::Common128 => DigestWidth::W32,
            _ => DigestWidth::W48,
        }
    }

    /// Whether proofs at this target may be settled, relayed or accepted by a verifier that
    /// stands for a security claim. `false` only for the comparison-only target.
    pub const fn is_deployable(self) -> bool {
        match self {
            BinTarget::Classical128 | BinTarget::Qrom128 | BinTarget::Qrom148 | BinTarget::Common128 | BinTarget::Everyday80 => true,
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => false,
        }
    }
}

/// How the query phase's Merkle openings are encoded (`notes/wire.md` 3.3). The commitment, the
/// drawn indices and the accounting are the same in both; [`BinPcsParams::descriptor`] names the
/// encoding, so a verifier of one refuses the other.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum OpeningEncoding {
    /// Sorted, deduplicated queries with shared siblings (`MerkleTreeN::open`): the fewest bytes
    /// and hashes, for proofs a native verifier reads.
    #[default]
    Merged,
    /// Per stage the `2^c` nodes at depth `c = min(h, ceil(log2 queries))`, then per drawn query,
    /// in drawn order with repeats, its fiber and its `h - c` siblings from the leaf up: every
    /// query is checked alone and every count is a function of the shape, for proofs a program
    /// verifies.
    CanopyPaths,
}

impl OpeningEncoding {
    /// The word that binds the encoding into [`BinPcsParams::descriptor_words`]: `0` merged,
    /// `1` canopy paths (`notes/wire.md` 2.3 item 3).
    pub const fn descriptor_tag(self) -> u64 {
        match self {
            OpeningEncoding::Merged => 0,
            OpeningEncoding::CanopyPaths => 1,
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
    /// The code's evaluation domain is `domain_offset + span(1, X, .., X^(d0 - 1))`, `d0 =
    /// word_vars + log_inv_rate`: `0` is the subspace itself, and any other value has a bit at
    /// `d0` or above ([`Self::on_coset`]). [`Self::descriptor`] binds it when it is not zero.
    pub domain_offset: u64,
    /// The Merkle suite and opening format ([`OpeningEncoding`]), bound by the descriptor.
    pub encoding: OpeningEncoding,
    // Independent of path compression. Other consumers exhaustively
    // distinguish the two path formats, including the SemVM compiler.
    merkle: BinMerkleHash,
    /// The query agreement `theta = agreement / 2^AGREEMENT_BITS` and the interpolation pair
    /// `(mca_m, mca_d)` of `[CWYZ26]` Theorem 4.10 the accounting holds every fold to
    /// ([`accounting::proximity`]). They do not reach the wire.
    pub agreement: u32,
    pub mca_m: u32,
    pub mca_d: u32,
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
    /// The compiled verifier (`Dsig.Verifier.BinPcsC.verifyBoundC`) refused the opening: it decides
    /// whether the opening holds, not which of its checks failed.
    Refused,
    /// The challenge field is narrower than the target admits ([`BinTarget::field_bits`]).
    Field,
}


/// The most claims one opening accepts ([`bind_pcs_statement`]); the accounting charges the
/// claim-batching term at this count.
pub const MAX_CLAIMS: usize = 1024;

/// Bits per query of the conventional accounting, `-log2(sqrt(rho))`. Used only to size
/// [`BinTarget::Conventional128`].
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
        Self::build_params(bit_vars, log_inv_rate, fold_schedule, FINAL_VARS, target, pow_bits, None, None)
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
        // The query search and the reported levels are exact big-number arithmetic, a pure
        // function of the arguments, and a shape outside the plan table is rebuilt by
        // `canonical` at every commitment, opening and verification: a millisecond each time,
        // which a small proof notices.
        type Key = (usize, usize, Vec<usize>, usize, u8, u32);
        static BUILT: std::sync::OnceLock<std::sync::Mutex<std::collections::HashMap<Key, BinPcsParams>>> = std::sync::OnceLock::new();
        let built = BUILT.get_or_init(Default::default);
        let key = (bit_vars, log_inv_rate, fold_schedule.clone(), final_vars, target.transcript_tag(), pow_bits);
        if let Some(hit) = built.lock().expect("cache").get(&key) {
            return Ok(hit.clone());
        }
        let out = Self::build_params(bit_vars, log_inv_rate, fold_schedule, final_vars, target, pow_bits, None, None)?;
        built.lock().expect("cache").insert(key, out.clone());
        Ok(out)
    }

    /// Fixture-only expansion sweep. Keep the normal constructor's rate limit and
    /// derive the query count from the same exact accounting as the deployed rows.
    #[cfg(feature = "verification-trace")]
    pub fn quarter_expansion_fixture(log_inv_rate: usize) -> Result<Self, BinPcsError> {
        if !(10..=12).contains(&log_inv_rate) {
            return Err(BinPcsError::Size);
        }
        Self::build_params(20, log_inv_rate, vec![6], 8, BinTarget::Qrom128, 18, None, None)
    }

    /// Cost of a tighter opening error budget at fixed 2^64 queries. The enclosing
    /// protocol still uses its normal profile. See Lean's quarter160Checks.
    #[cfg(feature = "verification-trace")]
    pub fn quarter_tighter_fixture() -> Result<Self, BinPcsError> {
        let p = accounting::least_proximity(accounting::FoldShape {
            word_vars: 14, log_inv_rate: 10, final_vars: 8, log_field: BinTarget::Qrom128.field_bits(),
        }).ok_or(BinPcsError::Size)?;
        let rounds = Self::challenge_rounds_of(14, 1, 18);
        let q = accounting::least_affine_queries_for_qrom_bits(&p, 9, MAX_CLAIMS, rounds, 160)
            .ok_or(BinPcsError::Size)?;
        Self::build_params(20, 10, vec![6], 8, BinTarget::Qrom128, 18, None, Some(q))
    }

    /// Parameters with an explicit schedule, query count and proximity witness
    /// (`agreement, mca_m, mca_d`), taken as given (a table row's, [`crate::pcs_plan`]): the
    /// witness is checked, nothing is searched, and the levels are computed for reporting.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn with_queries(
        bit_vars: usize,
        log_inv_rate: usize,
        fold_schedule: Vec<usize>,
        final_vars: usize,
        target: BinTarget,
        pow_bits: u32,
        witness: (u32, u32, u32),
        queries: usize,
    ) -> Result<Self, BinPcsError> {
        Self::check_schedule(bit_vars, log_inv_rate, &fold_schedule, final_vars)?;
        if queries == 0 {
            return Err(BinPcsError::Size);
        }
        Self::build_params(bit_vars, log_inv_rate, fold_schedule, final_vars, target, pow_bits, Some(witness), Some(queries))
    }

    /// The shape limits of [`Self::new_with_schedule`].
    fn check_schedule(bit_vars: usize, log_inv_rate: usize, fold_schedule: &[usize], final_vars: usize) -> Result<(), BinPcsError> {
        if !(1..=9).contains(&log_inv_rate)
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

    /// The grinding bits the target credits: all of them classically, `floor(pow_bits / 2)` in
    /// the QROM (Grover).
    fn credit(target: BinTarget, pow_bits: u32) -> u32 {
        match target {
            BinTarget::Qrom128 | BinTarget::Qrom148 | BinTarget::Everyday80 => pow_bits / 2,
            _ => pow_bits,
        }
    }

    /// The accounting ([`accounting`]): the proximity analysis at the given witness or the least
    /// agreement the search finds, and the least query count meeting `target` unless `queries`
    /// gives one. All exact; the `f64` levels report it.
    #[allow(clippy::too_many_arguments)]
    fn build_params(
        bit_vars: usize,
        log_inv_rate: usize,
        fold_schedule: Vec<usize>,
        final_vars: usize,
        target: BinTarget,
        pow_bits: u32,
        witness: Option<(u32, u32, u32)>,
        queries: Option<usize>,
    ) -> Result<Self, BinPcsError> {
        if pow_bits > 63 {
            return Err(BinPcsError::Size);
        }
        let word_vars = bit_vars - 6;
        let shape = accounting::FoldShape { word_vars, log_inv_rate, final_vars, log_field: target.field_bits() };
        let prox = match witness {
            Some((c, m, d)) => accounting::proximity(shape, c, m, d),
            None => accounting::least_proximity(shape),
        }
        .ok_or(BinPcsError::Size)?;
        let rounds = Self::challenge_rounds_of(word_vars, fold_schedule.len(), pow_bits);
        let qrom_rounds = matches!(target, BinTarget::Qrom128).then_some(rounds);
        let credit = Self::credit(target, pow_bits);
        let queries = match (queries, target) {
            (Some(q), _) => q,
            // Comparison only: `128` round-by-round bits at `-log2(sqrt rho)` a query, no query budget.
            #[cfg(feature = "comparison-params")]
            (None, BinTarget::Conventional128) => {
                ((128.0 - pow_bits as f64) / conventional_bits_per_query(log_inv_rate)).ceil().max(1.0) as usize
            }
            (None, BinTarget::Qrom148) => {
                accounting::least_affine_queries_for_qrom_bits(&prox, credit, MAX_CLAIMS, rounds, 148)
                    .ok_or(BinPcsError::Size)?
            }
            (None, BinTarget::Common128) => {
                accounting::least_common_queries(&prox, credit, MAX_CLAIMS).ok_or(BinPcsError::Size)?
            }
            (None, BinTarget::Everyday80) => {
                accounting::least_everyday80_queries(&prox, credit, MAX_CLAIMS, rounds).ok_or(BinPcsError::Size)?
            }
            (None, _) => accounting::least_affine_queries(&prox, credit, MAX_CLAIMS, qrom_rounds).ok_or(BinPcsError::Size)?,
        };
        let rbr = accounting::rbr(&prox, queries, credit, MAX_CLAIMS);
        let rbr_qrom = accounting::rbr(&prox, queries, pow_bits / 2, MAX_CLAIMS);
        let rbr_classical = accounting::rbr(&prox, queries, pow_bits, MAX_CLAIMS);
        let d0 = word_vars + log_inv_rate;
        assert!(d0 + 1 <= 64, "coset offset X^d0 must fit in GF(2^64)");
        Ok(Self {
            bit_vars,
            word_vars,
            log_inv_rate,
            fold: fold_schedule[0],
            fold_schedule,
            final_vars,
            queries,
            target,
            pow_bits,
            domain_offset: 1u64 << d0,
            encoding: OpeningEncoding::Merged,
            merkle: BinMerkleHash::turboshake(target.digest_width()),
            agreement: prox.agreement,
            mca_m: prox.m,
            mca_d: prox.big_d,
            rbr_bits: rbr.bits(),
            qrom_bits: accounting::qrom_envelope(rounds, &rbr_qrom).bits(),
            classical_bits: accounting::classical_envelope(&rbr_classical).bits(),
        })
    }

    /// The proximity analysis of these parameters (`[CWYZ26]` Theorem 4.10 at every fold).
    pub fn proximity(&self) -> accounting::Proximity {
        let shape = accounting::FoldShape {
            word_vars: self.word_vars,
            log_inv_rate: self.log_inv_rate,
            final_vars: self.final_vars,
            log_field: self.target.field_bits(),
        };
        accounting::proximity(shape, self.agreement, self.mca_m, self.mca_d).expect("checked when built")
    }

    /// The parameters an opening of a `2^bit_vars`-bit table uses at `target`: the one place
    /// that choice is made. Every caller that is handed a [`BinTarget`] (the slab, the Keccak
    /// GKR, Twist, the batch and bridge openings) goes through here.
    ///
    /// For the security targets it is the plan table's row ([`crate::pcs_plan`],
    /// [`Self::from_row`]): the rate, the fold per stage, the final size, the grinding bits, the
    /// proximity witness and the query count, pinned in Lean (`Dsig.ConcreteSecurity.BinPcsShipped`).
    /// Sizes the table does not cover are [`BinPcsError::Size`]. The comparison-only
    /// [`BinTarget::Conventional128`] takes the `Classical128` row's shape and sizes its queries by
    /// the conventional accounting. A tier with a row per destination
    /// ([`BinTarget::rows_by_destination`]: `Everyday80`, `Common128`) is [`BinPcsError::Size`]
    /// here: its row depends on where the proof goes, which its protocol names on both sides with
    /// [`Self::for_destination`].
    pub fn for_target(bit_vars: usize, target: BinTarget) -> Result<Self, BinPcsError> {
        if target.rows_by_destination() {
            return Err(BinPcsError::Size);
        }
        Self::for_destination(bit_vars, target, crate::pcs_plan::Destination::Offchain)
    }

    /// The parameters an opening of a `2^bit_vars`-bit table uses at `target` for a proof that
    /// goes to `dest` ([`crate::pcs_plan::plan`]): the common rows differ by destination, the
    /// other targets have one row a size.
    pub fn for_destination(bit_vars: usize, target: BinTarget, dest: crate::pcs_plan::Destination) -> Result<Self, BinPcsError> {
        match target {
            #[cfg(feature = "comparison-params")]
            BinTarget::Conventional128 => {
                let row = crate::pcs_plan::plan(bit_vars, BinTarget::Classical128, dest).ok_or(BinPcsError::Size)?;
                Self::new_with_schedule(bit_vars, row.log_inv_rate, row.folds.to_vec(), row.final_vars, target, row.pow_bits)
            }
            BinTarget::Qrom148 => {
                let row = crate::pcs_plan::plan(bit_vars, BinTarget::Qrom128, dest).ok_or(BinPcsError::Size)?;
                Self::build_params(
                    bit_vars,
                    row.log_inv_rate,
                    row.folds.to_vec(),
                    row.final_vars,
                    BinTarget::Qrom148,
                    row.pow_bits,
                    Some((row.agreement, row.mca_m, row.mca_d)),
                    None,
                )
            }
            _ => Self::from_row(crate::pcs_plan::plan(bit_vars, target, dest).ok_or(BinPcsError::Size)?),
        }
    }

    pub fn qrom_128(bit_vars: usize) -> Result<Self, BinPcsError> {
        Self::for_target(bit_vars, BinTarget::Qrom128)
    }

    /// Headroom-hardened 148-bit QROM parameters (`+20`-bit headroom for `<= 2^20`-node recursive
    /// `DagPcd` causal cones at `T = 2^64` quantum queries).
    pub fn qrom_148(bit_vars: usize) -> Result<Self, BinPcsError> {
        Self::for_target(bit_vars, BinTarget::Qrom148)
    }

    /// Certified QROM parameters meeting `target_bits + max_log2_cone_nodes` QROM bits for an
    /// acyclic `DagPcd` causal cone of size `<= 2^max_log2_cone_nodes` (returns `Qrom128` when the
    /// required node budget is `<= 128`, `Qrom148` when `129..=148`, or `Err(BinPcsError::Size)`
    /// if the requested target exceeds the 148-bit deployable profile).
    pub fn for_qrom_headroom(bit_vars: usize, target_bits: u64, max_log2_cone_nodes: u8) -> Result<Self, BinPcsError> {
        let required = target_bits.saturating_add(max_log2_cone_nodes as u64);
        let params = if required <= 128 {
            Self::qrom_128(bit_vars)?
        } else if required <= 148 {
            Self::qrom_148(bit_vars)?
        } else {
            return Err(BinPcsError::Size);
        };
        if params.qrom_bits < required as f64 {
            return Err(BinPcsError::Size);
        }
        Ok(params)
    }

    pub fn classical_128(bit_vars: usize) -> Result<Self, BinPcsError> {
        Self::for_target(bit_vars, BinTarget::Classical128)
    }

    /// Comparison only; see [`BinTarget::Conventional128`].
    #[cfg(feature = "comparison-params")]
    pub fn conventional_128(bit_vars: usize) -> Result<Self, BinPcsError> {
        Self::for_target(bit_vars, BinTarget::Conventional128)
    }

    /// Round-by-round bits of these parameters under the conventional accounting (`-log2(sqrt rho)`
    /// a query, grinding credited in full, no query budget): the figure
    /// [`BinTarget::Conventional128`] is sized by. Not a claim of this crate.
    #[cfg(feature = "comparison-params")]
    pub fn conventional_rbr_bits(&self) -> f64 {
        self.queries as f64 * conventional_bits_per_query(self.log_inv_rate) + self.pow_bits as f64
    }

    /// Recompute canonical parameters matching `self`'s `(bit_vars, log_inv_rate, schedule,
    /// final_vars, target, pow_bits)` for verifier validation. A shape that is the plan table's
    /// row for its size and target ([`crate::pcs_plan`]) takes the row's witness and query count;
    /// any other shape is sized by the accounting's search. A digest narrower than the target's
    /// ([`BinTarget::digest_width`]) has no canonical parameters: the target's accounting charges
    /// collisions at that width (Lean `Row.soundness`, `Target.digestBytes`), and at 32 bytes that
    /// term alone, `4 t^2 / 2^256`, is above `2^-128` at `t = 2^64`.
    pub fn canonical(&self) -> Result<Self, BinPcsError> {
        if self.merkle.width.bytes() < self.target.digest_width().bytes() {
            return Err(BinPcsError::Shape);
        }
        if self.uses_keccak_merkle() && self.encoding != OpeningEncoding::Merged {
            return Err(BinPcsError::Shape);
        }
        // UniformPlan checks exact equality with the recomputed descriptor.
        // Only recognize the named test rows, never arbitrary rates.
        #[cfg(feature = "verification-trace")]
        if (10..=12).contains(&self.log_inv_rate) {
            let mut row = if self.log_inv_rate == 10 && self.queries == 59 {
                Self::quarter_tighter_fixture()?
            } else {
                Self::quarter_expansion_fixture(self.log_inv_rate)?
            };
            if self.uses_keccak_merkle() {
                row = row.with_keccak_merkle();
            }
            return if self == &row { Ok(row) } else { Err(BinPcsError::Shape) };
        }
        if let Some(row) = crate::pcs_plan::plans(self.bit_vars, self.target).find(|row| {
            (row.log_inv_rate, row.folds, row.final_vars, row.pow_bits)
                == (self.log_inv_rate, self.fold_schedule.as_slice(), self.final_vars, self.pow_bits)
        }) {
            return Ok(Self::from_row(row)?.with_format_of(self));
        }
        if self.target == BinTarget::Qrom148
            && let Some(row) = crate::pcs_plan::plan(self.bit_vars, BinTarget::Qrom128, crate::pcs_plan::Destination::Chain)
            && (row.log_inv_rate, row.folds, row.final_vars, row.pow_bits)
                == (self.log_inv_rate, self.fold_schedule.as_slice(), self.final_vars, self.pow_bits)
        {
            return Ok(Self::build_params(
                self.bit_vars,
                row.log_inv_rate,
                row.folds.to_vec(),
                row.final_vars,
                BinTarget::Qrom148,
                row.pow_bits,
                Some((row.agreement, row.mca_m, row.mca_d)),
                None,
            )?
            .with_format_of(self));
        }
        Ok(Self::new_with_schedule(
            self.bit_vars,
            self.log_inv_rate,
            self.fold_schedule.clone(),
            self.final_vars,
            self.target,
            self.pow_bits,
        )?
        .with_format_of(self))
    }

    fn with_format_of(mut self, other: &Self) -> Self {
        self.encoding = other.encoding;
        self.merkle = other.merkle;
        self
    }

    /// Keccak-256 Merkle trees with merged openings, at the parameters' digest width (one
    /// `keccak256` a node at 32 bytes, two at 40 or 48): the hash a chain computes natively.
    pub fn with_keccak_merkle(mut self) -> Self {
        self.merkle = BinMerkleHash::keccak(self.merkle.width);
        self.encoding = OpeningEncoding::Merged;
        self
    }

    pub const fn uses_keccak_merkle(&self) -> bool {
        matches!(self.merkle.kind, MerkleKind::Keccak)
    }

    /// These parameters with digests of `width` instead of the tier's
    /// ([`BinTarget::digest_width`]). The descriptor binds the width, and no opening is made or
    /// taken at one narrower than the tier's ([`Self::canonical`]).
    pub fn with_digest_width(mut self, width: DigestWidth) -> Self {
        self.merkle.width = width;
        self
    }

    /// The digest width of these parameters' trees.
    pub const fn digest_width(&self) -> DigestWidth {
        self.merkle.width
    }

    /// The hash of the trees and the width of their digests.
    pub const fn merkle_hash(&self) -> BinMerkleHash {
        self.merkle
    }

    /// These parameters with the Merkle openings in `encoding`.
    pub fn with_encoding(mut self, encoding: OpeningEncoding) -> Self {
        self.encoding = encoding;
        self
    }

    /// The canopy depth of a tree of height `height` in the canopy-path encoding:
    /// `min(height, ceil(log2 queries))`, where one more level would save fewer nodes than it adds.
    pub fn canopy_depth(&self, height: usize) -> usize {
        (self.queries.next_power_of_two().trailing_zeros() as usize).min(height)
    }

    /// The evaluation domain's bases and offsets for `max_steps` steps ([`Subspaces`]) on the
    /// coset `X^d0 + span(1, X, .., X^(d0 - 1))`.
    pub fn subspaces(&self, max_steps: usize) -> Subspaces {
        Subspaces::on_coset(self.word_vars + self.log_inv_rate, max_steps, GF2_64(self.domain_offset))
    }

    /// The challenge rounds `k` the QROM envelope charges: the two challenges `eta, alpha`, one per
    /// round of the sum-check (`word_vars`; a fold round's `(alpha, beta)` is one round), one per
    /// inner tree root and the final message, the query challenge, one more, and the grinding
    /// challenge when there is one. `Dsig.Spine.BinPcsShape.challengeRounds` is the same function
    /// of the shape.
    pub const fn challenge_rounds_of(word_vars: usize, num_trees: usize, pow_bits: u32) -> usize {
        4 + word_vars + num_trees + (pow_bits > 0) as usize
    }

    /// [`Self::challenge_rounds_of`] for these parameters.
    pub fn challenge_rounds(&self) -> usize {
        Self::challenge_rounds_of(self.word_vars, self.fold_schedule.len(), self.pow_bits)
    }

    /// The fold rounds: `word_vars - final_vars`.
    pub fn total_folds(&self) -> usize {
        self.word_vars - self.final_vars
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

    /// Every integer of the shape as 64-bit words (`notes/wire.md` 2.3 item 3), for binding into a
    /// transcript: `DESCRIPTOR_VERSION` (`"binpcs/4"`), `bit_vars`, `log_inv_rate`, `queries`,
    /// `target.transcript_tag()`, `pow_bits`, `final_vars`, `encoding`, `domain_offset`,
    /// `fold_schedule.len()`, then each fold of `fold_schedule`.
    pub fn descriptor_words(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity(10 + self.fold_schedule.len());
        out.extend_from_slice(&[
            DESCRIPTOR_VERSION,
            self.bit_vars as u64,
            self.log_inv_rate as u64,
            self.queries as u64,
            self.target.transcript_tag() as u64,
            self.pow_bits as u64,
            self.final_vars as u64,
            // 0 and 1 keep both existing path formats byte-identical; the digest width's code is
            // 0 at 48 bytes.
            self.encoding.descriptor_tag() + 2 * u64::from(self.uses_keccak_merkle()) + 4 * self.merkle.width.code(),
            self.domain_offset,
            self.fold_schedule.len() as u64,
        ]);
        out.extend(self.fold_schedule.iter().map(|&k| k as u64));
        out
    }
}
/// Precomputed subspace bases `b^(s)` and normalized twiddle bases `tw^(s)_i = b^(s)_{i+1} / b^(s)_0`
/// for `s = 0..max_steps` on `U^(0) = span(1, X, ..., X^(d-1))`.
///
/// Step `s`'s code is a polynomial in the step's normalized coordinate `Y = What_s(x)` in the
/// novel basis `X_c = prod_i What_(s+i)^(c_i)`; its point at index `2p + b` is `tw^(s)(p) + b`
/// ([`Self::point`]). The leading basis element before normalization, `b^(s+1)_0`, is
/// `a_s = W_(s+1)(v_(s+1)) / W_s(v_s)^2`, the constant of `What_s^2 = a_s What_(s+1) + What_s` that
/// multiplication by `Y` needs ([`Self::times_y_scales`]).
///
/// On a coset `c + U^(0)` ([`Self::on_coset`]) every step's coordinates are shifted by that
/// step's image of `c`, `offsets[s] = What_s(c)`: the maps between steps are `F_2`-linear, so
/// [`Self::twiddle`] and [`Self::point`] are affine in the index. The polynomials `What_s` and
/// the constants `a_s` are those of the subspace.
pub struct Subspaces {
    twiddle_basis: Vec<Vec<GF2_64>>,
    leading: Vec<GF2_64>,
    offsets: Vec<GF2_64>,
}

impl Subspaces {
    /// The canonical coset domain `X^d + span(1, X, .., X^(d - 1))` (`d < 64`).
    pub fn coset(d: usize, max_steps: usize) -> Self {
        assert!(d + 1 <= 64, "coset offset X^d must fit in GF(2^64)");
        Self::on_coset(d, max_steps, GF2_64(1u64 << d))
    }

    /// The domain `offset + span(1, X, .., X^(d - 1))`.
    pub fn on_coset(d: usize, max_steps: usize, offset: GF2_64) -> Self {
        let mut basis: Vec<GF2_64> = (0..d).map(|i| GF2_64(1u64 << i)).collect();
        let mut twiddle_basis = Vec::with_capacity(max_steps);
        let mut leading = Vec::with_capacity(max_steps);
        let mut offsets = Vec::with_capacity(max_steps);
        let mut shift = offset;
        for _ in 0..max_steps {
            leading.push(basis[0]);
            let g0_inv = basis[0].inverse();
            let tw: Vec<GF2_64> = basis[1..].iter().map(|&b| b * g0_inv).collect();
            let next: Vec<GF2_64> = tw.iter().map(|&w| w.square() ^ w).collect();
            twiddle_basis.push(tw);
            basis = next;
            let o = shift * g0_inv;
            offsets.push(o);
            shift = o.square() ^ o;
        }
        Self { twiddle_basis, leading, offsets }
    }

    #[inline(always)]
    pub fn step_basis(&self, step: usize) -> &[GF2_64] {
        &self.twiddle_basis[step]
    }

    #[inline(always)]
    pub fn twiddle(&self, step: usize, mut j: usize) -> GF2_64 {
        let tw = &self.twiddle_basis[step];
        let mut acc = self.offsets[step];
        while j != 0 {
            let i = j.trailing_zeros() as usize;
            acc ^= tw[i];
            j &= j - 1;
        }
        acc
    }

    /// The step-`step` coordinate of the point at index `idx`: `tw^(step)(idx >> 1) + (idx & 1)`.
    #[inline(always)]
    pub fn point(&self, step: usize, idx: usize) -> GF2_64 {
        GF2_64((idx & 1) as u64) ^ self.twiddle(step, idx >> 1)
    }

    /// `A_r = a_step a_(step+1) ... a_(step+r-1)` for `r = 0..=m` (`A_0 = 1`), with
    /// `a_t = b^(t+1)_0`: the scales of [`times_y`] at step `step` on `2^m` coefficients.
    pub fn times_y_scales(&self, step: usize, m: usize) -> Vec<GF2_64> {
        let mut out = Vec::with_capacity(m + 1);
        let mut acc = GF2_64::ONE;
        out.push(acc);
        for r in 0..m {
            acc = acc * self.leading[step + r + 1];
            out.push(acc);
        }
        out
    }

    /// Four 256-entry byte lookup tables for `twiddle(step, j)` (`j < 2^32`); the step's offset
    /// is in every entry of the first.
    pub(crate) fn byte_luts(&self, step: usize) -> [[GF2_64; 256]; 4] {
        let tw = &self.twiddle_basis[step];
        let mut lut = [[GF2_64::ZERO; 256]; 4];
        lut[0][0] = self.offsets[step];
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
pub(crate) fn bit_reversed(src: &[GF2_64]) -> Vec<GF2_64> {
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
    let mut out = par::fill_vec(n, GF2_64::ZERO, 1 << 14, |_, _| {});
    struct Dst(*mut GF2_64);
    // SAFETY: the workers write disjoint rows of `out` (one middle value `y` each), and `out`
    // outlives them.
    unsafe impl Sync for Dst {}
    let dst = Dst(out.as_mut_ptr());
    let tiles = 1usize << mid_bits;
    let workers = if n < (1 << 16) { 1 } else { par::threads().min(tiles) };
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
    dsig_field::traffic::pass::<GF2_64>(n, 1, 1);
    out
}

/// Lin–Chung–Han Additive FFT evaluating `2^m` Novel-Basis coefficients on `U^(0)` of size `2^d`,
/// given in bit-reversed order (`coeffs_rev[i]` is coefficient `bit_reverse(i, m)`).
///
/// The transform is `m` layers, the one with half `2^(d - s - 1)` for `s = m - 1` down to `0`; a layer
/// works inside blocks of twice its half ([`crate::clmul::additive_fft_chunk`]). The layers whose
/// blocks fit in `2^FFT_CACHE_BITS` words run on one such block at a time, from the coefficients to
/// the block's words in memory; the rest run up to six at a time through tiles that fit in cache
/// ([`fft_tile_pass`]), one pass over the codeword per six layers.
pub(crate) fn additive_fft(coeffs_rev: &[GF2_64], d: usize, subs: &Subspaces) -> Vec<GF2_64> {
    let m = coeffs_rev.len().trailing_zeros() as usize;
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();
    additive_fft_luts(coeffs_rev, d, &luts, 0)
}

/// [`additive_fft`] with the layers' byte lookup tables given (`luts[s]` for the layer with half
/// `2^(d - s - 1)`): the encoder of any domain whose layers' twiddles are affine in the index.
/// Only the layers `s >= stop` run: with `stop > 0` the result is the transform before its last `stop` layers.
pub(crate) fn additive_fft_luts(coeffs_rev: &[GF2_64], d: usize, luts: &[[[GF2_64; 256]; 4]], stop: usize) -> Vec<GF2_64> {
    let m = coeffs_rev.len().trailing_zeros() as usize;
    assert_eq!(coeffs_rev.len(), 1 << m);
    assert!(d >= m && luts.len() >= m);
    let n = 1usize << d;
    if stop == 0 && (11..=14).contains(&m) && d >= m + 4 && d <= 32 {
        let out = tiled::transform(coeffs_rev, d, luts);
        dsig_field::traffic::stream(core::mem::size_of_val(coeffs_rev), core::mem::size_of_val(&out[..]));
        return out;
    }
    let c = d.min(FFT_CACHE_BITS);
    // Layers `s >= s_cache` have blocks of at most `2^c` words.
    let s_cache = (d - c).min(m).max(stop.min(m));
    let mut trace = PhaseTrace::start();
    let blocks = |off: usize, part: &mut [GF2_64]| {
        let (mut a, mut b) = (vec![GF2_64::ZERO; 1 << c], vec![GF2_64::ZERO; 1 << c]);
        for (i, out) in part.chunks_exact_mut(1 << c).enumerate() {
            fft_cache_block(coeffs_rev, off + (i << c), d, m, s_cache, luts, &mut a, &mut b);
            out.copy_from_slice(&a);
        }
    };
    let cur = if d == c {
        // The whole transform fits in one cache block. Return the buffer
        // holding its last pass instead of copying it into a third vector.
        let mut a = vec![GF2_64::ZERO; n];
        let mut b = vec![GF2_64::ZERO; n];
        fft_cache_block(coeffs_rev, 0, d, m, s_cache, luts, &mut a, &mut b);
        a
    } else if n < (1 << 16) {
        let mut out = vec![GF2_64::ZERO; n];
        blocks(0, &mut out);
        out
    } else {
        par::fill_vec_aligned(n, GF2_64::ZERO, 1 << c, 1, blocks)
    };
    dsig_field::traffic::stream(core::mem::size_of_val(coeffs_rev), n * core::mem::size_of::<GF2_64>());
    trace.lap(format_args!("fft: spread and layers {s_cache}..{m} in cache"));
    fft_passes(cur, d, s_cache, stop, luts, None, |n, align, min_units, pass| par::fill_vec_aligned(n, GF2_64::ZERO, align, min_units, pass))
}

/// The in-cache part of [`additive_fft_luts`] for the block of `a.len() = 2^c` outputs at `off`:
/// the spread of `coeffs_rev` (output `k` starts as `coeffs_rev[(off + k) >> (d - m)]`) and the
/// layers `m - 1` down to `s_cache`, whose blocks fit in it, through `b`. The block ends in `a`.
#[allow(clippy::too_many_arguments)]
fn fft_cache_block(
    coeffs_rev: &[GF2_64],
    off: usize,
    d: usize,
    m: usize,
    s_cache: usize,
    luts: &[[[GF2_64; 256]; 4]],
    a: &mut Vec<GF2_64>,
    b: &mut Vec<GF2_64>,
) {
    for (k, slot) in a.iter_mut().enumerate() {
        *slot = coeffs_rev[(off + k) >> (d - m)];
    }
    let mut s = m;
    while s > s_cache {
        let g = fft_layers_in_one_pass(d, s, s_cache, false);
        fft_pass(a, b, 0, d, s, g, luts, None);
        core::mem::swap(a, b);
        s -= g;
    }
}

/// What [`fft_passes`] shows the finished codeword to: `see(off, words)` for parts that tile it, each
/// of whole runs of `unit` words (a power of two), however many threads share the pass.
#[derive(Clone, Copy)]
struct CodeHook<'a> {
    unit: usize,
    see: &'a (dyn Fn(usize, &[GF2_64]) + Sync),
}

/// The layers `s - 1` down to `stop` of the transform of the codeword `cur`, up to six per pass
/// over memory ([`fft_layers_in_one_pass`]); `new_buf(n, align, min_units, pass)` makes the second
/// buffer, running `pass` on its aligned chunks ([`par::for_each_aligned_chunk_mut`]), the first
/// time one is needed. `last` sees each part of the finished codeword as the last pass writes it
/// (a tile while it is in cache, [`fft_tile_pass`]).
fn fft_passes<B: core::ops::DerefMut<Target = [GF2_64]> + Default>(
    mut cur: B,
    d: usize,
    mut s: usize,
    stop: usize,
    luts: &[[[GF2_64; 256]; 4]],
    last: Option<CodeHook<'_>>,
    new_buf: impl Fn(usize, usize, usize, &(dyn Fn(usize, &mut [GF2_64]) + Sync)) -> B,
) -> B {
    let n = 1usize << d;
    let mut trace = PhaseTrace::start();
    let mut next = B::default();
    while s > stop {
        let g = fft_layers_in_one_pass(d, s, stop, true);
        {
            let src = &cur[..];
            let hook = if s - g == stop { last } else { None };
            let pass = |off: usize, out: &mut [GF2_64]| fft_pass(src, out, off, d, s, g, luts, hook.map(|h| h.see));
            // A small codeword is one task; a tile pass hands each task whole tiles; the others,
            // runs of 64 words, or of the hook's unit where that is longer.
            let (align, min_units) = if n < (1 << 16) {
                (n, 1)
            } else if g > 3 {
                (FFT_TILE_ROW << g, 1)
            } else {
                let run = hook.map_or(1 << 6, |h| h.unit.max(1 << 6));
                (run, ((1 << 13) / run).max(1))
            };
            if next.is_empty() {
                next = new_buf(n, align, min_units, &pass);
            } else {
                par::for_each_aligned_chunk_mut(&mut next, align, min_units, pass);
            }
        }
        core::mem::swap(&mut cur, &mut next);
        dsig_field::traffic::pass::<GF2_64>(n, 1, 1);
        trace.lap(format_args!("fft: layers {}..{s}", s - g));
        s -= g;
    }
    cur
}

/// How many of the layers `s - 1, s - 2, ..` (down to `s_lo`) one pass runs: up to six, evenly
/// split, through tiles ([`fft_tile_pass`], with `tiles`: the passes over the whole codeword) when a tile fits the
/// codeword and its rows fit the halves, three when the halves hold a run of
/// [`crate::clmul::additive_fft_group_lanes`] words, else one.
fn fft_layers_in_one_pass(d: usize, s: usize, s_lo: usize, tiles: bool) -> usize {
    let half = 1usize << (d - s);
    let lanes = crate::clmul::additive_fft_group_lanes();
    // Over the whole codeword the layers left go in as few passes as six a pass allows, split
    // evenly (13 layers: 5 + 4 + 4, not 6 + 6 + 1): a pass of one layer still moves the codeword.
    let left = s - s_lo;
    let g = if tiles { left.div_ceil(left.div_ceil(FFT_TILE_LAYERS)) } else { left.min(FFT_TILE_LAYERS) };
    if tiles && g > 3 && half >= FFT_TILE_ROW && FFT_TILE_ROW.is_multiple_of(lanes) && d >= (FFT_TILE_ROW << g).trailing_zeros() as usize {
        g
    } else if half >= lanes {
        g.min(3)
    } else {
        1
    }
}

/// Offsets of a half one tile covers: a tile is `2^g` rows of this many words.
const FFT_TILE_ROW: usize = 1 << 8;
/// Layers of one tile pass.
const FFT_TILE_LAYERS: usize = 6;

/// A pass visits at most six layers in reverse order. Only the first
/// `g` references are used, including for a partial final group.
#[inline]
fn fft_layer_luts(luts: &[[[GF2_64; 256]; 4]], s: usize, g: usize) -> [&[[GF2_64; 256]; 4]; FFT_TILE_LAYERS] {
    let mut layers = [&luts[s - 1]; FFT_TILE_LAYERS];
    for (layer, lut) in layers[..g].iter_mut().zip(luts[s - g..s].iter().rev()) {
        *layer = lut;
    }
    layers
}

/// Layers `s - 1` down to `s - g` (`3 < g <= 6`) of the transform from `src` to `out`, the part of
/// the output at `out_off`, in one pass over memory. A layer with half `h` sends the pair at offset
/// `j` of a block of `2h` words to `2j, 2j + 1`, so the `2^g` outputs `B b + 2^g j + q` (`B = half
/// << g`) depend only on the inputs `B b + j + k half`, `k < 2^g`. A tile is the `FFT_TILE_ROW`
/// offsets `j` from `j0` of one block. Its first three layers read the codeword in place: they are
/// the runs `8 half (2^(g-3) b + u) + 8 j0` of the three-layer pass, `u < 2^(g-3)`, laid side by side
/// in a scratch. The scratch is then the same transform with half `8 FFT_TILE_ROW` and twiddles at
/// offset `8 j0`, and its last `g - 3` layers write the tile's run of `FFT_TILE_ROW << g` outputs at
/// `B b + 2^g j0` ([`crate::clmul::additive_fft_group`] for both steps).
#[allow(clippy::too_many_arguments)]
fn fft_tile_pass(
    src: &[GF2_64],
    out: &mut [GF2_64],
    out_off: usize,
    d: usize,
    s: usize,
    g: usize,
    luts: &[[[GF2_64; 256]; 4]],
    hook: Option<&(dyn Fn(usize, &[GF2_64]) + Sync)>,
) {
    let row = FFT_TILE_ROW;
    let half = 1usize << (d - s);
    let (tile, block) = (row << g, half << g);
    assert!((4..=6).contains(&g), "three layers in place and up to three in the scratch");
    assert!(half >= row && out_off.is_multiple_of(tile) && out.len().is_multiple_of(tile), "whole tiles");
    let layers = fft_layer_luts(luts, s, g);
    let (first, rest) = layers[..g].split_at(3);
    let run = 8 * row;
    let mut scratch = vec![GF2_64::ZERO; tile];
    for (n, dst) in out.chunks_exact_mut(tile).enumerate() {
        let at = out_off + n * tile;
        let (b, j0) = (at / block, (at % block) >> g);
        for (u, part) in scratch.chunks_exact_mut(run).enumerate() {
            crate::clmul::additive_fft_group(src, part, 8 * half * ((b << (g - 3)) + u) + 8 * j0, half, first, 0);
        }
        crate::clmul::additive_fft_group(&scratch, dst, 0, run, rest, 8 * j0);
        if let Some(h) = hook {
            h(at, dst);
        }
    }
}

/// Layers `s - 1` down to `s - g` of the transform from `src` to `out`, the part of the output at
/// `out_off`; `src` starts at a block boundary of layer `s - g`.
/// `hook(out_off, out)` sees the part written, a tile at a time in a tile pass.
#[allow(clippy::too_many_arguments)]
fn fft_pass(
    src: &[GF2_64],
    out: &mut [GF2_64],
    out_off: usize,
    d: usize,
    s: usize,
    g: usize,
    luts: &[[[GF2_64; 256]; 4]],
    hook: Option<&(dyn Fn(usize, &[GF2_64]) + Sync)>,
) {
    let half_bits = d - s;
    let half = 1usize << half_bits;
    let lanes = crate::clmul::additive_fft_group_lanes();
    if g > 3 {
        return fft_tile_pass(src, out, out_off, d, s, g, luts, hook);
    } else if half >= lanes && out.len().is_multiple_of(lanes << g) {
        let layers = fft_layer_luts(luts, s, g);
        crate::clmul::additive_fft_group(src, out, out_off, half, &layers[..g], 0);
    } else {
        assert_eq!(g, 1, "a pass of one layer");
        let pairs: &mut [[GF2_64; 2]] = out.as_chunks_mut::<2>().0;
        let flat: &mut [GF2_64] = pairs.as_flattened_mut();
        crate::clmul::additive_fft_chunk(src, flat, out_off / 2, half_bits, half, half - 1, half << 1, &luts[s - 1]);
    }
    if let Some(h) = hook {
        h(out_off, out);
    }
}

/// Coefficient `x` of `low(Y p)`, `Y` the coordinate of the domain whose novel basis `p` is in and
/// `scales = A_0..A_m` ([`Subspaces::times_y_scales`]): for `x = 2^r y` with `y` odd,
/// `A_r (p[x - 1] + p[x + 2^r - 1])`, and `0` at `x = 0`. (From `Y X_c = sum_(i < t) A_i X_(c with
/// its low i bits cleared) + A_t X_(c + 1)`, `t` the trailing ones of `c`.) The coefficient past
/// the end, `A_m p[2^m - 1]`, is [`times_y_high`].
#[inline(always)]
fn times_y_ext<E: ChallengeField>(p: &[E], x: usize, scales: &[GF2_64]) -> E {
    if x == 0 {
        return E::ZERO;
    }
    let r = x.trailing_zeros() as usize;
    let s = p[x - 1] ^ p[x + (1 << r) - 1];
    if r == 0 { s } else { s.mul_gf64(scales[r]) }
}

/// [`times_y_ext`] of the odd half `p_o[x] = p[2x + 1]` of `p`, read in place.
#[inline(always)]
fn times_y_odd_ext<E: ChallengeField>(p: &[E], x: usize, scales: &[GF2_64]) -> E {
    if x == 0 {
        return E::ZERO;
    }
    let r = x.trailing_zeros() as usize;
    let s = p[2 * x - 1] ^ p[2 * (x + (1 << r) - 1) + 1];
    if r == 0 { s } else { s.mul_gf64(scales[r]) }
}

/// [`times_y_ext`] for `GF2_64` coefficients, of the odd half of `p`, read in place.
#[inline(always)]
fn times_y_odd_gf64(p: &[GF2_64], x: usize, scales: &[GF2_64]) -> GF2_64 {
    if x == 0 {
        return GF2_64::ZERO;
    }
    let r = x.trailing_zeros() as usize;
    let s = p[2 * x - 1] ^ p[2 * (x + (1 << r) - 1) + 1];
    if r == 0 { s } else { s * scales[r] }
}

/// `low(Y p)` in full ([`times_y_ext`] at every coefficient).
pub fn times_y<E: ChallengeField>(p: &[E], scales: &[GF2_64]) -> Vec<E> {
    (0..p.len()).map(|x| times_y_ext(p, x, scales)).collect()
}

/// The coefficient of `Y p` past the end, `A_m p[2^m - 1]`.
pub fn times_y_high<E: ChallengeField>(p: &[E], scales: &[GF2_64]) -> E {
    p[p.len() - 1].mul_gf64(scales[p.len().trailing_zeros() as usize])
}

/// A codeword the affine fold reads: the committed `GF2_64` code (the tests' reference for
/// [`encode_stage`], which the opening builds stage 1 with), or a folded `E` code.
#[derive(Clone, Copy)]
enum Code<'a, E> {
    #[cfg(test)]
    Base(&'a [GF2_64]),
    Ext(&'a [E]),
}

/// `steps.len() = k` affine folds of a step-`first` codeword, fold `t` at `steps[t] = (alpha,
/// beta)`. The fold of a step-`step` codeword takes each pair `(lo, hi)` at the points `(x, x + 1)`,
/// `x = tw^(step)(j)`, to the value at the next step's point `Y_j` ([`Subspaces::point`]) of
/// `A + (alpha + beta Y) B`, `B = lo + hi`, `A = lo + x B`: `lo + (x + alpha + beta Y_j)(lo + hi)`
/// ([`fold_pair`]; from a `GF2_64` code, the product with the `GF2_64` difference). Output symbol
/// `o` depends only on the fiber of `2^k` input symbols at `o 2^k`, so each fiber is folded all the
/// way in cache: the intermediate codewords are never written to memory.
///
/// The factor `x + alpha + beta Y_j` of a fold is affine over `GF(2)` in the bits of `j`, because
/// [`Subspaces::twiddle`] and [`Subspaces::point`] are: it is its value at `j = 0` plus, for each
/// set bit `i` of `j`, its change at `j = 2^i`. A [`FiberFold`] sums those per fiber, so the fold
/// costs one product per pair and none per factor.
fn fold_code<E: ChallengeField>(code: Code<'_, E>, first: usize, steps: &[(E, E)], subs: &Subspaces) -> Vec<E> {
    let k = steps.len();
    let n = match code {
        #[cfg(test)]
        Code::Base(c) => c.len(),
        Code::Ext(c) => c.len(),
    };
    assert!(k >= 1 && n.is_power_of_two() && n >> k >= 1, "whole fibers of 2^k symbols of a power-of-two code");
    let in_bytes = match code {
        #[cfg(test)]
        Code::Base(c) => core::mem::size_of_val(c),
        Code::Ext(c) => core::mem::size_of_val(c),
    };
    dsig_field::traffic::stream(in_bytes, (n >> k) * core::mem::size_of::<E>());
    let factors: Vec<(E, Vec<E>)> = steps
        .iter()
        .enumerate()
        .map(|(t, &(alpha, beta))| {
            let factor = |j: usize| E::from_gf64(subs.twiddle(first + t, j)) ^ alpha ^ beta.mul_gf64(subs.point(first + t + 1, j));
            let at_zero = factor(0);
            (at_zero, (0..n.trailing_zeros() as usize - 1 - t).map(|i| factor(1 << i) ^ at_zero).collect())
        })
        .collect();
    let plan = FiberFold::new(&factors);
    par::fill_vec(n >> k, E::ZERO, ((1 << 13) >> k).max(1), |off, out| {
        let fibers = off << k..(off + out.len()) << k;
        match code {
            #[cfg(test)]
            Code::Base(c) => crate::ext::fold_fibers_gf64(&plan, off, &c[fibers], out),
            Code::Ext(c) => fold_fibers(&plan, off, &c[fibers], out),
        }
    })
}

/// The affine fold of one pair, as the verifier folds an opened fiber: `lo + (x + alpha + beta y)(lo + hi)`.
#[inline(always)]
pub fn fold_pair<E: ChallengeField>(lo: E, hi: E, x: GF2_64, y: GF2_64, alpha: E, beta: E) -> E {
    lo ^ ((E::from_gf64(x) ^ alpha ^ beta.mul_gf64(y)) * (lo ^ hi))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinCommitment {
    pub root: BinDigest,
}

/// An accelerator's committed table opened at the challenge field `E`: its
/// [`first_stage::StageCoeffs`] are the passes over its committed words that an opening of several
/// tables ([`forest`]) reads, and [`Self::open_after_bind`] the whole opening.
pub trait AcceleratedOpening<E: ChallengeField>: first_stage::StageCoeffs<E> {
    /// Complete the opening after statement binding has already been absorbed into `t`.
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn open_after_bind(
        &self,
        params: &BinPcsParams,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        canopy_depth: Option<usize>,
        t: &mut BinTranscript,
        apply_pow: &mut dyn FnMut(&mut BinTranscript, u32) -> Result<(u64, Vec<u8>), BinPcsError>,
    ) -> Result<(BinPcsProof<E>, Vec<u8>, Vec<Vec<BinDigest>>, OpeningCoins<E>), BinPcsError>;
}

/// Device-resident prover state created by a [`BinPcsAccelerator`], kept opaque to `dsig-binfield`
/// so VRAM buffers and Merkle heaps never bounce over PCIe between `commit` and `open`. The
/// commitment is over `GF(2^64)` and opens at either challenge field
/// ([`ChallengeField::accelerated`] picks the one an opening runs at).
pub trait AcceleratedBinProverState: AcceleratedOpening<BinExt> + AcceleratedOpening<BinExt192> {
    /// The `2^min(depth, height_0)` depth-`depth` Merkle canopy nodes for stage 0.
    fn stage0_canopy(&self, depth: usize) -> Vec<BinDigest>;

    /// Stage 0's opening at the fiber indices `queries` (sorted, distinct): their `GF2_64` fibers
    /// and the tree's siblings.
    fn open_stage0(&self, queries: &[usize]) -> TreeOpening;
}

/// Explicit hardware accelerator for [`commit`] and [`open`] (no silent CPU fallback when active).
pub trait BinPcsAccelerator {
    /// Commit `bit_words` (`1 << params.word_vars` words) on the accelerator.
    fn commit(
        &self,
        params: &BinPcsParams,
        bit_words: &[u64],
    ) -> (BinCommitment, Box<dyn AcceleratedBinProverState>);

    /// Optional hardware-accelerated exact `GF(2^64)` matrix rank on the first `n` columns of a
    /// flat row-major `rows x cols` matrix (row `r` at `data[r * cols..(r + 1) * cols]`).
    fn forward_rank_gf64(&self, _data: &[GF2_64], _rows: usize, _cols: usize, _n: usize) -> Option<usize> {
        None
    }
}

pub(super) fn try_accel_forward_rank_gf64(data: &[GF2_64], rows: usize, cols: usize, n: usize) -> Option<usize> {
    let accel = ACTIVE_BINPCS_ACCEL.with(|slot| slot.borrow().clone())?;
    accel.forward_rank_gf64(data, rows, cols, n)
}

thread_local! {
    static ACTIVE_BINPCS_ACCEL: core::cell::RefCell<Option<std::rc::Rc<dyn BinPcsAccelerator>>> =
        const { core::cell::RefCell::new(None) };
    static ACTIVE_ACCEL_STATES: core::cell::RefCell<Vec<Option<Box<dyn AcceleratedBinProverState>>>> =
        const { core::cell::RefCell::new(Vec::new()) };
}

/// Thread-checked `Send + Sync` handle to a thread-local [`AcceleratedBinProverState`], keeping
/// [`BinProverState`] `Send + Sync` (for `par::join` callers) without `unsafe` or forcing single-thread
/// GPU device handles to implement `Send`.
struct AccelStateHandle {
    owner: std::thread::ThreadId,
    slot: usize,
}

impl AccelStateHandle {
    fn insert(state: Box<dyn AcceleratedBinProverState>) -> Self {
        let owner = std::thread::current().id();
        let slot = ACTIVE_ACCEL_STATES.with(|states| {
            let mut tbl = states.borrow_mut();
            if let Some(free_idx) = tbl.iter().position(|entry| entry.is_none()) {
                tbl[free_idx] = Some(state);
                free_idx
            } else {
                let idx = tbl.len();
                tbl.push(Some(state));
                idx
            }
        });
        Self { owner, slot }
    }

    fn with<R>(&self, f: impl FnOnce(&dyn AcceleratedBinProverState) -> R) -> R {
        assert_eq!(
            std::thread::current().id(),
            self.owner,
            "AcceleratedBinProverState accessed from a different thread than the accelerator thread that committed it"
        );
        // Temporarily take the entry so nested accelerator calls on the same thread cannot double-borrow `ACTIVE_ACCEL_STATES`.
        let state = ACTIVE_ACCEL_STATES.with(|states| {
            states.borrow_mut()[self.slot]
                .take()
                .expect("AcceleratedBinProverState slot live")
        });
        struct Restore {
            slot: usize,
            state: Option<Box<dyn AcceleratedBinProverState>>,
        }
        impl Drop for Restore {
            fn drop(&mut self) {
                if let Some(s) = self.state.take() {
                    ACTIVE_ACCEL_STATES.with(|states| {
                        states.borrow_mut()[self.slot] = Some(s);
                    });
                }
            }
        }
        let guard = Restore { slot: self.slot, state: Some(state) };
        f(guard.state.as_deref().unwrap())
    }
}

impl Drop for AccelStateHandle {
    fn drop(&mut self) {
        if std::thread::current().id() == self.owner {
            let _ = ACTIVE_ACCEL_STATES.with(|states| {
                let mut tbl = states.borrow_mut();
                if self.slot < tbl.len() {
                    tbl[self.slot].take()
                } else {
                    None
                }
            });
        }
    }
}

/// Run `f` with `accel` attached as the thread-local [`BinPcsAccelerator`] for [`commit`] (and
/// therefore `UniformPlan::commit`, `SlabProver::commit`, and `ZkSlabProver::commit*`).
///
/// There is no silent CPU fallback: while inside this scope, every `BinPcs` commitment and its
/// subsequent opening runs on `accel`.
pub fn with_binpcs_accelerator<R>(accel: std::rc::Rc<dyn BinPcsAccelerator>, f: impl FnOnce() -> R) -> R {
    struct Guard(Option<std::rc::Rc<dyn BinPcsAccelerator>>);
    impl Drop for Guard {
        fn drop(&mut self) {
            let prev = self.0.take();
            ACTIVE_BINPCS_ACCEL.with(|slot| *slot.borrow_mut() = prev);
        }
    }
    let prev = ACTIVE_BINPCS_ACCEL.with(|slot| slot.borrow_mut().replace(accel));
    let _guard = Guard(prev);
    f()
}

/// Attach `accel` to this thread, or none, and return the one that was attached: for a caller that cannot hold a closure
/// open, as [`with_binpcs_accelerator`] does, and puts the old one back itself.
pub fn replace_binpcs_accelerator(accel: Option<std::rc::Rc<dyn BinPcsAccelerator>>) -> Option<std::rc::Rc<dyn BinPcsAccelerator>> {
    ACTIVE_BINPCS_ACCEL.with(|slot| core::mem::replace(&mut *slot.borrow_mut(), accel))
}

pub struct BinProverState {
    params: BinPcsParams,
    commitment: BinCommitment,
    /// The committed polynomial's novel-basis (= multilinear monomial) coefficients (empty when
    /// set aside or when `accel` holds a device-resident prover state).
    coeffs: Buf<GF2_64>,
    /// The code in one piece, up to [`WHOLE_CODE_BITS`]; else empty.
    code0: Buf<GF2_64>,
    /// A longer code's parts ([`PartEncoder`]), up to [`KEPT_CODE_BITS`]; a code past them is not
    /// kept ([`BinProverState::fibers`] evaluates the fibers it is asked for).
    code_parts: Vec<Buf<GF2_64>>,
    /// Complete on the CPU except for streamed commitments, where the
    /// leaf count encodes the retained height. A device owns its own tree.
    tree0: Option<BinMerkleTree>,
    accel: Option<AccelStateHandle>,
}

impl BinProverState {
    /// Wrap an explicit device-resident [`AcceleratedBinProverState`] as a [`BinProverState`].
    pub fn from_accelerated(
        params: BinPcsParams,
        commitment: BinCommitment,
        accel: Box<dyn AcceleratedBinProverState>,
    ) -> Self {
        Self {
            params,
            commitment,
            coeffs: Buf::empty(),
            code0: Buf::empty(),
            code_parts: Vec::new(),
            tree0: None,
            accel: Some(AccelStateHandle::insert(accel)),
        }
    }

    pub fn commitment(&self) -> &BinCommitment {
        &self.commitment
    }

    /// Between the commitment and the opening of a table whose code is not kept, give the
    /// coefficients back too; nothing for a smaller table or a device's. The caller makes the
    /// committed words again for the opening ([`Self::restore`]).
    pub fn set_aside(&mut self) {
        if self.accel.is_none() && self.code0.is_empty() && self.code_parts.is_empty() {
            self.coeffs = Buf::empty();
        }
    }

    /// Whether [`Self::set_aside`] gave the coefficients back.
    pub fn is_aside(&self) -> bool {
        self.accel.is_none() && self.coeffs.is_empty()
    }

    /// Take the committed words again, in code order. Other words than the committed ones make an
    /// opening its verifier refuses.
    pub fn restore(&mut self, mut words: Buf<GF2_64>) {
        assert!(self.is_aside() && words.len() == 1 << self.params.word_vars, "the words of a table set aside");
        mobius_gf64(&mut words);
        self.coeffs = words;
    }

    /// Stage 0's opening at the fiber indices `queries` (sorted, distinct).
    pub(crate) fn open_stage0<E: ChallengeField>(&self, queries: &[usize]) -> TreeOpening<E> {
        if let Some(accel) = &self.accel {
            // Stage 0 opens `GF(2^64)` fibers only, the same at every field.
            let o = accel.with(|a| a.open_stage0(queries));
            return TreeOpening { base_fibers: o.base_fibers, ext_fibers: Vec::new(), siblings: o.siblings };
        }
        let tree = self.tree0.as_ref().expect("CPU tree0 present");
        let height = self.params.word_vars + self.params.log_inv_rate - self.params.fold_schedule[0];
        if tree.num_leaves() < 1 << height {
            return streamed::merged::opening(self, tree, queries);
        }
        debug_assert_eq!(tree.num_leaves(), 1 << height, "full stage-zero tree");
        TreeOpening { base_fibers: self.fibers(queries), ext_fibers: Vec::new(), siblings: tree.open(queries) }
    }

    /// The code's fibers at the indices `queries`, in their order (any order, repeats kept): read
    /// off the code where it was kept, else each evaluated alone ([`encode_fibers`]).
    fn fibers(&self, queries: &[usize]) -> Vec<GF2_64> {
        let f0 = 1usize << self.params.fold_schedule[0];
        let mut out = vec![GF2_64::ZERO; queries.len() * f0];
        let mut read = |first: usize, code: &[GF2_64]| {
            for (dst, &q) in out.chunks_exact_mut(f0).zip(queries) {
                if let Some(at) = (q * f0).checked_sub(first).filter(|&at| at < code.len()) {
                    dst.copy_from_slice(&code[at..at + f0]);
                }
            }
        };
        if !self.code0.is_empty() {
            read(0, &self.code0);
        } else if !self.code_parts.is_empty() {
            self.code_parts.iter().enumerate().for_each(|(i, part)| read(i * part.len(), part));
        } else {
            encode_fibers(&self.params, &self.coeffs, queries, &mut out, self.params.fold_schedule[0]);
        }
        out
    }

    /// The `2^min(depth, height_0)` depth-`depth` Merkle canopy nodes for stage 0.
    pub fn stage0_canopy(&self, depth: usize) -> Vec<BinDigest> {
        if let Some(accel) = &self.accel {
            accel.with(|a| a.stage0_canopy(depth))
        } else {
            streamed::canopy(self, self.tree0.as_ref().expect("CPU tree0 present"), depth)
        }
    }
}

/// A committed table's words where its state keeps them: the slice, or the accelerator's device.
impl<E: ChallengeField> first_stage::StageCoeffs<E> for BinProverState {
    fn words(&self) -> usize {
        1usize << self.params.word_vars
    }

    fn banks(&self, hi: &StreamingEq<E>, k: usize) -> Vec<[E; 64]> {
        match &self.accel {
            Some(accel) => accel.with(|a| E::accelerated(a).banks(hi, k)),
            None => self.coeffs[..].banks(hi, k),
        }
    }

    fn banks_many(&self, his: &[&StreamingEq<E>], k: usize) -> Vec<Vec<[E; 64]>> {
        match &self.accel {
            Some(accel) => accel.with(|a| E::accelerated(a).banks_many(his, k)),
            None => self.coeffs[..].banks_many(his, k),
        }
    }

    fn block_dots(&self, row: &[E], from: usize, k: usize) -> Vec<E> {
        match &self.accel {
            Some(accel) => accel.with(|a| E::accelerated(a).block_dots(row, from, k)),
            None => self.coeffs[..].block_dots(row, from, k),
        }
    }

    fn gather_blocks(&self, mask_hi: usize, k: usize) -> Vec<GF2_64> {
        match &self.accel {
            Some(accel) => accel.with(|a| E::accelerated(a).gather_blocks(mask_hi, k)),
            None => <[GF2_64] as first_stage::StageCoeffs<E>>::gather_blocks(&self.coeffs[..], mask_hi, k),
        }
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
    pub fn of<E: ChallengeField>(params: &BinPcsParams, proof: &BinPcsProof<E>) -> Vec<Self> {
        let mut out: Vec<Self> = Vec::with_capacity(proof.openings.len());
        for (op, &k) in proof.openings.iter().zip(&params.fold_schedule) {
            let elided = out.last().map_or(0, |prev| prev.fibers);
            out.push(Self { fibers: (op.base_fibers.len() + op.ext_fibers.len() + elided) >> k, siblings: op.siblings.len() });
        }
        out
    }

    /// The counts of each stage when the stage-0 fiber indices `sampled` (with repeats, in any
    /// order) are queried: in [`OpeningEncoding::Merged`], the opening's own sort, dedup and shift
    /// per stage, and the siblings [`BinMerkleTree::open`] sends; in
    /// [`OpeningEncoding::CanopyPaths`], `sampled.len()` fibers and `sampled.len() * (h - c)` path
    /// siblings per stage.
    pub fn of_queries(params: &BinPcsParams, sampled: &[usize]) -> Vec<Self> {
        if params.encoding == OpeningEncoding::CanopyPaths {
            return params
                .stage_leaf_bits()
                .into_iter()
                .map(|h| {
                    let c = params.canopy_depth(h);
                    Self { fibers: sampled.len(), siblings: sampled.len() * (h - c) }
                })
                .collect();
        }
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeOpening<E = BinExt> {
    pub base_fibers: Vec<GF2_64>,
    pub ext_fibers: Vec<E>,
    pub siblings: Vec<BinDigest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinPcsProof<E = BinExt> {
    /// Per claim, the 64 Ring-Switching lane evaluations `s_u = m~(u, z_hi)`.
    pub lane_evals: Vec<[E; 64]>,
    /// `(c0, c2)` per round of the `word_vars`-round sum-check `sum_y P(y) W(y) = sigma`, whose first
    /// `word_vars - final_vars` rounds fold the code.
    pub sumcheck: Vec<[E; 2]>,
    /// `(e0, e1)` per fold round: the weight's inner products with `low(Y p_o)`, the part of the
    /// folded polynomial `beta` multiplies.
    pub fold_terms: Vec<[E; 2]>,
    pub inner_roots: Vec<BinDigest>,
    /// The final polynomial: its `2^final_vars` low novel-basis (= multilinear monomial)
    /// coefficients, then its high coefficient.
    pub final_coeffs: Vec<E>,
    /// Per stage, the opened fibers and their Merkle siblings; a fiber of stage `i > 0` without the
    /// symbols the verifier folds from stage `i - 1`.
    pub openings: Vec<TreeOpening<E>>,
    /// Pre-query PoW grinding nonce (`0` when `params.pow_bits == 0` or external consensus PoW is used).
    pub pow_nonce: u64,
    /// In the canopy-path encoding, per stage the `2^c` canopy nodes left to right; empty in the
    /// merged encoding.
    pub canopies: Vec<Vec<BinDigest>>,
    /// The width of every digest above ([`BinPcsParams::digest_width`]); the wire carries `w`
    /// bytes a digest and not the width, which the parameters' descriptor binds.
    pub digest_width: DigestWidth,
}

impl<E: ChallengeField> BinPcsProof<E> {
    /// Every digest of the proof is zero past [`Self::digest_width`], as the wire reads them.
    pub fn digests_hold_width(&self) -> bool {
        let w = self.digest_width;
        self.inner_roots.iter().all(|d| w.holds(d))
            && self.openings.iter().all(|o| o.siblings.iter().all(|d| w.holds(d)))
            && self.canopies.iter().all(|c| c.iter().all(|d| w.holds(d)))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.lane_evals.len());
        self.lane_evals.iter().for_each(|s| w.exts(s));
        w.count(self.sumcheck.len());
        self.sumcheck.iter().for_each(|c| w.exts(c));
        w.count(self.fold_terms.len());
        self.fold_terms.iter().for_each(|e| w.exts(e));
        w.count(self.inner_roots.len());
        w.digests_at(self.digest_width, &self.inner_roots);
        w.count(self.final_coeffs.len());
        w.exts(&self.final_coeffs);
        w.count(self.openings.len());
        for op in &self.openings {
            w.count(op.base_fibers.len());
            w.gf64s(&op.base_fibers);
            w.count(op.ext_fibers.len());
            w.exts(&op.ext_fibers);
            w.count(op.siblings.len());
            w.digests_at(self.digest_width, &op.siblings);
        }
        w.word(self.pow_nonce);
        w.count(self.canopies.len());
        for canopy in &self.canopies {
            w.count(canopy.len());
            w.digests_at(self.digest_width, canopy);
        }
        w.finish()
    }

    /// Every vector must fit both its protocol limit and its remaining wire footprint; digests are
    /// `digest_width` bytes ([`BinPcsParams::digest_width`]).
    pub fn from_bytes(bytes: &[u8], digest_width: DigestWidth) -> Option<Self> {
        let db = digest_width.bytes();
        let mut r = Reader::new(bytes);
        let pairs = |r: &mut Reader<'_>, n: usize| -> Option<Vec<[E; 2]>> {
            (0..n).map(|_| Some([r.field()?, r.field()?])).collect()
        };
        let k_claims = r.count_within(1024, 64 * E::BYTES)?;
        let lane_evals = (0..k_claims)
            .map(|_| r.fields(64).map(|v| <[E; 64]>::try_from(v).expect("64 elements")))
            .collect::<Option<Vec<_>>>()?;
        let n_rounds = r.count_within(64, 2 * E::BYTES)?;
        let sumcheck = pairs(&mut r, n_rounds)?;
        let n_fold = r.count_within(64, 2 * E::BYTES)?;
        let fold_terms = pairs(&mut r, n_fold)?;
        let n_roots = r.count_within(64, db)?;
        let inner_roots = r.digests_at(digest_width, n_roots)?;
        let n_final = r.count_within(4097, E::BYTES)?;
        let final_coeffs = r.fields(n_final)?;
        let n_open = r.count_within(64, 3 * COUNT_BYTES)?;
        let mut openings = Vec::with_capacity(n_open);
        for _ in 0..n_open {
            let nb = r.count_within(1 << 20, 8)?;
            let base_fibers = r.gf64s(nb)?;
            let ne = r.count_within(1 << 20, E::BYTES)?;
            let ext_fibers = r.fields(ne)?;
            let ns = r.count_within(1 << 20, db)?;
            let siblings = r.digests_at(digest_width, ns)?;
            openings.push(TreeOpening { base_fibers, ext_fibers, siblings });
        }
        let pow_nonce = r.word()?;
        let n_can = r.count_within(64, COUNT_BYTES + db)?;
        let mut canopies = Vec::with_capacity(n_can);
        for _ in 0..n_can {
            let n = r.count_within(1 << 20, db)?;
            if n == 0 {
                return None;
            }
            canopies.push(r.digests_at(digest_width, n)?);
        }
        r.finish()?;
        Some(Self { lane_evals, sumcheck, fold_terms, inner_roots, final_coeffs, openings, pow_nonce, canopies, digest_width })
    }
}

/// Commit a packed bit-table (`words.len() == 1 << (bit_vars - 6)`) explicitly on `accel`.
pub fn commit_with_accelerator(
    accel: &dyn BinPcsAccelerator,
    params: &BinPcsParams,
    bit_words: &[u64],
) -> (BinCommitment, BinProverState) {
    assert_eq!(bit_words.len(), 1 << params.word_vars, "packed bit word count");
    let (commitment, state) = accel.commit(params, bit_words);
    (commitment.clone(), BinProverState::from_accelerated(params.clone(), commitment, state))
}

/// The committed polynomial's novel-basis (= multilinear monomial) coefficients, the Möbius
/// transform of the words, and its code: the additive transform ([`additive_fft`]) of the
/// coefficients in bit-reversed order on the `2^d0`-point domain.
///
/// In three passes over memory where the codeword has `2^17` words or more (two tile chains,
/// [`tile::run`], then the transform's passes outside its cache blocks, [`fft_passes`]): with
/// `2^c` words a cache block of the transform and `L = d0 - c`, a block of outputs reads the
/// `2^(m - L)` coefficients whose low `L` index bits are one value, in bit-reversed order. The
/// Möbius transform acts on each index bit alike, so its layers split at bit `L`:
/// 1. per `2^L` consecutive words: the layers of the low `L` bits, stored as coefficients;
/// 2. per eight values `p` of the low bits (one cache line of each of the `2^(m - L)` rows): the
///    layers of the high bits, stored as the final coefficients, and for each `p` the transform's
///    cache block `bit_reverse(p, L)` from that column read in bit-reversed order.
///
/// The coefficients are never bit-reversed in memory and the codeword's first pass is the
/// second chain. Both tables come from the arena ([`arena`]). Smaller shapes run the composition.
///
/// For codes of at most `2^`[`WHOLE_CODE_BITS`] words; [`commit_by_parts`] commits the longer ones.
fn commit_tables(params: &BinPcsParams, words: &[u64]) -> (Buf<GF2_64>, Buf<GF2_64>, BinMerkleTree) {
    let f0 = 1usize << params.fold_schedule[0];
    let m = params.word_vars;
    let d = m + params.log_inv_rate;
    let subs = params.subspaces(m);
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();
    let c = d.min(FFT_CACHE_BITS);
    let low = d - c;
    let tiled_shape = (11..=14).contains(&m) && d >= m + 4 && d <= 32;
    if d < 17 || low < 3 || low > m || tiled_shape {
        let mut coeffs = arena::map(words.len(), 1 << 14, |i| GF2_64(words[i]));
        mobius_gf64(&mut coeffs);
        let code0 = arena::copied(&additive_fft_luts(&bit_reversed(&coeffs), d, &luts, 0));
        let tree0 = params.merkle_hash().tree_of_gf64_fibers(0, &code0, f0);
        return (coeffs, code0, tree0);
    }
    let mut trace = PhaseTrace::start();
    let (rows, row) = (1usize << (m - low), 1usize << low);
    let word = core::mem::size_of::<GF2_64>();

    // SAFETY: the first chain writes every coefficient before anything reads it.
    let mut coeffs: Buf<GF2_64> = unsafe { arena::uninit(1 << m) };
    {
        let out = tile::Out::new(&mut coeffs);
        let load = tile::step("words", row * word, 0, |t, x: &mut Vec<GF2_64>| {
            for (v, &w) in x.iter_mut().zip(&words[t * row..(t + 1) * row]) {
                *v = GF2_64(w);
            }
        });
        let moebius = tile::step("Moebius layers of the low bits", 0, 0, |_, x: &mut Vec<GF2_64>| mobius_layers(x, 1));
        // SAFETY: tile `t` alone holds the row `t`.
        let store = tile::step("store", 0, row * word, |t, x: &mut Vec<GF2_64>| unsafe { out.range(t * row, row) }.copy_from_slice(x));
        tile::run(rows, 1, || vec![GF2_64::ZERO; row], &[&load, &moebius, &store]);
    }
    trace.lap(format_args!("commit: words to coefficients, Moebius layers of the low {low} bits"));

    // SAFETY: the second chain writes every block of the codeword before anything reads it.
    let mut code0: Buf<GF2_64> = unsafe { arena::uninit(1 << d) };
    cache_blocks(Columns::Transform(&mut coeffs), &mut code0, m, &luts);
    trace.lap(format_args!("commit: Moebius layers of the high {} bits, bit reversal, transform layers {low}..{m} in cache", m - low));
    // The tree's leaves are hashed as the transform's last pass writes each part of the code.
    let hash = params.merkle_hash();
    let leaves = 1usize << (d - params.fold_schedule[0]);
    let mut nodes = par::fill_vec(2 * leaves, [0u8; BIN_DIGEST_BYTES], 1 << 12, |_, _| {});
    let parts = dsig_field::laps::Parts::<1>::new(trace_enabled());
    let code0 = {
        let leaf_out = tile::Out::new(&mut nodes[leaves..]);
        let hash_part = |off: usize, part: &[GF2_64]| {
            assert!(off.is_multiple_of(f0) && part.len().is_multiple_of(f0), "whole fibers");
            // SAFETY: the parts of the last pass are disjoint, and so are their leaves.
            let out = unsafe { leaf_out.range(off / f0, part.len() / f0) };
            parts.of(0, || hash.hash_leaves_gf64_at(0, off / f0, part, f0, out));
        };
        fft_passes(code0, d, low, 0, &luts, Some(CodeHook { unit: f0, see: &hash_part }), |n, align, min_units, pass| {
            // SAFETY: the pass writes every word of each chunk it is given, and the chunks tile `0..n`.
            let mut next: Buf<GF2_64> = unsafe { arena::uninit(n) };
            par::for_each_aligned_chunk_mut(&mut next, align, min_units, pass);
            next
        })
    };
    dsig_field::traffic::stream(0, 2 * leaves * hash.digest_bytes());
    parts.say("pcs", ["commit: leaves, hashed in the transform's last pass"]);
    trace.lap(format_args!("commit: transform layers 0..{low} and the leaves"));
    let tree0 = hash.tree_of_leaves(0, nodes);
    trace.lap(format_args!("commit: the tree over the leaves"));
    (coeffs, code0, tree0)
}

/// The coefficients [`cache_blocks`] reads by columns.
enum Columns<'a> {
    /// Before their Moebius layers of the high bits, which the pass runs and stores.
    Transform(&'a mut [GF2_64]),
    /// Finished, and folded over their high bits: coefficient `i < 2^m` is
    /// `sum_k weights[k] coeffs[(k << m) | i]`, `weights[0] = 1`.
    Folded { coeffs: &'a [GF2_64], weights: &'a [GF2_64] },
}

/// The transform's layers inside its cache blocks, for the `2^m` coefficients of `columns` on the
/// `code.len()`-point domain of `luts`: eight columns a tile, as [`commit_tables`] describes. Writes
/// every word of `code`.
fn cache_blocks(columns: Columns<'_>, code: &mut [GF2_64], m: usize, luts: &[[[GF2_64; 256]; 4]]) {
    struct Scratch {
        /// The tile's eight columns, row-major: `cols[8 h + u]` is coefficient `(h << L) | (8 t + u)`.
        cols: Vec<GF2_64>,
        /// The columns of one summand of a fold.
        part: Vec<GF2_64>,
        /// The tile's columns one after another, each in bit-reversed order.
        rev: Vec<GF2_64>,
        a: Vec<GF2_64>,
        b: Vec<GF2_64>,
    }
    let d = code.len().trailing_zeros() as usize;
    let (c, low) = (FFT_CACHE_BITS, d - FFT_CACHE_BITS);
    let (rows, row) = (1usize << (m - low), 1usize << low);
    let word = core::mem::size_of::<GF2_64>();
    let line = 8 * word;
    let (out, done, weights) = match columns {
        Columns::Transform(coeffs) => (Some(tile::Out::new(coeffs)), &[][..], &[GF2_64::ONE][..]),
        Columns::Folded { coeffs, weights } => (None, coeffs, weights),
    };
    assert!(weights[0] == GF2_64::ONE && (out.is_some() || done.len() == weights.len() << m), "the first summand as it is");
    // SAFETY (all four steps): tile `t` alone reads and writes the words `8 t .. 8 t + 8` of
    // every row of the coefficients, and the cache blocks `bit_reverse(8 t + u, L)` of the code.
    let eight = |k: usize, h: usize, t: usize| -> &[GF2_64] {
        let at = (k << m) | (h << low) | (8 * t);
        match &out {
            Some(co) => unsafe { co.range(at, 8) },
            None => &done[at..at + 8],
        }
    };
    let cw = tile::Out::new(code);
    let gather = tile::step("gather eight columns", weights.len() * rows * line, 0, |t, s: &mut Scratch| {
        // The rows are a page or more apart, where no hardware prefetcher follows.
        const AHEAD: usize = 24;
        for (k, &weight) in weights.iter().enumerate() {
            let cols = if k == 0 { &mut s.cols } else { &mut s.part };
            for (h, dst) in cols.chunks_exact_mut(8).enumerate() {
                if h + AHEAD < rows {
                    tile::prefetch(eight(k, h + AHEAD, t).as_ptr());
                }
                dst.copy_from_slice(eight(k, h, t));
            }
            if k > 0 {
                crate::clmul::gf64_mul_add_slice(&mut s.cols, &s.part, weight);
            }
        }
    });
    let moebius = tile::step("Moebius layers of the high bits", 0, 0, |_, s: &mut Scratch| mobius_layers(&mut s.cols, 8));
    let store = tile::step("store", 0, rows * line, |t, s: &mut Scratch| {
        let co = out.as_ref().expect("coefficients to store");
        for (h, src) in s.cols.chunks_exact(8).enumerate() {
            tile::stream_copy(unsafe { co.range((h << low) | (8 * t), 8) }, src);
        }
        tile::stream_fence();
    });
    let from: Vec<u32> = (0..rows).map(|q| bit_reverse(q, m - low) as u32).collect();
    let encode = tile::step("bit reversal and the transform's cache blocks", 0, 8 * (word << c), |t, s: &mut Scratch| {
        // All eight columns in one walk: a line of `cols` is a row of all of them, and the rows are read once.
        for (q, lines) in from.chunks(8).enumerate() {
            let mut part = [[GF2_64::ZERO; 8]; 8];
            for (j, &h) in lines.iter().enumerate() {
                let line: &[GF2_64; 8] = s.cols[8 * h as usize..][..8].try_into().expect("a line");
                for u in 0..8 {
                    part[u][j] = line[u];
                }
            }
            for (rev, part) in s.rev.chunks_exact_mut(rows).zip(&part) {
                rev[8 * q..][..lines.len()].copy_from_slice(&part[..lines.len()]);
            }
        }
        for (u, rev) in s.rev.chunks_exact(rows).enumerate() {
            fft_cache_block(rev, 0, d, m, low, luts, &mut s.a, &mut s.b);
            tile::stream_copy(unsafe { cw.range(bit_reverse(8 * t + u, low) << c, 1 << c) }, &s.a);
        }
        tile::stream_fence();
    });
    let scratch = || Scratch {
        cols: vec![GF2_64::ZERO; 8 * rows],
        part: vec![GF2_64::ZERO; if weights.len() > 1 { 8 * rows } else { 0 }],
        rev: vec![GF2_64::ZERO; 8 * rows],
        a: vec![GF2_64::ZERO; 1 << c],
        b: vec![GF2_64::ZERO; 1 << c],
    };
    let transform: [&dyn tile::Kernel<Scratch>; 4] = [&gather, &moebius, &store, &encode];
    let as_they_are: [&dyn tile::Kernel<Scratch>; 2] = [&gather, &encode];
    tile::run(row / 8, 1, scratch, if out.is_some() { &transform } else { &as_they_are });
}

/// `log2` of the longest code (words) encoded in one piece (`512 MiB`). A longer one is encoded and
/// hashed a part at a time ([`PartEncoder`]): the transform needs two buffers of what it encodes.
const WHOLE_CODE_BITS: usize = 26;
/// `log2` of the longest code a prover state keeps between the commitment and the opening (`2 GiB`).
/// A longer one is encoded again for the queries: the coefficients are kept, and [`encode_fibers`] evaluates the fibers asked for.
const KEPT_CODE_BITS: usize = 28;
/// `log2` of the longest part of a code encoded at once (`1 GiB`).
const CODE_PART_BITS: usize = 27;
/// `log2` of the longest part that is more than one coset of the coefficients' size (`512 MiB`), and of how many cosets it is at most: the
/// halves of the transform's first layers are that many words, and those shorter than a vector go one layer a pass. On one core of a
/// Ryzen AI 9 HX 370, `2^21` words at rate `2^-6` in parts of `2^21` took 1.26 times a word what a code in one piece takes.
const COSETS_PART_BITS: usize = 26;
const PART_COSET_BITS: usize = 3;

/// The encoder of a code a part at a time: part `i` is the code's indices `i << p .. (i + 1) << p`, a
/// coset of the subspace of the low `2^p`. There the high `m - p` factors of the novel basis, if any, are
/// constants, so the `2^m` coefficients fold to `2^p`, and the transform of size `2^p` evaluates
/// those with each layer's twiddles moved by a constant.
struct PartEncoder {
    m: usize,
    p: usize,
    subs: Subspaces,
    luts: Vec<[[GF2_64; 256]; 4]>,
}

// Layer s uses index idx >> (s + 1), with the part number above its low
// p - s - 1 bits. The first byte table carries the entire affine offset.
// Entry zero gives its current value, even after a previous part or a repeat.
fn set_fft_part(subs: &Subspaces, step: usize, luts: &mut [[[GF2_64; 256]; 4]], p: usize, part: usize) {
    for (s, lut) in luts.iter_mut().enumerate() {
        let delta = subs.twiddle(step + s, part << (p - s - 1)) ^ lut[0][0];
        if delta != GF2_64::ZERO {
            lut[0].iter_mut().for_each(|x| *x ^= delta);
        }
    }
}

impl PartEncoder {
    fn new(params: &BinPcsParams) -> Self {
        let m = params.word_vars;
        let cosets = (m + params.log_inv_rate.min(PART_COSET_BITS)).min(COSETS_PART_BITS);
        Self::with_parts(params, m.min(CODE_PART_BITS).max(cosets))
    }

    /// Parts of `2^p` words of the code, `FFT_CACHE_BITS + 3 <= p <= m + FFT_CACHE_BITS`.
    fn with_parts(params: &BinPcsParams, p: usize) -> Self {
        let m = params.word_vars;
        assert!(p <= m + params.log_inv_rate.min(FFT_CACHE_BITS) && (FFT_CACHE_BITS + 3..=32).contains(&p), "a part past the transform's cache blocks");
        let subs = params.subspaces(m);
        let luts = (0..p.min(m)).map(|s| subs.byte_luts(s)).collect();
        Self { m, p, subs, luts }
    }

    /// Prepare the same high-bit fold and shifted FFT tables for a part
    /// whether its last pass stores the code or goes straight to leaf hashes.
    fn prepare(&mut self, part: usize) -> Vec<GF2_64> {
        let (m, p) = (self.m, self.p);
        // The basis' factor of coefficient bit `p + i` at every point of the part.
        let mut weights = vec![GF2_64::ONE];
        for i in 0..m.saturating_sub(p) {
            let factor = self.subs.point(p + i, part >> i);
            weights.extend_from_within(..);
            weights[1 << i..].iter_mut().for_each(|w| *w = *w * factor);
        }
        set_fft_part(&self.subs, 0, &mut self.luts, p, part);
        weights
    }

    /// Part `part` of the code of `coeffs`, its layers' last pass calling `last` ([`fft_passes`]) at
    /// offsets in the part.
    fn encode(&mut self, coeffs: &[GF2_64], part: usize, last: Option<CodeHook<'_>>) -> Buf<GF2_64> {
        assert_eq!(coeffs.len(), 1 << self.m);
        let weights = self.prepare(part);
        let p = self.p;
        // SAFETY: cache_blocks writes every word before anything reads it.
        let mut code: Buf<GF2_64> = unsafe { arena::uninit(1 << p) };
        cache_blocks(Columns::Folded { coeffs, weights: &weights }, &mut code, p.min(self.m), &self.luts);
        fft_passes(code, p, p - FFT_CACHE_BITS, 0, &self.luts, last, |n, align, min_units, pass| {
            // SAFETY: the pass writes every word of each chunk it is given, and the chunks tile `0..n`.
            let mut next: Buf<GF2_64> = unsafe { arena::uninit(n) };
            par::for_each_aligned_chunk_mut(&mut next, align, min_units, pass);
            next
        })
    }
}

/// The fibers `queries` of the code of `coeffs`, one after another into `out`, and nothing else of the code.
///
/// A fiber is a part of the code ([`PartEncoder`]) of `2^k0` words: the coefficients folded over their high bits at the fiber's
/// weights, then a transform of size `2^k0`. The folds of all the fibers are one pass over the coefficients, a block that
/// fits in cache at a time: a block's rows are folded at the weights of the row's low bits, and that at its high bits' one.
fn encode_fibers(params: &BinPcsParams, coeffs: &[GF2_64], queries: &[usize], out: &mut [GF2_64], k0: usize) {
    let m = params.word_vars;
    let f0 = 1usize << k0;
    assert!(coeffs.len() == 1 << m && out.len() == queries.len() << k0, "a fiber a query");
    let subs = params.subspaces(m);
    // `log2` of the rows of a block of `2^12` words (`32 KiB`), and the rest of a row's bits.
    let low = 12usize.saturating_sub(k0).min(m - k0);
    let high = m - k0 - low;
    // The products of the basis' factors of the coefficient bits `from .. from + bits` in the fiber `q`.
    let weights = |q: usize, from: usize, bits: usize| {
        let mut w = vec![GF2_64::ONE];
        for i in from..from + bits {
            let factor = subs.point(k0 + i, q >> i);
            w.extend_from_within(..);
            w[1 << (i - from)..].iter_mut().for_each(|x| *x = *x * factor);
        }
        w
    };
    let tables: Vec<[Vec<GF2_64>; 2]> = par::map_range(queries.len(), 1, |i| [weights(queries[i], 0, low), weights(queries[i], low, high)]);
    // One spare row per parallel task, reused for all its coefficient blocks.
    let (folded, _) = par::fold_range(
        1 << high,
        4,
        || (vec![GF2_64::ZERO; out.len()], vec![GF2_64::ZERO; f0]),
        |(mut acc, mut part), b| {
            let block = &coeffs[b << (low + k0)..][..1 << (low + k0)];
            for ([row_weights, block_weights], acc) in tables.iter().zip(acc.chunks_exact_mut(f0)) {
                part.fill(GF2_64::ZERO);
                for (row, w) in block.chunks_exact(f0).zip(row_weights) {
                    crate::clmul::gf64_mul_add_slice(&mut part, row, *w);
                }
                crate::clmul::gf64_mul_add_slice(acc, &part, block_weights[b]);
            }
            (acc, part)
        },
        |(mut a, part), (b, _)| {
            a.iter_mut().zip(b).for_each(|(a, b)| *a ^= b);
            (a, part)
        },
    );
    dsig_field::traffic::stream(core::mem::size_of_val(coeffs), 0);
    let mut luts: Vec<_> = (0..k0).map(|s| subs.byte_luts(s)).collect();
    let (mut a, mut b) = (vec![GF2_64::ZERO; f0], vec![GF2_64::ZERO; f0]);
    for ((&q, folded), out) in queries.iter().zip(folded.chunks_exact(f0)).zip(out.chunks_exact_mut(f0)) {
        set_fft_part(&subs, 0, &mut luts, k0, q);
        // The destination is free until the transform finishes.
        for (i, x) in out.iter_mut().enumerate() {
            *x = folded[bit_reverse(i, k0)];
        }
        fft_cache_block(out, 0, k0, k0, 0, &luts, &mut a, &mut b);
        out.copy_from_slice(&a);
    }
}

/// The state of the words `table`: its coefficients (its Moebius transform, in place), the tree of
/// their code and, where `keep`, the code's parts, each else dropped once its fibers are hashed.
fn commit_by_parts(params: &BinPcsParams, mut table: Buf<GF2_64>, keep: bool) -> BinProverState {
    let mut trace = PhaseTrace::start();
    mobius_gf64(&mut table);
    trace.lap(format_args!("commit: words to coefficients"));
    let k0 = params.fold_schedule[0];
    let f0 = 1usize << k0;
    let hash = params.merkle_hash();
    let leaves = 1usize << (params.word_vars + params.log_inv_rate - k0);
    let mut nodes = par::fill_vec(2 * leaves, [0u8; BIN_DIGEST_BYTES], 1 << 12, |_, _| {});
    let mut encoder = PartEncoder::new(params);
    let part_leaves = 1usize << (encoder.p - k0);
    let mut code_parts = Vec::new();
    for (part, digests) in nodes[leaves..].chunks_exact_mut(part_leaves).enumerate() {
        let leaf_out = tile::Out::new(digests);
        let hash_part = |off: usize, words: &[GF2_64]| {
            assert!(off.is_multiple_of(f0) && words.len().is_multiple_of(f0), "whole fibers");
            // SAFETY: the parts of the last pass are disjoint, and so are their leaves.
            let out = unsafe { leaf_out.range(off / f0, words.len() / f0) };
            hash.hash_leaves_gf64_at(0, part * part_leaves + off / f0, words, f0, out);
        };
        let code = encoder.encode(&table, part, Some(CodeHook { unit: f0, see: &hash_part }));
        if keep {
            code_parts.push(code);
        }
        trace.lap(format_args!("commit: part {part} of the code encoded and hashed"));
    }
    dsig_field::traffic::stream(0, 2 * leaves * hash.digest_bytes());
    let tree0 = hash.tree_of_leaves(0, nodes);
    let commitment = BinCommitment { root: tree0.root() };
    BinProverState { params: params.clone(), commitment, coeffs: table, code0: Buf::empty(), code_parts, tree0: Some(tree0), accel: None }
}

fn keep_cpu_code(params: &BinPcsParams) -> bool {
    params.word_vars + params.log_inv_rate <= KEPT_CODE_BITS
}

/// Whether a prover state of `params` keeps the coefficients and the code from the commitment to the opening
/// ([`BinProverState::set_aside`]); where it does not, tables of the committed size do not fit beside each
/// other in the memory the proof is meant to take.
pub fn keeps_code(params: &BinPcsParams) -> bool {
    keep_cpu_code(params) || ACTIVE_BINPCS_ACCEL.with(|slot| slot.borrow().is_some())
}

/// [`commit`] of a table that is not needed after: where the code is made by parts, its buffer
/// becomes the coefficients', else it is zeroed and given back.
pub fn commit_owned(params: &BinPcsParams, mut table: Buf<GF2_64>) -> (BinCommitment, BinProverState) {
    assert_eq!(table.len(), 1 << params.word_vars, "packed bit word count");
    let on_device = ACTIVE_BINPCS_ACCEL.with(|slot| slot.borrow().is_some());
    let code_vars = params.word_vars + params.log_inv_rate;
    if code_vars > WHOLE_CODE_BITS && !on_device {
        let state = commit_by_parts(params, table, keep_cpu_code(params));
        return (state.commitment.clone(), state);
    }
    let out = commit(params, crate::gf64::as_words(&table));
    par::for_each_chunk_mut(&mut table, 1 << 14, |_, part| part.fill(GF2_64::ZERO));
    core::hint::black_box(&table[..]);
    out
}

/// Commit a packed bit-table (`words.len() == 1 << (bit_vars - 6)`).
pub fn commit(params: &BinPcsParams, bit_words: &[u64]) -> (BinCommitment, BinProverState) {
    assert_eq!(bit_words.len(), 1 << params.word_vars, "packed bit word count");
    let active = ACTIVE_BINPCS_ACCEL.with(|slot| slot.borrow().clone());
    if let Some(accel) = active {
        return commit_with_accelerator(accel.as_ref(), params, bit_words);
    }
    let d0 = params.word_vars + params.log_inv_rate;
    if d0 > WHOLE_CODE_BITS {
        return commit_owned(params, arena::map(bit_words.len(), 1 << 14, |i| GF2_64(bit_words[i])));
    }
    let mut trace = PhaseTrace::start();
    let (coeffs, code0, tree0) = match code_device::device_for(1 << d0) {
        Some(device) => {
            let mut coeffs = arena::map(bit_words.len(), 1 << 14, |i| GF2_64(bit_words[i]));
            mobius_gf64(&mut coeffs);
            let (code0, tree0) = code_device::committed_code(device.as_ref(), params, &coeffs);
            (coeffs, code0, tree0)
        }
        None => commit_tables(params, bit_words),
    };
    trace.lap(format_args!("commit: coefficients, code of 2^{d0} and its tree"));
    let commitment = BinCommitment { root: tree0.root() };
    (
        commitment.clone(),
        BinProverState { params: params.clone(), commitment, coeffs, code0, code_parts: Vec::new(), tree0: Some(tree0), accel: None },
    )
}

/// `[alpha^0, alpha^1, .., alpha^(BITS - 1)]`, the images of the `F_2`-basis under the
/// ring-switching map `phi_alpha`.
pub fn powers_alpha<E: ChallengeField>(alpha: E) -> E::Bits<E> {
    let mut out = E::bits_array(E::ZERO);
    let mut cur = E::ONE;
    for slot in out.as_mut() {
        *slot = cur;
        cur *= alpha;
    }
    out
}

/// The ring-switching claim of the combined lane evaluations: `c_k = sum_{u=0..63} bit(s[u], k) X^u`
/// in `GF2_64` and `sigma = sum_{k < BITS} c_k alpha^k`, `pows[k] = alpha^k`. Additive in `s`.
fn ring_sigma<E: ChallengeField>(combined_s: &[E; 64], pows: &E::Bits<E>) -> E {
    let mut packed = E::bits_array(GF2_64::ZERO);
    uniform::pack_lanes_into(combined_s, packed.as_mut());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, E::BITS as u64);
    dot_gf64(pows.as_ref(), packed.as_ref())
}

/// Apply an `F_2`-linear map `phi : E -> E` (`gamma_k -> pows[k]`) via one limb
/// [`crate::poly::WordBitMap`] a word of `E` (GFNI+VBMI bit-matrices on AVX-512+GFNI CPUs, or
/// sparse-aware byte LUTs on fallback targets).
pub struct PhiLut<E = BinExt>(Vec<crate::poly::WordBitMap<E>>);

impl<E: ChallengeField> PhiLut<E> {
    pub fn new(pows: &E::Bits<E>) -> Self {
        let pows = pows.as_ref();
        Self(
            (0..E::WORDS)
                .map(|limb| {
                    let slice: &[E; 64] = pows[64 * limb..64 * (limb + 1)].try_into().expect("64 entries");
                    crate::poly::WordBitMap::new(slice)
                })
                .collect(),
        )
    }

    #[inline(always)]
    pub(crate) fn apply(&self, x: E) -> E {
        let mut acc = E::ZERO;
        for (map, w) in self.0.iter().zip(x.words()) {
            acc ^= map.eval(w.0);
        }
        acc
    }

    /// Evaluate `dst[i] ^= self.apply(src[i])` across slices in 8-wide GFNI batches.
    pub(crate) fn apply_xor_slice(&self, src: &[E], dst: &mut [E]) {
        debug_assert_eq!(src.len(), dst.len());
        let n = src.len();
        let mut i = 0usize;
        while i + 8 <= n {
            for (limb, map) in self.0.iter().enumerate() {
                let words: [u64; 8] = core::array::from_fn(|k| src[i + k].words()[limb].0);
                let out = map.eval8(&words);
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
        let small = dual_y_frob::<BinExt>();
        let dual_y_frob = core::array::from_fn(|b| core::array::from_fn(|v| small[b][v]));
        DualFrobTables { dual_x_frob, dual_y_frob }
    })
}

/// Read-only access to `dual_x_frob[a][u] = dual_X(u)^{2^a}` (`0 <= a, u < 64`) in `GF(2^64)`.
pub fn dual_x_frob_tables() -> &'static [[GF2_64; 64]; 64] {
    &dual_frob_tables().dual_x_frob
}

/// Read-only access to `dual_y_frob[b][v] = dual_Y(v)^{2^b}` (`0 <= b, v < 5`) as 5-bit masks, for
/// [`BinExt`]: `dual_Y = (1 + Y + Y^2 + Y^4, 1 + Y^3 + Y^4, 1 + Y^3, Y + Y^2 + Y^4, 1 + Y + Y^3)`.
pub fn dual_y_frob_tables() -> &'static [[u8; 5]; 5] {
    &dual_frob_tables().dual_y_frob
}

/// The subfield `F_2[Y]/(f)` of `E` (`f` of degree `D = E::WORDS`, coefficients in `GF(2)`): its
/// elements as `D`-bit masks of `1, Y, .., Y^(D-1)`, through `E`'s own arithmetic.
fn small_of<E: ChallengeField>(m: u32) -> E {
    (0..E::WORDS).filter(|d| (m >> d) & 1 == 1).fold(E::ZERO, |acc, d| acc ^ E::basis(64 * d))
}

fn small_mask<E: ChallengeField>(x: E) -> u32 {
    (0..E::WORDS).fold(0, |m, d| m | ((x.bit(64 * d) as u32) << d))
}

/// `out[b][v] = dual_Y(v)^(2^b)` (`b, v < D`) as masks: `dual_Y` the trace-dual basis of
/// `{1, Y, .., Y^(D-1)}` in `F_2[Y]/(f)`, `Tr(Y^u dual_Y(v)) = [u = v]`, found among the `2^D`
/// elements by the trace `sum_(i < D) x^(2^i)`.
fn dual_y_frob<E: ChallengeField>() -> Vec<Vec<u8>> {
    let d = E::WORDS;
    let trace = |x: E| -> u32 {
        let (mut acc, mut cur) = (E::ZERO, x);
        for _ in 0..d {
            acc ^= cur;
            cur = cur.square();
        }
        assert!(acc == E::ZERO || acc == E::ONE, "the trace lies in F_2");
        (acc == E::ONE) as u32
    };
    let dual: Vec<u32> = (0..d)
        .map(|v| {
            (0u32..1 << d)
                .find(|&m| (0..d).all(|u| trace(small_of::<E>(1 << u) * small_of::<E>(m)) == (u == v) as u32))
                .expect("a trace-dual basis exists")
        })
        .collect();
    let mut out = vec![dual.iter().map(|&m| m as u8).collect::<Vec<u8>>()];
    for b in 1..d {
        let row = out[b - 1].iter().map(|&m| small_mask(small_of::<E>(m as u32).square()) as u8).collect();
        out.push(row);
    }
    out
}

/// Linearized-polynomial coefficients `c[0..BITS]` of `phi_alpha(x) = sum_i c[i] x^(2^i)` where
/// `phi_alpha(gamma_k) = alpha^k`. `E = GF(2^64) (x) F_2[Y]/(f)` (`gcd(64, D) = 1`), so `x -> x^(2^i)`
/// acts as the Frobenius `i mod 64` on the first factor and `i mod D` on the second, and
/// `c[i] = t[i mod D] s[i mod 64]` from the trace-dual bases of both. Evaluates the Ring-Switching
/// weight polynomial in `O(BITS * word_vars)` field operations instead of the tensor expansion.
pub struct RingFrobCoeffs<E: ChallengeField = BinExt>(E::Bits<E>);

impl<E: ChallengeField> RingFrobCoeffs<E> {
    pub fn new(pows: &E::Bits<E>) -> Self {
        let pows = pows.as_ref();
        let d = E::WORDS;
        let tab = dual_frob_tables();
        let dual_y = dual_y_frob::<E>();
        let mut s_tab = [E::ZERO; 64];
        for a in 0..64 {
            s_tab[a] = dot_gf64(&pows[..64], &tab.dual_x_frob[a]);
        }
        let a64_y: Vec<Vec<E>> = (0..d)
            .map(|v| {
                let mut cur = pows[64 * v];
                (0..d)
                    .map(|_| {
                        let x = cur;
                        cur = cur.mul_y();
                        x
                    })
                    .collect()
            })
            .collect();
        let t_tab: Vec<E> = (0..d)
            .map(|b| {
                let mut acc = E::ZERO;
                for v in 0..d {
                    let mask = dual_y[b][v];
                    for dd in 0..d {
                        if (mask >> dd) & 1 == 1 {
                            acc ^= a64_y[v][dd];
                        }
                    }
                }
                acc
            })
            .collect();
        let mut coeffs = E::bits_array(E::ZERO);
        for (i, c) in coeffs.as_mut().iter_mut().enumerate() {
            *c = t_tab[i % d] * s_tab[i % 64];
        }
        Self(coeffs)
    }

    #[inline]
    pub fn coeffs(&self) -> &E::Bits<E> {
        &self.0
    }

    /// Evaluate `sum_y eq(r_prime, y) * phi_alpha(eq(z_hi, y) * weight)` in characteristic 2:
    /// `= sum_{i < BITS} c[i] * weight^{2^i} * prod_t (1 + r_prime[t] + z_hi[t]^{2^i})`.
    pub fn eval(&self, r_prime: &[E], z_hi: &[E], weight: E) -> E {
        self.eval_sum(r_prime, [(z_hi, weight)])
    }

    /// Add evaluations sharing the same terminal point and ring coefficients.
    /// Keep each query paired with its own Frobenius-conjugated weight. Only
    /// the final linear contraction distributes across independent queries.
    pub fn eval_sum<'a>(&self, r_prime: &[E], queries: impl IntoIterator<Item = (&'a [E], E)>) -> E {
        let one_plus_r: Vec<_> = r_prime.iter().map(|&r| E::ONE ^ r).collect();
        let mut z_cur = Vec::with_capacity(r_prime.len());
        let mut sums = E::bits_array(E::ZERO);
        let mut nonempty = false;
        for (z, mut weight) in queries {
            assert_eq!(r_prime.len(), z.len());
            if weight == E::ZERO {
                continue;
            }
            nonempty = true;
            z_cur.clear();
            z_cur.extend_from_slice(z);
            for acc in sums.as_mut() {
                let mut p = weight;
                for (&or, &zc) in one_plus_r.iter().zip(&z_cur) {
                    p *= or ^ zc;
                }
                *acc ^= p;
                weight = weight.square();
                for zc in &mut z_cur {
                    *zc = zc.square();
                }
            }
        }
        if nonempty { dot(self.0.as_ref(), sums.as_ref()) } else { E::ZERO }
    }
}

/// `sum_y eq(r_prime, y) (x) (eq(z_hi, y) * weight)` in `E (x)_{F_2} E`, as its left coefficients
/// `acc[k]` in the right basis `{1 (x) gamma_k}`: the tensor is `sum_k acc[k] (x) gamma_k`, and
/// `(id (x) phi_alpha)` of it is `sum_k acc[k] alpha^k`.
pub(crate) fn ring_tensor<E: ChallengeField>(r_prime: &[E], z_hi: &[E], weight: E) -> E::Bits<E> {
    assert_eq!(r_prime.len(), z_hi.len());
    let mut acc = E::bits_array(E::ZERO);
    for (k, a) in acc.as_mut().iter_mut().enumerate() {
        if weight.bit(k) == 1 {
            *a = E::ONE;
        }
    }
    for (&rp, &zh) in r_prime.iter().zip(z_hi) {
        // One factor `(1 + r) (x) (1 + z) + r (x) z`. Since `gamma_k (1 + z) = gamma_k + gamma_k z` and
        // `(1 + r) + r = 1`, the product with `sum_k acc[k] (x) gamma_k` is
        // `sum_k ((1 + r) acc[k]) (x) gamma_k + acc[k] (x) (gamma_k z)`.
        let a0 = E::ONE ^ rp;
        let mut next = E::bits_array(E::ZERO);
        scale_slice(a0, acc.as_ref(), next.as_mut());
        let (acc_s, next_s) = (acc.as_ref(), next.as_mut());
        let mut base_y = zh;
        for d in 0..E::WORDS {
            let mut gz = base_y;
            let off = 64 * d;
            for b in 0..64 {
                let left = acc_s[off + b];
                if left != E::ZERO {
                    for (limb_idx, limb) in gz.words().iter().enumerate() {
                        let mut bits = limb.0;
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            next_s[64 * limb_idx + bit] ^= left;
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

/// A claim on the committed words themselves, proved in the opening's one sum-check beside the
/// evaluation claims ([`open_with_words`], [`verify_with_words`]):
/// `sum_j weight_j P(word_j) = value`, the word `P(word_j)` read in `GF(2^64)` inside the
/// challenge field. An index may repeat; its weights add.
///
/// With `K` evaluation claims it enters at `eta^K`: the sum-check's weight becomes
/// `W + eta^K V` and its sum `sigma + eta^K value`, `V` the claim's weights on the cube. A false
/// word claim or a false lane value survives `eta` with probability at most `K / 2^320` (the
/// lanes' errors are polynomials of degree below `K` in `eta` and the word claim's error has
/// the coefficient of `eta^K`), which is the batching term of `K + 1` evaluation claims; so
/// `K + 1 <= MAX_CLAIMS` and the accounting's charge at [`MAX_CLAIMS`] covers it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordClaim<E = BinExt> {
    pub terms: Vec<(usize, E)>,
    pub value: E,
}

/// The most distinct index bits the terms of a [`WordClaim`] may use between them: the prover
/// keeps the claim's weight on that subcube ([`WordDual`], `40 B` an entry).
pub const WORD_CLAIM_INDEX_BITS: u32 = 22;

impl<E: ChallengeField> WordClaim<E> {
    /// `V~(r) = sum_j weight_j eq(r, word_j)`, the multilinear extension of the weights at `r`:
    /// one product a node of the indices' binary trie.
    pub fn mle(&self, r: &[E]) -> E {
        fn go<E: ChallengeField>(terms: &[(usize, E)], bits: usize, r: &[E]) -> E {
            if terms.is_empty() {
                return E::ZERO;
            }
            if bits == 0 {
                return terms.iter().fold(E::ZERO, |acc, &(_, w)| acc ^ w);
            }
            let split = terms.partition_point(|&(i, _)| (i >> (bits - 1)) & 1 == 0);
            let (lo, hi) = (go(&terms[..split], bits - 1, r), go(&terms[split..], bits - 1, r));
            lo ^ (r[bits - 1] * (lo ^ hi))
        }
        let mut terms = self.terms.clone();
        terms.sort_unstable_by_key(|&(i, _)| i);
        go(&terms, r.len(), r)
    }

    /// The union of the indices' bits.
    fn index_mask(&self) -> usize {
        self.terms.iter().fold(0, |m, &(i, _)| m | i)
    }

    /// Return `(index_mask, dual_values)` of this word claim scaled by `scale`: the Möbius
    /// transpose of the claim's weights over the subcube spanned by `index_mask`.
    pub fn dual_components(&self, scale: E) -> (usize, Vec<E>) {
        let wd = self.dual(scale);
        (wd.mask, wd.values)
    }

    fn dual(&self, scale: E) -> WordDual<E> {
        let mask = self.index_mask();
        let mut values = vec![E::ZERO; 1 << mask.count_ones()];
        for &(i, w) in &self.terms {
            values[extract_bits(i, mask)] ^= w;
        }
        let mut half = 1usize;
        while half < values.len() {
            for blk in values.chunks_exact_mut(half << 1) {
                let (lo, hi) = blk.split_at_mut(half);
                lo.iter_mut().zip(hi.iter()).for_each(|(a, b)| *a ^= *b);
            }
            half <<= 1;
        }
        values.iter_mut().for_each(|v| *v = scale * *v);
        WordDual { mask, values }
    }
}

/// The bits of `x` at the set bits of `mask`, packed to the low end in order.
fn extract_bits(x: usize, mut mask: usize) -> usize {
    let (mut out, mut k) = (0usize, 0u32);
    while mask != 0 {
        out |= ((x >> mask.trailing_zeros()) & 1) << k;
        k += 1;
        mask &= mask - 1;
    }
    out
}

/// A [`WordClaim`]'s weight in the dual of the novel basis, as the ring-switching weight is kept
/// (`V^(c) = sum_(y >= c) V(y)`, the Möbius transpose), times a scale. It is zero off the
/// submasks `c` of the union `mask` of the claim's indices; `values[i]` is its value at the
/// `i`-th submask in increasing order.
struct WordDual<E> {
    mask: usize,
    values: Vec<E>,
}

impl<E: ChallengeField> WordDual<E> {
    /// Add the entries `at .. at + block.len()` (an aligned power-of-two block) to `block`.
    fn add_to_block(&self, at: usize, block: &mut [E]) {
        if at & !self.mask != 0 {
            return;
        }
        let low = self.mask & (block.len() - 1);
        let base = extract_bits(at, self.mask);
        let mut sub = 0usize;
        for i in 0..1usize << low.count_ones() {
            block[sub] ^= self.values[base | i];
            sub = sub.wrapping_sub(low) & low;
        }
    }
}

/// What a proof that holds an opening has already bound before it (wire.md 2.3): the opening's
/// parameters (their descriptor) and its commitment's root. Made by that proof's binding (the
/// slab's `bind`), and handed to [`open_bound`] / [`verify_bound`] and their variants.
#[derive(Clone, Debug, PartialEq)]
pub struct BoundStatement {
    params: BinPcsParams,
    root: BinDigest,
}

impl BoundStatement {
    /// Crate-internal test-only constructor; all production callers must use [`Self::bind_with`]
    /// so `params.descriptor_words()` and `commitment.root` cannot be omitted from the transcript (`H-08`).
    #[cfg(test)]
    pub(crate) fn new(params: &BinPcsParams, commitment: &BinCommitment) -> Self {
        Self { params: params.clone(), root: commitment.root }
    }

    /// Construct a [`BoundStatement`] by absorbing `params.descriptor_words()` and
    /// `commitment.root` into `t` (with optional caller header sections before and between them).
    pub fn bind_with(
        params: &BinPcsParams,
        commitment: &BinCommitment,
        t: &mut BinTranscript,
        params_label: &[u8],
        root_label: &[u8],
        absorb_before_params: impl FnOnce(&mut BinTranscript),
        absorb_between: impl FnOnce(&mut BinTranscript),
    ) -> Self {
        absorb_before_params(t);
        t.absorb_words(params_label, &params.descriptor_words());
        absorb_between(t);
        t.absorb_digest_at(root_label, &commitment.root, params.digest_width());
        Self { params: params.clone(), root: commitment.root }
    }

    /// The bound opening parameters.
    pub fn params(&self) -> &BinPcsParams {
        &self.params
    }

    /// The bound commitment root digest.
    pub fn root(&self) -> &BinDigest {
        &self.root
    }
}

/// How an opening's statement enters the transcript: a bare opening binds its parameters, root
/// and claims; an opening inside a proof binds what its [`BoundStatement`] did not.
#[derive(Clone, Copy)]
pub enum Binding<'a> {
    Bare,
    InProof(&'a BoundStatement),
}

/// The statement of an opening under `binding` (`notes/wire.md` 2.3):
/// - [`Binding::Bare`] absorbs the descriptor words, the claim count, each claim's point and value,
///   any word claim (term count, index and coefficient words, value), and finally the commitment
///   root (six words).
/// - [`Binding::InProof`] checks that `b` matches `params` and `commitment.root`, absorbs nothing
///   of the statement, and flushes the pending block via [`BinTranscript::align`] so the opening
///   always begins on a block boundary.
fn bind_statement<E: ChallengeField>(
    binding: Binding<'_>,
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    if let Binding::InProof(b) = binding
        && (b.params != *params || b.root != commitment.root)
    {
        return Err(BinPcsError::Shape);
    }
    validate_pcs_claims(params, claims, words)?;
    match binding {
        Binding::Bare => bind_pcs_statement(params, commitment, claims, words, t),
        Binding::InProof(_) => {
            t.align();
            Ok(())
        }
    }
}

fn validate_pcs_claims<E: ChallengeField>(
    params: &BinPcsParams,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
) -> Result<(), BinPcsError> {
    if (E::BITS as u64) < params.target.field_bits() {
        return Err(BinPcsError::Field);
    }
    if claims.is_empty() || claims.len() > MAX_CLAIMS || claims.iter().any(|(z, _)| z.len() != params.bit_vars) {
        return Err(BinPcsError::Claims);
    }
    if let Some(wc) = words
        && (claims.len() >= MAX_CLAIMS
            || wc.terms.iter().any(|&(i, _)| i >> params.word_vars != 0)
            || wc.index_mask().count_ones() > WORD_CLAIM_INDEX_BITS)
    {
        return Err(BinPcsError::Claims);
    }
    Ok(())
}

fn bind_pcs_statement<E: ChallengeField>(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    validate_pcs_claims(params, claims, words)?;
    t.absorb_words(b"binpcs/params", &params.descriptor_words());
    t.absorb_count(b"binpcs/num_claims", claims.len());
    for (z, v) in claims {
        t.absorb_ext(b"binpcs/point", z);
        t.absorb_ext(b"binpcs/value", &[*v]);
    }
    if let Some(wc) = words {
        let mut terms = Vec::with_capacity(wc.terms.len() * 6);
        for (i, w) in &wc.terms {
            terms.push(*i as u64);
            terms.extend(w.words().iter().map(|c| c.0));
        }
        t.absorb_count(b"binpcs/word_claim", wc.terms.len());
        t.absorb_words(b"binpcs/word_terms", &terms);
        t.absorb_ext(b"binpcs/word_value", &[wc.value]);
    }
    t.absorb_digest_at(b"binpcs/root0", &commitment.root, params.digest_width());
    Ok(())
}

/// Output entries of a round's fold per task: a block of the folded `p` and `w` (`160 KiB` each)
/// stays in cache while the next round's message is read off it, so a round costs one pass over
/// its tables instead of one for the message and one for the fold.
const FOLD_BLOCK: usize = 1 << 12;

/// A round's message: `(c0, c2)` and, in a fold round, the fold terms `(e0, e1)` (else zero).
type RoundMessage<E = BinExt> = ([E; 2], [E; 2]);

fn xor_messages<E: ChallengeField>((a, b): RoundMessage<E>, (c, d): RoundMessage<E>) -> RoundMessage<E> {
    ([a[0] ^ c[0], a[1] ^ c[1]], [b[0] ^ d[0], b[1] ^ d[1]])
}

/// Novel-basis coefficients a round folds: the committed `GF2_64` ones (step 0), or folded `E`.
trait Coeffs<E: ChallengeField>: Copy + Send + Sync {
    type Scratch: Send;
    fn new_scratch(len: usize) -> Self::Scratch;
    /// Entry `x` of the fold `p_e + alpha p_o + beta low(Y p_o)` (`fold = Some((beta, scales))`,
    /// [`times_y_ext`]), or of the tail fold `p_e + alpha p_o`.
    fn fold_at(p: &[Self], x: usize, alpha: E, fold: Option<(E, &[GF2_64])>) -> E;
    /// Vectorized block fold writing `out[i] = fold_at(p, at + i, alpha, fold)` for `i in 0..out.len()`.
    fn fold_block(
        p: &[Self],
        at: usize,
        alpha: E,
        fold: Option<(E, &[GF2_64])>,
        scratch: &mut Self::Scratch,
        out: &mut [E],
    );
}

impl<E: ChallengeField> Coeffs<E> for GF2_64 {
    type Scratch = (Vec<GF2_64>, Vec<GF2_64>);

    fn new_scratch(len: usize) -> Self::Scratch {
        (vec![GF2_64::ZERO; len], vec![GF2_64::ZERO; len])
    }

    #[inline(always)]
    fn fold_at(p: &[Self], x: usize, alpha: E, fold: Option<(E, &[GF2_64])>) -> E {
        let mut o = E::from_gf64(p[2 * x]) ^ alpha.mul_gf64(p[2 * x + 1]);
        if let Some((beta, scales)) = fold {
            o ^= beta.mul_gf64(times_y_odd_gf64(p, x, scales));
        }
        o
    }

    fn fold_block(
        p: &[Self],
        at: usize,
        alpha: E,
        fold: Option<(E, &[GF2_64])>,
        scratch: &mut Self::Scratch,
        out: &mut [E],
    ) {
        let len = out.len();
        let (po, t) = scratch;
        for i in 0..len {
            let x = at + i;
            out[i] = E::from_gf64(p[2 * x]);
            po[i] = p[2 * x + 1];
        }
        mul_gf64_add_slice(alpha, &po[..len], out);
        if let Some((beta, scales)) = fold {
            for i in 0..len {
                t[i] = times_y_odd_gf64(p, at + i, scales);
            }
            mul_gf64_add_slice(beta, &t[..len], out);
        }
    }
}

impl<E: ChallengeField> Coeffs<E> for E {
    type Scratch = (Vec<E>, Vec<E>);

    fn new_scratch(len: usize) -> Self::Scratch {
        (vec![E::ZERO; len], vec![E::ZERO; len])
    }

    #[inline(always)]
    fn fold_at(p: &[Self], x: usize, alpha: E, fold: Option<(E, &[GF2_64])>) -> E {
        let mut o = p[2 * x] ^ (alpha * p[2 * x + 1]);
        if let Some((beta, scales)) = fold {
            o ^= beta * times_y_odd_ext(p, x, scales);
        }
        o
    }

    fn fold_block(
        p: &[Self],
        at: usize,
        alpha: E,
        fold: Option<(E, &[GF2_64])>,
        scratch: &mut Self::Scratch,
        out: &mut [E],
    ) {
        let len = out.len();
        let (po, t) = scratch;
        for i in 0..len {
            let x = at + i;
            out[i] = p[2 * x];
            po[i] = p[2 * x + 1];
        }
        mul_add_slice(alpha, &po[..len], out);
        if let Some((beta, scales)) = fold {
            for i in 0..len {
                t[i] = times_y_odd_ext(p, at + i, scales);
            }
            mul_add_slice(beta, &t[..len], out);
        }
    }
}

/// The round that follows a fold, whose message the fold's pass computes.
#[derive(Clone, Copy)]
enum NextRound<'a> {
    /// A fold round, at its [`times_y`] scales.
    Fold(&'a [GF2_64]),
    /// A tail round: no fold terms.
    Tail,
    /// None: the sum-check ends.
    End,
}

/// Per-task scratch of a round's message over a block: the pairs' `p_e, p_o, t = low(Y p_o)`
/// and `w_e, w_e + w_o`.
struct PairScratch<E> {
    pe: Vec<E>,
    po: Vec<E>,
    t: Vec<E>,
    we: Vec<E>,
    ws: Vec<E>,
}

impl<E: ChallengeField> PairScratch<E> {
    fn new(pairs: usize) -> Self {
        let z = || vec![E::ZERO; pairs];
        Self { pe: z(), po: z(), t: z(), we: z(), ws: z() }
    }
}

/// The part of a round's message over the pairs of one block `p`, `w` of the tables (the block at
/// an even entry of a table aligned to the block's length): `c0 = <p_e, w_e + w_o>`,
/// `c2 = <p_o, w_e>` and, with `scales` (a fold round), `e0 = <t, w_e + w_o>`, `e1 = <t, w_e>`
/// for `t = low(Y p_o)` ([`times_y_odd_ext`]). Every `t` but the block's first reads inside the
/// block; the first, `first_t`, reads the last entries of two other blocks and is the caller's.
fn block_message<E: ChallengeField>(p: &[E], w: &[E], scales: Option<&[GF2_64]>, first_t: E, s: &mut PairScratch<E>) -> RoundMessage<E> {
    let pairs = p.len() / 2;
    for k in 0..pairs {
        s.pe[k] = p[2 * k];
        s.po[k] = p[2 * k + 1];
        s.we[k] = w[2 * k];
        s.ws[k] = w[2 * k] ^ w[2 * k + 1];
    }
    let c = [dot(&s.pe[..pairs], &s.ws[..pairs]), dot(&s.po[..pairs], &s.we[..pairs])];
    let e = match scales {
        Some(scales) => {
            s.t[0] = first_t;
            for k in 1..pairs {
                s.t[k] = times_y_odd_ext(p, k, scales);
            }
            dot2_shared_lhs(&s.t[..pairs], &s.ws[..pairs], &s.we[..pairs])
        }
        None => [E::ZERO; 2],
    };
    (c, e)
}

/// The first round of the opening's sum-check, in one pass that also writes the weight: block by
/// block, `w = phi_alpha(sum_i eta^i z_i^c)` from the claims' factored monomial tables `monos`
/// (`(z_i^c, eta^i)`, [`StreamingEq::new_monomial`]) and its message on the committed coefficients
/// `coeffs` at the `times_y` scales `scales` ([`coeff_message_gf64`]). `extra` is a word claim's
/// weight, added to `w` ([`WordDual`]).
fn first_round<E: ChallengeField>(
    coeffs: &[GF2_64],
    monos: &[(StreamingEq<E>, E)],
    phi: &PhiLut<E>,
    scales: &[GF2_64],
    extra: Option<&WordDual<E>>,
) -> (Vec<E>, RoundMessage<E>) {
    first_round_blocks(coeffs.len(), monos, phi, extra, Some((coeffs, scales)))
}

/// The uniform check only needs the transpose weights. With no coefficients, skip
/// the message on a zero table and its temporary coefficient and scale vectors.
fn first_round_blocks<E: ChallengeField>(
    n: usize,
    monos: &[(StreamingEq<E>, E)],
    phi: &PhiLut<E>,
    extra: Option<&WordDual<E>>,
    message: Option<(&[GF2_64], &[GF2_64])>,
) -> (Vec<E>, RoundMessage<E>) {
    assert!(n.is_power_of_two());
    let len = (2 * FOLD_BLOCK).min(n);
    let read = message.map_or(0, |(coeffs, _)| core::mem::size_of_val(coeffs));
    dsig_field::traffic::stream(read, n * core::mem::size_of::<E>());
    let mut w: Vec<E> = Vec::with_capacity(n);
    let out = par::DisjointOut::new(&mut w, n);
    let zero: RoundMessage<E> = ([E::ZERO; 2], [E::ZERO; 2]);
    let msg = par::fold_range(
        n / len,
        1,
        || (zero, vec![E::ZERO; len], vec![E::ZERO; len]),
        |(acc, mut u, mut wb), blk| {
            let at = blk * len;
            u.fill(E::ZERO);
            for (mono, power) in monos {
                let lo = mono.lo_table();
                for b in (0..len).step_by(lo.len()) {
                    let s = *power * mono.block_scale((at + b) / lo.len());
                    if s != E::ZERO {
                        mul_add_slice(s, lo, &mut u[b..b + lo.len()]);
                    }
                }
            }
            wb.fill(E::ZERO);
            phi.apply_xor_slice(&u, &mut wb);
            if let Some(extra) = extra {
                extra.add_to_block(at, &mut wb);
            }
            // SAFETY: block `blk` alone writes entries `at .. at + len < n` of `w`.
            unsafe { out.put(at, &wb) };
            let acc = match message {
                Some((coeffs, scales)) => xor_messages(acc, coeff_message_gf64(coeffs, at / 2, &wb, scales)),
                None => acc,
            };
            (acc, u, wb)
        },
        |(a, u, wb), (b, _, _)| (xor_messages(a, b), u, wb),
    )
    .0;
    // SAFETY: the blocks tile `0 .. n` and every one was written.
    unsafe { w.set_len(n) };
    (w, msg)
}

/// The message of a fold round on `GF2_64` coefficients over the pairs `x0 ..` of the weight block
/// `w` (`w.len() / 2` pairs), `t = low(Y p_o)` read from the whole of `coeffs`.
fn coeff_message_gf64<E: ChallengeField>(coeffs: &[GF2_64], x0: usize, w: &[E], scales: &[GF2_64]) -> RoundMessage<E> {
    let pairs = w.len() / 2;
    let pe: Vec<GF2_64> = (x0..x0 + pairs).map(|x| coeffs[2 * x]).collect();
    let po: Vec<GF2_64> = (x0..x0 + pairs).map(|x| coeffs[2 * x + 1]).collect();
    let t: Vec<GF2_64> = (x0..x0 + pairs).map(|x| times_y_odd_gf64(coeffs, x, scales)).collect();
    let we: Vec<E> = (0..pairs).map(|k| w[2 * k]).collect();
    let ws: Vec<E> = (0..pairs).map(|k| w[2 * k] ^ w[2 * k + 1]).collect();
    ([dot_gf64(&ws, &pe), dot_gf64(&we, &po)], [dot_gf64(&ws, &t), dot_gf64(&we, &t)])
}

/// A round's fold of the tables, `p <- p_e + alpha p_o (+ beta low(Y p_o))` ([`Coeffs::fold_at`])
/// and `w <- (w_e + w_o) + alpha w_e` (the dual weight at `alpha`), and the message of the round
/// after it read off each folded block while it is in cache ([`block_message`]). The first `t` of
/// a block reads the folded `p` in two other blocks, at their last entries, which are folded first.
fn fold_round<E: ChallengeField, P: Coeffs<E>>(
    p: &[P],
    w: &[E],
    alpha: E,
    fold: Option<(E, &[GF2_64])>,
    next: NextRound<'_>,
) -> (Vec<E>, Vec<E>, RoundMessage<E>) {
    let h = p.len() / 2;
    let len = FOLD_BLOCK.min(h);
    let blocks = h / len;
    dsig_field::traffic::stream(core::mem::size_of_val(p) + core::mem::size_of_val(w), 2 * h * core::mem::size_of::<E>());
    let ends: Vec<E> = match next {
        NextRound::Fold(_) => (0..blocks).map(|c| P::fold_at(p, (c + 1) * len - 1, alpha, fold)).collect(),
        _ => Vec::new(),
    };
    let (mut np, mut nw): (Vec<E>, Vec<E>) = (Vec::with_capacity(h), Vec::with_capacity(h));
    let (out_p, out_w) = (par::DisjointOut::new(&mut np, h), par::DisjointOut::new(&mut nw, h));
    let zero: RoundMessage<E> = ([E::ZERO; 2], [E::ZERO; 2]);
    let msg = par::fold_range(
        blocks,
        1,
        || (zero, vec![E::ZERO; len], vec![E::ZERO; len], vec![E::ZERO; len], P::new_scratch(len), PairScratch::new(len / 2)),
        |(acc, mut bp, mut bw, mut we_buf, mut p_scratch, mut s), c| {
            let at = c * len;
            P::fold_block(p, at, alpha, fold, &mut p_scratch, &mut bp);
            for i in 0..len {
                let x = at + i;
                let (we, wo) = (w[2 * x], w[2 * x + 1]);
                we_buf[i] = we;
                bw[i] = we ^ wo;
            }
            mul_add_slice(alpha, &we_buf, &mut bw);
            // SAFETY: block `c` alone writes entries `at .. at + len <= h` of `np` and `nw`.
            unsafe {
                out_p.put(at, &bp);
                out_w.put(at, &bw);
            }
            let part = match next {
                NextRound::End => zero,
                NextRound::Tail => block_message(&bp, &bw, None, E::ZERO, &mut s),
                NextRound::Fold(scales) => {
                    // `t` at the block's first pair `x0 = at / 2`: `A_r (p[at - 1] + p[at + 2^(r + 1) - 1])`,
                    // `r` the trailing zeros of `x0`, both entries the last of a block.
                    let x0 = at / 2;
                    let first_t = if x0 == 0 {
                        E::ZERO
                    } else {
                        let r = x0.trailing_zeros() as usize;
                        let s = ends[c - 1] ^ ends[(at + (2 << r)) / len - 1];
                        if r == 0 { s } else { s.mul_gf64(scales[r]) }
                    };
                    block_message(&bp, &bw, Some(scales), first_t, &mut s)
                }
            };
            (xor_messages(acc, part), bp, bw, we_buf, p_scratch, s)
        },
        |(a, bp, bw, we_buf, p_scratch, s), (b, _, _, _, _, _)| (xor_messages(a, b), bp, bw, we_buf, p_scratch, s),
    )
    .0;
    // SAFETY: the blocks tile `0 .. h` and every one was written.
    unsafe {
        np.set_len(h);
        nw.set_len(h);
    }
    (np, nw, msg)
}

/// Bind a tail round's message and draw its challenge `r`: the claim becomes `q(r)`.
fn sumcheck_challenge<E: ChallengeField>(t: &mut BinTranscript, claim: &mut E, [c0, c2]: [E; 2]) -> E {
    let c1 = *claim ^ c2;
    t.absorb_ext(b"binpcs/sumcheck", &[c0, c2]);
    let r = t.challenge_field();
    *claim = c0 ^ (r * (c1 ^ (r * c2)));
    r
}

/// Bind a fold round's message `(c0, c2)`, `(e0, e1)` and draw `(alpha, beta)`: the claim becomes
/// `q(alpha) + beta (e0 + alpha e1)`.
fn fold_challenge<E: ChallengeField>(t: &mut BinTranscript, claim: &mut E, [c0, c2]: [E; 2], [e0, e1]: [E; 2]) -> (E, E) {
    let c1 = *claim ^ c2;
    t.absorb_ext(b"binpcs/sumcheck", &[c0, c2]);
    t.absorb_ext(b"binpcs/fold_terms", &[e0, e1]);
    let alpha: E = t.challenge_field();
    let beta = t.challenge_field();
    *claim = c0 ^ (alpha * (c1 ^ (alpha * c2))) ^ (beta * (e0 ^ (alpha * e1)));
    (alpha, beta)
}

/// Hypercube values `P(y)` (`y in {0, 1}^k`) to the multilinear monomial coefficients, and back:
/// the transform is its own inverse over `GF(2)`.
fn hypercube_monomial_transform<E: ChallengeField>(v: &mut [E]) {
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
pub(crate) fn for_each_inner_symbol(fibers: &[usize], k: usize, known: &[usize], mut f: impl FnMut(usize, usize, Option<usize>)) {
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
pub fn lane_evals<E: ChallengeField>(n_words: usize, word: impl Fn(usize) -> u64 + Sync, z_hi: &[E]) -> [E; 64] {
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
pub fn lane_evals_strided<E: ChallengeField>(
    n_rows: usize,
    stride: usize,
    word: impl Fn(usize) -> u64 + Sync,
    z_hi: &[E],
) -> Vec<[E; 64]> {
    lane_evals_by(n_rows, stride, word, &StreamingEq::new(z_hi))
}

/// [`lane_evals_strided`] with the row weights of `eq_hi` (`eq(z_hi, .)`, or the monomials
/// `z_hi^c` for rows of coefficients).
fn lane_evals_by<E: ChallengeField>(n_rows: usize, stride: usize, word: impl Fn(usize) -> u64 + Sync, eq_hi: &StreamingEq<E>) -> Vec<[E; 64]> {
    // One word per row and one low block: every group of 64 weights is used
    // just once. There is no high factor, for either eq or monomial weights.
    if stride == 1 && n_rows >= 8 && n_rows == eq_hi.total_len() && n_rows == eq_hi.lo_len() {
        dsig_field::traffic::stream(n_rows * core::mem::size_of::<u64>(), 0);
        let lo = eq_hi.lo_table();
        return vec![crate::poly::bit_column_sums(n_rows, |at, out| out.copy_from_slice(&lo[at..at + out.len()]), word)];
    }
    lane_evals_multi(n_rows, stride, word, &[eq_hi]).pop().expect("one weight")
}

/// [`lane_evals_by`] for several row weights at once (`eqs`, one split of the cube): one pass
/// over the words for as many weights as a block's partial sums keep in cache, each group of 64
/// rows read and transposed once for all of them; `out[i][q]` are the lanes of word `q` of a row
/// under `eqs[i]`.
pub fn lane_evals_multi<E: ChallengeField>(n_rows: usize, stride: usize, word: impl Fn(usize) -> u64 + Sync, eqs: &[&StreamingEq<E>]) -> Vec<Vec<[E; 64]>> {
    assert!(!eqs.is_empty(), "one weight at least");
    assert!(eqs.iter().all(|e| e.total_len() == n_rows), "one row per point of the high cube");
    assert!(stride >= 1, "at least one word per row");
    // A block's partial sums of all the weights stay in a core's L2 (256 KiB): more weights than
    // that go in several passes.
    let per_weight = stride * 64 * core::mem::size_of::<E>();
    let fit = ((256usize << 10) / per_weight).max(1);
    eqs.chunks(fit).flat_map(|group| lane_evals_group(n_rows, stride, &word, group)).collect()
}

/// [`lane_evals_multi`] for one group of weights, in one pass.
fn lane_evals_group<E: ChallengeField>(n_rows: usize, stride: usize, word: &(impl Fn(usize) -> u64 + Sync), eqs: &[&StreamingEq<E>]) -> Vec<Vec<[E; 64]>> {
    let los: Vec<&[E]> = eqs.iter().map(|e| e.lo_table()).collect();
    let lo_len = los[0].len();
    assert!(los.iter().all(|l| l.len() == lo_len), "the weights split the cube alike");
    let ne = eqs.len();
    if lo_len < 8 {
        let mut acc = vec![vec![[E::ZERO; 64]; stride]; ne];
        for y in 0..n_rows {
            for (eq_hi, acc) in eqs.iter().zip(acc.iter_mut()) {
                let e = eq_hi.eval_at(y);
                for (q, a) in acc.iter_mut().enumerate() {
                    let mut w = word(y * stride + q);
                    while w != 0 {
                        a[w.trailing_zeros() as usize] ^= e;
                        w &= w - 1;
                    }
                }
            }
        }
        return acc;
    }
    dsig_field::traffic::stream(n_rows * stride * core::mem::size_of::<u64>(), 0);
    let g_rows = lo_len.min(64);
    let groups = lo_len / g_rows;
    // Weights with one low table (claims that share their point's low coordinates) share a
    // block's partial sums: `class[i]` is the place of weight `i`'s table among the distinct ones.
    let mut distinct: Vec<&[E]> = Vec::new();
    let class: Vec<usize> = los
        .iter()
        .map(|lo| {
            distinct.iter().position(|d| d == lo).unwrap_or_else(|| {
                distinct.push(lo);
                distinct.len() - 1
            })
        })
        .collect();
    // `maps[c][g]`: the low weights `c` of group `g` of a block.
    let maps: Vec<Vec<WordBitMap<E>>> = distinct
        .iter()
        .map(|lo| {
            (0..groups)
                .map(|g| {
                    let mut wts = [E::ZERO; 64];
                    wts[..g_rows].copy_from_slice(&lo[g * g_rows..(g + 1) * g_rows]);
                    WordBitMap::new(&wts)
                })
                .collect()
        })
        .collect();
    // Per worker: the running sums (per weight, per word of a row), one block's partial sums (per
    // low table, per word) and the words with a nonzero bit in the block.
    let fresh = || {
        let part: Vec<Vec<BitSums<E>>> = distinct.iter().map(|_| (0..stride).map(|_| BitSums::new(64)).collect()).collect();
        (vec![vec![[E::ZERO; 64]; stride]; ne], part, vec![false; stride])
    };
    let (acc, _, _) = par::fold_range(
        n_rows / lo_len,
        1,
        fresh,
        |(mut acc, mut part, mut any), blk| {
            let scales: Vec<E> = eqs.iter().map(|e| e.block_scale(blk)).collect();
            if scales.iter().all(|&x| x == E::ZERO) {
                return (acc, part, any);
            }
            let live: Vec<bool> = (0..distinct.len()).map(|c| class.iter().zip(&scales).any(|(&i, &x)| i == c && x != E::ZERO)).collect();
            let base = blk * lo_len;
            any.iter_mut().for_each(|a| *a = false);
            for g in 0..groups {
                let row = base + g_rows * g;
                for q in 0..stride {
                    let mut planes = [0u64; 64];
                    let mut or_all = 0u64;
                    for (k, slot) in planes.iter_mut().take(g_rows).enumerate() {
                        let w = word((row + k) * stride + q);
                        *slot = w;
                        or_all |= w;
                    }
                    if or_all == 0 {
                        continue;
                    }
                    any[q] = true;
                    transpose64(&mut planes);
                    for ((maps, part), &live) in maps.iter().zip(&mut part).zip(&live) {
                        if live {
                            part[q].add(&maps[g], &planes);
                        }
                    }
                }
            }
            for (c, part) in part.iter_mut().enumerate().filter(|(c, _)| live[*c]) {
                for q in (0..stride).filter(|&q| any[q]) {
                    let sums = part[q].take();
                    for (i, &scale) in scales.iter().enumerate().filter(|&(i, &x)| class[i] == c && x != E::ZERO) {
                        mul_add_slice(scale, sums, &mut acc[i][q]);
                    }
                }
            }
            (acc, part, any)
        },
        |(mut a, p, f), (b, _, _)| {
            for (xs, ys) in a.iter_mut().zip(&b) {
                for (x, y) in xs.iter_mut().zip(ys) {
                    for u in 0..64 {
                        x[u] ^= y[u];
                    }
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
pub fn open<E: ChallengeField>(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    t: &mut BinTranscript,
) -> Result<BinPcsProof<E>, BinPcsError> {
    open_inner(Binding::Bare, params, state, claims, None, OpenPow::Internal, None, t).map(|(p, _)| p)
}

/// [`open`] with a claim on the committed words beside the evaluation claims ([`WordClaim`]).
pub fn open_with_words<E: ChallengeField>(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    words: &WordClaim<E>,
    t: &mut BinTranscript,
) -> Result<BinPcsProof<E>, BinPcsError> {
    open_inner(Binding::Bare, params, state, claims, Some(words), OpenPow::Internal, None, t).map(|(p, _)| p)
}

/// The verifier's coins of an opening as its prover drew them: the claim-batching `eta`, the
/// ring-switching `alpha`, every fold round's `(alpha, beta)` and the opened stage-0 fiber
/// indices (sorted, distinct). For a prover-side check of what the opening shows
/// ([`uniform::UniformPlan::general_position`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpeningCoins<E = BinExt> {
    pub eta: E,
    pub ring_alpha: E,
    pub folds: Vec<(E, E)>,
    pub queries: Vec<usize>,
}

/// [`open`] with an optional word claim, returning the coins it drew beside the proof.
pub fn open_with_coins<E: ChallengeField>(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof<E>, OpeningCoins<E>), BinPcsError> {
    open_inner_internal(Binding::Bare, params, state, claims, words, None, t).map(|(p, _, coins)| (p, coins))
}

/// Open `claims` against `state`, also extracting each stage's `2^min(canopy_depth, height)`
/// depth-`canopy_depth` Merkle canopy nodes as prover hints for recursive verification.
pub fn open_with_canopy<E: ChallengeField>(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    canopy_depth: usize,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof<E>, Vec<Vec<BinDigest>>), BinPcsError> {
    open_inner(Binding::Bare, params, state, claims, None, OpenPow::Internal, Some(canopy_depth), t)
}

/// Open `claims` against `state` using an external consensus PoW header/nonce (`external_pow`)
/// bound before query sampling (`b"binpcs/ext_pow"`). Returns [`BinPcsError::Pow`] if `params.pow_bits > 0`
/// and the squeezed word's low `pow_bits` bits are nonzero.
pub fn open_with_external_pow<E: ChallengeField>(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    external_pow: &[u8],
    t: &mut BinTranscript,
) -> Result<BinPcsProof<E>, BinPcsError> {
    open_inner(Binding::Bare, params, state, claims, None, OpenPow::External(external_pow), None, t).map(|(p, _)| p)
}

/// Open `claims` with an external consensus-PoW mining callback invoked on the exact pre-query
/// transcript (right after absorbing `b"binpcs/final"`). Returns `(proof, external_pow_bytes)`.
pub fn open_with_external_pow_miner<E: ChallengeField>(
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    t: &mut BinTranscript,
    mine: impl FnOnce(&BinTranscript) -> Vec<u8>,
) -> Result<(BinPcsProof<E>, Vec<u8>), BinPcsError> {
    open_inner_with_miner(Binding::Bare, params, state, claims, None, None, t, mine).map(|(p, ext, _)| (p, ext))
}

/// [`open`] for an opening inside a proof that bound `bound` before it.
pub fn open_bound<E: ChallengeField>(
    bound: &BoundStatement,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    t: &mut BinTranscript,
) -> Result<BinPcsProof<E>, BinPcsError> {
    open_inner(Binding::InProof(bound), &bound.params, state, claims, None, OpenPow::Internal, None, t).map(|(p, _)| p)
}

/// [`open_with_coins`] for an opening inside a proof that bound `bound` before it.
pub fn open_bound_with_coins<E: ChallengeField>(
    bound: &BoundStatement,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof<E>, OpeningCoins<E>), BinPcsError> {
    open_inner_internal(Binding::InProof(bound), &bound.params, state, claims, words, None, t).map(|(p, _, coins)| (p, coins))
}

/// [`open_with_canopy`] for an opening inside a proof that bound `bound` before it.
pub fn open_bound_with_canopy<E: ChallengeField>(
    bound: &BoundStatement,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    canopy_depth: usize,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof<E>, Vec<Vec<BinDigest>>), BinPcsError> {
    open_inner(Binding::InProof(bound), &bound.params, state, claims, None, OpenPow::Internal, Some(canopy_depth), t)
}

/// [`open_with_external_pow`] for an opening inside a proof that bound `bound` before it.
pub fn open_bound_with_external_pow<E: ChallengeField>(
    bound: &BoundStatement,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    external_pow: &[u8],
    t: &mut BinTranscript,
) -> Result<BinPcsProof<E>, BinPcsError> {
    open_inner(Binding::InProof(bound), &bound.params, state, claims, None, OpenPow::External(external_pow), None, t).map(|(p, _)| p)
}

fn open_inner<E: ChallengeField>(
    binding: Binding<'_>,
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    pow_mode: OpenPow<'_>,
    canopy_depth: Option<usize>,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof<E>, Vec<Vec<BinDigest>>), BinPcsError> {
    let mut fixed = match pow_mode {
        OpenPow::Internal => None,
        OpenPow::External(bytes) => Some(bytes.to_vec()),
    };
    let use_external = fixed.is_some();
    if use_external {
        let ext = fixed.take().unwrap();
        open_inner_with_miner(binding, params, state, claims, words, canopy_depth, t, |_| ext).map(|(p, _, c)| (p, c))
    } else {
        open_inner_internal(binding, params, state, claims, words, canopy_depth, t).map(|(p, c, _)| (p, c))
    }
}

fn open_inner_internal<E: ChallengeField>(
    binding: Binding<'_>,
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    canopy_depth: Option<usize>,
    t: &mut BinTranscript,
) -> Result<(BinPcsProof<E>, Vec<Vec<BinDigest>>, OpeningCoins<E>), BinPcsError> {
    open_pre_and_post(binding, params, state, claims, words, canopy_depth, t, |t_pre, pow_bits| {
        let nonce = if pow_bits > 0 {
            t_pre.find_pow_nonce(b"binpcs/pow", pow_bits, None)
        } else {
            0
        };
        t_pre.absorb_word(b"binpcs/pow", nonce);
        let w = t_pre.draw_word();
        if pow_bits > 0 && (w & ((1u64 << pow_bits) - 1)) != 0 {
            return Err(BinPcsError::Pow);
        }
        Ok((nonce, Vec::new()))
    })
    .map(|(p, _, c, coins)| (p, c, coins))
}

fn open_inner_with_miner<E: ChallengeField>(
    binding: Binding<'_>,
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    canopy_depth: Option<usize>,
    t: &mut BinTranscript,
    mine: impl FnOnce(&BinTranscript) -> Vec<u8>,
) -> Result<(BinPcsProof<E>, Vec<u8>, Vec<Vec<BinDigest>>), BinPcsError> {
    let mut mine_opt = Some(mine);
    open_pre_and_post(binding, params, state, claims, words, canopy_depth, t, |t_pre, pow_bits| {
        if pow_bits == 0 {
            return Err(BinPcsError::Shape);
        }
        let ext = (mine_opt.take().expect("called once"))(t_pre);
        t_pre.absorb_header(b"binpcs/ext_pow", &ext);
        let w = t_pre.draw_word();
        if (w & ((1u64 << pow_bits) - 1)) != 0 {
            return Err(BinPcsError::Pow);
        }
        Ok((0, ext))
    })
    .map(|(p, ext, c, _)| (p, ext, c))
}

fn open_pre_and_post<E: ChallengeField>(
    binding: Binding<'_>,
    params: &BinPcsParams,
    state: &BinProverState,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    canopy_depth: Option<usize>,
    t: &mut BinTranscript,
    mut apply_pow: impl FnMut(&mut BinTranscript, u32) -> Result<(u64, Vec<u8>), BinPcsError>,
) -> Result<(BinPcsProof<E>, Vec<u8>, Vec<Vec<BinDigest>>, OpeningCoins<E>), BinPcsError> {
    if *params != state.params || state.is_aside()
        || (params.uses_keccak_merkle() && params.encoding != OpeningEncoding::Merged)
    {
        return Err(BinPcsError::Shape);
    }
    let mut trace = PhaseTrace::start();
    bind_statement(binding, params, &state.commitment, claims, words, t)?;
    if let Some(accel) = &state.accel {
        return accel.with(|a| E::accelerated(a).open_after_bind(params, claims, words, canopy_depth, t, &mut apply_pow));
    }

    // 1. Compute `s^(i)_u = m~(u, z^(i)_hi) = sum_c z^(i)_hi^c coeff_u(c)` for each claim `i`, from
    //    the novel-basis (= multilinear monomial) coefficients the commitment kept.
    //    The first stage runs on per-block lanes ([`first_stage`]), whose sum over the block
    //    positions is `s^(i)`.
    let coeffs = &state.coeffs[..];
    let k0 = params.fold_schedule[0];
    let zs: Vec<&[E]> = claims.iter().map(|(z, _)| &z[..]).collect();
    let banks = first_stage::ClaimBanks::many(coeffs, &zs, k0);
    let mut lane_evals = Vec::with_capacity(claims.len());
    for bank in &banks {
        let s_vec = bank.lanes();
        t.absorb_ext(b"binpcs/lanes", &s_vec);
        lane_evals.push(s_vec);
    }

    let eta = t.challenge_field();
    let alpha: E = t.challenge_field();
    let mut coins = OpeningCoins { eta, ring_alpha: alpha, folds: Vec::with_capacity(params.total_folds()), queries: Vec::new() };
    let pows = powers_alpha(alpha);

    // Combine claims by powers of `eta`: `combined_s[u] = sum_i eta^i s^(i)_u`.
    let mut eta_pows = Vec::with_capacity(claims.len());
    let mut cur_eta = E::ONE;
    for _ in 0..claims.len() {
        eta_pows.push(cur_eta);
        cur_eta *= eta;
    }
    let mut combined_s = [E::ZERO; 64];
    for (s, &ep) in lane_evals.iter().zip(&eta_pows) {
        for u in 0..64 {
            combined_s[u] ^= ep * s[u];
        }
    }
    let mut sigma = ring_sigma(&combined_s, &pows);
    // A word claim enters at `eta^K`: its value here, its weight through the first stage
    // ([`first_stage::WordStage`], from the words of the blocks its terms reach).
    let word_stage = words.map(|wc| {
        sigma ^= cur_eta * wc.value;
        let rows = <[GF2_64] as first_stage::StageCoeffs<E>>::gather_blocks(coeffs, first_stage::WordStage::block_mask(wc, k0), k0);
        first_stage::WordStage::new(wc, cur_eta, k0, rows)
    });

    // The ring-switching weight in the dual of the novel basis:
    // `W^(c) = phi_alpha(sum_i eta^i z^(i)_hi^c)`, the Möbius transpose of
    // `W(y) = phi_alpha(sum_i eta^i eq(z^(i)_hi, y))` (`sum_(y >= c) eq(z, y) = z^c`), so that
    // `sum_y P(y) W(y) = <p, W^>` for `p` the committed polynomial's novel-basis (= multilinear
    // monomial) coefficients. Each claim's factored monomial table (`<= 80 KiB`) streams into the
    // weight block by block, in the pass of the first round's message ([`first_round`]).
    trace.lap(format_args!("open: {} claims' lanes", claims.len()));

    // 2. One sum-check `<p, W^> = sigma` over the `word_vars` variables, lowest first, in coefficient
    //    form. Its first `total_folds` rounds also fold the code with the affine combiner
    //    `A + (alpha + beta Y) B` (lockstep BaseFold, a tree after every stage but the last): the
    //    round sends `(c0, c2)` and `(e0, e1)`, and the polynomial becomes
    //    `p_e + alpha p_o + beta low(Y p_o)` with one high coefficient past its `2^m` low ones. The
    //    prover then sends the final polynomial (`2^final_vars` low coefficients and the high one)
    //    and the last `final_vars` rounds run on its low part. Each round's fold and the next
    //    round's message are one pass over the tables ([`fold_round`]); a message does not depend
    //    on the code folds or the trees, only its place in the transcript does.
    let d0 = params.word_vars + params.log_inv_rate;
    let subs = params.subspaces(params.word_vars + 1);
    let total_folds = params.total_folds();
    assert!(total_folds >= 1, "the opening folds at least once");
    // `Y` is the coordinate of the step the fold lands on, on `2^m` coefficients, `m = word_vars - step - 1`.
    let scales_at = |step: usize| subs.times_y_scales(step + 1, params.word_vars - step - 1);
    let mut scales = scales_at(0);
    let (mut w_table, mut msg): (Vec<E>, RoundMessage<E>) = (Vec::new(), ([E::ZERO; 2], [E::ZERO; 2]));
    let mut claim = sigma;
    let mut sumcheck = Vec::with_capacity(params.word_vars);
    let mut fold_terms = Vec::with_capacity(total_folds);
    let mut inner_roots = Vec::with_capacity(params.fold_schedule.len() - 1);
    let mut inner_trees: Vec<(Vec<E>, BinMerkleTree, usize)> = Vec::with_capacity(params.fold_schedule.len() - 1);
    let mut canopies: Vec<Vec<BinDigest>> = Vec::with_capacity(if canopy_depth.is_some() { params.fold_schedule.len() } else { 0 });
    if let Some(depth) = canopy_depth {
        canopies.push(state.stage0_canopy(depth));
    }
    let mut p_cur: Vec<E> = Vec::new();
    let mut high = E::ZERO;
    let mut step = 0usize;
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        let stage_first = step;
        let mut stage_coins = Vec::with_capacity(k_fold);
        let bank_stage = (stage_idx == 0).then_some(&banks[..]);
        if let Some(banks) = bank_stage {
            let stage_scales: Vec<Vec<GF2_64>> = (0..k_fold).map(scales_at).collect();
            let next_scales = (k_fold < total_folds).then(|| scales_at(k_fold));
            let after = match &next_scales {
                Some(next_scales) => first_stage::After::Fold(next_scales),
                None if params.final_vars > 0 => first_stage::After::Tail,
                None => first_stage::After::End,
            };
            let stage_claims: Vec<first_stage::StageClaim<'_, E>> = banks
                .iter()
                .zip(&eta_pows)
                .map(|(cb, &ep)| first_stage::StageClaim { banks: core::slice::from_ref(cb), ep, outside: E::ONE })
                .collect();
            let cols = first_stage::HostColumns::new(vec![coeffs], vec![E::ONE], k_fold);
            let out = first_stage::run(
                cols, &stage_claims, &pows, word_stage.as_ref(), &stage_scales, after, t, &mut claim, &mut sumcheck, &mut fold_terms, &mut coins,
            );
            ((p_cur, w_table), msg, high, stage_coins) = (out.tables, out.msg, out.high, out.coins);
            if let Some(next_scales) = next_scales {
                scales = next_scales;
            }
            step = k_fold;
        }
        for _ in 0..if bank_stage.is_some() { 0 } else { k_fold } {
            let m = params.word_vars - step - 1;
            let (c, e) = msg;
            sumcheck.push(c);
            fold_terms.push(e);
            let (alpha, beta) = fold_challenge(t, &mut claim, c, e);
            stage_coins.push((alpha, beta));
            coins.folds.push((alpha, beta));
            let top = if step == 0 { E::from_gf64(coeffs[coeffs.len() - 1]) } else { p_cur[p_cur.len() - 1] };
            high ^= beta * top.mul_gf64(scales[m]);
            let next_scales = (step + 1 < total_folds).then(|| scales_at(step + 1));
            let next = match &next_scales {
                Some(next_scales) => NextRound::Fold(next_scales),
                None if params.final_vars > 0 => NextRound::Tail,
                None => NextRound::End,
            };
            (p_cur, w_table, msg) = if step == 0 {
                fold_round(coeffs, &w_table, alpha, Some((beta, &scales)), next)
            } else {
                fold_round(&p_cur, &w_table, alpha, Some((beta, &scales)), next)
            };
            if let Some(next_scales) = next_scales {
                scales = next_scales;
            }
            step += 1;
        }
        trace.lap(format_args!("open: stage {stage_idx}, {k_fold} rounds"));
        // The stage's code folds, which no message of the stage depends on: all at once, to the
        // next stage's tree. The last stage has no tree (the verifier encodes the final
        // polynomial itself), so its code is not folded. Stage 1's code is the code of the
        // polynomial stage 0 folded to ([`encode_stage`]: `2^(word_vars - k0)` coefficients,
        // instead of reading the `2^d0` words of the committed code); later ones fold the code
        // before, which is already that small.
        if stage_idx + 1 < params.fold_schedule.len() {
            let next_fold = params.fold_schedule[stage_idx + 1];
            let tree_id = (stage_idx + 1) as u64;
            let (code_ext, tree) = if let Some(device) = code_device::device_for(E::WORDS << (d0 - step)) {
                code_device::stage_code(device.as_ref(), params, &subs, step, tree_id, next_fold, &p_cur, high)
            } else {
                let code_ext = match inner_trees.last() {
                    None if state.tree0.as_ref().is_some_and(|tree| tree.num_leaves() < 1 << (d0 - step)) => {
                        streamed::encode_folded(params, &subs, step, &p_cur, high)
                    }
                    None => encode_stage(params, &subs, step, &p_cur, high),
                    Some((code, _, _)) => fold_code(Code::Ext(code), stage_first, &stage_coins, &subs),
                };
                trace.lap(format_args!("open: stage {stage_idx}, {k_fold} code folds"));
                let tree = params.merkle_hash().tree_of_ext_fibers(tree_id, &code_ext, 1 << next_fold);
                (code_ext, tree)
            };
            if let Some(depth) = canopy_depth {
                canopies.push(tree.level(depth).to_vec());
            }
            let root = tree.root();
            t.absorb_digest_at(b"binpcs/inner_root", &root, params.digest_width());
            inner_roots.push(root);
            inner_trees.push((code_ext, tree, next_fold));
            trace.lap(format_args!("open: tree {}", stage_idx + 1));
        }
    }
    let mut final_coeffs = p_cur.clone();
    final_coeffs.push(high);
    t.absorb_ext(b"binpcs/final", &final_coeffs);
    for i in 0..params.final_vars {
        let (c, _) = msg;
        sumcheck.push(c);
        let r = sumcheck_challenge(t, &mut claim, c);
        let next = if i + 1 < params.final_vars { NextRound::Tail } else { NextRound::End };
        (p_cur, w_table, msg) = fold_round(&p_cur, &w_table, r, None, next);
    }
    debug_assert!(words.is_some() || claim == p_cur[0] * w_table[0], "the sum-check ends at the folded polynomial and weight");
    drop((p_cur, w_table));

    // Optional pre-query `[HKKTW26]` PoW grinding or external consensus PoW binding.
    let (pow_nonce, ext_pow) = apply_pow(t, params.pow_bits)?;
    trace.lap(format_args!("open: final rounds and grinding ({} bits)", params.pow_bits));

    // 4. Sample correlated query trajectories on Tree 0's fiber index space `0 .. 2^(d0 - fold0)`.
    let top_fiber_bits = d0 - params.fold_schedule[0];
    let drawn = draw_queries(params.queries, top_fiber_bits, t);
    let mut queries = drawn.clone();
    queries.sort_unstable();
    queries.dedup();
    coins.queries.clone_from(&queries);

    if params.encoding == OpeningEncoding::CanopyPaths {
        let (openings, paths_canopies) = canopy_path_openings(params, state, &inner_trees, &drawn);
        trace.lap(format_args!("open: queries"));
        return Ok((
            BinPcsProof { lane_evals, sumcheck, fold_terms, inner_roots, final_coeffs, openings, pow_nonce, canopies: paths_canopies, digest_width: params.digest_width() },
            ext_pow,
            canopies,
            coins,
        ));
    }

    let mut openings = Vec::with_capacity(params.fold_schedule.len());
    // Stage 0 opening (`GF2_64` fibers).
    openings.push(state.open_stage0(&queries));
    // Later stage openings (`E` fibers): after folding stage `i`, fiber index `q` lands at codeword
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
        BinPcsProof { lane_evals, sumcheck, fold_terms, inner_roots, final_coeffs, openings, pow_nonce, canopies: Vec::new(), digest_width: params.digest_width() },
        ext_pow,
        canopies,
        coins,
    ))
}

/// The canopy-path openings of the drawn queries `drawn` (in drawn order, repeats kept): per
/// stage, each query's fiber (after stage 0 without the one symbol the verifier folds from the
/// stage before) and its path to depth [`BinPcsParams::canopy_depth`]; and per stage the canopy.
fn canopy_path_openings<E: ChallengeField>(
    params: &BinPcsParams,
    state: &BinProverState,
    inner_trees: &[(Vec<E>, BinMerkleTree, usize)],
    drawn: &[usize],
) -> (Vec<TreeOpening<E>>, Vec<Vec<BinDigest>>) {
    let mut openings = Vec::with_capacity(params.fold_schedule.len());
    let mut canopies = Vec::with_capacity(params.fold_schedule.len());
    let tree0 = state.tree0.as_ref().expect("CPU tree0 present");
    let height = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
    let c0 = params.canopy_depth(height);
    openings.push(if tree0.num_leaves() < 1 << height {
        streamed::paths(state, tree0, drawn, c0)
    } else {
        let siblings = drawn.iter().flat_map(|&q| tree0.path(q, c0)).collect();
        TreeOpening { base_fibers: state.fibers(drawn), ext_fibers: Vec::new(), siblings }
    });
    canopies.push(tree0.level(c0).to_vec());
    let mut prev: Vec<usize> = drawn.to_vec();
    for (code, tree, k) in inner_trees {
        let width = 1usize << *k;
        let c = params.canopy_depth(tree.num_leaves().trailing_zeros() as usize);
        let mut ext_fibers = Vec::with_capacity(drawn.len() * (width - 1));
        let mut siblings = Vec::new();
        for q in &mut prev {
            let fiber = *q >> *k;
            let folded = *q & (width - 1);
            ext_fibers.extend((0..width).filter(|&off| off != folded).map(|off| code[fiber * width + off]));
            siblings.extend(tree.path(fiber, c));
            *q = fiber;
        }
        openings.push(TreeOpening { base_fibers: Vec::new(), ext_fibers, siblings });
        canopies.push(tree.level(c).to_vec());
    }
    (openings, canopies)
}

/// Verify `proof` for `claims` against `commitment`: the field's own verifier
/// ([`ChallengeField::verify_opening`]), at `GF(2^320)` the compiled Lean `BinPcsC.verifyBoundAll`
/// with the bare binding.
pub fn verify<E: ChallengeField>(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    proof: &BinPcsProof<E>,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    E::verify_opening(Binding::Bare, params, commitment, claims, None, proof, FiberWire::Full, t)
}

/// [`verify`] with a claim on the committed words beside the evaluation claims ([`WordClaim`]).
pub fn verify_with_words<E: ChallengeField>(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    words: &WordClaim<E>,
    proof: &BinPcsProof<E>,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    E::verify_opening(Binding::Bare, params, commitment, claims, Some(words), proof, FiberWire::Full, t)
}

/// Verify `proof` for `claims` against `commitment` with an external consensus PoW header/nonce
/// (`external_pow`) bound under `b"binpcs/ext_pow"` before query sampling.
pub fn verify_with_external_pow<E: ChallengeField>(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    proof: &BinPcsProof<E>,
    external_pow: &[u8],
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    verify_inner(Binding::Bare, params, commitment, claims, None, proof, Some(external_pow), FiberWire::Full, t)
}

/// [`verify`] for an opening inside a proof that bound `bound` before it: the field's own verifier
/// ([`ChallengeField::verify_opening`]), at `GF(2^320)` the compiled Lean `BinPcsC.verifyBoundAll`
/// with the binding of an opening inside a proof.
pub fn verify_bound<E: ChallengeField>(
    bound: &BoundStatement,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    proof: &BinPcsProof<E>,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    E::verify_opening(Binding::InProof(bound), &bound.params, commitment, claims, None, proof, FiberWire::Full, t)
}

/// The opening's verifier as the Rust replay (`verify_inner`): the verifier at a field the compiled
/// `BinPcsC` has no width for yet (`GF(2^192)`), and at `GF(2^320)` for the statements it does not
/// cover (the canopy-path encoding, the reduced fiber encoding).
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_replay<E: ChallengeField>(
    binding: Binding<'_>,
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    proof: &BinPcsProof<E>,
    wire: FiberWire,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    verify_inner(binding, params, commitment, claims, words, proof, None, wire, t)
}

/// [`verify_with_words`] for an opening inside a proof that bound `bound` before it (`pub(crate)`:
/// `Binding::InProof` absorbs no external `WordClaim`, so only crate-internal callers whose
/// `WordClaim` is derived from verifier transcript challenges may invoke it, closing `H-08`).
pub(crate) fn verify_bound_with_words<E: ChallengeField>(
    bound: &BoundStatement,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    proof: &BinPcsProof<E>,
    wire: FiberWire,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    E::verify_opening(Binding::InProof(bound), &bound.params, commitment, claims, words, proof, wire, t)
}

/// [`verify_with_external_pow`] for an opening inside a proof that bound `bound` before it.
pub fn verify_bound_with_external_pow<E: ChallengeField>(
    bound: &BoundStatement,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    proof: &BinPcsProof<E>,
    external_pow: &[u8],
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    verify_inner(Binding::InProof(bound), &bound.params, commitment, claims, None, proof, Some(external_pow), FiberWire::Full, t)
}

/// Cross-runtime test vectors for the most recent successful single-stage
/// merged verification on this thread. Values are recovered by the verifier.
#[cfg(feature = "verification-trace")]
pub mod verification_trace {
    use super::*;
    #[derive(Debug)]
    pub struct Trace<E = BinExt> {
        pub state: [u64; 25],
        pub sigma: E,
        pub end_state: [u64; 25],
        pub claim: E,
        pub low_mle: E,
        pub folds: Vec<(E, E)>,
        pub tail: Vec<E>,
        pub queries: Vec<usize>,
        pub base_fibers: Vec<GF2_64>,
    }
    std::thread_local! {
        /// A `Trace<E>` at the field `E` of the verification it records.
        static LAST: std::cell::RefCell<Option<Box<dyn std::any::Any>>> = const { std::cell::RefCell::new(None) };
    }
    pub(super) fn record<E: ChallengeField>(trace: Trace<E>) {
        LAST.with(|last| last.replace(Some(Box::new(trace))));
    }
    /// The last trace, if it was recorded at `GF(2^320)`; it is removed either way.
    pub fn take() -> Option<Trace> {
        LAST.with(|last| last.take())?.downcast().ok().map(|trace| *trace)
    }
}

/// On an opening the Rust replay refuses at `reason`: the replay's verdict `replay` names that
/// check, and the field's own verifier (`own`: [`verify`], [`verify_with_words`], [`verify_bound`])
/// refuses the opening too, as [`BinPcsError::Refused`] at `GF(2^320)` (the compiled `BinPcsC`, in
/// the merged encoding with full fibers) and as the replay does at the other fields.
#[cfg(test)]
pub(crate) fn assert_refused_at<E: ChallengeField>(
    own: Result<(), BinPcsError>,
    replay: Result<(), BinPcsError>,
    reason: BinPcsError,
    what: &str,
) {
    assert_eq!(replay, Err(reason.clone()), "{what}: the replay's check");
    assert_eq!(own, Err(if E::BITS == 320 { BinPcsError::Refused } else { reason }), "{what}: the field's verifier");
}

fn verify_inner<E: ChallengeField>(
    binding: Binding<'_>,
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<E>, E)],
    words: Option<&WordClaim<E>>,
    proof: &BinPcsProof<E>,
    external_pow: Option<&[u8]>,
    wire: FiberWire,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    let mut trace = PhaseTrace::start();
    let canonical = params.canonical()?;
    if *params != canonical {
        return Err(BinPcsError::Shape);
    }
    bind_statement(binding, params, commitment, claims, words, t)?;
    let total_folds = params.word_vars - params.final_vars;
    let n_stages = params.fold_schedule.len();
    if proof.lane_evals.len() != claims.len()
        || proof.sumcheck.len() != params.word_vars
        || proof.inner_roots.len() != n_stages - 1
        || proof.fold_terms.len() != total_folds
        || proof.final_coeffs.len() != (1 << params.final_vars) + 1
        || proof.openings.len() != n_stages
        || proof.digest_width != params.digest_width()
        || !proof.digests_hold_width()
    {
        return Err(BinPcsError::Shape);
    }

    for (s, (z, expected)) in proof.lane_evals.iter().zip(claims) {
        t.absorb_ext(b"binpcs/lanes", s);
        let eq_lo = eq_table(&z[..6]);
        let got = s.iter().zip(&eq_lo).fold(E::ZERO, |acc, (&su, &eu)| acc ^ (su * eu));
        if got != *expected {
            return Err(BinPcsError::RingSwitch);
        }
    }

    let eta = t.challenge_field();
    let alpha: E = t.challenge_field();
    let pows = powers_alpha(alpha);
    let mut eta_pows = Vec::with_capacity(claims.len());
    let mut cur_eta = E::ONE;
    for _ in 0..claims.len() {
        eta_pows.push(cur_eta);
        cur_eta *= eta;
    }
    let mut combined_s = [E::ZERO; 64];
    for (s, &ep) in proof.lane_evals.iter().zip(&eta_pows) {
        for u in 0..64 {
            combined_s[u] ^= ep * s[u];
        }
    }
    let mut sigma = ring_sigma(&combined_s, &pows);
    if let Some(wc) = words {
        sigma ^= cur_eta * wc.value;
    }

    // Replay the sum-check: its first `total_folds` rounds draw the fold challenges `(alpha, beta)`,
    // an inner root after every stage but the last, then the final polynomial and the last
    // `final_vars` rounds.
    #[cfg(feature = "verification-trace")]
    let state = (!t.is_evm()).then(|| *t.state());
    let mut claim = sigma;
    let mut r_prime = Vec::with_capacity(params.word_vars);
    let mut fold_challenges = Vec::with_capacity(total_folds);
    let mut rounds = proof.sumcheck.iter();
    let mut terms = proof.fold_terms.iter();
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            let (alpha, beta) = fold_challenge(t, &mut claim, *rounds.next().expect("word_vars rounds"), *terms.next().expect("total_folds terms"));
            r_prime.push(alpha);
            fold_challenges.push((alpha, beta));
        }
        if stage_idx + 1 < n_stages {
            t.absorb_digest_at(b"binpcs/inner_root", &proof.inner_roots[stage_idx], params.digest_width());
        }
    }
    t.absorb_ext(b"binpcs/final", &proof.final_coeffs);
    for msg in rounds {
        r_prime.push(sumcheck_challenge(t, &mut claim, *msg));
    }

    // The sum-check ends in `P_low~(r_tail) W~(r')`, `r' = (alphas, r_tail)`: `P_low` the final
    // polynomial's low coefficients read as a multilinear's monomial coefficients, `W~(r')` the
    // `phi_alpha`-weighted `eq` the verifier evaluates.
    let low = 1usize << params.final_vars;
    let mut final_hyp = proof.final_coeffs[..low].to_vec();
    hypercube_monomial_transform(&mut final_hyp);
    let final_mle = crate::poly::mle_eval(&final_hyp, &r_prime[total_folds..]);
    #[cfg(feature = "verification-trace")]
    let end_state = (!t.is_evm()).then(|| *t.state());
    let frob = RingFrobCoeffs::new(&pows);
    let mut w_eval = frob.eval_sum(
        &r_prime,
        claims.iter().zip(&eta_pows).map(|((z, _), &ep)| (&z[6..], ep)),
    );
    if let Some(wc) = words {
        w_eval ^= cur_eta * wc.mle(&r_prime);
    }
    if claim != final_mle * w_eval {
        return Err(BinPcsError::Sumcheck);
    }

    // Verify pre-query `[HKKTW26]` PoW grinding or external consensus PoW before sampling queries
    // (`notes/wire.md` 2.4): the internal route always absorbs `pow_nonce` (`0` when `pow_bits == 0`)
    // and draws the grinding word.
    match external_pow {
        None => {
            if params.pow_bits == 0 && proof.pow_nonce != 0 {
                return Err(BinPcsError::Shape);
            }
            t.absorb_word(b"binpcs/pow", proof.pow_nonce);
            let w = t.draw_word();
            if params.pow_bits > 0 && (w & ((1u64 << params.pow_bits) - 1)) != 0 {
                return Err(BinPcsError::Pow);
            }
        }
        Some(ext) => {
            if proof.pow_nonce != 0 || params.pow_bits == 0 {
                return Err(BinPcsError::Shape);
            }
            t.absorb_header(b"binpcs/ext_pow", ext);
            let w = t.draw_word();
            if (w & ((1u64 << params.pow_bits) - 1)) != 0 {
                return Err(BinPcsError::Pow);
            }
        }
    }
    trace.lap(format_args!("verify: {} claims' lanes, {} sum-check rounds, last claim, grinding", claims.len(), params.word_vars));

    let d0 = params.word_vars + params.log_inv_rate;
    let subs = params.subspaces(params.word_vars + 1);

    // Sample and verify query chains across all Merkle trees.
    let top_fiber_bits = d0 - params.fold_schedule[0];
    let drawn = draw_queries(params.queries, top_fiber_bits, t);
    if wire == FiberWire::Reduced && params.encoding != OpeningEncoding::Merged {
        return Err(BinPcsError::Shape);
    }
    match params.encoding {
        OpeningEncoding::CanopyPaths => {
            let final_codeword = final_codeword(params, &proof.final_coeffs, &subs);
            let r = verify_canopy_paths(params, commitment, proof, &drawn, &fold_challenges, &subs, &final_codeword);
            trace.lap(format_args!("verify: {} queries on canopy paths", drawn.len()));
            return r;
        }
        OpeningEncoding::Merged if !proof.canopies.is_empty() => return Err(BinPcsError::Shape),
        OpeningEncoding::Merged => {}
    }
    let mut queries = drawn;
    queries.sort_unstable();
    queries.dedup();

    let expanded = if wire == FiberWire::Reduced {
        Some(reduced::expand(params, proof, &queries, &fold_challenges, &subs, &mut final_hyp)?)
    } else {
        None
    };
    let proof = expanded.as_ref().map_or(proof, |full| &full.proof);
    let fibers = OpenedFibers::rebuild(params, proof, queries, &fold_challenges, &subs)?;
    trace.lap(format_args!("verify: subspaces, {} queries drawn, fibers rebuilt and folded", fibers.stages[0].queries.len()));
    let mut d_cur = d0;
    for (stage_idx, stage) in fibers.stages.iter().enumerate() {
        let k_fold = params.fold_schedule[stage_idx];
        let width = 1usize << k_fold;
        let tree_id = stage_idx as u64;
        let expected_root = if stage_idx == 0 { commitment.root } else { proof.inner_roots[stage_idx - 1] };
        let opening = MerkleOpeningCheck {
            params, tree_id, height: d_cur - k_fold, positions: &stage.queries, width,
            siblings: &proof.openings[stage_idx].siblings, root: expected_root,
        };
        if stage_idx == 0 {
            opening.verify_gf64(&proof.openings[0].base_fibers)?;
        } else {
            opening.verify_ext(&stage.fibers)?;
        }
        d_cur -= k_fold;
    }
    trace.lap(format_args!("verify: Merkle openings of {n_stages} stages"));
    if let Some(full) = &expanded {
        // Reduced openings have one stage. Expansion evaluated the final
        // polynomial at these exact positions before rebuilding the fibers.
        if full.expected != fibers.last_folds {
            return Err(BinPcsError::FinalPoly);
        }
    } else {
        let mut evaluate = final_evaluator(params, &proof.final_coeffs, &subs, fibers.last_folds.len(), &mut final_hyp);
        for &(pos, folded) in &fibers.last_folds {
            if evaluate(pos) != folded {
                return Err(BinPcsError::FinalPoly);
            }
        }
    }
    trace.lap(format_args!("verify: final polynomial at {} positions", fibers.last_folds.len()));
    #[cfg(feature = "verification-trace")]
    if n_stages == 1 && let (Some(state), Some(end_state)) = (state, end_state) {
        verification_trace::record(verification_trace::Trace {
            state, sigma, end_state, claim, low_mle: final_mle,
            folds: fold_challenges, tail: r_prime[total_folds..].to_vec(),
            queries: fibers.stages[0].queries.clone(),
            base_fibers: proof.openings[0].base_fibers.clone(),
        });
    }
    Ok(())
}

/// The stage-0 fiber indices of the query phase, in drawn order with repeats. Tests may replace
/// the drawn indices (the transcript still draws them) to reach repeats and collapses by choice.
fn draw_queries(queries: usize, bits: usize, t: &mut BinTranscript) -> Vec<usize> {
    let drawn: Vec<usize> = (0..queries).map(|_| t.challenge_index(bits)).collect();
    #[cfg(test)]
    if let Some(chosen) = DRAWN.with(|d| d.borrow().clone()) {
        assert_eq!(chosen.len(), queries, "chosen queries: one per drawn query");
        return chosen;
    }
    drawn
}

#[cfg(test)]
thread_local! {
    static DRAWN: core::cell::RefCell<Option<Vec<usize>>> = const { core::cell::RefCell::new(None) };
}

/// Whether the verifier's check `name` is on; tests switch single checks off to show that each
/// refusal comes from the check it names.
#[cfg(not(test))]
#[inline(always)]
fn check_on(_name: &str) -> bool {
    true
}

#[cfg(test)]
thread_local! {
    static CHECKS_OFF: core::cell::RefCell<Vec<&'static str>> = const { core::cell::RefCell::new(Vec::new()) };
}

#[cfg(test)]
fn check_on(name: &str) -> bool {
    CHECKS_OFF.with(|off| !off.borrow().contains(&name))
}

/// The query phase in the canopy-path encoding: each drawn query is folded and its paths checked
/// alone ([`OpenedFibers::rebuild_openings`] on that one query), each canopy is hashed to its root
/// once.
fn verify_canopy_paths<E: ChallengeField>(
    params: &BinPcsParams,
    commitment: &BinCommitment,
    proof: &BinPcsProof<E>,
    drawn: &[usize],
    fold_challenges: &[(E, E)],
    subs: &Subspaces,
    final_codeword: &[E],
) -> Result<(), BinPcsError> {
    let n_stages = params.fold_schedule.len();
    if proof.openings.len() != n_stages || proof.canopies.len() != n_stages {
        return Err(BinPcsError::Shape);
    }
    let mut heights = Vec::with_capacity(n_stages);
    let mut d_cur = params.word_vars + params.log_inv_rate;
    for &k in &params.fold_schedule {
        heights.push(d_cur - k);
        d_cur -= k;
    }
    let n = drawn.len();
    let mut fiber_len = Vec::with_capacity(n_stages);
    for (s, (&k, &h)) in params.fold_schedule.iter().zip(&heights).enumerate() {
        let c = params.canopy_depth(h);
        let op = &proof.openings[s];
        let len = if s == 0 { 1usize << k } else { (1usize << k) - 1 };
        let (base, ext) = if s == 0 { (n * len, 0) } else { (0, n * len) };
        if op.base_fibers.len() != base || op.ext_fibers.len() != ext || op.siblings.len() != n * (h - c) || proof.canopies[s].len() != 1 << c {
            return Err(BinPcsError::Shape);
        }
        fiber_len.push(len);
        let expected = if s == 0 { commitment.root } else { proof.inner_roots[s - 1] };
        if check_on("canopy root") && params.merkle_hash().canopy_root(s as u64, h, &proof.canopies[s]) != Some(expected) {
            return Err(BinPcsError::Merkle { tree: s });
        }
    }
    for (j, &q) in drawn.iter().enumerate() {
        let one: Vec<TreeOpening<E>> = (0..n_stages)
            .map(|s| {
                let op = &proof.openings[s];
                let len = fiber_len[s];
                let base_fibers = if s == 0 { op.base_fibers[j * len..(j + 1) * len].to_vec() } else { Vec::new() };
                let ext_fibers = if s == 0 { Vec::new() } else { op.ext_fibers[j * len..(j + 1) * len].to_vec() };
                TreeOpening { base_fibers, ext_fibers, siblings: Vec::new() }
            })
            .collect();
        let fibers = OpenedFibers::rebuild_openings(params, &one, vec![q], fold_challenges, subs)?;
        for (s, stage) in fibers.stages.iter().enumerate() {
            let at = stage.queries[0];
            let leaf = if s == 0 {
                params.merkle_hash().hash_field_leaf(0, at as u64, &one[0].base_fibers)
            } else {
                params.merkle_hash().hash_field_leaf(s as u64, at as u64, &stage.fibers)
            };
            let path_len = heights[s] - params.canopy_depth(heights[s]);
            let path = &proof.openings[s].siblings[j * path_len..(j + 1) * path_len];
            if check_on("canopy path") && params.merkle_hash().climb_path(s as u64, at, leaf, path) != proof.canopies[s][at >> path_len] {
                return Err(BinPcsError::Merkle { tree: s });
            }
        }
        let (pos, folded) = fibers.last_folds[0];
        if check_on("final codeword") && final_codeword[pos] != folded {
            return Err(BinPcsError::FinalPoly);
        }
    }
    Ok(())
}

/// One point costs 2^f scalar multiplies. The full FFT costs (f+1) * 2^(f+R-1).
/// Keep the FFT for dense queries and reuse the sum-check buffer for sparse ones.
fn final_evaluator<'a, E: ChallengeField>(
    params: &'a BinPcsParams,
    coeffs: &'a [E],
    subs: &'a Subspaces,
    queries: usize,
    scratch: &'a mut [E],
) -> impl FnMut(usize) -> E + 'a {
    let crossover = (params.final_vars + 1) << (params.log_inv_rate - 1);
    let full = (queries > crossover).then(|| final_codeword(params, coeffs, subs));
    move |pos| match &full {
        Some(code) => code[pos],
        None => final_codeword_at(params, coeffs, subs, pos, scratch),
    }
}

/// The code of the stage that starts at fold step `step`: the polynomial with the `2^m` low
/// novel-basis coefficients `low` and the high one `high` at index `2^m` (`m = word_vars - step`)
/// on the step-`step` domain of `2^(m + log_inv_rate)` points, one additive transform per limb, as
/// [`final_codeword`] encodes the final polynomial. A stage's `k` affine folds of the code before
/// it are this code of the polynomial the folds left (a fold of `Enc(p)` is `Enc` of the folded
/// `p`), which [`fold_code`] computes from the code.
pub(crate) fn encode_stage<E: ChallengeField>(params: &BinPcsParams, subs: &Subspaces, step: usize, low: &[E], high: E) -> Vec<E> {
    let m = params.word_vars - step;
    assert_eq!(low.len(), 1 << m, "the stage's low coefficients");
    let vars = m + 1;
    let d = m + params.log_inv_rate;
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..vars).map(|s| subs.byte_luts(step + s)).collect();
    let limbs: Vec<Vec<GF2_64>> = (0..E::WORDS)
        .map(|limb| {
            let row = par::map_range(1 << vars, 1 << 14, |i| match i.cmp(&(1 << m)) {
                core::cmp::Ordering::Less => low[i].words()[limb],
                core::cmp::Ordering::Equal => high.words()[limb],
                core::cmp::Ordering::Greater => GF2_64::ZERO,
            });
            additive_fft_luts(&bit_reversed(&row), d, &luts, 0)
        })
        .collect();
    // The limb codes go into the symbols in one pass.
    let out = par::fill_vec(1 << d, E::ZERO, 1 << 12, |off, part| {
        for (i, o) in part.iter_mut().enumerate() {
            for (limb, code) in limbs.iter().enumerate() {
                o.words_mut()[limb] = code[off + i];
            }
        }
    });
    dsig_field::traffic::stream(E::WORDS * (8 << d), E::BYTES << d);
    out
}

/// One entry of [`final_codeword`]. The low novel-basis coefficients are multilinear
/// monomial coefficients in the successive subspace coordinates. Each pair consumes
/// one coordinate and the domain index loses its low bit. The lone high coefficient
/// multiplies just the next coordinate.
fn final_codeword_at<E: ChallengeField>(params: &BinPcsParams, coeffs: &[E], subs: &Subspaces, mut pos: usize, scratch: &mut [E]) -> E {
    let low = 1usize << params.final_vars;
    scratch.copy_from_slice(&coeffs[..low]);
    let mut len = low;
    for step in params.total_folds()..params.word_vars {
        let x = subs.point(step, pos);
        len /= 2;
        for i in 0..len {
            scratch[i] = scratch[2 * i] ^ scratch[2 * i + 1].mul_gf64(x);
        }
        pos >>= 1;
    }
    scratch[0] ^ coeffs[low].mul_gf64(subs.point(params.word_vars, pos))
}

/// The final polynomial (`2^final_vars` low novel-basis coefficients and the high one at index
/// `2^final_vars`) on its `2^(final_vars + log_inv_rate)`-point domain, the step-`total_folds`
/// subspace: the additive transform on `2^(final_vars + 1)` coefficients, padded with zeros.
pub fn final_codeword<E: ChallengeField>(params: &BinPcsParams, final_coeffs: &[E], subs: &Subspaces) -> Vec<E> {
    let total_folds = params.total_folds();
    let vars = params.final_vars + 1;
    let d_final = params.final_vars + params.log_inv_rate;
    let rep = 1usize << (d_final - vars);
    let mut cur = vec![E::ZERO; 1 << d_final];
    for blk in 0..(1usize << vars) {
        let c = final_coeffs.get(bit_reverse(blk, vars)).copied().unwrap_or(E::ZERO);
        cur[blk * rep..(blk + 1) * rep].fill(c);
    }
    let mut next = vec![E::ZERO; 1 << d_final];
    for s_local in (0..vars).rev() {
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
}

// Each layer overwrites only pairs already consumed. At local layer i the
// next symbols start at q << (k - 1 - i) in the whole folded codeword.
fn fold_opened_fiber<E: ChallengeField>(
    fiber: &mut [E],
    q: usize,
    step: usize,
    challenges: &[(E, E)],
    subs: &Subspaces,
) -> E {
    debug_assert_eq!(fiber.len(), 1 << challenges.len());
    for (i, &(alpha, beta)) in challenges.iter().enumerate() {
        let half = fiber.len() >> (i + 1);
        for u in 0..half {
            let j = q * half + u;
            fiber[u] = fold_pair(
                fiber[2 * u], fiber[2 * u + 1], subs.twiddle(step + i, j),
                subs.point(step + i + 1, j), alpha, beta,
            );
        }
    }
    fiber[0]
}

/// One stage of [`OpenedFibers`]: the queried fiber indices (sorted, distinct) and, after stage 0,
/// their `2^f_i` symbols each in that order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageFibers<E = BinExt> {
    pub queries: Vec<usize>,
    pub fibers: Vec<E>,
}

/// The query phase's fibers as the verifier sees them: per stage the queried fibers, those after
/// stage 0 with the symbols it folds from the stage before put back into them, and the folded
/// values of the last stage, which the final codeword must have at those positions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedFibers<E = BinExt> {
    pub stages: Vec<StageFibers<E>>,
    pub last_folds: Vec<(usize, E)>,
}

impl<E: ChallengeField> OpenedFibers<E> {
    /// Rebuild the fibers of `proof` at the stage-0 fiber indices `queries` (sorted, distinct) and the
    /// fold challenges, checking only the lengths of what the proof sends ([`BinPcsError::Shape`]).
    pub fn rebuild(
        params: &BinPcsParams,
        proof: &BinPcsProof<E>,
        queries: Vec<usize>,
        fold_challenges: &[(E, E)],
        subs: &Subspaces,
    ) -> Result<Self, BinPcsError> {
        Self::rebuild_openings(params, &proof.openings, queries, fold_challenges, subs)
    }

    /// [`Self::rebuild`] from the tree openings alone.
    pub fn rebuild_openings(
        params: &BinPcsParams,
        openings: &[TreeOpening<E>],
        queries: Vec<usize>,
        fold_challenges: &[(E, E)],
        subs: &Subspaces,
    ) -> Result<Self, BinPcsError> {
        let Some((op0, inner)) = openings.split_first() else {
            return Err(BinPcsError::Shape);
        };
        if !op0.ext_fibers.is_empty() {
            return Err(BinPcsError::Shape);
        }
        let stage0: Vec<E> = op0.base_fibers.iter().map(|&x| E::from_gf64(x)).collect();
        Self::rebuild_from(params, &stage0, inner, queries, fold_challenges, subs)
    }

    /// [`Self::rebuild_openings`] from the stage-0 fibers as symbols of the challenge field
    /// (`queries.len() << fold_schedule[0]` of them, in query order) and the openings `inner` of
    /// the later stages: a stage-0 word that is a combination of committed words has such fibers.
    pub(crate) fn rebuild_from(
        params: &BinPcsParams,
        stage0: &[E],
        inner: &[TreeOpening<E>],
        queries: Vec<usize>,
        fold_challenges: &[(E, E)],
        subs: &Subspaces,
    ) -> Result<Self, BinPcsError> {
        let n_stages = params.fold_schedule.len();
        if inner.len() + 1 != n_stages || fold_challenges.len() != params.word_vars - params.final_vars {
            return Err(BinPcsError::Shape);
        }
        let f0 = params.fold_schedule[0];
        if stage0.len() != queries.len() << f0 {
            return Err(BinPcsError::Shape);
        }
        // The caller retains the original symbols for Merkle checks. Share one
        // scratch fiber across every query and stage.
        let widest = params.fold_schedule.iter().copied().max().unwrap();
        let mut scratch = Vec::with_capacity(1 << widest);
        let mut fold = |q: usize, fiber: &[E], step: usize, k: usize| {
            scratch.clear();
            scratch.extend_from_slice(fiber);
            fold_opened_fiber(&mut scratch, q, step, &fold_challenges[step..step + k], subs)
        };
        let mut folds: Vec<E> = queries.iter().zip(stage0.chunks_exact(1 << f0))
            .map(|(&q, f)| fold(q, f, 0, f0)).collect();
        let mut stages = vec![StageFibers { queries, fibers: Vec::new() }];
        let mut step = f0;
        for stage_idx in 1..n_stages {
            let k = params.fold_schedule[stage_idx];
            let prev = &stages[stage_idx - 1].queries;
            let mut next_q: Vec<usize> = prev.iter().map(|&q| q >> k).collect();
            next_q.dedup();
            let op = &inner[stage_idx - 1];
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
            folds.clear();
            folds.extend(next_q.iter().zip(fibers.chunks_exact(1 << k)).map(|(&q, f)| fold(q, f, step, k)));
            stages.push(StageFibers { queries: next_q, fibers });
            step += k;
        }
        let last_folds = stages[n_stages - 1].queries.iter().copied().zip(folds).collect();
        Ok(Self { stages, last_folds })
    }
}

#[path = "pcs_uniform.rs"]
pub mod uniform;

#[path = "pcs_prefix.rs"]
pub mod prefix;

#[path = "pcs_forest.rs"]
pub mod forest;

#[cfg(test)]
#[path = "pcs_verify_kat.rs"]
mod verify_kat;

#[cfg(test)]
#[path = "pcs_fiber_pads.rs"]
mod fiber_pads;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::mle_eval_bits;
    use crate::BinExt192;
    use dsig_field::rng::SplitMix64;

    /// At each digest width, TurboSHAKE and Keccak trees: an opening commits, opens and
    /// verifies; every digest is zero past the width; the wire carries `w` bytes a digest and
    /// reads back to the proof. A changed sibling, a byte past the width, and a verifier holding
    /// another width each refuse it.
    #[test]
    fn every_digest_width_round_trips_and_refuses_a_changed_sibling() {
        let mut rng = SplitMix64::new(0xD16E_5732);
        let n = 16;
        let words: Vec<u64> = (0..1usize << (n - 6)).map(|_| rng.next_u64()).collect();
        let z: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        for keccak in [false, true] {
            for width in DigestWidth::ALL {
                let mut params = BinPcsParams::for_destination(n, BinTarget::Everyday80, crate::pcs_plan::Destination::Offchain).unwrap().with_digest_width(width);
                if keccak {
                    params = params.with_keccak_merkle();
                }
                assert_eq!(params.canonical().unwrap(), params);
                let ctx = b"digest-width";
                let (comm, state) = commit(&params, &words);
                assert!(width.holds(&comm.root));
                let proof = open(&params, &state, &claims, &mut BinTranscript::new(ctx)).unwrap();
                assert_eq!(proof.digest_width, width);
                assert!(proof.digests_hold_width());
                verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(ctx)).unwrap();

                let wire = proof.to_bytes();
                assert_eq!(BinPcsProof::from_bytes(&wire, width).as_ref(), Some(&proof));
                // The queries differ by width (the descriptor binds it), so compare one proof's
                // encodings: read at 48 bytes, only its digests grow.
                let digests = proof.inner_roots.len() + proof.openings.iter().map(|o| o.siblings.len()).sum::<usize>();
                let mut wide = proof.clone();
                wide.digest_width = DigestWidth::W48;
                assert_eq!(wide.to_bytes().len() - wire.len(), digests * (48 - width.bytes()), "{width:?}: only the digests change size");

                let mut bad = proof.clone();
                let op = bad.openings.iter_mut().find(|o| !o.siblings.is_empty()).expect("a sibling");
                op.siblings[0][width.bytes() - 1] ^= 1;
                assert!(verify(&params, &comm, &claims, &bad, &mut BinTranscript::new(ctx)).is_err(), "{width:?} keccak={keccak}");

                if width != DigestWidth::W48 {
                    let mut past = proof.clone();
                    let op = past.openings.iter_mut().find(|o| !o.siblings.is_empty()).unwrap();
                    op.siblings[0][width.bytes()] = 1;
                    assert_eq!(verify(&params, &comm, &claims, &past, &mut BinTranscript::new(ctx)), Err(BinPcsError::Shape));
                }
                for other in DigestWidth::ALL.into_iter().filter(|&o| o != width) {
                    let q = params.clone().with_digest_width(other);
                    assert!(verify(&q, &comm, &claims, &proof, &mut BinTranscript::new(ctx)).is_err(), "{width:?} read at {other:?}");
                    assert_ne!(q.descriptor_words(), params.descriptor_words());
                }
            }
        }
    }

    /// The tier fixes the least width: 32 bytes at `Everyday80` and `Common128`, 48 at the others,
    /// where parameters at a narrower one are not canonical.
    #[test]
    fn tiers_take_their_digest_width() {
        assert_eq!(BinTarget::Everyday80.digest_width(), DigestWidth::W32);
        assert_eq!(BinTarget::Common128.digest_width(), DigestWidth::W32);
        for t in [BinTarget::Classical128, BinTarget::Qrom128, BinTarget::Qrom148] {
            assert_eq!(t.digest_width(), DigestWidth::W48);
            let params = BinPcsParams::for_target(20, t).unwrap();
            assert_eq!(params.digest_width(), DigestWidth::W48);
            for narrow in [DigestWidth::W32, DigestWidth::W40] {
                for p in [params.clone(), params.clone().with_keccak_merkle()] {
                    assert_eq!(p.with_digest_width(narrow).canonical(), Err(BinPcsError::Shape), "{t:?} at {narrow:?}");
                }
            }
        }
    }

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    /// The accounting is inside the Johnson radius and, at a final size of `2^10`, below unique
    /// decoding: the query agreement `theta` is above `sqrt(rho)` and below `(1 + rho)/2`, and the
    /// counts it asks for are below the unique-decoding counts of the same shape at both targets.
    /// (At a final size of `2^6` and rate `1/2` it is not: the lost coordinates are `2/2^7` of the
    /// final domain and (4.5) needs a larger `eta` on `2^7` points, and `theta` passes `3/4`.)
    #[test]
    fn agreement_is_inside_johnson_and_below_unique_decoding() {
        let small = BinPcsParams::new(24, 1, 4, BinTarget::Classical128).unwrap();
        assert!(small.agreement as f64 / (1u64 << accounting::AGREEMENT_BITS) as f64 > 0.75);
        for log_inv_rate in 1..=4usize {
            let rho = 0.5f64.powi(log_inv_rate as i32);
            for target in [BinTarget::Qrom128, BinTarget::Classical128] {
                let p = BinPcsParams::new_with_schedule(24, log_inv_rate, vec![4, 4], 10, target, 0).unwrap();
                let theta = p.agreement as f64 / (1u64 << accounting::AGREEMENT_BITS) as f64;
                assert!(theta > rho.sqrt() && theta < (1.0 + rho) / 2.0, "rate 2^-{log_inv_rate}: theta {theta}");
                let d0 = p.word_vars + log_inv_rate;
                let unique = accounting::least_queries(log_inv_rate, d0, |q| {
                    let rbr = accounting::rbr_bits(q, log_inv_rate, 0.0, d0);
                    match target {
                        BinTarget::Qrom128 => accounting::qrom_bits(rbr, p.challenge_rounds(), 64.0, 384.0) >= 128.0,
                        _ => accounting::classical_bits(rbr, 384.0) >= 128.0,
                    }
                })
                .unwrap();
                assert!(p.queries < unique, "{target:?} rate 2^-{log_inv_rate}: {} against {unique}", p.queries);
                let level = if target == BinTarget::Qrom128 { p.qrom_bits } else { p.classical_bits };
                assert!(level >= 128.0);
            }
        }
    }

    /// The affine fold with `beta = 0` is the scalar fold: folding the code at `(r_i, 0)` all the
    /// way lands every point on the multilinear evaluation at `r`.
    #[test]
    fn additive_fft_folds_to_multilinear_evaluation() {
        let mut rng = SplitMix64::new(606);
        let evals: Vec<GF2_64> = (0..128).map(|_| GF2_64(rng.next_u64())).collect();
        let mut coeffs = bit_reversed(&evals);
        mobius_gf64(&mut coeffs);
        let subs = Subspaces::coset(9, 8);
        let code0 = additive_fft(&coeffs, 9, &subs);
        let r: Vec<BinExt> = (0..7).map(|_| rand_ext(&mut rng)).collect();
        let coins: Vec<(BinExt, BinExt)> = r.iter().map(|&ri| (ri, BinExt::ZERO)).collect();
        let cur = fold_code(Code::Base(&code0), 0, &coins, &subs);
        assert_eq!(cur.len(), 4);
        let expected = crate::poly::mle_eval_gf64(&evals, &r);
        for v in cur {
            assert_eq!(v, expected);
        }
    }

    /// Folding `k` steps at once, in each fiber, is folding one pair at a time as the verifier
    /// folds an opened fiber ([`fold_pair`] at the pair's twiddle and point): from the base code
    /// and from a folded code, at a later first step, with nonzero `beta`, on a code long enough
    /// that the folds run in several blocks.
    #[test]
    fn fiber_folds_are_the_stepwise_folds() {
        let mut rng = SplitMix64::new(0xF1BE);
        let subs = Subspaces::coset(17, 12);
        let code0: Vec<GF2_64> = (0..1usize << 17).map(|_| GF2_64(rng.next_u64())).collect();
        let coins: Vec<(BinExt, BinExt)> = (0..11).map(|_| (rand_ext(&mut rng), rand_ext(&mut rng))).collect();
        let stepwise = |from: usize, k: usize| -> Vec<BinExt> {
            let mut cur: Vec<BinExt> = code0.iter().map(|x| BinExt::from_gf64(*x)).collect();
            for (t, &(alpha, beta)) in coins.iter().enumerate().take(from + k) {
                cur = (0..cur.len() / 2)
                    .map(|j| fold_pair(cur[2 * j], cur[2 * j + 1], subs.twiddle(t, j), subs.point(t + 1, j), alpha, beta))
                    .collect();
            }
            cur
        };
        let mid = stepwise(0, 3);
        for k in 1..=7 {
            assert_eq!(fold_code(Code::Base(&code0), 0, &coins[..k], &subs), stepwise(0, k), "base, k {k}");
            assert_eq!(fold_code(Code::Ext(&mid), 3, &coins[3..3 + k], &subs), stepwise(3, k), "ext from step 3, k {k}");
        }
    }

    /// Multiplication by the coordinate in the novel basis is multiplication by the point: on the
    /// step-0 domain, whose point at index `i` is `GF2_64(i)`, the code of `low(Y p)` plus its high
    /// coefficient is `x` times the code of `p`.
    #[test]
    fn times_y_is_multiplication_by_the_point() {
        let mut rng = SplitMix64::new(0x71E5);
        for m in [1usize, 3, 6, 9] {
            let d = m + 2;
            let subs = Subspaces::coset(d, m + 2);
            let p: Vec<BinExt> = (0..1usize << m).map(|_| rand_ext(&mut rng)).collect();
            let scales = subs.times_y_scales(0, m);
            let mut yp = times_y(&p, &scales);
            yp.push(times_y_high(&p, &scales));
            yp.resize(2 << m, BinExt::ZERO);
            // Each `GF(2^320)` coefficient's five limbs are five `GF(2^64)` codes.
            let code = |c: &[BinExt]| -> Vec<BinExt> {
                let k = c.len().trailing_zeros() as usize;
                let limbs: Vec<Vec<GF2_64>> = (0..5)
                    .map(|l| {
                        let v: Vec<GF2_64> = c.iter().map(|x| x.0[l]).collect();
                        additive_fft(&bit_reversed(&v), d, &subs)
                    })
                    .collect();
                assert_eq!(limbs[0].len(), 1 << d, "2^{k} coefficients on 2^{d} points");
                (0..1usize << d).map(|i| BinExt([0, 1, 2, 3, 4].map(|l| limbs[l][i]))).collect()
            };
            let (cp, cy) = (code(&p), code(&yp));
            for i in 0..1usize << d {
                assert_eq!(cy[i], cp[i].mul_gf64(subs.point(0, i)), "m {m} point {i}");
            }
        }
    }

    /// The prover's coefficient-form fold and the code's fold agree at every step: the code of
    /// `p_e + alpha p_o + beta low(Y p_o)` and the high coefficient, on the next step's domain, is
    /// the folded code.
    #[test]
    fn fused_rounds_are_the_plain_rounds() {
        // Tables of several fold blocks, so that the first `t` of a block reads other blocks' ends.
        let mut rng = SplitMix64::new(0xF05E);
        let m = 15usize;
        let subs = Subspaces::coset(m + 2, m + 1);
        let coeffs: Vec<GF2_64> = (0..1usize << m).map(|_| GF2_64(rng.next_u64())).collect();
        let w0: Vec<BinExt> = (0..1usize << m).map(|_| rand_ext(&mut rng)).collect();
        let message = |p: &[BinExt], w: &[BinExt], scales: Option<&[GF2_64]>| -> RoundMessage {
            let mut out = ([BinExt::ZERO; 2], [BinExt::ZERO; 2]);
            for x in 0..p.len() / 2 {
                let (we, ws) = (w[2 * x], w[2 * x] ^ w[2 * x + 1]);
                out.0[0] ^= p[2 * x] * ws;
                out.0[1] ^= p[2 * x + 1] * we;
                if let Some(scales) = scales {
                    let t = times_y_odd_ext(p, x, scales);
                    out.1[0] ^= t * ws;
                    out.1[1] ^= t * we;
                }
            }
            out
        };
        let plain_fold = |p: &[BinExt], w: &[BinExt], alpha: BinExt, fold: Option<(BinExt, &[GF2_64])>| -> (Vec<BinExt>, Vec<BinExt>) {
            let h = p.len() / 2;
            ((0..h).map(|x| BinExt::fold_at(p, x, alpha, fold)).collect(), (0..h).map(|x| w[2 * x] ^ w[2 * x + 1] ^ (alpha * w[2 * x])).collect())
        };
        let sc: Vec<Vec<GF2_64>> = (0..4).map(|step| subs.times_y_scales(step + 1, m - step - 1)).collect();
        let lifted: Vec<BinExt> = coeffs.iter().map(|&c| BinExt::from_gf64(c)).collect();
        let w0_lo: Vec<BinExt> = w0[..2 * FOLD_BLOCK].to_vec();
        // The first round's message on the `GF2_64` coefficients, over one block of the weight
        // (`t` read from the whole table).
        let mut want = message(&lifted, &w0, Some(&sc[0]));
        let rest = coeff_message_gf64(&coeffs, FOLD_BLOCK, &w0[2 * FOLD_BLOCK..], &sc[0]);
        want = xor_messages(want, rest);
        assert_eq!(coeff_message_gf64(&coeffs, 0, &w0_lo, &sc[0]), want);
        let (a0, b0) = (rand_ext(&mut rng), rand_ext(&mut rng));
        let (p1, w1, msg1) = fold_round(&coeffs, &w0, a0, Some((b0, &sc[0])), NextRound::Fold(&sc[1]));
        let (q1, v1) = plain_fold(&lifted, &w0, a0, Some((b0, &sc[0])));
        assert!(p1 == q1 && w1 == v1);
        assert_eq!(msg1, message(&q1, &v1, Some(&sc[1])));
        let (a1, b1) = (rand_ext(&mut rng), rand_ext(&mut rng));
        let (p2, w2, msg2) = fold_round(&p1, &w1, a1, Some((b1, &sc[1])), NextRound::Fold(&sc[2]));
        let (q2, v2) = plain_fold(&q1, &v1, a1, Some((b1, &sc[1])));
        assert!(p2 == q2 && w2 == v2);
        assert_eq!(msg2, message(&q2, &v2, Some(&sc[2])));
        let r = rand_ext(&mut rng);
        let (p3, w3, msg3) = fold_round(&p2, &w2, r, None, NextRound::Tail);
        let (q3, v3) = plain_fold(&q2, &v2, r, None);
        assert!(p3 == q3 && w3 == v3);
        assert_eq!(msg3, message(&q3, &v3, None));
    }

    /// Lanes under several weights in one pass are each weight's lanes alone: one and five words a
    /// row, cubes split below and above 64 rows a group, a weight whose high blocks are zero.
    #[test]
    fn lanes_of_several_weights_are_each_weights_lanes() {
        let mut rng = SplitMix64::new(0x1A7E);
        for (vars, stride) in [(2usize, 1usize), (9, 5), (12, 1), (14, 5), (16, 3)] {
            let words: Vec<u64> = (0..stride << vars).map(|i| if i % 7 == 3 { 0 } else { rng.next_u64() }).collect();
            let mut zs: Vec<Vec<BinExt>> = (0..3).map(|_| (0..vars).map(|_| rand_ext(&mut rng)).collect()).collect();
            zs[2][vars - 1] = BinExt::ZERO;
            let eqs: Vec<StreamingEq> = zs.iter().enumerate().map(|(i, z)| if i == 0 { StreamingEq::new(z) } else { StreamingEq::new_monomial(z) }).collect();
            let refs: Vec<&StreamingEq> = eqs.iter().collect();
            let many = lane_evals_multi(1 << vars, stride, |c| words[c], &refs);
            for (i, e) in eqs.iter().enumerate() {
                let one = lane_evals_by(1 << vars, stride, |c| words[c], e);
                let mut alone = vec![[BinExt::ZERO; 64]; stride];
                for y in 0..1usize << vars {
                    let w = e.eval_at(y);
                    for q in 0..stride {
                        for u in 0..64 {
                            if words[y * stride + q] >> u & 1 == 1 {
                                alone[q][u] ^= w;
                            }
                        }
                    }
                }
                assert_eq!(many[i], alone, "vars {vars} stride {stride} weight {i}");
                assert_eq!(one, alone, "vars {vars} stride {stride} weight {i} alone");
            }
        }
    }

    /// A table committed by parts: each part of the code, whole and split, is that range of the whole
    /// transform; the root is the same; and after its coefficients were set aside and restored its
    /// opening is the kept code's, in both encodings. Other words restored are refused.
    #[test]
    fn a_code_made_by_parts_commits_and_opens_as_the_kept_one() {
        let root = BinPcsParams::new_with_schedule(31, 4, vec![5, 4, 4, 3, 3], 6, BinTarget::Everyday80, 20).unwrap();
        let child = BinPcsParams::new_with_schedule(30, 4, vec![5, 4, 4, 3, 2], 6, BinTarget::Everyday80, 20).unwrap();
        assert!(keeps_code(&child) && !keeps_code(&root) && !keeps_code(&root.with_keccak_merkle()));
        let mut rng = SplitMix64::new(0xC05E7);
        for (bit_vars, rate, folds) in [(25usize, 1usize, vec![5usize, 3]), (24, 2, vec![4, 3])] {
            let m = bit_vars - 6;
            let words: Vec<u64> = (0..1usize << m).map(|_| rng.next_u64()).collect();
            for encoding in [OpeningEncoding::Merged, OpeningEncoding::CanopyPaths] {
                let last = m - folds.iter().sum::<usize>();
                let params =
                    BinPcsParams::new_with_schedule(bit_vars, rate, folds.clone(), last, BinTarget::Classical128, 0).unwrap().with_encoding(encoding);
                let (commitment, kept) = commit(&params, &words);
                assert!(!kept.code0.is_empty() && !kept.is_aside());
                for p in [m + 1, m, m - 1, 17] {
                    let mut encoder = PartEncoder::with_parts(&params, p);
                    for part in 0..1usize << (m + rate - p) {
                        assert_eq!(&encoder.encode(&kept.coeffs, part, None)[..], &kept.code0[part << p..(part + 1) << p], "part {part} of 2^{p}");
                    }
                }
                let table = |words: &[u64]| arena::map(words.len(), 1 << 14, |i| GF2_64(words[i]));
                let mut parts = commit_by_parts(&params, table(&words), false);
                assert_eq!((&parts.coeffs, parts.commitment.root), (&kept.coeffs, commitment.root));
                // Fiber regeneration also serves unsorted queries with repetitions.
                let end = (kept.code0.len() >> folds[0]) - 1;
                let queries = [end, 1, 1, 0, end / 2, end, 0];
                assert_eq!(parts.fibers(&queries), kept.fibers(&queries));
                let mut with_code = commit_by_parts(&params, table(&words), true);
                with_code.set_aside();
                assert!(with_code.code_parts.len() == 1 << (m + rate - PartEncoder::new(&params).p) && !with_code.is_aside());

                let z: Vec<BinExt> = (0..bit_vars).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
                let claims = vec![(z.clone(), crate::poly::mle_eval_bits(&words, &z))];
                let run = |state: &BinProverState| open(&params, state, &claims, &mut BinTranscript::new(b"by-parts"));
                let want = run(&kept).unwrap();
                assert_eq!(run(&with_code).unwrap(), want, "{encoding:?}, the parts kept");
                parts.set_aside();
                assert!(parts.is_aside() && run(&parts).is_err(), "no opening without the coefficients");
                parts.restore(table(&words));
                assert_eq!(run(&parts).unwrap(), want, "{encoding:?}");
                verify(&params, &commitment, &claims, &want, &mut BinTranscript::new(b"by-parts")).unwrap();
                let mut other = words.clone();
                other[12345] ^= 1;
                parts.set_aside();
                parts.restore(table(&other));
                let forged = run(&parts).unwrap();
                assert!(verify(&params, &commitment, &claims, &forged, &mut BinTranscript::new(b"by-parts")).is_err());
            }
        }
    }

    #[test]
    fn chain_fibers_match_kept_parts_byte_for_byte() {
        let params = BinPcsParams::new_with_schedule(23, 4, vec![5, 3, 3], 6, BinTarget::Everyday80, 0).unwrap().with_keccak_merkle();
        let mut rng = SplitMix64::new(1921);
        let words: Vec<_> = (0..1 << params.word_vars).map(|_| rng.next_u64()).collect();
        let point: Vec<BinExt192> = (0..params.bit_vars).map(|_| rand_e(&mut rng)).collect();
        let claims = [(point.clone(), mle_eval_bits(&words, &point))];
        let run = |keep| {
            let table = arena::map(words.len(), 1 << 14, |i| GF2_64(words[i]));
            let state = commit_by_parts(&params, table, keep);
            assert_eq!(state.code_parts.len(), if keep { 2 } else { 0 });
            let mut t = BinTranscript::new_evm(b"chain-parts");
            let proof = open(&params, &state, &claims, &mut t).unwrap();
            let mut v = BinTranscript::new_evm(b"chain-parts");
            verify(&params, state.commitment(), &claims, &proof, &mut v).unwrap();
            let draws = |t: &mut BinTranscript| [(); 4].map(|_| t.draw_word());
            let next = draws(&mut t);
            assert_eq!(draws(&mut v), next);
            (state.commitment().root, proof.to_bytes(), next)
        };
        assert_eq!(run(false), run(true));
    }

    /// The last pass of a transform shows its hook whole units however the pass is split: here into
    /// the shortest chunks it allows, which is what an awkward number of threads comes to.
    #[test]
    fn the_last_pass_shows_whole_units_in_the_shortest_chunks() {
        let (d, m) = (17usize, 14usize);
        let params = BinPcsParams::new_with_schedule(m + 6, 1, vec![4, 3], m - 7, BinTarget::Classical128, 0).unwrap();
        let subs = params.subspaces(m);
        let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();
        let mut rng = SplitMix64::new(0x0F1BE5);
        let code: Vec<GF2_64> = (0..1usize << d).map(|_| GF2_64(rng.next_u64())).collect();
        let whole = |n: usize, _: usize, _: usize, pass: &(dyn Fn(usize, &mut [GF2_64]) + Sync)| {
            let mut out = vec![GF2_64::ZERO; n];
            pass(0, &mut out);
            out
        };
        let want = fft_passes(code.clone(), d, 3, 0, &luts, None, whole);
        for unit in [1usize << 4, 1 << 6, 1 << 8, 1 << 10] {
            let seen = std::sync::Mutex::new(vec![GF2_64::ZERO; 1 << d]);
            let see = |off: usize, part: &[GF2_64]| {
                assert!(off.is_multiple_of(unit) && part.len().is_multiple_of(unit), "{} words at {off} for units of {unit}", part.len());
                seen.lock().unwrap()[off..off + part.len()].copy_from_slice(part);
            };
            let got = fft_passes(code.clone(), d, 3, 0, &luts, Some(CodeHook { unit, see: &see }), |n, align, _, pass| {
                let mut out = vec![GF2_64::ZERO; n];
                out.chunks_mut(align).enumerate().for_each(|(i, part)| pass(i * align, part));
                out
            });
            assert!(got == want && *seen.lock().unwrap() == want, "units of {unit}");
        }
    }

    /// The commitment's two tile chains ([`commit_tables`]) give the coefficients, the code and the
    /// tree of the composition (Möbius transform, bit reversal, additive transform, then the tree
    /// over the code's fibers; here the leaves are hashed in the last pass): at rates 1/2 to 1/8,
    /// on the subspace and on cosets, at shapes on both sides of where the chains take over.
    #[test]
    fn fused_commit_tables_are_the_composition() {
        let mut rng = SplitMix64::new(0xF05E);
        for (m, r, offset) in [(14, 1, 0), (14, 3, 0), (15, 2, 1u64 << 20), (16, 1, 0), (16, 3, 5u64 << 30), (18, 1, 0), (19, 2, 0), (20, 3, 1u64 << 40)] {
            let base = BinPcsParams::new(13, 2, 3, BinTarget::Everyday80).unwrap();
            let params = BinPcsParams { word_vars: m, log_inv_rate: r, domain_offset: offset, ..base };
            // One shape with the Keccak tree, whose leaves are addressed the same way.
            let params = if m == 16 && r == 3 { params.with_keccak_merkle() } else { params };
            let words: Vec<u64> = (0..1usize << m).map(|_| rng.next_u64()).collect();
            let mut coeffs: Vec<GF2_64> = words.iter().map(|&w| GF2_64(w)).collect();
            mobius_gf64(&mut coeffs);
            let code0 = additive_fft(&bit_reversed(&coeffs), m + r, &params.subspaces(m));
            let tree0 = params.merkle_hash().tree_of_gf64_fibers(0, &code0, 1 << params.fold_schedule[0]);
            let (c, code, tree) = commit_tables(&params, &words);
            assert_eq!(&c[..], &coeffs[..], "coefficients, m {m} rate 1/2^{r}");
            assert_eq!(&code[..], &code0[..], "code, m {m} rate 1/2^{r}");
            assert_eq!(tree.root(), tree0.root(), "tree, m {m} rate 1/2^{r}");
            assert_eq!(tree.open(&[0, 5]), tree0.open(&[0, 5]), "paths, m {m} rate 1/2^{r}");
        }
    }

    /// Stage 1's code built from the folded coefficients ([`encode_stage`], what the opening
    /// commits) is the committed code folded `k` times ([`fold_code`] of the base code), with the
    /// high coefficient each fold adds: at rates 1/2 to 1/8, first stages of 1 to 6 folds, on the
    /// subspace and on a coset, and at codes long enough that the transform runs passes outside
    /// its cache blocks.
    #[test]
    fn stage_one_encoding_is_the_folded_committed_code() {
        let mut rng = SplitMix64::new(0x5E1C);
        for (m, r, k, offset) in [(8, 1, 1, 0), (9, 1, 5, 1u64 << 12), (10, 2, 3, 0), (10, 3, 5, 3u64 << 13), (11, 3, 6, 0), (12, 1, 6, 0), (18, 1, 3, 0), (19, 3, 5, 1u64 << 40)] {
            let base = BinPcsParams::new(13, 2, 3, BinTarget::Everyday80).unwrap();
            let params = BinPcsParams { word_vars: m, log_inv_rate: r, domain_offset: offset, ..base };
            let subs = params.subspaces(m + 1);
            let coeffs: Vec<GF2_64> = (0..1usize << m).map(|_| GF2_64(rng.next_u64())).collect();
            let code0 = additive_fft(&bit_reversed(&coeffs), m + r, &params.subspaces(m));
            let coins: Vec<(BinExt, BinExt)> = (0..k).map(|_| (rand_ext(&mut rng), rand_ext(&mut rng))).collect();
            let mut p: Vec<BinExt> = coeffs.iter().map(|&c| BinExt::from_gf64(c)).collect();
            let mut high = BinExt::ZERO;
            for (step, &(alpha, beta)) in coins.iter().enumerate() {
                let top = m - step - 1;
                let scales = subs.times_y_scales(step + 1, top);
                high ^= beta * p[p.len() - 1].mul_gf64(scales[top]);
                let w = vec![BinExt::ZERO; p.len()];
                p = fold_round(&p, &w, alpha, Some((beta, &scales)), NextRound::End).0;
            }
            assert_eq!(
                encode_stage(&params, &subs, k, &p, high),
                fold_code(Code::Base(&code0), 0, &coins, &subs),
                "m {m} rate 1/2^{r} k {k} offset {offset:#x}"
            );
        }
    }

    #[test]
    fn coefficient_fold_is_the_code_fold() {
        let mut rng = SplitMix64::new(0xC0F0);
        let (m, r) = (8usize, 2usize);
        let d0 = m + r;
        let subs = Subspaces::coset(d0, m + 1);
        let words: Vec<GF2_64> = (0..1usize << m).map(|_| GF2_64(rng.next_u64())).collect();
        let mut coeffs = words.clone();
        mobius_gf64(&mut coeffs);
        let code0 = additive_fft(&bit_reversed(&coeffs), d0, &subs);
        let w = vec![BinExt::ZERO; 1 << m];
        let (alpha, beta) = (rand_ext(&mut rng), rand_ext(&mut rng));
        let scales = subs.times_y_scales(1, m - 1);
        let (p1, _, _) = fold_round(&coeffs, &w, alpha, Some((beta, &scales)), NextRound::End);
        let high = beta * BinExt::from_gf64(coeffs[(1 << m) - 1]).mul_gf64(scales[m - 1]);
        let folded = fold_code(Code::Base(&code0), 0, &[(alpha, beta)], &subs);
        // The step-1 code of `p1 + high X_(2^(m-1))`: the final-codeword transform, at a shape whose
        // final level is step 1.
        let params = BinPcsParams { word_vars: m, final_vars: m - 1, log_inv_rate: r, ..BinPcsParams::new(13, 2, 3, BinTarget::Everyday80).unwrap() };
        let mut fc = p1.clone();
        fc.push(high);
        assert_eq!(final_codeword(&params, &fc, &subs), folded);
    }

    #[test]
    fn final_codeword_queries_match_fft() {
        let mut rng = SplitMix64::new(0xFA11);
        for (bits, rate, folds, f) in [(16, 1, vec![4], 6), (19, 2, vec![4, 2], 7), (21, 6, vec![6], 9), (20, 9, vec![6], 8)] {
            let p = BinPcsParams::new_with_schedule(bits, rate, folds, f, BinTarget::Qrom128, 18).unwrap();
            assert_eq!(p.encoding, OpeningEncoding::Merged);
            let subs = p.subspaces(p.word_vars + 1);
            let low = 1usize << f;
            let coeffs: Vec<_> = (0..=low).map(|_| rand_ext(&mut rng)).collect();
            let code = final_codeword(&p, &coeffs, &subs);
            let mut scratch = vec![BinExt::ZERO; low];
            // Exhaust the small domains. On larger ones include both edges and
            // the actual query distribution after all subsequent stage folds.
            let mut positions = if code.len() <= 1024 {
                (0..code.len()).collect::<Vec<_>>()
            } else {
                vec![0, 1, code.len() - 2, code.len() - 1]
            };
            let mut t = BinTranscript::new(b"final-codeword-queries");
            let shift = p.total_folds() - p.fold_schedule[0];
            positions.extend(draw_queries(p.queries, p.stage_leaf_bits()[0], &mut t).into_iter().map(|q| q >> shift));
            for pos in positions {
                assert_eq!(final_codeword_at(&p, &coeffs, &subs, pos, &mut scratch), code[pos], "rate {rate}, pos {pos}");
            }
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
        // `(17, 2)`, `(16, 4)` and `(18, 4)` leave 5, 6 and 8 layers past the cache blocks: one tile
        // pass of five, one of six, and one of six followed by a pass of two.
        for (m, r) in [(0, 1), (1, 1), (3, 2), (6, 1), (9, 4), (12, 2), (13, 1), (14, 3), (15, 2), (16, 1), (13, 4), (17, 2), (16, 4), (18, 4)] {
            let d = m + r;
            let coeffs: Vec<GF2_64> = (0..1usize << m).map(|_| GF2_64(rng.next_u64())).collect();
            let subs = Subspaces::coset(d, m);
            assert_eq!(additive_fft(&bit_reversed(&coeffs), d, &subs), one_layer_per_pass(&coeffs, d, &subs), "m = {m}, rate 2^-{r}");
        }
    }

    /// The factored ring weight equals its dense definition

    fn rand_e<E: ChallengeField>(rng: &mut SplitMix64) -> E {
        let words: Vec<GF2_64> = (0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect();
        E::from_words(&words)
    }

    #[test]
    fn ring_sigma_and_packing_match_scalar_bits() {
        fn check<E: ChallengeField>() {
            let mut rng = SplitMix64::new(1809);
            let pows = powers_alpha(rand_e::<E>(&mut rng));
            let mut packed = vec![GF2_64(u64::MAX); E::BITS];
            for lanes in [
                [E::ZERO; 64],
                core::array::from_fn(|u| E::basis((65 * u) % E::BITS)),
                core::array::from_fn(|_| rand_e::<E>(&mut rng)),
            ] {
                uniform::pack_lanes_into(&lanes, &mut packed);
                let mut expected = E::ZERO;
                for (k, pk) in pows.as_ref().iter().enumerate() {
                    let word = lanes.iter().enumerate().fold(0, |w, (u, x)| w | (x.bit(k) << u));
                    assert_eq!(packed[k], GF2_64(word));
                    expected ^= pk.mul_gf64(GF2_64(word));
                }
                assert_eq!(ring_sigma(&lanes, &pows), expected);
            }
        }
        check::<BinExt192>();
        check::<BinExt>();
    }

    /// The trace-dual basis the ring switch reads at 320 bits, computed from the field
    /// (`dual_y_frob`), is the table written out in its documentation, and at 192 bits it is dual
    /// under the trace of `F_2[Z]/(Z^3 + Z + 1)`: `Tr(Z^u dual(v)) = [u = v]`, the trace taken as
    /// `x + x^2 + x^4` of schoolbook-reduced masks (`Z^3 = Z + 1`, `Z^4 = Z^2 + Z`).
    #[test]
    fn ring_switch_dual_bases_at_both_fields() {
        assert_eq!(dual_y_frob::<BinExt>()[0], vec![0b10111, 0b11001, 0b01001, 0b10110, 0b01011]);
        let mul3 = |a: u32, b: u32| -> u32 {
            let mut c = 0u32;
            for i in 0..3 {
                if (b >> i) & 1 == 1 {
                    c ^= a << i;
                }
            }
            for k in (3..5).rev() {
                if (c >> k) & 1 == 1 {
                    c ^= (1 << k) | (1 << (k - 2)) | (1 << (k - 3));
                }
            }
            c
        };
        let trace3 = |x: u32| {
            let x2 = mul3(x, x);
            (x ^ x2 ^ mul3(x2, x2)) & 1
        };
        let dual = dual_y_frob::<BinExt192>();
        for u in 0..3 {
            for v in 0..3 {
                assert_eq!(trace3(mul3(1 << u, dual[0][v] as u32)), (u == v) as u32, "Tr(Z^{u} dual({v}))");
            }
        }
        for b in 1..3 {
            for v in 0..3 {
                assert_eq!(dual[b][v] as u32, mul3(dual[b - 1][v] as u32, dual[b - 1][v] as u32));
            }
        }
    }

    /// At 192 bits: the linearized form of `phi_alpha` and the tensor in `E (x)_{F_2} E` give the
    /// dense sum `sum_y eq(r, y) phi_alpha(eq(z, y) * weight)`.
    #[test]
    fn ring_weight_matches_its_dense_sum_at_192() {
        let mut rng = SplitMix64::new(1808);
        for k in 0..5usize {
            let r: Vec<BinExt192> = (0..k).map(|_| rand_e(&mut rng)).collect();
            let z: Vec<BinExt192> = (0..k).map(|_| rand_e(&mut rng)).collect();
            let (alpha, weight): (BinExt192, BinExt192) = (rand_e(&mut rng), rand_e(&mut rng));
            let pows = powers_alpha(alpha);
            let phi = PhiLut::new(&pows);
            for (j, p) in pows.iter().enumerate() {
                assert_eq!(phi.apply(BinExt192::basis(j)), *p, "phi of basis element {j}");
            }
            let (er, ez) = (crate::poly::eq_table(&r), crate::poly::eq_table(&z));
            let dense = er.iter().zip(&ez).fold(BinExt192::ZERO, |a, (&x, &y)| a ^ (x * phi.apply(y * weight)));
            let frob = RingFrobCoeffs::new(&pows);
            assert_eq!(frob.eval(&r, &z, weight), dense, "frob k = {k}");
            assert_eq!(dot(&ring_tensor(&r, &z, weight), &pows), dense, "tensor k = {k}");
        }
    }

    /// The opening at `GF(2^192)`: an honest proof of two claims (and of a word claim beside them)
    /// survives its byte encoding and verifies, on one- and two-stage shapes; a changed claim value,
    /// a changed word-claim value and a changed proof byte are each refused.
    #[test]
    fn opening_at_192_verifies_and_refuses_a_changed_claim() {
        let mut rng = SplitMix64::new(1920);
        let shapes = [
            BinPcsParams::new(15, 2, 3, BinTarget::Everyday80).unwrap(),
            BinPcsParams::new(18, 2, 3, BinTarget::Everyday80).unwrap(),
        ];
        for params in shapes {
            let n = params.bit_vars;
            let words: Vec<u64> = (0..1usize << (n - 6)).map(|_| rng.next_u64()).collect();
            let (comm, state) = commit(&params, &words);
            let zs: Vec<Vec<BinExt192>> = (0..2).map(|_| (0..n).map(|_| rand_e(&mut rng)).collect()).collect();
            let claims: Vec<(Vec<BinExt192>, BinExt192)> = zs.iter().map(|z| (z.clone(), mle_eval_bits(&words, z))).collect();
            let proof = open(&params, &state, &claims, &mut BinTranscript::new(b"pcs-192")).unwrap();
            let encoded = proof.to_bytes();
            let decoded = BinPcsProof::<BinExt192>::from_bytes(&encoded, params.digest_width()).expect("canonical decode");
            assert_eq!(decoded, proof);
            verify(&params, &comm, &claims, &decoded, &mut BinTranscript::new(b"pcs-192")).unwrap();
            assert!(proof.lane_evals.iter().all(|s| s.len() == 64));

            let mut changed = claims.clone();
            changed[1].1 ^= BinExt192::ONE;
            assert!(verify(&params, &comm, &changed, &proof, &mut BinTranscript::new(b"pcs-192")).is_err());

            let mut bad_bytes = encoded.clone();
            let mid = bad_bytes.len() / 2;
            bad_bytes[mid] ^= 1;
            if let Some(p) = BinPcsProof::<BinExt192>::from_bytes(&bad_bytes, params.digest_width()) {
                assert!(verify(&params, &comm, &claims, &p, &mut BinTranscript::new(b"pcs-192")).is_err());
            }

            let terms: Vec<(usize, BinExt192)> = (0..5).map(|i| ((i * 37) % (1 << (n - 6)), rand_e(&mut rng))).collect();
            let value = terms.iter().fold(BinExt192::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(words[i])));
            let wc = WordClaim { terms, value };
            let proof = open_with_words(&params, &state, &claims, &wc, &mut BinTranscript::new(b"pcs-192w")).unwrap();
            verify_with_words(&params, &comm, &claims, &wc, &proof, &mut BinTranscript::new(b"pcs-192w")).unwrap();
            let changed = WordClaim { value: wc.value ^ BinExt192::ONE, ..wc.clone() };
            assert!(verify_with_words(&params, &comm, &claims, &changed, &proof, &mut BinTranscript::new(b"pcs-192w")).is_err());
        }
    }

    /// A field narrower than the target admits (`BinTarget::field_bits`) is refused by the prover
    /// and by the verifier: the strict targets at `GF(2^192)`. `Common128` opens and verifies there.
    #[test]
    fn a_field_narrower_than_the_target_is_refused() {
        let mut rng = SplitMix64::new(1921);
        let words: Vec<u64> = (0..1usize << 9).map(|_| rng.next_u64()).collect();
        let z: Vec<BinExt192> = (0..15).map(|_| rand_e(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let e80 = BinPcsParams::new(15, 2, 3, BinTarget::Everyday80).unwrap();
        let (_, state80) = commit(&e80, &words);
        let proof80 = open(&e80, &state80, &claims, &mut BinTranscript::new(b"narrow")).unwrap();
        for target in [BinTarget::Classical128, BinTarget::Qrom128, BinTarget::Qrom148] {
            let params = BinPcsParams::new(15, 2, 3, target).unwrap();
            let (comm, state) = commit(&params, &words);
            assert_eq!(open(&params, &state, &claims, &mut BinTranscript::new(b"narrow")).err(), Some(BinPcsError::Field), "{target:?}");
            assert_eq!(verify(&params, &comm, &claims, &proof80, &mut BinTranscript::new(b"narrow")), Err(BinPcsError::Field), "{target:?}");
        }
        let common = BinPcsParams::for_destination(15, BinTarget::Common128, crate::pcs_plan::Destination::Offchain).unwrap();
        let (comm, state) = commit(&common, &words);
        let proof = open(&common, &state, &claims, &mut BinTranscript::new(b"narrow")).unwrap();
        verify(&common, &comm, &claims, &proof, &mut BinTranscript::new(b"narrow")).unwrap();
    }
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
            let more: Vec<_> = (0..k).map(|_| ext()).collect();
            let extra = ext();
            let together = frob.eval_sum(&r, [
                (z.as_slice(), weight), (more.as_slice(), extra), (z.as_slice(), BinExt::ZERO),
            ]);
            let second = dot(&ring_tensor(&r, &more, extra), &pows);
            assert_eq!(together, dense ^ second);
            assert_eq!(frob.eval_sum(&r, [(z.as_slice(), weight); 2]), BinExt::ZERO);
            let tensor_eval = dot(&ring_tensor(&r, &z, weight), &pows);
            assert_eq!(tensor_eval, dense, "tensor k = {k}");
        }
    }

    #[test]
    fn reduced_fibers_reconstruct_full_proof() {
        let mut rng = SplitMix64::new(0x5eed);
        for (f, rate) in [(3, 3), (5, 3), (6, 3), (3, 7)] {
            let p = BinPcsParams::new_with_schedule(12 + f, rate, vec![f], 6, BinTarget::Qrom128, 0).unwrap();
            let words: Vec<_> = (0..1 << p.word_vars).map(|_| rng.next_u64()).collect();
            let (comm, state) = commit(&p, &words);
            let z: Vec<_> = (0..p.bit_vars).map(|_| rand_ext(&mut rng)).collect();
            let claims = [(z.clone(), mle_eval_bits(&words, &z))];
            let mut t = BinTranscript::new(b"fiber-test");
            let (full, coins) = open_with_coins(&p, &state, &claims, None, &mut t).unwrap();
            let mut short = full.clone();
            reduced::reduce(&p, &mut short, &coins).unwrap();
            assert_eq!(full.to_bytes().len() - short.to_bytes().len(), 40 * coins.queries.len());
            let subs = p.subspaces(p.word_vars + 1);
            let reconstructed = reduced::expand(&p, &short, &coins.queries, &coins.folds,
                &subs, &mut vec![BinExt::ZERO; 1 << p.final_vars]).unwrap();
            assert_eq!(full, reconstructed.proof);
            let code = final_codeword(&p, &full.final_coeffs, &subs);
            assert!(reconstructed.expected.iter().copied().eq(coins.queries.iter().map(|&q| (q, code[q]))));
            let check = |proof: &BinPcsProof| verify_inner(Binding::Bare, &p, &comm, &claims, None, proof,
                None, FiberWire::Reduced, &mut BinTranscript::new(b"fiber-test"));
            check(&short).unwrap();
            assert!(check(&full).is_err());
            assert!(verify(&p, &comm, &claims, &short, &mut BinTranscript::new(b"fiber-test")).is_err());
            short.openings[0].base_fibers[0] ^= GF2_64::ONE;
            assert!(check(&short).is_err());
            short.openings[0].base_fibers.pop();
            assert!(check(&short).is_err());
        }
    }

    #[test]
    fn binpcs_round_trips_multi_claim_and_rejects_corruption() {
        let mut rng = SplitMix64::new(707);
        for target in [BinTarget::Classical128, BinTarget::Qrom128, BinTarget::Everyday80] {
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
            let decoded = BinPcsProof::from_bytes(&encoded, params.digest_width()).expect("canonical decode");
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
            if let Some(p) = BinPcsProof::from_bytes(&bad_bytes, params.digest_width()) {
                assert!(verify(&params, &comm, &claims, &p, &mut BinTranscript::new(b"pcs-test")).is_err());
            }
        }
    }

    #[test]
    fn keccak_merged_records_reconstructed_fibers_and_checks_roots() {
        let mut rng = SplitMix64::new(709);
        let native = BinPcsParams::new(16, 2, 2, BinTarget::Classical128).unwrap();
        let params = native.clone().with_keccak_merkle();
        assert_eq!(params.descriptor_words()[7], 2);
        assert_eq!(params.canonical().unwrap(), params);
        assert_eq!(params.clone().with_encoding(OpeningEncoding::CanopyPaths).canonical(), Err(BinPcsError::Shape));
        let words: Vec<u64> = (0..1 << params.word_vars).map(|_| rng.next_u64()).collect();
        let point: Vec<_> = (0..params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
        let claims = [(point.clone(), mle_eval_bits(&words, &point))];
        let (commitment, state) = commit(&params, &words);
        assert_ne!(commitment.root, commit(&native, &words).0.root);
        let new_transcript = || BinTranscript::new(b"keccak-merkle-test");
        let proof = open(&params, &state, &claims, &mut new_transcript()).unwrap();
        let (result, witnesses) = with_keccak_merkle_witness(|| {
            verify(&params, &commitment, &claims, &proof, &mut new_transcript())
        });
        result.unwrap();
        assert_eq!(witnesses.len(), params.fold_schedule.len());
        assert!(witnesses.len() > 1);
        for (stage, witness) in witnesses.iter().enumerate() {
            assert_eq!(witness.tree_id, stage as u64);
            assert_eq!(witness.root, if stage == 0 { commitment.root } else { proof.inner_roots[stage - 1] });
            assert_eq!(witness.siblings, proof.openings[stage].siblings);
            let symbol_bytes = if stage == 0 { 8 } else { BIN_EXT_BYTES };
            assert!(witness.leaves.iter().all(|(_, payload)| payload.len() == symbol_bytes << params.fold_schedule[stage]));
            let leaves: Vec<_> = witness.leaves.iter().map(|(q, payload)| {
                (*q, BinMerkleHash::keccak(DigestWidth::W48).hash_leaf(witness.tree_id, *q as u64, payload))
            }).collect();
            assert_eq!(
                BinMerkleHash::keccak(DigestWidth::W48).root_from_opening(witness.tree_id, witness.height, &leaves, &witness.siblings),
                Some(witness.root)
            );
        }
        assert!(verify(&native, &commitment, &claims, &proof, &mut new_transcript()).is_err());
        let mut corrupted = proof;
        corrupted.openings[0].base_fibers[0] ^= GF2_64::ONE;
        assert_refused_at::<BinExt>(
            verify(&params, &commitment, &claims, &corrupted, &mut new_transcript()),
            verify_replay(Binding::Bare, &params, &commitment, &claims, None, &corrupted, FiberWire::Full, &mut new_transcript()),
            BinPcsError::Merkle { tree: 0 },
            "a changed stage-0 symbol",
        );
    }

    fn with_drawn<R>(chosen: Vec<usize>, f: impl FnOnce() -> R) -> R {
        DRAWN.with(|d| *d.borrow_mut() = Some(chosen));
        let r = f();
        DRAWN.with(|d| *d.borrow_mut() = None);
        r
    }

    /// The canopy-path encoding on chosen query indices (outside review, report t1b): an index
    /// drawn twice is checked twice, so a second copy with another fiber is refused at its path;
    /// two indices that collapse after the first fold are each checked at the shared fiber of the
    /// next stage, so a copy whose symbols there differ is refused at that path; and where the
    /// canopy is the whole leaf level (`c = h`) the paths are empty and the canopy alone is checked.
    /// The merged encoding accepts the same honest openings at the same indices.
    #[test]
    fn canopy_paths_match_merged_on_repeats_collapses_and_full_canopy() {
        let mut rng = SplitMix64::new(3305);
        let (mut full, mut collapsed) = (0, 0);
        for bit_vars in [22usize, 13] {
            let merged = BinPcsParams::for_destination(bit_vars, BinTarget::Everyday80, crate::pcs_plan::Destination::Chain).unwrap();
            let params = merged.clone().with_encoding(OpeningEncoding::CanopyPaths);
            let words: Vec<u64> = (0..1 << params.word_vars).map(|_| rng.next_u64()).collect();
            let (comm, state) = commit(&params, &words);
            let (_, merged_state) = commit(&merged, &words);
            let z: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(&mut rng)).collect();
            let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
            let top_bits = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
            let (a, b) = (5usize, (1usize << top_bits) - 4);
            let mut chosen: Vec<usize> = vec![a, a, b, b ^ 1];
            chosen.extend((4..params.queries).map(|i| (i * 7919) % (1 << top_bits)));
            let ctx = b"canopy-chosen";
            let (proof, merged_proof) = with_drawn(chosen.clone(), || {
                (
                    open(&params, &state, &claims, &mut BinTranscript::new(ctx)).unwrap(),
                    open(&merged, &merged_state, &claims, &mut BinTranscript::new(ctx)).unwrap(),
                )
            });
            let check = |p: &BinPcsProof| with_drawn(chosen.clone(), || verify(&params, &comm, &claims, p, &mut BinTranscript::new(ctx)));
            check(&proof).unwrap();
            // The merged encoding through the Rust replay, which reads the chosen indices.
            with_drawn(chosen.clone(), || {
                verify_replay(Binding::Bare, &merged, &comm, &claims, None, &merged_proof, FiberWire::Full, &mut BinTranscript::new(ctx))
            })
            .unwrap();

            let h0 = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
            let f0 = 1usize << params.fold_schedule[0];
            // The repeat: the second copy of `a` with one symbol changed.
            let mut bad = proof.clone();
            bad.openings[0].base_fibers[f0] += GF2_64(1);
            assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }), "{bit_vars}: a repeat is checked again");
            if params.canopy_depth(h0) == h0 {
                // The full canopy: no siblings, the canopy is the leaf level.
                assert!(proof.openings[0].siblings.is_empty() && proof.canopies[0].len() == 1 << h0);
                let mut bad = proof.clone();
                let at = chosen[2];
                bad.canopies[0][at] = [0; BIN_DIGEST_BYTES];
                assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));
                full += 1;
            }
            if params.fold_schedule.len() >= 2 {
                // The collapse: `b` and `b ^ 1` share their stage-1 fiber; change the symbols the
                // copy of `b ^ 1` sends there.
                assert_eq!(b >> params.fold_schedule[1], (b ^ 1) >> params.fold_schedule[1]);
                let len = (1usize << params.fold_schedule[1]) - 1;
                let mut bad = proof.clone();
                bad.openings[1].ext_fibers[3 * len] += BinExt::ONE;
                assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 1 }), "{bit_vars}: a collapse is checked at the shared fiber");
                collapsed += 1;
            }
        }
        assert!(full > 0 && collapsed > 0, "both shapes reached: full canopy {full}, collapse {collapsed}");
    }

    fn with_checks_off<R>(checks: &[&'static str], f: impl FnOnce() -> R) -> R {
        CHECKS_OFF.with(|off| off.borrow_mut().extend_from_slice(checks));
        let r = f();
        CHECKS_OFF.with(|off| off.borrow_mut().clear());
        r
    }

    /// The canopy-path encoding (wire.md 3.3) at a plan shape of two or more stages: the same
    /// commitment as the merged encoding; the proof round-trips its bytes and verifies; its length
    /// is a function of the shape (two proofs of different tables and claims have the same
    /// length); and each refusal comes from the check it names, shown by the tampered proof
    /// passing with that check off: a canopy node no query lands on (the canopy's root), a path's
    /// sibling (the path), a stage-0 fiber symbol (the path and, through the folds, the final
    /// codeword); a path one sibling short and a proof of the other encoding are refused by shape
    /// and by the descriptor.
    /// An opening inside a proof is checked against what that proof bound: another root or other
    /// parameters are refused on both sides (wire.md 9.2, E3).
    #[test]
    fn a_bound_opening_refuses_a_root_or_parameters_it_was_not_bound_to() {
        let mut rng = SplitMix64::new(3304);
        let params = BinPcsParams::for_destination(13, BinTarget::Everyday80, crate::pcs_plan::Destination::Offchain).unwrap();
        let other = BinPcsParams::for_destination(14, BinTarget::Everyday80, crate::pcs_plan::Destination::Offchain).unwrap();
        let words: Vec<u64> = (0..1 << params.word_vars).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let (comm2, _) = commit(&params, &words.iter().map(|w| w ^ 1).collect::<Vec<_>>());
        let z: Vec<BinExt> = (0..13).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let ctx = b"bound-test";
        let bound = BoundStatement::new(&params, &comm);
        let proof = open_bound(&bound, &state, &claims, &mut BinTranscript::new(ctx)).unwrap();
        verify_bound(&bound, &comm, &claims, &proof, &mut BinTranscript::new(ctx)).unwrap();
        let wrong_root = BoundStatement::new(&params, &comm2);
        assert_eq!(open_bound(&wrong_root, &state, &claims, &mut BinTranscript::new(ctx)), Err(BinPcsError::Shape));
        assert_eq!(verify_bound(&wrong_root, &comm, &claims, &proof, &mut BinTranscript::new(ctx)), Err(BinPcsError::Shape));
        // The opening runs under the bound parameters: the prover's state was committed under
        // others, and the verifier's claims do not fit them.
        let wrong_params = BoundStatement { params: other, root: comm.root };
        assert_eq!(open_bound(&wrong_params, &state, &claims, &mut BinTranscript::new(ctx)), Err(BinPcsError::Shape));
        assert_eq!(verify_bound(&wrong_params, &comm, &claims, &proof, &mut BinTranscript::new(ctx)), Err(BinPcsError::Refused));
    }

    #[test]
    fn canopy_paths_round_trip_and_each_refusal_is_its_check() {
        let mut rng = SplitMix64::new(3303);
        let merged = BinPcsParams::for_destination(22, BinTarget::Everyday80, crate::pcs_plan::Destination::Chain).unwrap();
        assert!(merged.fold_schedule.len() >= 2, "{:?}", merged.fold_schedule);
        let params = merged.clone().with_encoding(OpeningEncoding::CanopyPaths);
        assert_eq!(params.canonical().unwrap(), params);
        assert_ne!(params.descriptor_words(), merged.descriptor_words());
        let table = |rng: &mut SplitMix64| -> Vec<u64> { (0..1 << params.word_vars).map(|_| rng.next_u64()).collect() };
        let words = table(&mut rng);
        let (comm, state) = commit(&params, &words);
        assert_eq!(comm.root, commit(&merged, &words).0.root);
        let z: Vec<BinExt> = (0..22).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let ctx = b"canopy-test";
        let proof = open(&params, &state, &claims, &mut BinTranscript::new(ctx)).unwrap();
        assert_eq!(proof.canopies.len(), params.fold_schedule.len());
        let bytes = proof.to_bytes();
        assert_eq!(BinPcsProof::from_bytes(&bytes, proof.digest_width).as_ref(), Some(&proof));
        let check = |p: &BinPcsProof| verify(&params, &comm, &claims, p, &mut BinTranscript::new(ctx));
        check(&proof).unwrap();

        let words2 = table(&mut rng);
        let (_, state2) = commit(&params, &words2);
        let z2: Vec<BinExt> = (0..22).map(|_| rand_ext(&mut rng)).collect();
        let claims2 = vec![(z2.clone(), mle_eval_bits(&words2, &z2)), (z.clone(), mle_eval_bits(&words2, &z))];
        let proof2 = open(&params, &state2, &claims2, &mut BinTranscript::new(ctx)).unwrap();
        assert_eq!(proof2.to_bytes().len() - 64 * BIN_EXT_BYTES, bytes.len(), "one claim's lanes more, nothing else");

        // A canopy node no query lands on: only the canopy's root sees it.
        let untouched = (0..proof.canopies[0].len())
            .find(|&u| {
                let mut bad = proof.clone();
                bad.canopies[0][u][0] ^= 1;
                with_checks_off(&["canopy root"], || check(&bad)).is_ok()
            })
            .expect("a canopy node no query lands on");
        let mut bad = proof.clone();
        bad.canopies[0][untouched][0] ^= 1;
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));

        // A sibling of a path.
        let mut bad = proof.clone();
        bad.openings[0].siblings[0][0] ^= 1;
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));
        assert_eq!(with_checks_off(&["canopy path"], || check(&bad)), Ok(()));

        // A symbol of a stage-0 fiber.
        let mut bad = proof.clone();
        bad.openings[0].base_fibers[0] ^= GF2_64(1);
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));
        assert_eq!(with_checks_off(&["canopy path"], || check(&bad)), Err(BinPcsError::FinalPoly));
        assert_eq!(with_checks_off(&["canopy path", "final codeword"], || check(&bad)), Ok(()));

        // A path one sibling short.
        let mut bad = proof.clone();
        bad.openings[1].siblings.pop();
        assert_eq!(check(&bad), Err(BinPcsError::Shape));

        // The other encoding, either way round.
        assert!(verify(&merged, &comm, &claims, &proof, &mut BinTranscript::new(ctx)).is_err());
        let (_, merged_state) = commit(&merged, &words);
        let merged_proof = open(&merged, &merged_state, &claims, &mut BinTranscript::new(ctx)).unwrap();
        verify(&merged, &comm, &claims, &merged_proof, &mut BinTranscript::new(ctx)).unwrap();
        assert!(check(&merged_proof).is_err());
        let mut relabelled = proof.clone();
        relabelled.canopies.clear();
        assert!(verify(&merged, &comm, &claims, &relabelled, &mut BinTranscript::new(ctx)).is_err());
    }

    /// The affine opening refuses, each at its own check: a final polynomial that is not the
    /// folded one (a low coefficient, the high coefficient), a changed round message of a fold
    /// round or of a tail round, a changed `beta` term `(e0, e1)`, a sent symbol of an inner fiber,
    /// a fiber with a symbol too few or too many, and the other target's parameters.
    #[test]
    fn affine_opening_refuses_forged_rounds_terms_final_and_inner_fibers() {
        let mut rng = SplitMix64::new(0xF05E);
        let params = BinPcsParams::new_with_schedule(19, 2, vec![4, 2], 7, BinTarget::Everyday80, 0).unwrap();
        let words: Vec<u64> = (0..1 << 13).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let z: Vec<BinExt> = (0..19).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let proof = open(&params, &state, &claims, &mut BinTranscript::new(b"fused")).unwrap();
        let check = |p: &BinPcsProof| verify(&params, &comm, &claims, p, &mut BinTranscript::new(b"fused"));
        check(&proof).unwrap();
        assert_eq!(proof.sumcheck.len(), params.word_vars);
        let total_folds = params.total_folds();
        assert_eq!(proof.fold_terms.len(), total_folds);
        assert_eq!(proof.final_coeffs.len(), (1 << params.final_vars) + 1);

        // The final polynomial changed in a low coefficient: the sum-check's last claim no longer
        // holds (the compiled `BinPcsC.sumcheckC`'s check refuses).
        let mut bad = proof.clone();
        bad.final_coeffs[3] ^= BinExt::ONE;
        assert_eq!(check(&bad), Err(BinPcsError::Refused));
        // Its high coefficient is bound by the transcript before the tail rounds.
        let mut bad = proof.clone();
        *bad.final_coeffs.last_mut().unwrap() ^= BinExt::ONE;
        assert_eq!(check(&bad), Err(BinPcsError::Refused));
        // A round message of the folding rounds, and of the last rounds.
        for k in [0, total_folds - 1, total_folds, params.word_vars - 1] {
            let mut bad = proof.clone();
            bad.sumcheck[k][1] ^= BinExt::ONE;
            assert!(check(&bad).is_err(), "round {k}");
        }
        // The `beta` terms of a fold round, each.
        for (k, i) in [(0, 0), (0, 1), (total_folds - 1, 0), (total_folds - 1, 1)] {
            let mut bad = proof.clone();
            bad.fold_terms[k][i] ^= BinExt::ONE;
            assert!(check(&bad).is_err(), "fold term {k}.{i}");
        }
        // A sent symbol of a stage-1 fiber fails that tree's Merkle check (`BinPcsC.merkleStage`).
        let mut bad = proof.clone();
        bad.openings[1].ext_fibers[0] ^= BinExt::ONE;
        assert_eq!(check(&bad), Err(BinPcsError::Refused));
        // The folded symbols are not sent: one more or one fewer symbol fails the opening's lengths
        // (`BinPcsC.stagesC`).
        let mut bad = proof.clone();
        bad.openings[1].ext_fibers.pop();
        assert_eq!(check(&bad), Err(BinPcsError::Refused));
        let mut bad = proof.clone();
        bad.openings[1].ext_fibers.push(BinExt::ZERO);
        assert_eq!(check(&bad), Err(BinPcsError::Refused));
        // A `beta` term too few fails the proof's lengths (`BinPcsC.shapeOk`).
        let mut bad = proof.clone();
        bad.fold_terms.pop();
        assert_eq!(check(&bad), Err(BinPcsError::Refused));
        // The same shape at the other target is other parameters, and they refuse the proof.
        let qrom = BinPcsParams::new_with_schedule(19, 2, vec![4, 2], 7, BinTarget::Qrom128, 0).unwrap();
        assert!(verify(&qrom, &comm, &claims, &proof, &mut BinTranscript::new(b"fused")).is_err());
    }

    /// A committed word that is the code except on one stage-0 fiber: its folded word agrees with
    /// the final polynomial everywhere but at that fiber's one coordinate of the final domain, the
    /// coordinate the analysis lets a fold lose. The verifier refuses exactly the transcripts whose
    /// queries land there, at the final-codeword check, and accepts the others.
    #[test]
    fn a_word_off_the_code_at_the_lost_coordinate_is_refused_where_queried() {
        let mut rng = SplitMix64::new(0x1057);
        // One stage, so the fold of every stage-0 fiber is checked against the final codeword.
        let params = BinPcsParams::new_with_schedule(16, 1, vec![4], 6, BinTarget::Everyday80, 0).unwrap();
        let words: Vec<u64> = (0..1 << 10).map(|_| rng.next_u64()).collect();
        let (_, honest) = commit(&params, &words);
        let f0 = 1usize << params.fold_schedule[0];
        let fibers = honest.code0.len() / f0;
        let bad_fiber = 37 % fibers;
        let mut code0 = honest.code0.clone();
        code0[bad_fiber * f0 + 1] ^= GF2_64(1);
        let tree0 = params.merkle_hash().tree_of_gf64_fibers(0, &code0, f0);
        let comm = BinCommitment { root: tree0.root() };
        let state = BinProverState { params: params.clone(), commitment: comm.clone(), coeffs: honest.coeffs.clone(), code0, code_parts: Vec::new(), tree0: Some(tree0), accel: None };
        let z: Vec<BinExt> = (0..16).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let (mut hit, mut missed) = (0, 0);
        for label in 0u64..400 {
            let l = label.to_le_bytes();
            let proof = open(&params, &state, &claims, &mut BinTranscript::new(&l)).unwrap();
            let lands = proof.openings[0].base_fibers.chunks_exact(f0).any(|f| f == &state.code0[bad_fiber * f0..(bad_fiber + 1) * f0]);
            let got = verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(&l));
            let replay = verify_replay(Binding::Bare, &params, &comm, &claims, None, &proof, FiberWire::Full, &mut BinTranscript::new(&l));
            if lands {
                assert_refused_at::<BinExt>(got, replay, BinPcsError::FinalPoly, &format!("label {label}"));
                hit += 1;
            } else {
                assert_eq!(got, Ok(()), "label {label}");
                assert_eq!(replay, Ok(()), "label {label}");
                missed += 1;
            }
            if hit > 0 && missed > 0 {
                break;
            }
        }
        assert!(hit > 0 && missed > 0, "hit {hit} missed {missed}");
    }

    #[test]
    fn extreme_input_dimensions_return_size_errors() {
        for (bits, rate) in [(13, usize::MAX), (usize::MAX, 4), (usize::MAX, usize::MAX)] {
            assert_eq!(BinPcsParams::new(bits, rate, 2, BinTarget::Everyday80), Err(BinPcsError::Size));
        }
    }

    /// The hiding opening `zk_pcs` keeps the unique-decoding counts of the uniform rate-1/4,
    /// fold-3 shape (390/391/392 under QROM) now that `BinPcsParams` is affine.
    #[test]
    fn zk_pcs_keeps_the_unique_decoding_query_counts() {
        for vars in 7..=52 {
            let Ok(p) = crate::zk_pcs::ZkPcsParams::qrom_128(vars) else { continue };
            let expected = match vars + 7 {
                13..=55 => 390,
                56..=58 => 391,
                59 => 392,
                n => unreachable!("{n}"),
            };
            assert_eq!(p.queries, expected, "zk_pcs({vars})");
        }
        assert!(crate::zk_pcs::ZkPcsParams::qrom_128(53).is_err());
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
            assert_ne!(p.descriptor_words(), c.descriptor_words());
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
        // `[HKKTW26]` grinding credited classically in full: 20 bits remove about `20 / 1.97`
        // queries at rate 1/16 (`theta` about `0.2556`), whatever the fold.
        let p20 = BinPcsParams::new_with_pow(24, 4, 4, BinTarget::Classical128, 20).unwrap();
        assert!(p20.classical_bits >= 128.0);
        let p20_f5 = BinPcsParams::new_with_pow(24, 4, 5, BinTarget::Classical128, 20).unwrap();
        assert_eq!(p20_f5.queries, p20.queries);
        let p0 = BinPcsParams::new(24, 4, 4, BinTarget::Classical128).unwrap();
        assert_eq!(p0.pow_bits, 0);
        assert!((10..=11).contains(&(p0.queries - p20.queries)), "{} -> {}", p0.queries, p20.queries);
        assert_eq!(BinPcsParams::new_with_pow(24, 4, 4, BinTarget::Classical128, 64), Err(BinPcsError::Size));

        // Internal SIMD PoW grinding round-trip + bad-nonce rejection.
        let mut rng = SplitMix64::new(919);
        let params = BinPcsParams::new_with_pow(15, 4, 3, BinTarget::Everyday80, 12).unwrap();
        let words: Vec<u64> = (0..1 << 9).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let z0: Vec<BinExt> = (0..15).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let claims = vec![(z0.clone(), mle_eval_bits(&words, &z0))];

        let (proof, canopies) = open_with_canopy(&params, &state, &claims, 4, &mut BinTranscript::new(b"pow-int")).unwrap();
        assert_eq!(canopies.len(), params.fold_schedule.len());
        // Verify canopy roots equal commitment.root and inner_roots.
        let heights = params.stage_leaf_bits();
        for (stage, can) in canopies.iter().enumerate() {
            let expected_root = if stage == 0 { comm.root } else { proof.inner_roots[stage - 1] };
            assert_eq!(
                params.merkle_hash().canopy_root(stage as u64, heights[stage], can),
                Some(expected_root),
                "canopy root stage {stage}"
            );
        }
        let wire = proof.to_bytes();
        assert_eq!(BinPcsProof::from_bytes(&wire, proof.digest_width).unwrap(), proof);
        verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(b"pow-int")).unwrap();

        // A changed nonce is refused, at the grinding check.
        let mut bad_pow = proof.clone();
        bad_pow.pow_nonce ^= 1;
        assert_refused_at::<BinExt>(
            verify(&params, &comm, &claims, &bad_pow, &mut BinTranscript::new(b"pow-int")),
            verify_replay(Binding::Bare, &params, &comm, &claims, None, &bad_pow, FiberWire::Full, &mut BinTranscript::new(b"pow-int")),
            BinPcsError::Pow,
            "a changed nonce",
        );
        // Without grinding the nonce is zero, and any other is refused as a shape.
        let free = BinPcsParams::new(15, 4, 3, BinTarget::Everyday80).unwrap();
        assert_eq!(free.pow_bits, 0);
        let (comm0, state0) = commit(&free, &words);
        let mut stray = open(&free, &state0, &claims, &mut BinTranscript::new(b"pow-none")).unwrap();
        verify(&free, &comm0, &claims, &stray, &mut BinTranscript::new(b"pow-none")).unwrap();
        stray.pow_nonce = 1;
        assert_refused_at::<BinExt>(
            verify(&free, &comm0, &claims, &stray, &mut BinTranscript::new(b"pow-none")),
            verify_replay(Binding::Bare, &free, &comm0, &claims, None, &stray, FiberWire::Full, &mut BinTranscript::new(b"pow-none")),
            BinPcsError::Shape,
            "a nonce where nothing is ground",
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
                    tc.absorb_header(b"binpcs/ext_pow", &cand);
                    if (tc.draw_word() & mask) == 0 {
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
        let sched_params = BinPcsParams::new_with_schedule(16, 3, vec![2, 1], 7, BinTarget::Everyday80, 10).unwrap();
        let w16: Vec<u64> = (0..1 << 10).map(|_| rng.next_u64()).collect();
        let (c16, s16) = commit(&sched_params, &w16);
        let z16: Vec<BinExt> = (0..16).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let cl16 = vec![(z16.clone(), mle_eval_bits(&w16, &z16))];
        let p16 = open(&sched_params, &s16, &cl16, &mut BinTranscript::new(b"sched")).unwrap();
        assert_eq!(p16.final_coeffs.len(), (1 << 7) + 1);
        verify(&sched_params, &c16, &cl16, &p16, &mut BinTranscript::new(b"sched")).unwrap();

        // External PoW with `pow_bits == 0` must be rejected (never silently ignored).
        let zero_pow = BinPcsParams::new(15, 3, 2, BinTarget::Everyday80).unwrap();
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
        // 10 bits at about 1.97 bits a query: 5 or 6 queries saved (not 10).
        assert!((5..=6).contains(&(q0.queries - q20.queries)), "{} -> {}", q0.queries, q20.queries);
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

    /// Largest shipped `d0 = 60` (`bit_vars = 64, log_inv_rate = 2`) keeps `d0 + 1 <= 64` and its
    /// coset subspaces construct cleanly.
    #[test]
    fn largest_shipped_coset_fits_in_gf64() {
        let p = BinPcsParams::for_target(64, BinTarget::Classical128).unwrap();
        let d0 = p.word_vars + p.log_inv_rate;
        assert!(d0 + 1 <= 64, "d0 = {d0}");
        assert_eq!(p.domain_offset, 1u64 << d0);
        let subs = p.subspaces(p.word_vars + 1);
        assert!(subs.point(0, 0).0 >= 1u64 << d0);
    }

    /// Pre-flip test required by `report-t1b`: mutating one descriptor field, the encoding, the
    /// domain offset, the claim set, the context/program string, or the protocol mode (bare vs
    /// bound, internal vs external PoW) produces pairwise distinct aligned transcript states.
    #[test]
    fn header_separates_target_encoding_domain_program_and_protocol_mode() {
        let mut rng = SplitMix64::new(0x4EAD_5E9A);
        let base = BinPcsParams::new_with_schedule(16, 3, vec![2, 2], 6, BinTarget::Classical128, 8).unwrap();
        let words: Vec<u64> = (0..1usize << base.word_vars).map(|_| rng.next_u64()).collect();
        let (comm, _) = commit(&base, &words);
        let z0: Vec<BinExt> = (0..16).map(|_| rand_ext(&mut rng)).collect();
        let z1: Vec<BinExt> = (0..16).map(|_| rand_ext(&mut rng)).collect();
        let v0 = mle_eval_bits(&words, &z0);
        let v1 = mle_eval_bits(&words, &z1);
        let claims1 = vec![(z0.clone(), v0)];
        let claims2 = vec![(z0.clone(), v0), (z1.clone(), v1)];
        let wc = WordClaim { terms: vec![(3, BinExt::ONE)], value: BinExt::from_gf64(GF2_64(words[3])) };

        let bare_state = |ctx: &[u8], p: &BinPcsParams, c: &BinCommitment, cl: &[(Vec<BinExt>, BinExt)], w: Option<&WordClaim>| -> [u64; 25] {
            let mut t = BinTranscript::new(ctx);
            bind_pcs_statement(p, c, cl, w, &mut t).unwrap();
            t.align();
            *t.state()
        };

        let mut states: Vec<(&str, [u64; 25])> = Vec::new();
        states.push(("baseline", bare_state(b"prog-a", &base, &comm, &claims1, None)));
        states.push(("program-context", bare_state(b"prog-b", &base, &comm, &claims1, None)));
        states.push(("target", bare_state(b"prog-a", &BinPcsParams { target: BinTarget::Qrom128, ..base.clone() }, &comm, &claims1, None)));
        states.push(("encoding", bare_state(b"prog-a", &base.clone().with_encoding(OpeningEncoding::CanopyPaths), &comm, &claims1, None)));
        states.push(("domain-offset", bare_state(b"prog-a", &BinPcsParams { domain_offset: base.domain_offset << 1, ..base.clone() }, &comm, &claims1, None)));
        states.push(("log-inv-rate", bare_state(b"prog-a", &BinPcsParams { log_inv_rate: base.log_inv_rate + 1, ..base.clone() }, &comm, &claims1, None)));
        states.push(("queries", bare_state(b"prog-a", &BinPcsParams { queries: base.queries + 1, ..base.clone() }, &comm, &claims1, None)));
        states.push(("pow-bits", bare_state(b"prog-a", &BinPcsParams { pow_bits: base.pow_bits + 1, ..base.clone() }, &comm, &claims1, None)));
        states.push(("final-vars", bare_state(b"prog-a", &BinPcsParams { final_vars: base.final_vars + 1, ..base.clone() }, &comm, &claims1, None)));
        states.push(("fold-schedule", bare_state(b"prog-a", &BinPcsParams { fold_schedule: vec![3, 1], ..base.clone() }, &comm, &claims1, None)));
        let mut alt_z = z0.clone();
        alt_z[0] ^= BinExt::ONE;
        states.push(("claim-point", bare_state(b"prog-a", &base, &comm, &[(alt_z, v0)], None)));
        states.push(("claim-value", bare_state(b"prog-a", &base, &comm, &[(z0.clone(), v0 ^ BinExt::ONE)], None)));
        states.push(("claim-count", bare_state(b"prog-a", &base, &comm, &claims2, None)));
        states.push(("word-claim", bare_state(b"prog-a", &base, &comm, &claims1, Some(&wc))));
        let mut alt_comm = comm.clone();
        alt_comm.root[0] ^= 1;
        states.push(("root", bare_state(b"prog-a", &base, &alt_comm, &claims1, None)));

        // Bound mode (`Binding::InProof`): slab-style header (descriptor + statement + root) vs bare.
        let bound_state = {
            let mut t = BinTranscript::new(b"prog-a");
            t.absorb_words(b"params", &base.descriptor_words());
            t.absorb_header(b"stmt", b"slab-statement");
            t.absorb_digest(b"root", &comm.root);
            let b = BoundStatement::new(&base, &comm);
            bind_statement(Binding::InProof(&b), &base, &comm, &claims1, None, &mut t).unwrap();
            assert!(t.is_aligned());
            *t.state()
        };
        states.push(("bound-in-proof", bound_state));

        // Internal PoW vs nonempty external PoW header on the same pre-PoW state.
        let int_vs_ext = |ext: Option<&[u8]>| -> [u64; 25] {
            let mut t = BinTranscript::new(b"prog-a");
            bind_pcs_statement(&base, &comm, &claims1, None, &mut t).unwrap();
            match ext {
                None => t.absorb_word(b"pow", 42),
                Some(h) => t.absorb_header(b"ext_pow", h),
            }
            let _ = t.draw_word();
            t.align();
            *t.state()
        };
        let st_int = int_vs_ext(None);
        let st_ext = int_vs_ext(Some(b"consensus-parent-header"));
        assert_ne!(st_int, st_ext, "internal nonce vs external PoW header");

        for i in 0..states.len() {
            for j in (i + 1)..states.len() {
                assert_ne!(
                    states[i].1, states[j].1,
                    "header collision between {} and {}",
                    states[i].0, states[j].0
                );
            }
        }
    }

    /// Pre-flip test required by `report-t1b`: canopy-path openings reject wrong canopy/sibling
    /// lengths, reordered canopy digests, reordered path siblings, reordered query fibers, wrong
    /// fiber values, and wrong siblings.
    #[test]
    fn canopy_paths_reject_wrong_length_order_fiber_and_sibling() {
        let mut rng = SplitMix64::new(0xCA40_9911);
        let params = BinPcsParams::for_destination(22, BinTarget::Everyday80, crate::pcs_plan::Destination::Chain)
            .unwrap()
            .with_encoding(OpeningEncoding::CanopyPaths);
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let z: Vec<BinExt> = (0..22).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let ctx = b"canopy-reject";
        let proof = open(&params, &state, &claims, &mut BinTranscript::new(ctx)).unwrap();
        let check = |p: &BinPcsProof| verify(&params, &comm, &claims, p, &mut BinTranscript::new(ctx));
        check(&proof).unwrap();

        // 1. Wrong lengths: canopy missing/extra, sibling missing/extra, stage canopy vector missing.
        for mutate in [
            |p: &mut BinPcsProof| { p.canopies[0].pop(); },
            |p: &mut BinPcsProof| { p.canopies[0].push([0u8; BIN_DIGEST_BYTES]); },
            |p: &mut BinPcsProof| { p.openings[0].siblings.pop(); },
            |p: &mut BinPcsProof| { p.openings[0].siblings.push([0u8; BIN_DIGEST_BYTES]); },
            |p: &mut BinPcsProof| { p.canopies.pop(); },
        ] {
            let mut bad = proof.clone();
            mutate(&mut bad);
            assert_eq!(check(&bad), Err(BinPcsError::Shape));
        }

        // 2. Wrong canopy order: swap two distinct canopy nodes in stage 0.
        let swap_can = (1..proof.canopies[0].len())
            .find(|&i| proof.canopies[0][i] != proof.canopies[0][0])
            .expect("distinct canopy nodes");
        let mut bad = proof.clone();
        bad.canopies[0].swap(0, swap_can);
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));

        // 3. Wrong sibling order within query 0's path.
        let h0 = params.stage_leaf_bits()[0];
        let path_len = h0 - params.canopy_depth(h0);
        assert!(path_len >= 2);
        let swap_sib = (1..path_len)
            .find(|&i| proof.openings[0].siblings[i] != proof.openings[0].siblings[0])
            .expect("distinct path siblings");
        let mut bad = proof.clone();
        bad.openings[0].siblings.swap(0, swap_sib);
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));

        // 4. Wrong query order: swap query 0 and query 1 (both their stage-0 fibers and paths).
        let f0 = 1usize << params.fold_schedule[0];
        let q_other = (1..params.queries)
            .find(|&j| proof.openings[0].base_fibers[j * f0..(j + 1) * f0] != proof.openings[0].base_fibers[..f0])
            .expect("distinct queried fibers");
        let mut bad = proof.clone();
        for u in 0..f0 {
            bad.openings[0].base_fibers.swap(u, q_other * f0 + u);
        }
        for u in 0..path_len {
            bad.openings[0].siblings.swap(u, q_other * path_len + u);
        }
        assert!(matches!(check(&bad), Err(BinPcsError::Merkle { .. }) | Err(BinPcsError::FinalPoly)));

        // 5. Wrong fiber symbol and wrong sibling digest.
        let mut bad = proof.clone();
        bad.openings[0].base_fibers[0] ^= GF2_64(1);
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));

        let mut bad = proof.clone();
        bad.openings[0].siblings[0][0] ^= 1;
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));
    }

    /// Binding regression for bound openings (`brief-g-pcs.md` item 8):
    /// 1. Pending words absorbed before `open_bound` are flushed into the aligned 25-word state,
    ///    so verifying from `BinTranscript::from_aligned_state` succeeds while changing one pending
    ///    word before `verify_bound` is refused.
    /// 2. Tooth: skipping `align()` on the handoff state (resuming from the unaligned state words,
    ///    which have not yet permuted the pending words) refuses the honest proof!
    #[test]
    fn bound_opening_alignment_binds_pending_words() {
        let mut rng = SplitMix64::new(0xA116_4BD0);
        let params = BinPcsParams::for_destination(14, BinTarget::Everyday80, crate::pcs_plan::Destination::Offchain).unwrap();
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let z: Vec<BinExt> = (0..14).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let bound = BoundStatement::new(&params, &comm);

        let prefix = |pending_last: u64| -> BinTranscript {
            let mut t = BinTranscript::new(b"slab-bound-align");
            t.absorb_words(b"params", &params.descriptor_words());
            t.absorb_digest(b"root", &comm.root);
            // Draw a challenge, then absorb 3 pending words (< 16, so they sit in `pending` until `align()`).
            let _ = t.challenge_ext();
            t.absorb_words(b"pending", &[11, 22, pending_last]);
            assert!(!t.is_aligned());
            t
        };

        let mut tp = prefix(33);
        // Snapshot the unaligned 25 state words BEFORE `open_bound` calls `t.align()`.
        let unaligned_state = *tp.state();
        let mut aligned_snapshot = tp.clone();
        aligned_snapshot.align();
        let aligned_state = *aligned_snapshot.state();
        assert_ne!(unaligned_state, aligned_state, "pending words must change the aligned state");

        let proof = open_bound(&bound, &state, &claims, &mut tp).unwrap();

        // Honest verifier with the same pending words accepts.
        let mut tv_ok = prefix(33);
        verify_bound(&bound, &comm, &claims, &proof, &mut tv_ok).unwrap();

        // Verifier program resuming from the 25 aligned state words accepts.
        let mut tv_resumed = BinTranscript::from_aligned_state(aligned_state);
        verify_bound(&bound, &comm, &claims, &proof, &mut tv_resumed).unwrap();

        // One pending word changed before the bound opening is refused!
        let mut tv_bad_pending = prefix(34);
        assert!(verify_bound(&bound, &comm, &claims, &proof, &mut tv_bad_pending).is_err());

        // Tooth: without `align()` (handing over `unaligned_state`), verification fails!
        let mut tv_no_align = BinTranscript::from_aligned_state(unaligned_state);
        assert!(verify_bound(&bound, &comm, &claims, &proof, &mut tv_no_align).is_err());
    }
}

//! Row-Interleaved Prefix `BinPcs` (`tiling.md` §2.3(a), `SCHOLAR_OUTLANDISH` §1.2)
//! with `UniformPlan`-Compatible Hiding Rows & Split-Commitment Early-Freeze DA Mode.
//!
//! # Why Row-Interleaved Prefix `BinPcs` Eliminates 30–46% Power-of-2 Tail Waste
//!
//! Monolithic [`crate::pcs::commit`] applies a global Möbius transform + `w`-layer additive RS FFT
//! over all `2^w` packed words, so a tiled trace with `72.35M` bits (`tree 13`, `35`–`36` of `64`
//! row blocks) or `93.18M` bits (`vp_c22`, `45` of `64` row blocks) still pays 100% of the `2^27`
//! FFT, leaf hashing, and stage-0 fiber bytes on zero-padded tail words.
//!
//! [`PrefixBinPcs`] partitions the `2^w` words into `2^f0` independent row blocks (`f0 =
//! fold_schedule[0]`, typically `2^6 = 64` rows) of `2^m` words each (`m = w - f0`, top `f0` word
//! bits = row index `u`, low `m` word bits = column index `y`):
//!
//! 1. **Commit (`commit_prefix` / `commit_prefix_streaming`)**: Only the `L <= 2^f0` live rows are
//!    transformed (`mobius_gf64` + `m`-layer additive RS FFT on the stage-1 coset `X^{m+R} +
//!    U^{(0)}`, `f0` fewer FFT layers per row, L2/L3-cache-resident per core!). Dead rows are
//!    implicitly zero and never encoded, hashed, or stored. Stage-0 leaf `q in 0..2^{m+R}` is the
//!    `L`-symbol fiber `[code_row[0][q], ..., code_row[L-1][q]]` hashed into a 48-byte addressed
//!    [`BinMerkleTree`] (`0` extra Merkle trees, identical height `h0 = m + R = d0 - f0`).
//!    [`commit_prefix_streaming`] commits one row at a time in `O(N / 2^f0)` peak working RAM,
//!    producing the bit-identical [`BinCommitment`] root.
//! 2. **Open & Verify (`open_prefix` / `verify_prefix`)**: Stage 0 runs `f0` pure multilinear
//!    row-binding sumcheck rounds (`[c0, c2]` only — `0` `fold_terms` in stage 0, skipping dead
//!    row pairs!) yielding one folded polynomial `p^{(1)} = sum_{u in active} eq(r_row, u) * c_u`
//!    in novel-basis coefficient form over `2^m` columns. By linearity of the additive RS code,
//!    combining the `L` stage-0 fiber symbols with `eq(r_row, active_rows)` lands directly on
//!    stage 1's codeword `code_1`, from which standard lockstep affine BaseFold runs unchanged
//!    through stages `1..S-1` with full `Qrom128` / `Classical128` soundness preserved!
//! 3. **Hiding (`UniformPlan`-Compatible) Mode (`PrefixBinPcs::new_hiding`)**: Keeps `L_data` live
//!    data rows (each prefixed with `2^pad_bits` uniform pad words) plus `J` wholly uniform rows
//!    at the top (`2^f0 - J .. 2^f0`), omitting the `2^f0 - J - L_data` dead middle rows completely,
//!    and certifies honest-verifier zero knowledge via an exact `GF(2^64)` general-position rank
//!    check (`PrefixBinPcs::general_position_hiding`).
//! 4. **Split-Commitment Mode (`commit_prefix_split_da` + `commit_prefix_split_trace`)**: Freezes
//!    a Stage-0 DA tree (`da_root`, `L_da` rows of `ephemeral_state_diff`) early for instant PoW
//!    headers and light-client sampling, then commits the execution trace (`trace_root`, `L_trace`
//!    rows) later and batch-folds BOTH into ONE shared Stage-1..S-1 `Qrom128` BaseFold opening —
//!    guaranteeing 128-bit post-quantum inductive soundness even after DA shards are pruned!

use super::*;
use dsig_field::keccak::{DOMAIN_LEAF, Sponge};

/// Descriptor version for row-interleaved prefix `BinPcs`.
pub const PREFIX_DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"prfpcs/1");

/// Descriptor version for split-commitment (early-freeze DA + trace) prefix `BinPcs`.
pub const SPLIT_PREFIX_DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"sprfpc/1");

/// Addressed Merkle tree ID for the trace half of a split-commitment Stage-0 pair (distinct from
/// tree `0` used by the DA half and trees `1..64` used by inner BaseFold stages).
pub const TREE_SPLIT_TRACE: u64 = 0x80;

/// Configuration of a Row-Interleaved Prefix `BinPcs` instance (transparent or `UniformPlan`-style
/// hiding).
#[derive(Clone, Debug, PartialEq)]
pub struct PrefixBinPcs {
    params: BinPcsParams,
    /// Number of live data rows (`>= 1`).
    live_data_rows: usize,
    /// Number of wholly uniform rows (`0` = transparent).
    uniform_rows: usize,
    /// `log2` of uniform pad words at the start of each live data row (`0` = transparent).
    pad_bits: usize,
    /// Sorted row indices carrying live data (`0..live_data_rows` in transparent mode).
    data_rows: Vec<usize>,
    /// Sorted bit-balanced row indices carrying wholly uniform hiding rows (empty in transparent mode).
    uniform_row_indices: Vec<usize>,
    /// Sorted union of `data_rows` and `uniform_row_indices` (`live_data_rows + uniform_rows` rows).
    active_rows: Vec<usize>,
}

/// Errors returned by [`PrefixBinPcs::open_hiding`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrefixHidingError {
    Pcs(BinPcsError),
    /// The hiding shape cannot accommodate `claims.len()` claims at `params.queries`.
    InfeasibleShape,
    /// Drawn opening coins failed the `GF(2^64)` general-position rank check; redraw uniform words.
    GeneralPosition,
}

impl From<BinPcsError> for PrefixHidingError {
    fn from(e: BinPcsError) -> Self {
        PrefixHidingError::Pcs(e)
    }
}

impl PrefixBinPcs {
    /// Construct a transparent Row-Interleaved Prefix `BinPcs` plan with `live_rows` live row
    /// blocks (`1 <= live_rows <= 2^f0`) out of `2^f0`.
    pub fn new(params: BinPcsParams, live_rows: usize) -> Result<Self, BinPcsError> {
        let canonical = params.canonical()?;
        if params != canonical || !params.target.is_deployable() {
            return Err(BinPcsError::Shape);
        }
        let f0 = params.fold_schedule[0];
        let total_rows = 1usize << f0;
        if live_rows == 0 || live_rows > total_rows || params.word_vars <= f0 {
            return Err(BinPcsError::Size);
        }
        let active_rows: Vec<usize> = (0..live_rows).collect();
        Ok(Self {
            params,
            live_data_rows: live_rows,
            uniform_rows: 0,
            pad_bits: 0,
            data_rows: active_rows.clone(),
            uniform_row_indices: Vec::new(),
            active_rows,
        })
    }

    /// Construct a transparent Prefix `BinPcs` plan from the shipped `(bit_vars, target)` plan row
    /// of a one-row tier ([`BinPcsParams::for_target`]).
    pub fn for_target(bit_vars: usize, live_rows: usize, target: BinTarget) -> Result<Self, BinPcsError> {
        Self::new(BinPcsParams::for_target(bit_vars, target)?, live_rows)
    }

    /// Construct a 128-bit `UniformPlan`-compatible hiding Prefix `BinPcs` plan with `live_data_rows`
    /// data rows (`0..live_data_rows`, each starting with `2^pad_bits` uniform pad words) and
    /// `uniform_rows >= MIN_UNIFORM_ROWS_128` (`16`) wholly uniform rows at `2^f0 - uniform_rows .. 2^f0`.
    pub fn new_hiding(
        params: BinPcsParams,
        live_data_rows: usize,
        uniform_rows: usize,
    ) -> Result<Self, BinPcsError> {
        Self::new_hiding_checked(params, live_data_rows, uniform_rows, uniform::MIN_UNIFORM_ROWS_128)
    }

    fn new_hiding_checked(
        params: BinPcsParams,
        live_data_rows: usize,
        uniform_rows: usize,
        min_uniform: usize,
    ) -> Result<Self, BinPcsError> {
        let canonical = params.canonical()?;
        if params != canonical || !params.target.is_deployable() {
            return Err(BinPcsError::Shape);
        }
        let f0 = params.fold_schedule[0];
        let total_rows = 1usize << f0;
        let row_word_vars = params.word_vars.checked_sub(f0).ok_or(BinPcsError::Size)?;
        let pad_bits = (params.queries + 2).next_power_of_two().trailing_zeros() as usize;
        if live_data_rows == 0
            || uniform_rows < min_uniform
            || live_data_rows + uniform_rows > total_rows
            || pad_bits >= row_word_vars
        {
            return Err(BinPcsError::Size);
        }
        // Select `uniform_rows` bit-balanced row indices so EVERY stage-0 bit position `t in 0..f0`
        // has both `0` and `1` uniform rows (avoiding the top-bit `c0 = 0` leak in the final
        // stage-0 round!). For `f0 >= 4` and `uniform_rows >= 16`, the first 16 indices form a
        // 4-dimensional linear code in `GF(2)^f0` with nonzero coordinate projection on every bit
        // `t in 0..f0` (exactly 8 zeros and 8 ones per bit!).
        let mut is_uniform_row = vec![false; total_rows];
        let mut uniform_row_indices = Vec::with_capacity(uniform_rows);
        if f0 >= 4 && uniform_rows >= 16 {
            // Nonzero 4-bit parity masks for extension bits `t >= 4`:
            // `[0b1111, 0b0111, 0b1011, 0b1101, 0b1110, 0b0011, 0b0101, 0b1001]`.
            const MASKS: [usize; 8] = [0b1111, 0b0111, 0b1011, 0b1101, 0b1110, 0b0011, 0b0101, 0b1001];
            for v in 0..16usize {
                let mut u = v;
                for t in 4..f0 {
                    let mask = MASKS[(t - 4) % MASKS.len()];
                    let bit = (v & mask).count_ones() as usize & 1;
                    u |= bit << t;
                }
                is_uniform_row[u] = true;
                uniform_row_indices.push(u);
            }
        }
        // Fill any remaining uniform rows from the highest unused indices.
        for u in (0..total_rows).rev() {
            if uniform_row_indices.len() == uniform_rows {
                break;
            }
            if !is_uniform_row[u] {
                is_uniform_row[u] = true;
                uniform_row_indices.push(u);
            }
        }
        uniform_row_indices.sort_unstable();
        let data_rows: Vec<usize> = (0..total_rows)
            .filter(|&u| !is_uniform_row[u])
            .take(live_data_rows)
            .collect();
        let mut active_rows = Vec::with_capacity(live_data_rows + uniform_rows);
        active_rows.extend_from_slice(&data_rows);
        active_rows.extend_from_slice(&uniform_row_indices);
        active_rows.sort_unstable();
        let plan = Self {
            params,
            live_data_rows,
            uniform_rows,
            pad_bits,
            data_rows,
            uniform_row_indices,
            active_rows,
        };
        if plan.check_hiding_shape(1, plan.params.queries).is_none() {
            return Err(BinPcsError::Size);
        }
        Ok(plan)
    }

    #[inline]
    pub fn params(&self) -> &BinPcsParams {
        &self.params
    }

    #[inline]
    pub fn f0(&self) -> usize {
        self.params.fold_schedule[0]
    }

    #[inline]
    pub fn total_rows(&self) -> usize {
        1usize << self.f0()
    }

    #[inline]
    pub fn live_data_rows(&self) -> usize {
        self.live_data_rows
    }

    #[inline]
    pub fn uniform_rows(&self) -> usize {
        self.uniform_rows
    }

    #[inline]
    pub fn pad_bits(&self) -> usize {
        self.pad_bits
    }

    #[inline]
    pub fn data_rows(&self) -> &[usize] {
        &self.data_rows
    }

    #[inline]
    pub fn uniform_row_indices(&self) -> &[usize] {
        &self.uniform_row_indices
    }

    #[inline]
    pub fn active_rows(&self) -> &[usize] {
        &self.active_rows
    }

    #[inline]
    pub fn active_row_count(&self) -> usize {
        self.active_rows.len()
    }

    /// `log2` of words per row block (`m = word_vars - f0`).
    #[inline]
    pub fn row_word_vars(&self) -> usize {
        self.params.word_vars - self.f0()
    }

    /// Words per row block (`2^m`).
    #[inline]
    pub fn row_words(&self) -> usize {
        1usize << self.row_word_vars()
    }

    /// `log2` of each row's stage-0 additive RS codeword length (`d_row = m + log_inv_rate = d0 - f0`).
    #[inline]
    pub fn row_code_bits(&self) -> usize {
        self.row_word_vars() + self.params.log_inv_rate
    }

    /// Length of each row's stage-0 codeword (`2^{m + R}` = number of stage-0 Merkle leaves).
    #[inline]
    pub fn row_code_len(&self) -> usize {
        1usize << self.row_code_bits()
    }

    /// Total live data words (`live_data_rows * 2^m`).
    #[inline]
    pub fn live_data_words(&self) -> usize {
        self.live_data_rows * self.row_words()
    }

    /// Whether table word index `table_idx = (u << m) | y` belongs to a hiding pad block or
    /// wholly uniform row.
    #[inline]
    pub fn is_uniform_word(&self, table_idx: usize) -> bool {
        if self.uniform_rows == 0 {
            return false;
        }
        let m = self.row_word_vars();
        let u = table_idx >> m;
        let y = table_idx & ((1usize << m) - 1);
        self.uniform_row_indices.binary_search(&u).is_ok()
            || (self.data_rows.binary_search(&u).is_ok() && y < (1usize << self.pad_bits))
    }

    /// Stage-1 canonical coset subspaces `X^{d_row} + span(1, X, ..., X^{d_row - 1})`.
    pub fn stage1_subspaces(&self) -> Subspaces {
        Subspaces::coset(self.row_code_bits(), self.row_word_vars() + 1)
    }

    /// Canonical 64-bit descriptor words bound into Fiat–Shamir transcripts.
    pub fn descriptor_words(&self) -> Vec<u64> {
        let mut out = vec![
            PREFIX_DESCRIPTOR_VERSION,
            self.live_data_rows as u64,
            self.uniform_rows as u64,
            self.pad_bits as u64,
        ];
        out.extend(self.params.descriptor_words());
        out
    }

    /// Re-validate `self` against canonical shipped/accounting parameters.
    pub(crate) fn validate(&self) -> Result<(), BinPcsError> {
        let rebuilt = if self.uniform_rows == 0 {
            Self::new(self.params.clone(), self.live_data_rows)?
        } else {
            Self::new_hiding_checked(
                self.params.clone(),
                self.live_data_rows,
                self.uniform_rows,
                self.uniform_rows.min(uniform::MIN_UNIFORM_ROWS_128),
            )?
        };
        if *self != rebuilt {
            return Err(BinPcsError::Shape);
        }
        Ok(())
    }

    /// Check feasibility of the hiding `GF(2^64)` general-position rank test for `claims`
    /// evaluation claims and `opened` opened stage-0 fibers: returns `(multiples, col_bits)`.
    pub fn check_hiding_shape(&self, claims: usize, opened: usize) -> Option<(usize, usize)> {
        if self.uniform_rows == 0 || opened > (1usize << self.pad_bits) {
            return None;
        }
        let j = self.uniform_rows;
        let per_col = j.checked_sub(5).filter(|&p| p > 0)?;
        // View dimension over `GF(2^64)`: `320 * claims + 10 * f0 - 5` (5 words tied to `S`).
        let need = 320usize.checked_mul(claims)?.checked_add(10usize.checked_mul(self.f0())?)?;
        let multiples = need.checked_add(16)?.div_ceil(per_col);
        let total = opened.checked_add(multiples)?;
        let col_bits = total.checked_next_power_of_two()?.trailing_zeros() as usize;
        (col_bits <= self.row_word_vars()).then_some((multiples, col_bits))
    }

    /// Expected stage-0 fiber bytes saved compared to full `2^f0`-row `BinPcs`.
    pub fn stage0_fiber_bytes_ratio(&self) -> f64 {
        (self.active_rows.len() as f64) / (self.total_rows() as f64)
    }
}

/// Device-resident prover state created by a [`PrefixBinPcsAccelerator`].
pub trait AcceleratedPrefixProverState {
    /// Complete a [`PrefixBinPcs`] opening after `plan.validate()` and `bind_prefix_statement(...)`.
    fn open_after_bind(
        &self,
        plan: &PrefixBinPcs,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        t: &mut BinTranscript,
    ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError>;
}

/// Explicit hardware accelerator for [`commit_prefix`] / [`commit_prefix_hiding`] and [`open_prefix`].
pub trait PrefixBinPcsAccelerator {
    /// Commit `active_words` (`plan.active_row_count() * plan.row_words()` words in active-row order).
    fn commit_active_rows(
        &self,
        plan: &PrefixBinPcs,
        active_words: &[u64],
    ) -> Result<(BinCommitment, Box<dyn AcceleratedPrefixProverState>), BinPcsError>;
}

thread_local! {
    static ACTIVE_PREFIX_ACCEL: core::cell::RefCell<Option<std::rc::Rc<dyn PrefixBinPcsAccelerator>>> =
        const { core::cell::RefCell::new(None) };
}

/// Run `f` with `accel` attached as the thread-local [`PrefixBinPcsAccelerator`] (no silent CPU fallback).
pub fn with_prefix_accelerator<R>(accel: std::rc::Rc<dyn PrefixBinPcsAccelerator>, f: impl FnOnce() -> R) -> R {
    struct Guard(Option<std::rc::Rc<dyn PrefixBinPcsAccelerator>>);
    impl Drop for Guard {
        fn drop(&mut self) {
            let prev = self.0.take();
            ACTIVE_PREFIX_ACCEL.with(|slot| *slot.borrow_mut() = prev);
        }
    }
    let prev = ACTIVE_PREFIX_ACCEL.with(|slot| slot.borrow_mut().replace(accel));
    let _guard = Guard(prev);
    f()
}

/// Prover state for Row-Interleaved Prefix `BinPcs`: stores ONLY the `L` active rows' novel-basis
/// coefficients and `L`-symbol fiber-major stage-0 codewords (`L / 2^f0` of monolithic RAM!).
pub struct PrefixProverState {
    plan: PrefixBinPcs,
    commitment: BinCommitment,
    /// One `2^m`-word novel-basis coefficient vector per active row (`active_rows.len()` rows).
    row_coeffs: Vec<Vec<GF2_64>>,
    /// Fiber-major stage-0 codewords: `code0_fibers[q * L + r_idx]` is row `active_rows[r_idx]`
    /// evaluated at code position `q in 0..2^{d_row}`.
    code0_fibers: Vec<GF2_64>,
    tree0: Option<BinMerkleTree>,
    accel: Option<Box<dyn AcceleratedPrefixProverState>>,
}

impl PrefixProverState {
    /// Wrap an explicit device-resident [`AcceleratedPrefixProverState`] as a [`PrefixProverState`].
    pub fn from_accelerated(
        plan: PrefixBinPcs,
        commitment: BinCommitment,
        accel: Box<dyn AcceleratedPrefixProverState>,
    ) -> Self {
        assert!(!plan.params.uses_keccak_merkle(), "accelerated commitment requires P12 Merkle hashing");
        Self {
            plan,
            commitment,
            row_coeffs: Vec::new(),
            code0_fibers: Vec::new(),
            tree0: None,
            accel: Some(accel),
        }
    }

    #[inline]
    pub fn plan(&self) -> &PrefixBinPcs {
        &self.plan
    }

    #[inline]
    pub fn commitment(&self) -> &BinCommitment {
        &self.commitment
    }

    #[inline]
    pub fn stage0_fiber(&self, q: usize) -> &[GF2_64] {
        let l = self.plan.active_row_count();
        &self.code0_fibers[q * l..(q + 1) * l]
    }

    #[inline]
    pub(crate) fn row_coeffs(&self) -> &[Vec<GF2_64>] {
        &self.row_coeffs
    }

    #[inline]
    pub(crate) fn has_cpu_stage0_state(&self) -> bool {
        self.accel.is_none()
            && self.tree0.is_some()
            && self.row_coeffs.len() == self.plan.active_row_count()
            && !self.code0_fibers.is_empty()
    }

    #[inline]
    pub(crate) fn open_stage0_siblings(&self, queries: &[usize]) -> Vec<BinDigest> {
        self.tree0.as_ref().expect("CPU tree0 present").open(queries)
    }
}

/// Coins drawn during a Prefix `BinPcs` opening (used by [`PrefixBinPcs::general_position_hiding`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrefixOpeningCoins {
    pub eta: BinExt,
    pub ring_alpha: BinExt,
    pub r_row: Vec<BinExt>,
    pub stage_folds: Vec<(BinExt, BinExt)>,
    pub queries: Vec<usize>,
}

/// Proof of a Row-Interleaved Prefix `BinPcs` opening.
///
/// Compared to monolithic [`BinPcsProof`]:
/// * `stage0_sumcheck` carries `f0` pure multilinear rounds `[c0, c2]` (`0` `fold_terms` in stage 0!),
/// * `openings[0].base_fibers` has `L` `GF2_64` symbols per queried fiber instead of `2^f0`
///   (shrinking stage-0 fibers by `L / 2^f0`),
/// * `inner_roots` and `openings[1..]` are identical BaseFold stages `1..S-1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrefixBinPcsProof {
    pub lane_evals: Vec<[BinExt; 64]>,
    /// Stage-0 pure multilinear row-binding rounds (`f0` rounds of `[c0, c2]`).
    pub stage0_sumcheck: Vec<[BinExt; 2]>,
    /// Remaining `m = word_vars - f0` column sumcheck rounds (`[c0, c2]`).
    pub col_sumcheck: Vec<[BinExt; 2]>,
    /// Affine BaseFold terms `[e0, e1]` for stages `1..S-1` (`m - final_vars` rounds).
    pub fold_terms: Vec<[BinExt; 2]>,
    pub inner_roots: Vec<BinDigest>,
    /// Final polynomial (`2^final_vars` low coefficients + 1 high coefficient).
    pub final_coeffs: Vec<BinExt>,
    /// Per stage (`0..S`): stage `0` holds `L`-symbol `base_fibers`, stages `1..S-1` hold elided `ext_fibers`.
    pub openings: Vec<TreeOpening>,
    pub pow_nonce: u64,
}

impl PrefixBinPcsProof {
    /// Exact serialized payload size in bytes (matching `BinPcsProof::to_bytes` accounting).
    pub fn byte_len(&self) -> usize {
        let mut n = 8 * COUNT_BYTES;
        n += self.lane_evals.len() * 64 * BIN_EXT_BYTES;
        n += self.stage0_sumcheck.len() * 2 * BIN_EXT_BYTES;
        n += self.col_sumcheck.len() * 2 * BIN_EXT_BYTES;
        n += self.fold_terms.len() * 2 * BIN_EXT_BYTES;
        n += self.inner_roots.len() * BIN_DIGEST_BYTES;
        n += self.final_coeffs.len() * BIN_EXT_BYTES;
        for op in &self.openings {
            n += 3 * COUNT_BYTES
                + op.base_fibers.len() * 8
                + op.ext_fibers.len() * BIN_EXT_BYTES
                + op.siblings.len() * BIN_DIGEST_BYTES;
        }
        n + 8
    }

    /// Stage-0 fiber payload bytes alone (`openings[0].base_fibers.len() * 8`).
    pub fn stage0_fiber_bytes(&self) -> usize {
        self.openings.first().map_or(0, |op| op.base_fibers.len() * 8)
    }
}

// ------------------------------------------------------------------------------------------------
// Single-Thread Cache-Resident Row Transform (Parallelized Across Rows!)
// ------------------------------------------------------------------------------------------------

/// Single-threaded Möbius transform on `2^m` `GF2_64` words (fits inside L2 cache per core).
fn mobius_gf64_seq(v: &mut [GF2_64]) {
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

/// Single-threaded bit-reversal permutation on `2^m` `GF2_64` words.
fn bit_reversed_seq(src: &[GF2_64]) -> Vec<GF2_64> {
    let n = src.len();
    let m = n.trailing_zeros() as usize;
    (0..n).map(|i| src[bit_reverse(i, m)]).collect()
}

/// Single-threaded cache-blocked Lin–Chung–Han additive RS FFT on one row (`2^m` novel-basis
/// coefficients -> `2^d` evaluations, using precomputed `luts`).
///
/// Running this sequentially inside an outer `par::map_range` across the `L` rows keeps each
/// `2^d`-word row (`2 MiB` at `n = 27`) hot inside a single core's L2/L3 cache with zero nested
/// thread-pool barriers.
pub(super) fn additive_fft_row_seq(
    coeffs_rev: &[GF2_64],
    d: usize,
    luts: &[[[GF2_64; 256]; 4]],
) -> Vec<GF2_64> {
    let m = coeffs_rev.len().trailing_zeros() as usize;
    assert_eq!(coeffs_rev.len(), 1 << m);
    let n = 1usize << d;
    let c = d.min(FFT_CACHE_BITS);
    let s_cache = (d - c).min(m);
    let mut cur = vec![GF2_64::ZERO; n];
    let mut a = vec![GF2_64::ZERO; 1 << c];
    let mut b = vec![GF2_64::ZERO; 1 << c];
    for (blk_idx, out) in cur.chunks_exact_mut(1 << c).enumerate() {
        let off = blk_idx << c;
        for (k, slot) in a.iter_mut().enumerate() {
            *slot = coeffs_rev[(off + k) >> (d - m)];
        }
        let mut s = m;
        while s > s_cache {
            let g = fft_layers_in_one_pass(d, s, s_cache, false);
            fft_pass(&a, &mut b, 0, d, s, g, luts, None);
            core::mem::swap(&mut a, &mut b);
            s -= g;
        }
        out.copy_from_slice(&a);
    }
    if s_cache > 0 {
        let mut next = vec![GF2_64::ZERO; n];
        let mut s = s_cache;
        while s > 0 {
            let g = fft_layers_in_one_pass(d, s, 0, true);
            fft_pass(&cur, &mut next, 0, d, s, g, luts, None);
            core::mem::swap(&mut cur, &mut next);
            s -= g;
        }
    }
    cur
}

/// Encode one row of `2^m` `u64` words into `(novel_coeffs, rs_codeword)` on `stage1` `luts`.
fn encode_one_row(
    row_words: &[u64],
    d_row: usize,
    luts: &[[[GF2_64; 256]; 4]],
) -> (Vec<GF2_64>, Vec<GF2_64>) {
    let mut coeffs: Vec<GF2_64> = row_words.iter().map(|&w| GF2_64(w)).collect();
    mobius_gf64_seq(&mut coeffs);
    let coeffs_rev = bit_reversed_seq(&coeffs);
    let code = additive_fft_row_seq(&coeffs_rev, d_row, luts);
    (coeffs, code)
}

/// Cache-blocked parallel transpose from `L` row codewords (`row_codes[r][q]`) into fiber-major
/// `code0_fibers[q * L + r]` followed by 8-way SIMD Keccak addressed leaf hashing (`tree_id`).
pub(super) fn transpose_and_build_tree_simd(
    mode: BinMerkleHash,
    tree_id: u64,
    row_codes: &[Vec<GF2_64>],
    n_leaves: usize,
) -> (Vec<GF2_64>, BinMerkleTree) {
    let l = row_codes.len();
    assert!(l > 0 && n_leaves.is_power_of_two());
    let mut fibers = Vec::with_capacity(n_leaves * l);
    let fiber_out = par::DisjointOut::new(&mut fibers, n_leaves * l);
    let workers = par::threads().min(n_leaves);
    par::for_each_worker(workers, |w| {
        let q0 = w * n_leaves / workers;
        let q1 = (w + 1) * n_leaves / workers;
        let mut strip = vec![GF2_64::ZERO; 256 * l];
        let mut q = q0;
        while q < q1 {
            let take = 256.min(q1 - q);
            let dst = &mut strip[..take * l];
            for (r, rc) in row_codes.iter().enumerate() {
                for i in 0..take {
                    dst[i * l + r] = rc[q + i];
                }
            }
            // SAFETY: worker `w` owns disjoint fiber range `[q0 * l, q1 * l)`.
            unsafe { fiber_out.put(q * l, dst) };
            q += take;
        }
    });
    drop(fiber_out);
    // SAFETY: workers partition `0..n_leaves` and write every fiber `[q * l .. (q + 1) * l)`.
    unsafe { fibers.set_len(n_leaves * l) };
    let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * n_leaves];
    mode.hash_leaves_gf64_into(tree_id, &fibers, l, &mut nodes[n_leaves..]);
    let tree = BinMerkleTree::from_heap_nodes_with_hash(mode, tree_id, nodes);
    (fibers, tree)
}

/// Commit `live_words` (`plan.live_data_words()` words = rows `0..L_data`) under a transparent
/// [`PrefixBinPcs`] plan. Only the `L` live rows are transformed and hashed.
pub fn commit_prefix(
    plan: &PrefixBinPcs,
    live_words: &[u64],
) -> Result<(BinCommitment, PrefixProverState), BinPcsError> {
    plan.validate()?;
    if plan.uniform_rows != 0 {
        return Err(BinPcsError::Shape);
    }
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let l = plan.active_row_count();
    if live_words.len() != l * rw {
        return Err(BinPcsError::Size);
    }
    let active_accel = ACTIVE_PREFIX_ACCEL.with(|slot| slot.borrow().clone());
    if !plan.params.uses_keccak_merkle() && let Some(accel) = active_accel {
        let (commitment, state) = accel.commit_active_rows(plan, live_words)?;
        return Ok((commitment.clone(), PrefixProverState::from_accelerated(plan.clone(), commitment, state)));
    }
    let d_row = plan.row_code_bits();
    let subs = plan.stage1_subspaces();
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();

    let encoded: Vec<(Vec<GF2_64>, Vec<GF2_64>)> = par::map_range(l, 1, |r_idx| {
        encode_one_row(&live_words[r_idx * rw..(r_idx + 1) * rw], d_row, &luts)
    });
    let mut row_coeffs = Vec::with_capacity(l);
    let mut row_codes = Vec::with_capacity(l);
    for (c, code) in encoded {
        row_coeffs.push(c);
        row_codes.push(code);
    }
    let (code0_fibers, tree0) = transpose_and_build_tree_simd(plan.params.merkle_hash(), 0, &row_codes, 1usize << d_row);
    drop(row_codes);
    let commitment = BinCommitment { root: tree0.root() };
    Ok((
        commitment.clone(),
        PrefixProverState {
            plan: plan.clone(),
            commitment,
            row_coeffs,
            code0_fibers,
            tree0: Some(tree0),
            accel: None,
        },
    ))
}

/// Commit a `UniformPlan`-compatible hiding [`PrefixBinPcs`] table (`live_data_words` holds rows
/// `0..live_data_rows`, with its pad blocks overwritten by `uniform`, plus `uniform_rows` wholly
/// uniform rows drawn from `uniform`). Dead middle rows are never encoded or stored.
pub fn commit_prefix_hiding(
    plan: &PrefixBinPcs,
    live_data_words: &[u64],
    mut uniform: impl FnMut() -> u64,
) -> Result<(BinCommitment, PrefixProverState), BinPcsError> {
    plan.validate()?;
    if plan.uniform_rows == 0 {
        return Err(BinPcsError::Shape);
    }
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let pad_words = 1usize << plan.pad_bits;
    if live_data_words.len() != plan.live_data_rows * rw {
        return Err(BinPcsError::Size);
    }
    let l = plan.active_row_count();
    let mut active_words: Vec<Vec<u64>> = Vec::with_capacity(l);
    let mut data_cursor = 0usize;
    for &u in &plan.active_rows {
        if plan.uniform_row_indices.binary_search(&u).is_ok() {
            active_words.push((0..rw).map(|_| uniform()).collect());
        } else {
            let mut row = live_data_words[data_cursor * rw..(data_cursor + 1) * rw].to_vec();
            data_cursor += 1;
            for slot in &mut row[..pad_words] {
                *slot = uniform();
            }
            active_words.push(row);
        }
    }
    debug_assert_eq!(data_cursor, plan.live_data_rows);

    let active_accel = ACTIVE_PREFIX_ACCEL.with(|slot| slot.borrow().clone());
    if !plan.params.uses_keccak_merkle() && let Some(accel) = active_accel {
        let mut flat = Vec::with_capacity(l * rw);
        for row in active_words {
            flat.extend_from_slice(&row);
        }
        let (commitment, state) = accel.commit_active_rows(plan, &flat)?;
        return Ok((commitment.clone(), PrefixProverState::from_accelerated(plan.clone(), commitment, state)));
    }

    let d_row = plan.row_code_bits();
    let subs = plan.stage1_subspaces();
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();
    let encoded: Vec<(Vec<GF2_64>, Vec<GF2_64>)> = par::map_range(l, 1, |r_idx| {
        encode_one_row(&active_words[r_idx], d_row, &luts)
    });
    drop(active_words);
    let mut row_coeffs = Vec::with_capacity(l);
    let mut row_codes = Vec::with_capacity(l);
    for (c, code) in encoded {
        row_coeffs.push(c);
        row_codes.push(code);
    }
    let (code0_fibers, tree0) = transpose_and_build_tree_simd(plan.params.merkle_hash(), 0, &row_codes, 1usize << d_row);
    drop(row_codes);
    let commitment = BinCommitment { root: tree0.root() };
    Ok((
        commitment.clone(),
        PrefixProverState {
            plan: plan.clone(),
            commitment,
            row_coeffs,
            code0_fibers,
            tree0: Some(tree0),
            accel: None,
        },
    ))
}

/// Column-strip streaming commitment in `O(N / 2^f0)` peak RAM: encodes ONE active row at a time
/// (`2^{d_row} * 8 B`, e.g. `2 MiB` at `2^27` bits instead of `128 MiB`!) and feeds its symbols
/// incrementally into running `TurboSHAKE256` leaf sponges, producing the **bit-exact** same
/// [`BinCommitment`] root as [`commit_prefix`].
///
/// `strip_bits` bounds the number of simultaneously live sponge states (`2^{strip_bits} * ~216 B`;
/// pass `plan.row_code_bits()` for single-pass encoding or e.g. `14` for `~3.5 MiB` peak sponge RAM).
/// Each active row is read and encoded once per strip, i.e. `2^(d-s)`
/// times where `d = plan.row_code_bits()` and `s = strip_bits.clamp(1, d)`.
/// Repeat reads must return identical words. Use [`commit_prefix_encoded_strips`]
/// for a pre-encoded, seekable source when rereading or encoding is expensive.
pub fn commit_prefix_streaming_bounded(
    plan: &PrefixBinPcs,
    row_reader: impl Fn(usize) -> Vec<u64>,
    strip_bits: usize,
) -> Result<BinCommitment, BinPcsError> {
    plan.validate()?;
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let d_row = plan.row_code_bits();
    let subs = plan.stage1_subspaces();
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();

    commit_strips(plan, strip_bits, |r_idx, q0, sponges| {
        let row = row_reader(r_idx);
        if row.len() != rw {
            return Err(BinPcsError::Size);
        }
        let (_, code) = encode_one_row(&row, d_row, &luts);
        absorb_strip(sponges, &code[q0..q0 + sponges.len()]);
        Ok(())
    })
}

/// Commit from pre-encoded stage-zero symbols. The source supplies exactly
/// the requested range for a row in active-row order, e.g. a slice from a
/// memory map or a read from a private spill file. The caller is responsible
/// for producing the correct codewords and protecting any hiding state.
pub fn commit_prefix_encoded_strips<C: AsRef<[GF2_64]>>(
    plan: &PrefixBinPcs,
    mut read: impl FnMut(usize, core::ops::Range<usize>) -> Result<C, BinPcsError>,
    strip_bits: usize,
) -> Result<BinCommitment, BinPcsError> {
    plan.validate()?;
    commit_strips(plan, strip_bits, |r_idx, q0, sponges| {
        let code = read(r_idx, q0..q0 + sponges.len())?;
        if code.as_ref().len() != sponges.len() {
            return Err(BinPcsError::Size);
        }
        absorb_strip(sponges, code.as_ref());
        Ok(())
    })
}

fn absorb_strip(sponges: &mut [Sponge], code: &[GF2_64]) {
    par::for_each_chunk_mut(sponges, 256, |off, chunk| {
        for (i, sp) in chunk.iter_mut().enumerate() {
            sp.absorb_u64(code[off + i].0);
        }
    });
}

fn commit_strips(
    plan: &PrefixBinPcs,
    strip_bits: usize,
    mut absorb_row: impl FnMut(usize, usize, &mut [Sponge]) -> Result<(), BinPcsError>,
) -> Result<BinCommitment, BinPcsError> {
    if plan.params.uses_keccak_merkle() {
        return Err(BinPcsError::Shape);
    }
    let d_row = plan.row_code_bits();
    let n_leaves = 1usize << d_row;
    let strip_bits = strip_bits.min(d_row).max(1);
    let strip_len = 1usize << strip_bits;
    let n_strips = n_leaves / strip_len;
    let l = plan.active_row_count();
    let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * n_leaves];
    let mut sponges: Vec<Sponge> = Vec::with_capacity(strip_len);

    for strip in 0..n_strips {
        let q0 = strip * strip_len;
        sponges.clear();
        sponges.resize_with(strip_len, || Sponge::new(12));
        for r_idx in 0..l {
            absorb_row(r_idx, q0, &mut sponges)?;
        }
        let leaf_dst = &mut nodes[n_leaves + q0..n_leaves + q0 + strip_len];
        par::for_each_chunk_mut(leaf_dst, 256, |off, chunk| {
            for (i, d) in chunk.iter_mut().enumerate() {
                let mut sp = sponges[off + i].clone();
                sp.absorb_u64(crate::merkle::bin_leaf_addr(0, (q0 + off + i) as u64));
                sp.finalize_into(DOMAIN_LEAF, d);
            }
        });
    }
    let tree0 = BinMerkleTree::from_heap_nodes(0, nodes);
    Ok(BinCommitment { root: tree0.root() })
}

/// Single-pass `O(N / 2^f0)` row-streaming commitment (encodes each active row once in `2^{d_row}`
/// working RAM, bit-identical to [`commit_prefix`]).
pub fn commit_prefix_streaming(
    plan: &PrefixBinPcs,
    row_reader: impl Fn(usize) -> Vec<u64>,
) -> Result<BinCommitment, BinPcsError> {
    commit_prefix_streaming_bounded(plan, row_reader, plan.row_code_bits())
}

// ------------------------------------------------------------------------------------------------
// Open & Verify (`open_prefix` / `verify_prefix`)
// ------------------------------------------------------------------------------------------------

fn bind_prefix_statement(
    plan: &PrefixBinPcs,
    commitment: &BinCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    validate_pcs_claims(&plan.params, claims, words)?;
    if plan.uniform_rows > 0
        && words.is_some_and(|wc| wc.terms.iter().any(|&(i, _)| plan.is_uniform_word(i)))
    {
        return Err(BinPcsError::Claims);
    }
    t.absorb_words(b"prfpcs/plan", &plan.descriptor_words());
    t.absorb_count(b"prfpcs/num_claims", claims.len());
    for (z, v) in claims {
        t.absorb_ext(b"prfpcs/point", z);
        t.absorb_ext(b"prfpcs/value", &[*v]);
    }
    if let Some(wc) = words {
        let mut terms = Vec::with_capacity(wc.terms.len() * 6);
        for (i, w) in &wc.terms {
            terms.push(*i as u64);
            terms.extend(w.0.iter().map(|c| c.0));
        }
        t.absorb_count(b"prfpcs/word_claim", wc.terms.len());
        t.absorb_words(b"prfpcs/word_terms", &terms);
        t.absorb_ext(b"prfpcs/word_value", &[wc.value]);
    }
    t.absorb_digest(b"prfpcs/root0", &commitment.root);
    Ok(())
}

/// Evaluate `sum_{u in active} eq_row[u] * sum_c z_col^c * bit_b(row_coeffs[r_idx][c])` across
/// ONLY the `L` active rows (skipping dead rows completely!).
pub(crate) fn prefix_lane_evals(
    plan: &PrefixBinPcs,
    row_coeffs: &[Vec<GF2_64>],
    z_col: &[BinExt],
    z_row: &[BinExt],
) -> [BinExt; 64] {
    let rw = plan.row_words();
    let eq_row = eq_table(z_row);
    let mono_col = StreamingEq::new_monomial(z_col);
    let mut acc = [BinExt::ZERO; 64];
    for (r_idx, &u) in plan.active_rows.iter().enumerate() {
        let scale = eq_row[u];
        if scale == BinExt::ZERO {
            continue;
        }
        let coeffs = &row_coeffs[r_idx];
        let row_lanes = lane_evals_by(rw, 1, |c| coeffs[c].0, &mono_col)[0];
        mul_add_slice(scale, &row_lanes, &mut acc);
    }
    acc
}

/// Build the per-row dual weight table `W_hat(u, c)` for all `2^f0` rows `u` and `2^m` columns `c`:
/// `W_hat(u, c) = phi_alpha(sum_i eta^i * eq(z_row^(i), u) * (z_col^(i))^c) ^ (eta^K * V_hat(u, c))`.
pub(crate) fn build_stage0_weights(
    plan: &PrefixBinPcs,
    claims: &[(Vec<BinExt>, BinExt)],
    eta_pows: &[BinExt],
    phi: &PhiLut,
    words: Option<(&WordClaim, BinExt)>,
) -> Vec<Vec<BinExt>> {
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let total_rows = plan.total_rows();
    let monos: Vec<(StreamingEq, Vec<BinExt>, BinExt)> = claims
        .iter()
        .zip(eta_pows)
        .map(|((z, _), &ep)| {
            (
                StreamingEq::new_monomial(&z[6..6 + m]),
                eq_table(&z[6 + m..]),
                ep,
            )
        })
        .collect();

    // Split optional `WordClaim` by row index `u = idx >> m`.
    let mut row_word_duals: Vec<Option<WordDual<BinExt>>> = (0..total_rows).map(|_| None).collect();
    if let Some((wc, cur_eta)) = words {
        let mut by_row: Vec<Vec<(usize, BinExt)>> = vec![Vec::new(); total_rows];
        let col_mask = rw - 1;
        for &(idx, w) in &wc.terms {
            by_row[idx >> m].push((idx & col_mask, w));
        }
        for (u, terms) in by_row.into_iter().enumerate() {
            if !terms.is_empty() {
                let row_wc = WordClaim { terms, value: BinExt::ZERO };
                row_word_duals[u] = Some(row_wc.dual(cur_eta));
            }
        }
    }

    // Build all `total_rows` rows in parallel (one row per task, staying L2-resident!).
    par::map_range(total_rows, 1, |u| {
        let mut raw = vec![BinExt::ZERO; rw];
        for (mono, eq_r, ep) in &monos {
            let row_scale = *ep * eq_r[u];
            if row_scale == BinExt::ZERO {
                continue;
            }
            let lo = mono.lo_table();
            for blk in 0..(rw / lo.len()) {
                let s = row_scale * mono.block_scale(blk);
                if s != BinExt::ZERO {
                    mul_add_slice(s, lo, &mut raw[blk * lo.len()..(blk + 1) * lo.len()]);
                }
            }
        }
        let mut w_row = vec![BinExt::ZERO; rw];
        phi.apply_xor_slice(&raw, &mut w_row);
        if let Some(wd) = &row_word_duals[u] {
            wd.add_to_block(0, &mut w_row);
        }
        w_row
    })
}

/// Evaluate `code_1` (`2^{d_row}` `BinExt`s) from novel-basis coefficients `p_cur` (`2^m` `BinExt`s)
/// on `subs_stage1` via 5-limb cache-blocked `additive_fft` (avoids re-reading all `L * 2^{d_row}`
/// stage-0 symbols from DRAM!).
fn encode_stage1_from_coeffs(
    p_cur: &[BinExt],
    d_row: usize,
    subs_stage1: &Subspaces,
) -> Vec<BinExt> {
    let m = p_cur.len().trailing_zeros() as usize;
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs_stage1.byte_luts(s)).collect();
    let limbs: Vec<Vec<GF2_64>> = par::map_range(5, 1, |l| {
        let coeffs: Vec<GF2_64> = p_cur.iter().map(|x| x.0[l]).collect();
        let rev = bit_reversed_seq(&coeffs);
        additive_fft_row_seq(&rev, d_row, &luts)
    });
    let n = 1usize << d_row;
    par::map_range(n, 1 << 12, |i| {
        BinExt([limbs[0][i], limbs[1][i], limbs[2][i], limbs[3][i], limbs[4][i]])
    })
}

/// Open `claims` against a transparent [`PrefixProverState`].
pub fn open_prefix(
    state: &PrefixProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
) -> Result<PrefixBinPcsProof, BinPcsError> {
    open_prefix_with_words(state, claims, None, t).map(|(p, _)| p)
}

/// Open `claims` (+ optional [`WordClaim`]) against a [`PrefixProverState`], returning both proof
/// and drawn [`PrefixOpeningCoins`].
pub fn open_prefix_with_words(
    state: &PrefixProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    t: &mut BinTranscript,
) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
    let plan = &state.plan;
    plan.validate()?;
    if t.is_evm() && state.accel.is_some() {
        return Err(BinPcsError::Shape);
    }
    bind_prefix_statement(plan, &state.commitment, claims, words, t)?;
    if let Some(accel) = &state.accel {
        return accel.open_after_bind(plan, claims, words, t);
    }
    let (proof, coins) = open_prefix_core(
        plan,
        &state.row_coeffs,
        |q, out| out.extend_from_slice(state.stage0_fiber(q)),
        |queries| state.tree0.as_ref().expect("CPU tree0 present").open(queries),
        claims,
        words,
        t,
    )?;
    Ok((proof, coins))
}

/// Open `claims` (+ optional [`WordClaim`]) against a hiding [`PrefixProverState`], certifying
/// honest-verifier zero knowledge via [`PrefixBinPcs::general_position_hiding`] before returning.
pub fn open_prefix_hiding(
    state: &PrefixProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    t: &mut BinTranscript,
) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), PrefixHidingError> {
    let plan = &state.plan;
    if plan.uniform_rows == 0 {
        return Err(BinPcsError::Shape.into());
    }
    if plan.check_hiding_shape(claims.len(), plan.params.queries).is_none() {
        return Err(PrefixHidingError::InfeasibleShape);
    }
    let mut t_cand = t.clone();
    let (proof, coins) = open_prefix_with_words(state, claims, words, &mut t_cand)?;
    if !plan.general_position_hiding(claims, words, &coins) {
        return Err(PrefixHidingError::GeneralPosition);
    }
    *t = t_cand;
    Ok((proof, coins))
}

#[allow(clippy::too_many_arguments)]
fn open_prefix_core(
    plan: &PrefixBinPcs,
    row_coeffs: &[Vec<GF2_64>],
    emit_stage0_fiber: impl FnMut(usize, &mut Vec<GF2_64>),
    open_stage0_siblings: impl FnOnce(&[usize]) -> Vec<BinDigest>,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    t: &mut BinTranscript,
) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
    let f0 = plan.f0();
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let total_rows = plan.total_rows();

    // 1. Ring-switching lane evaluations (computed over live rows ONLY!).
    let mut lane_evals = Vec::with_capacity(claims.len());
    for (z, _) in claims {
        let s_vec = prefix_lane_evals(plan, row_coeffs, &z[6..6 + m], &z[6 + m..]);
        t.absorb_ext(b"prfpcs/lanes", &s_vec);
        lane_evals.push(s_vec);
    }

    let eta = t.challenge_ext();
    let alpha = t.challenge_ext();
    let pows = powers_alpha(alpha);
    let phi = PhiLut::new(&pows);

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
    let mut sigma = BinExt::ZERO;
    for k in 0..320 {
        let mut ck = 0u64;
        for u in 0..64 {
            ck |= combined_s[u].bit(k) << u;
        }
        sigma ^= pows[k].mul_gf64(GF2_64(ck));
    }
    if let Some(wc) = words {
        sigma ^= cur_eta * wc.value;
    }

    // 2. Stage-0 pure multilinear row-binding sumcheck (`f0` rounds, skipping dead row pairs!).
    let mut w_rows = build_stage0_weights(plan, claims, &eta_pows, &phi, words.map(|wc| (wc, cur_eta)));
    let mut row_slot: Vec<Option<usize>> = vec![None; total_rows];
    for (r_idx, &u) in plan.active_rows.iter().enumerate() {
        row_slot[u] = Some(r_idx);
    }

    let mut claim = sigma;
    let mut stage0_sumcheck = Vec::with_capacity(f0);
    let mut r_row = Vec::with_capacity(f0);
    let mut p_ext_rows: Vec<Option<Vec<BinExt>>> = Vec::new();

    for round in 0..f0 {
        let pairs = 1usize << (f0 - 1 - round);
        let (c0, c2) = if round == 0 {
            let pair_msgs: Vec<[BinExt; 2]> = par::map_range(pairs, 1, |u| {
                let s0 = row_slot[2 * u];
                let s1 = row_slot[2 * u + 1];
                match (s0, s1) {
                    (None, None) => [BinExt::ZERO; 2],
                    (Some(i0), None) => {
                        let p0 = &row_coeffs[i0];
                        let w0 = &w_rows[2 * u];
                        let w1 = &w_rows[2 * u + 1];
                        let c0 = dot_gf64(w0, p0);
                        let wd: Vec<BinExt> = w0.iter().zip(w1).map(|(&a, &b)| a ^ b).collect();
                        let c2 = dot_gf64(&wd, p0);
                        [c0, c2]
                    }
                    (None, Some(i1)) => {
                        let p1 = &row_coeffs[i1];
                        let w0 = &w_rows[2 * u];
                        let w1 = &w_rows[2 * u + 1];
                        let wd: Vec<BinExt> = w0.iter().zip(w1).map(|(&a, &b)| a ^ b).collect();
                        let c2 = dot_gf64(&wd, p1);
                        [BinExt::ZERO, c2]
                    }
                    (Some(i0), Some(i1)) => {
                        let p0 = &row_coeffs[i0];
                        let p1 = &row_coeffs[i1];
                        let w0 = &w_rows[2 * u];
                        let w1 = &w_rows[2 * u + 1];
                        let c0 = dot_gf64(w0, p0);
                        let pd: Vec<GF2_64> = p0.iter().zip(p1).map(|(&a, &b)| a ^ b).collect();
                        let wd: Vec<BinExt> = w0.iter().zip(w1).map(|(&a, &b)| a ^ b).collect();
                        let c2 = dot_gf64(&wd, &pd);
                        [c0, c2]
                    }
                }
            });
            pair_msgs
                .into_iter()
                .fold((BinExt::ZERO, BinExt::ZERO), |(a0, a2), [b0, b2]| (a0 ^ b0, a2 ^ b2))
        } else {
            let pair_msgs: Vec<[BinExt; 2]> = par::map_range(pairs, 1, |u| {
                match (&p_ext_rows[2 * u], &p_ext_rows[2 * u + 1]) {
                    (None, None) => [BinExt::ZERO; 2],
                    (Some(p0), None) => {
                        let w0 = &w_rows[2 * u];
                        let w1 = &w_rows[2 * u + 1];
                        let c0 = dot(p0, w0);
                        let wd: Vec<BinExt> = w0.iter().zip(w1).map(|(&a, &b)| a ^ b).collect();
                        let c2 = dot(p0, &wd);
                        [c0, c2]
                    }
                    (None, Some(p1)) => {
                        let w0 = &w_rows[2 * u];
                        let w1 = &w_rows[2 * u + 1];
                        let wd: Vec<BinExt> = w0.iter().zip(w1).map(|(&a, &b)| a ^ b).collect();
                        let c2 = dot(p1, &wd);
                        [BinExt::ZERO, c2]
                    }
                    (Some(p0), Some(p1)) => {
                        let w0 = &w_rows[2 * u];
                        let w1 = &w_rows[2 * u + 1];
                        let c0 = dot(p0, w0);
                        let pd: Vec<BinExt> = p0.iter().zip(p1).map(|(&a, &b)| a ^ b).collect();
                        let wd: Vec<BinExt> = w0.iter().zip(w1).map(|(&a, &b)| a ^ b).collect();
                        let c2 = dot(&pd, &wd);
                        [c0, c2]
                    }
                }
            });
            pair_msgs
                .into_iter()
                .fold((BinExt::ZERO, BinExt::ZERO), |(a0, a2), [b0, b2]| (a0 ^ b0, a2 ^ b2))
        };

        let msg = [c0, c2];
        stage0_sumcheck.push(msg);
        let r = sumcheck_challenge(t, &mut claim, msg);
        r_row.push(r);
        let one_r = BinExt::ONE ^ r;

        // Fold `p` (active pairs ONLY!) and `w` in parallel.
        let next_p: Vec<Option<Vec<BinExt>>> = if round == 0 {
            par::map_range(pairs, 1, |u| match (row_slot[2 * u], row_slot[2 * u + 1]) {
                (None, None) => None,
                (Some(i0), None) => {
                    let p0 = &row_coeffs[i0];
                    Some(p0.iter().map(|&v| one_r.mul_gf64(v)).collect())
                }
                (None, Some(i1)) => {
                    let p1 = &row_coeffs[i1];
                    Some(p1.iter().map(|&v| r.mul_gf64(v)).collect())
                }
                (Some(i0), Some(i1)) => {
                    let p0 = &row_coeffs[i0];
                    let p1 = &row_coeffs[i1];
                    Some(
                        p0.iter()
                            .zip(p1)
                            .map(|(&a, &b)| BinExt::from_gf64(a) ^ r.mul_gf64(a ^ b))
                            .collect(),
                    )
                }
            })
        } else {
            par::map_range(pairs, 1, |u| match (&p_ext_rows[2 * u], &p_ext_rows[2 * u + 1]) {
                (None, None) => None,
                (Some(p0), None) => {
                    let mut out = vec![BinExt::ZERO; rw];
                    scale_slice(one_r, p0, &mut out);
                    Some(out)
                }
                (None, Some(p1)) => {
                    let mut out = vec![BinExt::ZERO; rw];
                    scale_slice(r, p1, &mut out);
                    Some(out)
                }
                (Some(p0), Some(p1)) => {
                    let mut out = p0.clone();
                    let diff: Vec<BinExt> = p0.iter().zip(p1).map(|(&a, &b)| a ^ b).collect();
                    mul_add_slice(r, &diff, &mut out);
                    Some(out)
                }
            })
        };
        let next_w: Vec<Vec<BinExt>> = par::map_range(pairs, 1, |u| {
            let w0 = &w_rows[2 * u];
            let w1 = &w_rows[2 * u + 1];
            let mut out = w0.clone();
            let diff: Vec<BinExt> = w0.iter().zip(w1).map(|(&a, &b)| a ^ b).collect();
            mul_add_slice(r, &diff, &mut out);
            out
        });
        p_ext_rows = next_p;
        w_rows = next_w;
    }

    let p_cur = p_ext_rows.pop().flatten().unwrap_or_else(|| vec![BinExt::ZERO; rw]);
    let w_table = w_rows.pop().expect("one folded weight row");

    finish_stage1_from_folded(
        plan,
        eta,
        alpha,
        lane_evals,
        stage0_sumcheck,
        r_row,
        claim,
        p_cur,
        w_table,
        emit_stage0_fiber,
        open_stage0_siblings,
        t,
    )
}

/// Complete Stage 1..S-1 BaseFold, pre-query PoW grinding, and correlated query openings from a
/// pre-folded Stage-1 polynomial `p_cur` and dual weight row `w_table`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn finish_stage1_from_folded(
    plan: &PrefixBinPcs,
    eta: BinExt,
    alpha: BinExt,
    lane_evals: Vec<[BinExt; 64]>,
    stage0_sumcheck: Vec<[BinExt; 2]>,
    r_row: Vec<BinExt>,
    mut claim: BinExt,
    mut p_cur: Vec<BinExt>,
    mut w_table: Vec<BinExt>,
    mut emit_stage0_fiber: impl FnMut(usize, &mut Vec<GF2_64>),
    open_stage0_siblings: impl FnOnce(&[usize]) -> Vec<BinDigest>,
    t: &mut BinTranscript,
) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
    let params = &plan.params;
    let m = plan.row_word_vars();
    let d_row = plan.row_code_bits();
    // 3. Stage 1..S-1 BaseFold over the `m = word_vars - f0` column variables on `subs_stage1`.
    let subs_stage1 = plan.stage1_subspaces();
    let tail_schedule = &params.fold_schedule[1..];
    let col_folds: usize = tail_schedule.iter().sum();
    debug_assert_eq!(col_folds, m - params.final_vars);

    let mut inner_roots = Vec::with_capacity(tail_schedule.len());
    let mut inner_trees: Vec<(Vec<BinExt>, BinMerkleTree, usize)> = Vec::with_capacity(tail_schedule.len());
    let mut stage_folds = Vec::with_capacity(col_folds);
    let mut col_sumcheck = Vec::with_capacity(m);
    let mut fold_terms = Vec::with_capacity(col_folds);
    let mut high = BinExt::ZERO;

    // Commit Stage 1's codeword (`code_1`) before running stages `1..S-1` (when there is at least
    // one inner fold stage!). Re-encoding `p_cur` avoids re-reading all `L * 2^{d_row}` stage-0
    // symbols from DRAM while matching `dot_gf64(&eq_r_row_active, &fiber_0(q))` bit-for-bit!
    if let Some(&first_inner_fold) = tail_schedule.first() {
        let code1 = encode_stage1_from_coeffs(&p_cur, d_row, &subs_stage1);
        let tree1 = params.merkle_hash().tree_of_ext_fibers(1, &code1, 1usize << first_inner_fold);
        let root1 = tree1.root();
        t.absorb_digest(b"prfpcs/inner_root", &root1);
        inner_roots.push(root1);
        inner_trees.push((code1, tree1, first_inner_fold));
    }

    // Initial column-round message from `(p_cur, w_table)`.
    let scales_at = |step: usize| subs_stage1.times_y_scales(step + 1, m - step - 1);
    let mut scales = if col_folds > 0 { scales_at(0) } else { Vec::new() };
    let mut msg = {
        let mut s = PairScratch::new(p_cur.len() / 2);
        let sc = if col_folds > 0 { Some(scales.as_slice()) } else { None };
        block_message(&p_cur, &w_table, sc, BinExt::ZERO, &mut s)
    };

    let mut step = 0usize;
    for (inner_idx, &k_fold) in tail_schedule.iter().enumerate() {
        let stage_first = step;
        let mut stage_coins = Vec::with_capacity(k_fold);
        for _ in 0..k_fold {
            let cur_m = m - step - 1;
            let (c, e) = msg;
            col_sumcheck.push(c);
            fold_terms.push(e);
            let (a_fold, b_fold) = fold_challenge(t, &mut claim, c, e);
            stage_coins.push((a_fold, b_fold));
            stage_folds.push((a_fold, b_fold));
            let top = p_cur[p_cur.len() - 1];
            high ^= b_fold * top.mul_gf64(scales[cur_m]);
            let next_scales = (step + 1 < col_folds).then(|| scales_at(step + 1));
            let next = match &next_scales {
                Some(ns) => NextRound::Fold(ns),
                None if params.final_vars > 0 => NextRound::Tail,
                None => NextRound::End,
            };
            (p_cur, w_table, msg) = fold_round(&p_cur, &w_table, a_fold, Some((b_fold, &scales)), next);
            if let Some(ns) = next_scales {
                scales = ns;
            }
            step += 1;
        }
        if inner_idx + 1 < tail_schedule.len() {
            let prev_code = &inner_trees.last().expect("stage1 tree present").0;
            let code_next = fold_code(Code::Ext(prev_code), stage_first, &stage_coins, &subs_stage1);
            let next_fold = tail_schedule[inner_idx + 1];
            let tree_id = (inner_idx + 2) as u64;
            let tree = params.merkle_hash().tree_of_ext_fibers(tree_id, &code_next, 1usize << next_fold);
            let root = tree.root();
            t.absorb_digest(b"prfpcs/inner_root", &root);
            inner_roots.push(root);
            inner_trees.push((code_next, tree, next_fold));
        }
    }

    // Final polynomial + last `final_vars` tail sumcheck rounds.
    let mut final_coeffs = p_cur.clone();
    final_coeffs.push(high);
    t.absorb_ext(b"prfpcs/final", &final_coeffs);
    for i in 0..params.final_vars {
        let (c, _) = msg;
        col_sumcheck.push(c);
        let r = sumcheck_challenge(t, &mut claim, c);
        let next = if i + 1 < params.final_vars { NextRound::Tail } else { NextRound::End };
        (p_cur, w_table, msg) = fold_round(&p_cur, &w_table, r, None, next);
    }
    debug_assert_eq!(claim, p_cur[0] * w_table[0], "prefix sumcheck final check");
    drop((p_cur, w_table));

    // Pre-query PoW grinding (identical semantics to `pcs.rs`).
    let pow_nonce = if params.pow_bits > 0 {
        let nonce = t.find_pow_nonce(b"prfpcs/pow", params.pow_bits, None);
        t.absorb_word(b"prfpcs/pow", nonce);
        let w = t.draw_word();
        if (w & ((1u64 << params.pow_bits) - 1)) != 0 {
            return Err(BinPcsError::Pow);
        }
        nonce
    } else {
        t.absorb_word(b"prfpcs/pow", 0);
        let _ = t.draw_word();
        0
    };

    // 4. Correlated query phase on `0..2^{d_row}`.
    let drawn = draw_queries(params.queries, d_row, t);
    let mut queries = drawn;
    queries.sort_unstable();
    queries.dedup();

    let mut openings = Vec::with_capacity(params.fold_schedule.len());
    // Stage 0: `L`-symbol `GF2_64` fibers (`L / 2^f0` of standard stage-0 fiber bytes!).
    let mut base_fibers = Vec::with_capacity(queries.len() * plan.active_row_count());
    for &q in &queries {
        emit_stage0_fiber(q, &mut base_fibers);
    }
    let siblings0 = open_stage0_siblings(&queries);
    openings.push(TreeOpening {
        base_fibers,
        ext_fibers: Vec::new(),
        siblings: siblings0,
    });

    // Stages `1..S-1`: exact same symbol-elided BaseFold Merkle openings.
    let mut stage_queries = queries.clone();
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
        openings.push(TreeOpening {
            base_fibers: Vec::new(),
            ext_fibers,
            siblings: tree.open(&next_q),
        });
        stage_queries = next_q;
    }

    let coins = PrefixOpeningCoins {
        eta,
        ring_alpha: alpha,
        r_row,
        stage_folds,
        queries,
    };
    Ok((
        PrefixBinPcsProof {
            lane_evals,
            stage0_sumcheck,
            col_sumcheck,
            fold_terms,
            inner_roots,
            final_coeffs,
            openings,
            pow_nonce,
        },
        coins,
    ))
}

/// Evaluate the final polynomial (`2^final_vars + 1` novel-basis coefficients) on step `col_folds`
/// of `subs_stage1` (length `2^{final_vars + log_inv_rate}`).
fn prefix_final_codeword(
    plan: &PrefixBinPcs,
    final_coeffs: &[BinExt],
    subs_stage1: &Subspaces,
) -> Vec<BinExt> {
    let params = &plan.params;
    let col_folds = plan.row_word_vars() - params.final_vars;
    let vars = params.final_vars + 1;
    let d_final = params.final_vars + params.log_inv_rate;
    let rep = 1usize << (d_final - vars);
    let mut cur = vec![BinExt::ZERO; 1 << d_final];
    for blk in 0..(1usize << vars) {
        let c = final_coeffs.get(bit_reverse(blk, vars)).copied().unwrap_or(BinExt::ZERO);
        cur[blk * rep..(blk + 1) * rep].fill(c);
    }
    let mut next = vec![BinExt::ZERO; 1 << d_final];
    for s_local in (0..vars).rev() {
        let step_global = col_folds + s_local;
        let half = 1usize << (d_final - s_local - 1);
        let block = half << 1;
        for b in 0..(1 << s_local) {
            let base = b * block;
            for j in 0..half {
                let tw = subs_stage1.twiddle(step_global, j);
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

/// Verify a Row-Interleaved Prefix `BinPcs` proof for `claims` against `commitment`.
pub fn verify_prefix(
    plan: &PrefixBinPcs,
    commitment: &BinCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &PrefixBinPcsProof,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    verify_prefix_with_words(plan, commitment, claims, None, proof, t)
}

/// Verify a Row-Interleaved Prefix `BinPcs` proof with an optional [`WordClaim`].
pub fn verify_prefix_with_words(
    plan: &PrefixBinPcs,
    commitment: &BinCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    proof: &PrefixBinPcsProof,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    plan.validate()?;
    bind_prefix_statement(plan, commitment, claims, words, t)?;
    let l = plan.active_row_count();
    let d_row = plan.row_code_bits();
    verify_prefix_core(
        plan,
        claims,
        words,
        proof,
        t,
        |queries, eq_active, op0| {
            if op0.base_fibers.len() != queries.len() * l || !op0.ext_fibers.is_empty() {
                return Err(BinPcsError::Shape);
            }
            MerkleOpeningCheck {
                params: &plan.params, tree_id: 0, height: d_row, positions: queries, width: l,
                siblings: &op0.siblings, root: commitment.root,
            }.verify_gf64(&op0.base_fibers)?;
            Ok(op0
                .base_fibers
                .chunks_exact(l)
                .map(|f| dot_gf64(eq_active, f))
                .collect())
        },
    )
}

pub(crate) fn verify_prefix_core(
    plan: &PrefixBinPcs,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    proof: &PrefixBinPcsProof,
    t: &mut BinTranscript,
    verify_stage0: impl FnOnce(&[usize], &[BinExt], &TreeOpening) -> Result<Vec<BinExt>, BinPcsError>,
) -> Result<(), BinPcsError> {
    let params = &plan.params;
    let f0 = plan.f0();
    let m = plan.row_word_vars();
    let tail_schedule = &params.fold_schedule[1..];
    let col_folds = m - params.final_vars;
    let n_stages = params.fold_schedule.len();

    if proof.lane_evals.len() != claims.len()
        || proof.stage0_sumcheck.len() != f0
        || proof.col_sumcheck.len() != m
        || proof.fold_terms.len() != col_folds
        || proof.inner_roots.len() != tail_schedule.len()
        || proof.final_coeffs.len() != (1usize << params.final_vars) + 1
        || proof.openings.len() != n_stages
    {
        return Err(BinPcsError::Shape);
    }

    for (s, (z, expected)) in proof.lane_evals.iter().zip(claims) {
        t.absorb_ext(b"prfpcs/lanes", s);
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
    if let Some(wc) = words {
        sigma ^= cur_eta * wc.value;
    }

    // Replay stage-0 row-binding rounds.
    let mut claim = sigma;
    let mut r_row = Vec::with_capacity(f0);
    for &msg in &proof.stage0_sumcheck {
        r_row.push(sumcheck_challenge(t, &mut claim, msg));
    }

    // Replay stages `1..S-1` inner roots + BaseFold rounds + final polynomial + tail rounds.
    let mut r_col = Vec::with_capacity(m);
    let mut fold_challenges = Vec::with_capacity(col_folds);
    let mut col_rounds = proof.col_sumcheck.iter();
    let mut terms = proof.fold_terms.iter();
    if !tail_schedule.is_empty() {
        t.absorb_digest(b"prfpcs/inner_root", &proof.inner_roots[0]);
    }
    for (inner_idx, &k_fold) in tail_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            let (a_fold, b_fold) = fold_challenge(
                t,
                &mut claim,
                *col_rounds.next().expect("m col rounds"),
                *terms.next().expect("col_folds terms"),
            );
            r_col.push(a_fold);
            fold_challenges.push((a_fold, b_fold));
        }
        if inner_idx + 1 < tail_schedule.len() {
            t.absorb_digest(b"prfpcs/inner_root", &proof.inner_roots[inner_idx + 1]);
        }
    }
    t.absorb_ext(b"prfpcs/final", &proof.final_coeffs);
    for &msg in col_rounds {
        r_col.push(sumcheck_challenge(t, &mut claim, msg));
    }

    // Final sumcheck check: `claim == final_mle * W~(r_col, r_row)`.
    let low = 1usize << params.final_vars;
    let mut final_hyp = proof.final_coeffs[..low].to_vec();
    hypercube_monomial_transform(&mut final_hyp);
    let final_mle = crate::poly::mle_eval(&final_hyp, &r_col[col_folds..]);
    let mut r_full = Vec::with_capacity(params.word_vars);
    r_full.extend_from_slice(&r_col);
    r_full.extend_from_slice(&r_row);

    let frob = RingFrobCoeffs::new(&pows);
    let mut w_eval = frob.eval_sum(
        &r_full,
        claims.iter().zip(&eta_pows).map(|((z, _), &ep)| (&z[6..], ep)),
    );
    if let Some(wc) = words {
        w_eval ^= cur_eta * wc.mle(&r_full);
    }
    if claim != final_mle * w_eval {
        return Err(BinPcsError::Sumcheck);
    }

    // Verify pre-query PoW grinding.
    if params.pow_bits == 0 && proof.pow_nonce != 0 {
        return Err(BinPcsError::Shape);
    }
    t.absorb_word(b"prfpcs/pow", proof.pow_nonce);
    let w = t.draw_word();
    if params.pow_bits > 0 && (w & ((1u64 << params.pow_bits) - 1)) != 0 {
        return Err(BinPcsError::Pow);
    }

    // Query phase on `0..2^{d_row}`.
    let d_row = plan.row_code_bits();
    let subs_stage1 = plan.stage1_subspaces();
    let final_cw = prefix_final_codeword(plan, &proof.final_coeffs, &subs_stage1);
    let mut queries = draw_queries(params.queries, d_row, t);
    queries.sort_unstable();
    queries.dedup();

    // Stage 0 Merkle + row-fold check.
    let eq_row_full = eq_table(&r_row);
    let eq_active: Vec<BinExt> = plan.active_rows.iter().map(|&u| eq_row_full[u]).collect();
    let mut folds = verify_stage0(&queries, &eq_active, &proof.openings[0])?;

    // Inner stages `1..S-1` Merkle + BaseFold butterfly checks on `subs_stage1`.
    let fold_fiber = |fiber: Vec<BinExt>, q: usize, k: usize, step0: usize| {
        let mut cur = fiber;
        for local in 0..k {
            let (a_fold, b_fold) = fold_challenges[step0 + local];
            let base_j = q << (k - 1 - local);
            cur = (0..cur.len() / 2)
                .map(|u| {
                    let j = base_j + u;
                    fold_pair(
                        cur[2 * u],
                        cur[2 * u + 1],
                        subs_stage1.twiddle(step0 + local, j),
                        subs_stage1.point(step0 + local + 1, j),
                        a_fold,
                        b_fold,
                    )
                })
                .collect();
        }
        cur[0]
    };

    let mut prev_q = queries;
    let mut d_cur = d_row;
    let mut step = 0usize;
    for (inner_idx, &k_fold) in tail_schedule.iter().enumerate() {
        let stage_idx = inner_idx + 1;
        let width = 1usize << k_fold;
        let mut next_q: Vec<usize> = prev_q.iter().map(|&q| q >> k_fold).collect();
        next_q.dedup();
        let op = &proof.openings[stage_idx];
        if !op.base_fibers.is_empty() || op.ext_fibers.len() != (next_q.len() << k_fold) - prev_q.len() {
            return Err(BinPcsError::Shape);
        }
        let mut fibers = Vec::with_capacity(next_q.len() << k_fold);
        let mut sent = op.ext_fibers.iter();
        for_each_inner_symbol(&next_q, k_fold, &prev_q, |_, _, elided| {
            fibers.push(match elided {
                Some(rank) => folds[rank],
                None => *sent.next().expect("length checked"),
            });
        });
        MerkleOpeningCheck {
            params, tree_id: stage_idx as u64, height: d_cur - k_fold, positions: &next_q, width,
            siblings: &op.siblings, root: proof.inner_roots[inner_idx],
        }.verify_ext(&fibers)?;
        folds = next_q
            .iter()
            .zip(fibers.chunks_exact(width))
            .map(|(&q, f)| fold_fiber(f.to_vec(), q, k_fold, step))
            .collect();
        prev_q = next_q;
        d_cur -= k_fold;
        step += k_fold;
    }

    for (&pos, &folded) in prev_q.iter().zip(&folds) {
        if final_cw[pos] != folded {
            return Err(BinPcsError::FinalPoly);
        }
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------------
// Hiding General-Position Rank Certification (`UniformPlan`-Compatible Hiding Rows!)
// ------------------------------------------------------------------------------------------------

impl PrefixBinPcs {
    /// Prover-side `GF(2^64)` general-position rank check for a hiding Prefix `BinPcs` opening:
    ///
    /// 1. **Surjectivity onto `S`**: the `J` uniform row weights `c_v = eq_{f0}(r_row, 2^f0 - J + v)`
    ///    form a `5 x J` matrix over `GF(2^64)` of full rank `5` (so the uniform rows span every
    ///    post-stage-0 polynomial `S(w)` divisible by `V(w) = prod_{o in Q} (w - w_o)`).
    /// 2. **Syzygy span of `(lane_evals, stage0_sumcheck)`**: the `J - 5` nullspace syzygies
    ///    `sigma_v V(w) w^e` (which leave all opened stage-0 fibers AND `S(w)` identically zero!)
    ///    span the full `320 * K + 10 * f0 - 5` `GF(2^64)` space of pre-stage-1 transcript messages.
    pub fn general_position_hiding(
        &self,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        coins: &PrefixOpeningCoins,
    ) -> bool {
        let Some((multiples, col_bits)) = self.check_hiding_shape(claims.len(), coins.queries.len()) else {
            return false;
        };
        let j = self.uniform_rows;
        let f0 = self.f0();
        let total_rows = self.total_rows();
        let eq_row = eq_table(&coins.r_row);

        // Step 1: check `5 x J` row-weight matrix has full rank `5` over `GF(2^64)`.
        let mut mat5 = vec![vec![GF2_64::ZERO; j]; 5];
        for (v, &u) in self.uniform_row_indices.iter().enumerate() {
            let c = eq_row[u];
            for l in 0..5 {
                mat5[l][v] = c.0[l];
            }
        }
        let pivots = uniform::eliminate(&mut mat5, j);
        if pivots.len() != 5 {
            return false;
        }
        // Extract exact `J - 5` basis vectors of the nullspace `{sigma in GF(2^64)^J : sum_v c_v sigma_v = 0}`.
        let mut is_pivot = vec![false; j];
        for &c in &pivots {
            is_pivot[c] = true;
        }
        let null_basis: Vec<Vec<GF2_64>> = (0..j)
            .filter(|&c| !is_pivot[c])
            .map(|free| {
                let mut x = vec![GF2_64::ZERO; j];
                x[free] = GF2_64::ONE;
                for (i, &c) in pivots.iter().enumerate() {
                    x[c] = mat5[i][free];
                }
                x
            })
            .collect();
        if null_basis.is_empty() {
            return false;
        }

        // Build `vw[e] = V(w) * w^e` (`e in 0..multiples`) on the first `2^{col_bits}` columns.
        let cols = 1usize << col_bits;
        let subs = self.stage1_subspaces();
        let scales = subs.times_y_scales(0, col_bits);
        let times_w = |p: &[GF2_64]| -> Vec<GF2_64> {
            let lifted: Vec<BinExt> = p.iter().map(|&x| BinExt::from_gf64(x)).collect();
            debug_assert_eq!(times_y_high(&lifted, &scales), BinExt::ZERO);
            times_y(&lifted, &scales).iter().map(|e| e.0[0]).collect()
        };
        let mut v_poly = vec![GF2_64::ZERO; cols];
        v_poly[0] = GF2_64::ONE;
        for &o in &coins.queries {
            let w_o = subs.point(0, o);
            let shifted = times_w(&v_poly);
            v_poly.iter_mut().zip(&shifted).for_each(|(a, &b)| *a = (*a * w_o) ^ b);
        }
        let mut vw = vec![v_poly];
        for _ in 1..multiples {
            let next = times_w(vw.last().unwrap());
            vw.push(next);
        }

        // Precompute the `2^{col_bits}` prefix of the stage-0 weight rows (at every folding depth `0..f0`)
        // so we can read off `(lane_evals, stage0_sumcheck)` for every unit row `(v, e)` in `O(f0 * cols)`.
        let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
        let mut eta_pows = Vec::with_capacity(claims.len());
        let mut cur_eta = BinExt::ONE;
        for _ in 0..claims.len() {
            eta_pows.push(cur_eta);
            cur_eta *= coins.eta;
        }
        let monos_small: Vec<(Vec<BinExt>, Vec<BinExt>, BinExt)> = claims
            .iter()
            .zip(&eta_pows)
            .map(|((z, _), &ep)| {
                let st = StreamingEq::new_monomial(&z[6..6 + col_bits]);
                let vals: Vec<BinExt> = (0..cols).map(|c| st.eval_at(c)).collect();
                (vals, eq_table(&z[6 + self.row_word_vars()..]), ep)
            })
            .collect();

        // Build `w_levels[round][row][0..cols]` for `round = 0..f0`.
        let mut w_cur: Vec<Vec<BinExt>> = (0..total_rows)
            .map(|u| {
                let mut raw = vec![BinExt::ZERO; cols];
                for (mv, eq_r, ep) in &monos_small {
                    let s = *ep * eq_r[u];
                    if s != BinExt::ZERO {
                        mul_add_slice(s, mv, &mut raw);
                    }
                }
                let mut out = vec![BinExt::ZERO; cols];
                phi.apply_xor_slice(&raw, &mut out);
                out
            })
            .collect();
        if let Some(wc) = words {
            let col_mask = self.row_words() - 1;
            let mut by_row: Vec<Vec<(usize, BinExt)>> = vec![Vec::new(); total_rows];
            for &(idx, w) in &wc.terms {
                let col = idx & col_mask;
                if col < cols {
                    by_row[idx >> self.row_word_vars()].push((col, w));
                }
            }
            for (u, terms) in by_row.into_iter().enumerate() {
                if !terms.is_empty() {
                    let wd = WordClaim { terms, value: BinExt::ZERO }.dual(cur_eta);
                    wd.add_to_block(0, &mut w_cur[u]);
                }
            }
        }
        let mut w_levels = Vec::with_capacity(f0);
        for &r in &coins.r_row {
            w_levels.push(w_cur.clone());
            let pairs = w_cur.len() / 2;
            w_cur = (0..pairs)
                .map(|u| {
                    let mut out = w_cur[2 * u].clone();
                    let diff: Vec<BinExt> = w_cur[2 * u].iter().zip(&w_cur[2 * u + 1]).map(|(&a, &b)| a ^ b).collect();
                    mul_add_slice(r, &diff, &mut out);
                    out
                })
                .collect();
        }

        // Precompute column lane evaluations of each `vw[e]` for each claim `i`.
        let vw_lanes: Vec<Vec<[BinExt; 64]>> = claims
            .iter()
            .map(|(z, _)| {
                let mono = StreamingEq::new_monomial(&z[6..6 + col_bits]);
                vw.iter()
                    .map(|p| lane_evals_by(cols, 1, |c| p[c].0, &mono)[0])
                    .collect()
            })
            .collect();

        // Compute the `GF(2^64)` view vector (`320 * K + 10 * f0` words) of placing `vw[e]` in uniform row `u_start + v`.
        let view_len = 320 * claims.len() + 10 * f0;
        let unit_views: Vec<Vec<Vec<GF2_64>>> = self
            .uniform_row_indices
            .iter()
            .map(|&u| {
                // Precompute running scales `scale[round]` for unit row `u` across the `f0` rounds.
                let mut scales_u = Vec::with_capacity(f0);
                let mut sc = BinExt::ONE;
                for (round, &r) in coins.r_row.iter().enumerate() {
                    scales_u.push(sc);
                    sc *= if ((u >> round) & 1) == 1 { r } else { BinExt::ONE ^ r };
                }
                (0..multiples)
                    .map(|e| {
                        let mut out = Vec::with_capacity(view_len);
                        for (ci, (_, eq_r, _)) in monos_small.iter().enumerate() {
                            let s = eq_r[u];
                            let lanes: [BinExt; 64] = core::array::from_fn(|b| s * vw_lanes[ci][e][b]);
                            out.extend_from_slice(&uniform::pack_lanes(&lanes));
                        }
                        let p = &vw[e];
                        for (round, wl) in w_levels.iter().enumerate() {
                            let idx = u >> round;
                            let bit = idx & 1;
                            let pair_base = idx & !1;
                            let sc_r = scales_u[round];
                            let c0 = if bit == 0 { sc_r * dot_gf64(&wl[pair_base], p) } else { BinExt::ZERO };
                            let wd: Vec<BinExt> = wl[pair_base]
                                .iter()
                                .zip(&wl[pair_base + 1])
                                .map(|(&a, &b)| a ^ b)
                                .collect();
                            let c2 = sc_r * dot_gf64(&wd, p);
                            out.extend_from_slice(&c0.0);
                            out.extend_from_slice(&c2.0);
                        }
                        out
                    })
                    .collect()
            })
            .collect();

        // Combine unit views by each nullspace syzygy `sigma` into a flat row-major matrix and
        // check rank == `view_len - 5` (accelerated by GPU blocked GF(2^64) elimination when active).
        let target_rank = view_len - 5;
        let total_rows = null_basis.len() * multiples;
        let mut mat = uniform::FlatMatrix::zeros(total_rows, view_len);
        let mut row_i = 0usize;
        for e in 0..multiples {
            for sigma in &null_basis {
                let row = &mut mat.data[row_i * view_len..(row_i + 1) * view_len];
                for (v, &s) in sigma.iter().enumerate() {
                    if s != GF2_64::ZERO {
                        crate::clmul::gf64_mul_add_slice(row, &unit_views[v][e], s);
                    }
                }
                row_i += 1;
            }
        }
        mat.forward_rank(view_len) == target_rank
    }
}

// ------------------------------------------------------------------------------------------------
// Split-Commitment Prefix `BinPcs` (Early-Freeze DA Tree + Trace Tree Batch-Folded at Stage 1)
// ------------------------------------------------------------------------------------------------

/// Two-root Stage-0 commitment (`96 B`) separating an early-frozen DA prefix (`da_root`, `L_da`
/// rows committed at header construction) from the prover execution trace (`trace_root`, `L_trace`
/// rows committed later), batch-folded into ONE shared Stage-1..S-1 `Qrom128` BaseFold opening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplitPrefixCommitment {
    pub da_root: BinDigest,
    pub trace_root: BinDigest,
}

/// Early-frozen DA half of a split-commitment Prefix `BinPcs`.
pub struct SplitDaState {
    plan: PrefixBinPcs,
    da_rows: usize,
    da_root: BinDigest,
    da_coeffs: Vec<Vec<GF2_64>>,
    da_fibers: Vec<GF2_64>,
    da_tree: BinMerkleTree,
}

impl SplitDaState {
    #[inline]
    pub fn da_root(&self) -> BinDigest {
        self.da_root
    }

    #[inline]
    pub fn da_rows(&self) -> usize {
        self.da_rows
    }
}

/// Combined prover state for a split-commitment Prefix `BinPcs` opening.
pub struct SplitPrefixProverState {
    plan: PrefixBinPcs,
    da_rows: usize,
    trace_rows: usize,
    commitment: SplitPrefixCommitment,
    row_coeffs: Vec<Vec<GF2_64>>,
    da_fibers: Vec<GF2_64>,
    trace_fibers: Vec<GF2_64>,
    da_tree: BinMerkleTree,
    trace_tree: BinMerkleTree,
}

/// Opening proof for split-commitment Prefix `BinPcs`: identical Stage-1..S-1 BaseFold proof plus
/// the second Stage-0 sibling frontier (`trace_siblings` against `trace_root`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SplitPrefixBinPcsProof {
    pub inner: PrefixBinPcsProof,
    pub trace_siblings: Vec<BinDigest>,
}

/// Phase 1 (header time `t = 1 ms`): commit the `da_rows` (`0..da_rows`) of `ephemeral_state_diff`
/// into an addressed Stage-0 tree (`tree_id = 0`) so `da_root` freezes immediately before PoW/GKR.
pub fn commit_prefix_split_da(
    plan: &PrefixBinPcs,
    da_rows: usize,
    da_words: &[u64],
) -> Result<(BinDigest, SplitDaState), BinPcsError> {
    plan.validate()?;
    if plan.uniform_rows != 0 || da_rows == 0 || da_rows >= plan.live_data_rows {
        return Err(BinPcsError::Shape);
    }
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    if da_words.len() != da_rows * rw {
        return Err(BinPcsError::Size);
    }
    let d_row = plan.row_code_bits();
    let subs = plan.stage1_subspaces();
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();
    let encoded: Vec<(Vec<GF2_64>, Vec<GF2_64>)> = par::map_range(da_rows, 1, |r_idx| {
        encode_one_row(&da_words[r_idx * rw..(r_idx + 1) * rw], d_row, &luts)
    });
    let mut da_coeffs = Vec::with_capacity(da_rows);
    let mut row_codes = Vec::with_capacity(da_rows);
    for (c, code) in encoded {
        da_coeffs.push(c);
        row_codes.push(code);
    }
    let (da_fibers, da_tree) = transpose_and_build_tree_simd(plan.params.merkle_hash(), 0, &row_codes, 1usize << d_row);
    let da_root = da_tree.root();
    Ok((
        da_root,
        SplitDaState {
            plan: plan.clone(),
            da_rows,
            da_root,
            da_coeffs,
            da_fibers,
            da_tree,
        },
    ))
}

/// Phase 2 (prover time): commit the remaining `trace_rows = plan.live_data_rows - da_rows` rows
/// into `TREE_SPLIT_TRACE` and join with the pre-committed `SplitDaState`.
pub fn commit_prefix_split_trace(
    da: SplitDaState,
    trace_words: &[u64],
) -> Result<(SplitPrefixCommitment, SplitPrefixProverState), BinPcsError> {
    let plan = da.plan;
    let trace_rows = plan.live_data_rows - da.da_rows;
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    if trace_words.len() != trace_rows * rw {
        return Err(BinPcsError::Size);
    }
    let d_row = plan.row_code_bits();
    let subs = plan.stage1_subspaces();
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();
    let encoded: Vec<(Vec<GF2_64>, Vec<GF2_64>)> = par::map_range(trace_rows, 1, |r_idx| {
        encode_one_row(&trace_words[r_idx * rw..(r_idx + 1) * rw], d_row, &luts)
    });
    let mut row_coeffs = da.da_coeffs;
    let mut trace_codes = Vec::with_capacity(trace_rows);
    for (c, code) in encoded {
        row_coeffs.push(c);
        trace_codes.push(code);
    }
    let (trace_fibers, trace_tree) =
        transpose_and_build_tree_simd(plan.params.merkle_hash(), TREE_SPLIT_TRACE, &trace_codes, 1usize << d_row);
    let commitment = SplitPrefixCommitment {
        da_root: da.da_root,
        trace_root: trace_tree.root(),
    };
    Ok((
        commitment,
        SplitPrefixProverState {
            plan,
            da_rows: da.da_rows,
            trace_rows,
            commitment,
            row_coeffs,
            da_fibers: da.da_fibers,
            trace_fibers,
            da_tree: da.da_tree,
            trace_tree,
        },
    ))
}

pub fn bind_split_statement_for_open(
    plan: &PrefixBinPcs,
    da_rows: usize,
    com: &SplitPrefixCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    plan.validate()?;
    bind_split_statement(plan, da_rows, com, claims, t)
}

fn bind_split_statement(
    plan: &PrefixBinPcs,
    da_rows: usize,
    com: &SplitPrefixCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    validate_pcs_claims(&plan.params, claims, None)?;
    if plan.uniform_rows != 0 || da_rows == 0 || da_rows >= plan.live_data_rows {
        return Err(BinPcsError::Shape);
    }
    let mut desc = vec![SPLIT_PREFIX_DESCRIPTOR_VERSION, da_rows as u64];
    desc.extend(plan.descriptor_words());
    t.absorb_words(b"sprfpc/plan", &desc);
    t.absorb_count(b"sprfpc/num_claims", claims.len());
    for (z, v) in claims {
        t.absorb_ext(b"sprfpc/point", z);
        t.absorb_ext(b"sprfpc/value", &[*v]);
    }
    t.absorb_digest(b"sprfpc/da_root", &com.da_root);
    t.absorb_digest(b"sprfpc/trace_root", &com.trace_root);
    Ok(())
}

/// Open `claims` against a split-commitment `(da_root, trace_root)` in ONE shared Stage-1..S-1
/// `Qrom128` BaseFold opening.
pub fn open_prefix_split(
    state: &SplitPrefixProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
) -> Result<SplitPrefixBinPcsProof, BinPcsError> {
    state.plan.validate()?;
    bind_split_statement(&state.plan, state.da_rows, &state.commitment, claims, t)?;
    let da_l = state.da_rows;
    let tr_l = state.trace_rows;
    let mut trace_siblings = Vec::new();
    let (inner, _) = open_prefix_core(
        &state.plan,
        &state.row_coeffs,
        |q, out| {
            out.extend_from_slice(&state.da_fibers[q * da_l..(q + 1) * da_l]);
            out.extend_from_slice(&state.trace_fibers[q * tr_l..(q + 1) * tr_l]);
        },
        |queries| {
            trace_siblings = state.trace_tree.open(queries);
            state.da_tree.open(queries)
        },
        claims,
        None,
        t,
    )?;
    Ok(SplitPrefixBinPcsProof { inner, trace_siblings })
}

/// Verify a split-commitment Prefix `BinPcs` proof against `(da_root, trace_root)`.
pub fn verify_prefix_split(
    plan: &PrefixBinPcs,
    da_rows: usize,
    com: &SplitPrefixCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &SplitPrefixBinPcsProof,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    plan.validate()?;
    bind_split_statement(plan, da_rows, com, claims, t)?;
    let total_l = plan.active_row_count();
    let d_row = plan.row_code_bits();
    verify_prefix_core(plan, claims, None, &proof.inner, t, |queries, eq_active, op0| {
        if op0.base_fibers.len() != queries.len() * total_l || !op0.ext_fibers.is_empty() {
            return Err(BinPcsError::Shape);
        }
        let mut da_fibers = Vec::with_capacity(queries.len() * da_rows);
        let mut trace_fibers = Vec::with_capacity(queries.len() * (total_l - da_rows));
        let mut folds = Vec::with_capacity(queries.len());
        for full_f in op0.base_fibers.chunks_exact(total_l) {
            let (da_f, trace_f) = full_f.split_at(da_rows);
            da_fibers.extend_from_slice(da_f);
            trace_fibers.extend_from_slice(trace_f);
            folds.push(dot_gf64(eq_active, full_f));
        }
        MerkleOpeningCheck {
            params: &plan.params, tree_id: 0, height: d_row, positions: queries, width: da_rows,
            siblings: &op0.siblings, root: com.da_root,
        }.verify_gf64(&da_fibers)?;
        MerkleOpeningCheck {
            params: &plan.params, tree_id: TREE_SPLIT_TRACE, height: d_row, positions: queries,
            width: total_l - da_rows, siblings: &proof.trace_siblings, root: com.trace_root,
        }.verify_gf64(&trace_fibers).map_err(|error| match error {
            BinPcsError::Merkle { .. } => BinPcsError::Merkle { tree: 0 },
            other => other,
        })?;
        Ok(folds)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::mle_eval_bits;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    #[cfg(feature = "row-lab")]
    #[test]
    fn keccak_prefix_real_fibers_refuse_native_and_streaming() {
        let mut rng = SplitMix64::new(0xa66a);
        let native = PrefixBinPcs::for_target(22, 18, BinTarget::Classical128).unwrap();
        let plan = PrefixBinPcs::new(native.params().clone().with_keccak_merkle(), 18).unwrap();
        let n = plan.row_words() * 18;
        let mut full = vec![0; 1 << plan.params().word_vars];
        for x in &mut full[..n] { *x = rng.next_u64(); }
        let (comm, state) = commit_prefix(&plan, &full[..n]).unwrap();
        let z = (0..22).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>();
        let claims = [(z.clone(), mle_eval_bits(&full, &z))];
        let tx = || BinTranscript::new_evm(b"prefix-evm-test");
        let proof = open_prefix(&state, &claims, &mut tx()).unwrap();
        let (ok, trees) = with_keccak_merkle_witness(|| verify_prefix(&plan, &comm, &claims, &proof, &mut tx()));
        ok.unwrap();
        assert_eq!(trees.len(), plan.params().fold_schedule.len());
        assert!(verify_prefix(&native, &comm, &claims, &proof, &mut tx()).is_err());
        assert_eq!(commit_prefix_streaming(&plan, |_| unreachable!()), Err(BinPcsError::Shape));
    }

    #[test]
    fn prefix_binpcs_roundtrip_single_and_multi_stage_with_streaming_parity() {
        let mut rng = SplitMix64::new(0x5052_4546_0001);
        // Test BOTH 1-stage (`bit_vars = 16`, `folds = [4]`) and multi-stage (`bit_vars = 22`,
        // `folds = [5, 2]`) across `Classical128` and `Qrom128` with non-power-of-two `L`.
        let cases = [
            (16usize, 9usize, BinTarget::Classical128),
            (16usize, 11usize, BinTarget::Qrom128),
            (22usize, 18usize, BinTarget::Classical128),
            (22usize, 23usize, BinTarget::Qrom128),
        ];
        for (bit_vars, live_rows, target) in cases {
            let plan = PrefixBinPcs::for_target(bit_vars, live_rows, target).unwrap();
            let rw = plan.row_words();
            let live_words: Vec<u64> = (0..live_rows * rw).map(|_| rng.next_u64()).collect();
            let mut full_words = vec![0u64; 1usize << plan.params().word_vars];
            full_words[..live_words.len()].copy_from_slice(&live_words);

            let (comm, state) = commit_prefix(&plan, &live_words).unwrap();

            // Streaming commitments (both 1-pass and bounded-strip) must be bit-identical!
            let stream_comm = commit_prefix_streaming(&plan, |r| {
                live_words[r * rw..(r + 1) * rw].to_vec()
            })
            .unwrap();
            assert_eq!(stream_comm, comm, "1-pass streaming root mismatch");
            let bounded_comm = commit_prefix_streaming_bounded(
                &plan,
                |r| live_words[r * rw..(r + 1) * rw].to_vec(),
                (plan.row_code_bits().saturating_sub(2)).max(1),
            )
            .unwrap();
            assert_eq!(bounded_comm, comm, "bounded-strip streaming root mismatch");
            let mut symbols = 0;
            let cached = commit_prefix_encoded_strips(&plan, |u, strip| {
                symbols += strip.len();
                Ok(strip.map(|q| state.stage0_fiber(q)[u]).collect::<Vec<_>>())
            }, plan.row_code_bits() - 2).unwrap();
            assert_eq!(symbols, live_rows * plan.row_code_len());
            assert_eq!(cached, comm);
            assert_eq!(commit_prefix_encoded_strips(&plan, |_, _| Ok(Vec::<GF2_64>::new()), 1), Err(BinPcsError::Size));

            // Verify Stage-1 codeword re-encoding matches direct Stage-0 fiber folding bit-for-bit!
            let r_test: Vec<BinExt> = (0..plan.f0()).map(|_| rand_ext(&mut rng)).collect();
            let eq_r = eq_table(&r_test);
            let eq_act: Vec<BinExt> = plan.active_rows().iter().map(|&u| eq_r[u]).collect();
            let mut folded_coeffs = vec![BinExt::ZERO; rw];
            for (r_idx, &w) in eq_act.iter().enumerate() {
                for c in 0..rw {
                    folded_coeffs[c] ^= w.mul_gf64(state.row_coeffs[r_idx][c]);
                }
            }
            let cw_reenc = encode_stage1_from_coeffs(&folded_coeffs, plan.row_code_bits(), &plan.stage1_subspaces());
            for q in [0usize, 1, 7, plan.row_code_len() - 1] {
                assert_eq!(cw_reenc[q], dot_gf64(&eq_act, state.stage0_fiber(q)));
            }

            // Open 2 claims + 1 WordClaim and verify!
            let z0: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(&mut rng)).collect();
            let z1: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(&mut rng)).collect();
            let claims = vec![
                (z0.clone(), mle_eval_bits(&full_words, &z0)),
                (z1.clone(), mle_eval_bits(&full_words, &z1)),
            ];
            let wc_terms = vec![
                (0usize, rand_ext(&mut rng)),
                (rw + 5, rand_ext(&mut rng)),
                ((live_rows - 1) * rw + 3, rand_ext(&mut rng)),
            ];
            let wc_val = wc_terms
                .iter()
                .fold(BinExt::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(full_words[i])));
            let wc = WordClaim { terms: wc_terms, value: wc_val };

            let (proof, _) =
                open_prefix_with_words(&state, &claims, Some(&wc), &mut BinTranscript::new(b"prf-test")).unwrap();
            verify_prefix_with_words(&plan, &comm, &claims, Some(&wc), &proof, &mut BinTranscript::new(b"prf-test"))
                .unwrap();

            // Negative tooth: tampering claim value or stage-0 fiber rejected!
            let mut bad_claims = claims.clone();
            bad_claims[0].1 ^= BinExt::ONE;
            assert!(verify_prefix_with_words(
                &plan,
                &comm,
                &bad_claims,
                Some(&wc),
                &proof,
                &mut BinTranscript::new(b"prf-test"),
            )
            .is_err());

            let mut bad_proof = proof.clone();
            bad_proof.openings[0].base_fibers[0] ^= GF2_64::ONE;
            assert_eq!(
                verify_prefix_with_words(
                    &plan,
                    &comm,
                    &claims,
                    Some(&wc),
                    &bad_proof,
                    &mut BinTranscript::new(b"prf-test"),
                ),
                Err(BinPcsError::Merkle { tree: 0 })
            );
        }
    }

    #[test]
    fn prefix_binpcs_hiding_mode_certifies_general_position_and_verifies() {
        let mut rng = SplitMix64::new(0x5052_4546_4849);
        // `bit_vars = 20`, `Classical128` (`folds = [5]`, 32 rows of 512 words, `pad_bits = 8`).
        // Keep only `10` live data rows + `16` uniform rows = `26` active rows (skipping 6 dead rows!).
        let params = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
        let plan = PrefixBinPcs::new_hiding(params, 10, uniform::MIN_UNIFORM_ROWS_128).unwrap();
        assert_eq!(plan.active_row_count(), 26);

        let rw = plan.row_words();
        let data_words: Vec<u64> = (0..10 * rw).map(|_| rng.next_u64()).collect();
        let mut seed_rng = SplitMix64::new(0xABCD_1234_5678);
        let mut drawn_uniform = Vec::new();
        let (comm, state) = commit_prefix_hiding(&plan, &data_words, || {
            let v = seed_rng.next_u64();
            drawn_uniform.push(v);
            v
        })
        .unwrap();

        // Reconstruct the committed full word table to compute the honest claim value.
        let mut full_words = vec![0u64; 1usize << plan.params().word_vars];
        let mut u_pos = 0usize;
        let mut data_cursor = 0usize;
        let pad_words = 1usize << plan.pad_bits();
        for &u in plan.active_rows() {
            if plan.uniform_row_indices().binary_search(&u).is_ok() {
                for w in &mut full_words[u * rw..(u + 1) * rw] {
                    *w = drawn_uniform[u_pos];
                    u_pos += 1;
                }
            } else {
                full_words[u * rw..(u + 1) * rw]
                    .copy_from_slice(&data_words[data_cursor * rw..(data_cursor + 1) * rw]);
                data_cursor += 1;
                for w in &mut full_words[u * rw..u * rw + pad_words] {
                    *w = drawn_uniform[u_pos];
                    u_pos += 1;
                }
            }
        }
        assert_eq!(u_pos, drawn_uniform.len());
        assert_eq!(data_cursor, plan.live_data_rows());

        let z0: Vec<BinExt> = (0..20).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z0.clone(), mle_eval_bits(&full_words, &z0))];
        let (proof, _) = open_prefix_hiding(&state, &claims, None, &mut BinTranscript::new(b"prf-hide")).unwrap();
        verify_prefix(&plan, &comm, &claims, &proof, &mut BinTranscript::new(b"prf-hide")).unwrap();

        // WordClaim reading a uniform word MUST be rejected!
        let bad_idx = plan.uniform_row_indices()[0] * rw;
        let bad_wc = WordClaim { terms: vec![(bad_idx, BinExt::ONE)], value: BinExt::ZERO };
        assert_eq!(
            verify_prefix_with_words(&plan, &comm, &claims, Some(&bad_wc), &proof, &mut BinTranscript::new(b"prf-hide")),
            Err(BinPcsError::Claims)
        );
    }

    #[test]
    fn split_commitment_prefix_binpcs_early_da_freeze_and_shared_stage1_fold() {
        let mut rng = SplitMix64::new(0x5350_4C49_5401);
        // `bit_vars = 22`, `Qrom128` (`folds = [5, 2]`): 7 early DA rows + 14 trace rows = 21 of 32 live rows!
        let plan = PrefixBinPcs::for_target(22, 21, BinTarget::Qrom128).unwrap();
        let rw = plan.row_words();
        let da_rows = 7usize;
        let trace_rows = 14usize;
        let da_words: Vec<u64> = (0..da_rows * rw).map(|_| rng.next_u64()).collect();
        let trace_words: Vec<u64> = (0..trace_rows * rw).map(|_| rng.next_u64()).collect();

        // Phase 1: freeze `da_root` early (t = 1 ms)!
        let (da_root, da_state) = commit_prefix_split_da(&plan, da_rows, &da_words).unwrap();
        // Phase 2: commit execution trace later and bind into `(da_root, trace_root)`.
        let (com, state) = commit_prefix_split_trace(da_state, &trace_words).unwrap();
        assert_eq!(com.da_root, da_root);

        let mut full_words = vec![0u64; 1usize << plan.params().word_vars];
        full_words[..da_words.len()].copy_from_slice(&da_words);
        full_words[da_words.len()..da_words.len() + trace_words.len()].copy_from_slice(&trace_words);

        let z0: Vec<BinExt> = (0..22).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z0.clone(), mle_eval_bits(&full_words, &z0))];

        let proof = open_prefix_split(&state, &claims, &mut BinTranscript::new(b"split-test")).unwrap();
        verify_prefix_split(&plan, da_rows, &com, &claims, &proof, &mut BinTranscript::new(b"split-test")).unwrap();

        // Tampering `da_root` or `trace_root` MUST be rejected!
        let mut bad_da_com = com;
        bad_da_com.da_root[0] ^= 1;
        assert!(verify_prefix_split(&plan, da_rows, &bad_da_com, &claims, &proof, &mut BinTranscript::new(b"split-test")).is_err());
        let mut bad_tr_com = com;
        bad_tr_com.trace_root[0] ^= 1;
        assert!(verify_prefix_split(&plan, da_rows, &bad_tr_com, &claims, &proof, &mut BinTranscript::new(b"split-test")).is_err());
    }

    /// Rank over `GF(2^64)` by Gaussian elimination.
    fn rank_gf64(mut rows: Vec<Vec<GF2_64>>) -> usize {
        let cols = rows.first().map_or(0, Vec::len);
        let mut rank = 0usize;
        for c in 0..cols {
            let Some(p) = (rank..rows.len()).find(|&r| rows[r][c] != GF2_64::ZERO) else { continue };
            rows.swap(rank, p);
            let inv = rows[rank][c].inverse();
            let pivot: Vec<GF2_64> = rows[rank].iter().map(|&x| x * inv).collect();
            for (r, row) in rows.iter_mut().enumerate() {
                if r != rank && row[c] != GF2_64::ZERO {
                    let f = row[c];
                    for (x, &pv) in row.iter_mut().zip(&pivot) {
                        *x ^= f * pv;
                    }
                }
            }
            rows[rank] = pivot;
            rank += 1;
        }
        rank
    }

    /// Codeword of each unit pad word of a data row on `subs`: `cols[y][x]` is the symbol at code
    /// position `x` contributed by pad word `y` (the row encoding is `GF(2^64)`-linear).
    fn pad_columns(plan: &PrefixBinPcs, subs: &Subspaces) -> Vec<Vec<GF2_64>> {
        let luts: Vec<[[GF2_64; 256]; 4]> = (0..plan.row_word_vars()).map(|s| subs.byte_luts(s)).collect();
        (0..1usize << plan.pad_bits())
            .map(|y| {
                let mut w = vec![0u64; plan.row_words()];
                w[y] = 1;
                encode_one_row(&w, plan.row_code_bits(), &luts).1
            })
            .collect()
    }

    /// **Data-row pads mask the opened stage-0 data symbols.** The `GF(2^64)`-linear map from one
    /// data row's `2^pad_bits` pad words to its symbols at the queried code positions must have
    /// full rank `|Q|`, so the opened data-row symbols are uniform whatever the data. This needs
    /// `Z(x_o) != 0` at every queried point, i.e. the stage-1 coset offset outside the message
    /// span: checked here as a nonzero pad row at every code position, then as rank `|Q|` on
    /// transcript-distributed query sets and on the lowest and highest `queries` positions. The
    /// control re-encodes on the zero-offset span itself, where some positions carry no pad
    /// contribution (an opened symbol there is pure data), so the test can fail.
    #[test]
    fn prefix_hiding_data_row_pads_have_full_rank_on_queried_fibers() {
        for (bits, target) in [(20usize, BinTarget::Classical128), (22, BinTarget::Qrom128)] {
            let params = BinPcsParams::for_target(bits, target).unwrap();
            let plan = PrefixBinPcs::new_hiding(params.clone(), 1, uniform::MIN_UNIFORM_ROWS_128).unwrap();
            let q = params.queries;
            assert!(1usize << plan.pad_bits() >= q + 2);
            let n = 1usize << plan.row_code_bits();

            let cols = pad_columns(&plan, &plan.stage1_subspaces());
            let dead: Vec<usize> = (0..n).filter(|&x| cols.iter().all(|c| c[x] == GF2_64::ZERO)).collect();
            assert!(dead.is_empty(), "bits {bits}: code positions with no pad contribution: {dead:?}");

            let mut rng = SplitMix64::new(0x5041_4452_414E_4B00 ^ bits as u64);
            let mut sets: Vec<Vec<usize>> = (0..16)
                .map(|_| {
                    let mut s: Vec<usize> = (0..q).map(|_| rng.next_u64() as usize & (n - 1)).collect();
                    s.sort_unstable();
                    s.dedup();
                    s
                })
                .collect();
            sets.push((0..q).collect());
            sets.push((n - q..n).collect());
            for s in &sets {
                let m: Vec<Vec<GF2_64>> = s.iter().map(|&x| cols.iter().map(|c| c[x]).collect()).collect();
                assert_eq!(rank_gf64(m), s.len(), "bits {bits}: pad map rank on {} queried positions", s.len());
            }

            let span = Subspaces::on_coset(plan.row_code_bits(), plan.row_word_vars() + 1, GF2_64::ZERO);
            let ctrl = pad_columns(&plan, &span);
            let ctrl_dead = (0..n).filter(|&x| ctrl.iter().all(|c| c[x] == GF2_64::ZERO)).count();
            assert!(ctrl_dead > 0, "bits {bits}: the zero-offset control must expose unmasked positions");
        }
    }

    #[test]
    fn open_prefix_hiding_leaves_caller_transcript_unmodified_on_error() {
        let mut rng = SplitMix64::new(0x5052_465F_5452_414E);
        let params = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
        let hiding_plan = PrefixBinPcs::new_hiding(params.clone(), 1, uniform::MIN_UNIFORM_ROWS_128).unwrap();
        let data: Vec<u64> = (0..hiding_plan.live_data_words()).map(|_| rng.next_u64()).collect();
        let (_, hiding_state) = commit_prefix_hiding(&hiding_plan, &data, || rng.next_u64()).unwrap();

        // 1. Non-hiding plan error (`Shape`) leaves transcript untouched.
        let plain_plan = PrefixBinPcs::new(params.clone(), 1).unwrap();
        let plain_data: Vec<u64> = (0..plain_plan.live_data_words()).map(|_| rng.next_u64()).collect();
        let (_, plain_state) = commit_prefix(&plain_plan, &plain_data).unwrap();
        let mut t1 = BinTranscript::new(b"prf-hide-rollback");
        t1.absorb_word(b"ctx", 0xABCD_1234);
        let t1_snap = t1.clone();
        assert!(open_prefix_hiding(&plain_state, &[], None, &mut t1).is_err());
        assert_eq!(t1.challenge_ext(), t1_snap.clone().challenge_ext());

        // 2. Post-bind error inside `open_prefix_with_words` (bad point length / uniform-word claim)
        //    occurs AFTER `bind_prefix_statement` mutates the inner transcript, yet caller `t` is untouched!
        let mut t2 = t1_snap.clone();
        let bad_claims = vec![(vec![BinExt::ONE; 3], BinExt::ZERO)];
        assert!(open_prefix_hiding(&hiding_state, &bad_claims, None, &mut t2).is_err());
        assert_eq!(t2.challenge_ext(), t1_snap.clone().challenge_ext());

        // 3. Invalid `WordClaim` touching a uniform pad word (word 0) also rolls back cleanly.
        let mut t3 = t1_snap.clone();
        let z: Vec<BinExt> = (0..params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
        let val = hiding_state_eval(&hiding_plan, &hiding_state, &z);
        let bad_wc = WordClaim { terms: vec![(0, BinExt::ONE)], value: BinExt::ZERO };
        assert!(open_prefix_hiding(&hiding_state, &[(z, val)], Some(&bad_wc), &mut t3).is_err());
        assert_eq!(t3.challenge_ext(), t1_snap.clone().challenge_ext());
    }

    fn hiding_state_eval(plan: &PrefixBinPcs, st: &PrefixProverState, z: &[BinExt]) -> BinExt {
        let m = plan.row_word_vars();
        let lanes = prefix_lane_evals(plan, st.row_coeffs(), &z[6..6 + m], &z[6 + m..]);
        let eq_lo = crate::poly::eq_table(&z[..6]);
        lanes.iter().zip(&eq_lo).fold(BinExt::ZERO, |acc, (&l, &e)| acc ^ (l * e))
    }
}

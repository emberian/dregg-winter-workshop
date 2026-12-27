//! `BinPcs` over the live rows of a table: a commitment and an opening that leave out whole row
//! blocks known to be zero, with a hiding form and a form whose stage-0 commitment comes in two parts.
//!
//! [`crate::pcs::commit`] transforms and hashes all `2^w` packed words, the zero ones too. Here the
//! `2^w` words are `2^f0` rows (`f0 = fold_schedule[0]`) of `2^m` words, `m = w - f0`: word
//! `(u << m) | y` is column `y` of row `u`, and only the `L <= 2^f0` active rows are encoded, hashed
//! or stored. A row that is not active is zero by definition.
//!
//! * **Commitment** ([`commit_prefix`], [`commit_prefix_streaming`]). Each active row is encoded by
//!   itself, `m` additive FFT layers on the stage-1 coset `X^(m+R) + U^(0)` (`R = log_inv_rate`).
//!   Leaf `q < 2^(m+R)` of the stage-0 tree holds the active rows' symbols at position `q`. The
//!   streaming form encodes a row at a time and gives the same root.
//! * **Opening** ([`open_prefix`], [`verify_prefix`]). Stage 0 is `f0` sum-check rounds that bind the
//!   row variables to `r_row`. The code is linear, so a stage-0 fiber combined with
//!   `eq(r_row, active rows)` is the symbol of the folded row, the word the later stages open as
//!   [`crate::pcs`] does.
//! * **Hiding** ([`PrefixBinPcs::new_hiding`], [`open_prefix_hiding`]). `J >= 16` rows are uniform
//!   throughout and each data row begins with `2^pad_bits` uniform words, while
//!   [`open_prefix_hiding`] blinds `(lane_evals, stage0_sumcheck)` and the Stage-1 folded
//!   polynomial straightline via prefix-causal pad coupling and Diamond's virtual mask combination
//!   (`Dsig.Crypto.PadCouplingZk`), with zero runtime Gaussian elimination or retry loops.
//! * **Six-row hiding** ([`PrefixBinPcs::new_direct_hiding`]). A separate descriptor with
//!   committed zero-sum quadratic `Char2Mask` factors. The first fold here has constant row
//!   weights, so one 5-by-6 rank check covers every column. The affine `ZKU1` fold cannot
//!   use this check.
//! * **Split commitment** ([`commit_prefix_split_da`], [`commit_prefix_split_trace`]). The first
//!   `da_rows` active rows have a stage-0 tree of their own, whose root is known before the other
//!   rows are; one opening ([`open_prefix_split`]) folds both trees' rows into one stage-1 word.

use super::*;
use crate::zk_sumcheck::Char2Mask;
use dsig_field::keccak::{DOMAIN_LEAF, Sponge};

/// Descriptor version for row-interleaved prefix `BinPcs`.
pub const PREFIX_DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"prfpcs/1");

/// Direct masking with six uniform rows and prefix-scaled quadratic masks.
pub const DIRECT_DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"prfpcs/2");
pub const DIRECT_ROWS: usize = 6;

/// Descriptor version for split-commitment (early-freeze DA + trace) prefix `BinPcs`.
pub const SPLIT_PREFIX_DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"sprfpc/1");

/// Addressed Merkle tree ID for the trace half of a split-commitment Stage-0 pair (distinct from
/// tree `0` used by the DA half and trees `1..64` used by inner BaseFold stages).
pub const TREE_SPLIT_TRACE: u64 = 0x80;

/// Addressed Merkle tree ID for the straightline hiding pad/mask commitment (`PrefixZkBlind`).
pub const TREE_PREFIX_BLIND: u64 = 0x81;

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
        match e {
            BinPcsError::Refused => PrefixHidingError::GeneralPosition,
            _ => PrefixHidingError::Pcs(e),
        }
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

    /// Opt-in constant-weight first fold for standalone openings. The Lean
    /// split-tape theorem is conditional on the embedding, codec and pad
    /// hypotheses. A hidden claim batch also needs its own bank correction.
    /// The last six rows are fully random.
    /// Keep this constructor separate so callers pinned to v1 retain its
    /// layout, lower bound, and byte-for-byte transcript.
    pub fn new_direct_hiding(params: BinPcsParams, live_data_rows: usize) -> Result<Self, BinPcsError> {
        let mut plan = Self::new(params, live_data_rows)?;
        let first = plan.total_rows().checked_sub(DIRECT_ROWS).ok_or(BinPcsError::Size)?;
        if live_data_rows > first {
            return Err(BinPcsError::Size);
        }
        plan.uniform_rows = DIRECT_ROWS;
        plan.pad_bits = (plan.params.queries + 2).next_power_of_two().trailing_zeros() as usize;
        plan.uniform_row_indices = (first..plan.total_rows()).collect();
        plan.active_rows.extend_from_slice(&plan.uniform_row_indices);
        plan.check_hiding_shape(1, plan.params.queries).ok_or(BinPcsError::Size)?;
        Ok(plan)
    }

    fn direct(&self) -> bool {
        self.uniform_rows == DIRECT_ROWS
    }

    /// Construct a 128-bit `UniformPlan`-compatible hiding Prefix `BinPcs` plan with `live_data_rows`
    /// data rows (each starting with `2^pad_bits` uniform pad words) and
    /// `uniform_rows >= MIN_UNIFORM_ROWS_128` (`16`) wholly uniform rows, at
    /// [`Self::uniform_row_indices`]. The data rows are the lowest indices those leave.
    pub fn new_hiding(
        params: BinPcsParams,
        live_data_rows: usize,
        uniform_rows: usize,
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
            || uniform_rows < uniform::MIN_UNIFORM_ROWS_128
            || live_data_rows + uniform_rows > total_rows
            || pad_bits >= row_word_vars
        {
            return Err(BinPcsError::Size);
        }
        // Every bit of the row index has to be `0` in some uniform row and `1` in another: were the
        // uniform rows a block at the top, the last stage-0 round's `c0` would read data rows alone.
        // The first 16 indices are a 4-dimensional linear code in `GF(2)^f0` that is not constant on
        // any bit `t < f0`, so eight of them have a zero there and eight a one.
        let mut is_uniform_row = vec![false; total_rows];
        let mut uniform_row_indices = Vec::with_capacity(uniform_rows);
        if f0 >= 4 {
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
            if self.direct() { DIRECT_DESCRIPTOR_VERSION } else { PREFIX_DESCRIPTOR_VERSION },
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
        } else if self.direct() {
            Self::new_direct_hiding(self.params.clone(), self.live_data_rows)?
        } else {
            Self::new_hiding(self.params.clone(), self.live_data_rows, self.uniform_rows)?
        };
        if *self != rebuilt {
            return Err(BinPcsError::Shape);
        }
        Ok(())
    }

    /// Check feasibility of straightline hiding Stage-0 pad blocks for `opened` opened fibers.
    pub fn check_hiding_shape(&self, _claims: usize, opened: usize) -> Option<(usize, usize)> {
        if (!self.direct() && self.uniform_rows < uniform::MIN_UNIFORM_ROWS_128)
            || self.pad_bits >= self.row_word_vars()
            || opened > (1usize << self.pad_bits)
        {
            return None;
        }
        Some((1, self.row_word_vars()))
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

    /// Complete a straightline hiding [`PrefixBinPcs`] opening after `plan.validate()` and
    /// `bind_prefix_statement(...)`.
    fn open_hiding_after_bind(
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

/// Coins drawn during a Prefix `BinPcs` opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrefixOpeningCoins {
    pub eta: BinExt,
    pub ring_alpha: BinExt,
    pub r_row: Vec<BinExt>,
    pub stage_folds: Vec<(BinExt, BinExt)>,
    pub queries: Vec<usize>,
}

/// Straightline prefix-causal zero-knowledge blinding witness (`Dsig.Crypto.PadCouplingZk`)
/// carried by hiding [`PrefixBinPcsProof`]s (and `None` on transparent openings).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrefixZkBlind {
    /// Addressed Stage-0 Merkle root (`TREE_PREFIX_BLIND = 0x81`) committing the `L_otp` `GF(2^64)`
    /// one-time-pad rows, the `2 * 5` `GF(2^64)` rows of `(M_sc_0, M_sc_1)`, and the `5` `GF(2^64)`
    /// rows of the Diamond Stage-1 mask polynomial `M_stage1`.
    pub blind_root: BinDigest,
    /// `320 * claims.len()` trace-zero `GF(2^64)` Artin–Schreier masked column-sum claims.
    pub u_trace: Vec<GF2_64>,
    /// Linear Artin–Schreier batch response `r_tr ^ sum_{i, r} delta_{i, r} * t_{i, r}`.
    pub a_trace: BinExt,
    /// Masked Stage-0 inner product `<P_data, w_data> ^ sigma_pad`.
    pub c_data_masked: BinExt,
    /// Pre-challenge hypercube sum `<M_sc_0, W_sc_0> ^ <M_sc_1, W_sc_1>` of the dual-table mask.
    pub sc_mask_sum: BinExt,
    /// `m`-round `(W_sc_0, W_sc_1)`-masked weight-unification sumcheck rounds (`[c0, c2]`).
    pub unif_sumcheck: Vec<[BinExt; 2]>,
    /// Monomial evaluation `M_stage1(r_eval)` of the Diamond Stage-1 mask polynomial at `r_eval`.
    pub m_stage1_eval: BinExt,
    /// Queried Stage-0 `GF(2^64)` fibers (`|Q| * L_blind` symbols) and Octopus siblings of `blind_root`.
    pub blind_opening: TreeOpening,
}

impl PrefixZkBlind {
    pub fn byte_len(&self) -> usize {
        BIN_DIGEST_BYTES
            + COUNT_BYTES
            + self.u_trace.len() * 8
            + 4 * BIN_EXT_BYTES
            + COUNT_BYTES
            + self.unif_sumcheck.len() * 2 * BIN_EXT_BYTES
            + 3 * COUNT_BYTES
            + self.blind_opening.base_fibers.len() * 8
            + self.blind_opening.ext_fibers.len() * BIN_EXT_BYTES
            + self.blind_opening.siblings.len() * BIN_DIGEST_BYTES
    }
}

/// Proof of a Row-Interleaved Prefix `BinPcs` opening.
///
/// Compared to monolithic [`BinPcsProof`]:
/// * `stage0_sumcheck` carries `f0` pure multilinear rounds `[c0, c2]` (`0` `fold_terms` in stage 0!),
/// * `openings[0].base_fibers` has `L` `GF2_64` symbols per queried fiber instead of `2^f0`
///   (shrinking stage-0 fibers by `L / 2^f0`),
/// * `inner_roots` and `openings[1..]` are identical BaseFold stages `1..S-1`,
/// * `zk_blind` carries the straightline pad-coupling / Diamond blinding witness in hiding mode.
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
    /// Present (`Some`) iff `plan.uniform_rows > 0`.
    pub zk_blind: Option<PrefixZkBlind>,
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
        if let Some(b) = &self.zk_blind {
            n += 1 + b.byte_len();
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
    if d <= FFT_CACHE_BITS {
        // The single-block encoder has no nested parallel passes.
        return additive_fft_luts(coeffs_rev, d, luts, 0);
    }
    let n = 1usize << d;
    let c = FFT_CACHE_BITS;
    let s_cache = (d - c).min(m);
    let mut cur = vec![GF2_64::ZERO; n];
    let mut a = vec![GF2_64::ZERO; 1 << c];
    let mut b = vec![GF2_64::ZERO; 1 << c];
    for (blk_idx, out) in cur.chunks_exact_mut(1 << c).enumerate() {
        fft_cache_block(coeffs_rev, blk_idx << c, d, m, s_cache, luts, &mut a, &mut b);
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
    if live_words.len() != plan.live_data_words() {
        return Err(BinPcsError::Size);
    }
    commit_active_rows(plan, live_words.into())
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
    if live_data_words.len() != plan.live_data_words() {
        return Err(BinPcsError::Size);
    }
    let rw = plan.row_words();
    let pad_words = 1usize << plan.pad_bits;
    let mut active_words = Vec::with_capacity(plan.active_row_count() * rw);
    let mut data = live_data_words.chunks_exact(rw);
    // Preserve the tape order even when uniform rows interleave with data rows.
    for &u in &plan.active_rows {
        if plan.uniform_row_indices.binary_search(&u).is_ok() {
            active_words.extend((0..rw).map(|_| uniform()));
        } else {
            let row = data.next().expect("validated data row count");
            active_words.extend((0..pad_words).map(|_| uniform()));
            active_words.extend_from_slice(&row[pad_words..]);
        }
    }
    debug_assert!(data.next().is_none());
    commit_active_rows(plan, active_words.into())
}

// Transparent rows are borrowed. Release the owned hiding table after encoding,
// before allocating the transposed code and tree.
fn commit_active_rows(
    plan: &PrefixBinPcs,
    active_words: std::borrow::Cow<'_, [u64]>,
) -> Result<(BinCommitment, PrefixProverState), BinPcsError> {
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let l = plan.active_row_count();
    let active_accel = ACTIVE_PREFIX_ACCEL.with(|slot| slot.borrow().clone());
    if let Some(accel) = active_accel {
        let (commitment, state) = accel.commit_active_rows(plan, &active_words)?;
        return Ok((commitment.clone(), PrefixProverState::from_accelerated(plan.clone(), commitment, state)));
    }
    let d_row = plan.row_code_bits();
    let subs = plan.stage1_subspaces();
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();

    let encoded: Vec<(Vec<GF2_64>, Vec<GF2_64>)> = par::map_range(l, 1, |r_idx| {
        encode_one_row(&active_words[r_idx * rw..(r_idx + 1) * rw], d_row, &luts)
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
    // Share the monomial bit maps across rows. A power-of-two stride
    // keeps the coefficient address a shift and mask. Eight rows bound
    // the live lane sums to 20 KiB per accumulator per worker.
    let rows: Vec<_> = plan.active_rows.iter().enumerate()
        .filter(|&(_, &u)| eq_row[u] != BinExt::ZERO)
        .map(|(i, &u)| (&row_coeffs[i], eq_row[u]))
        .collect();
    let mut live = &rows[..];
    while !live.is_empty() {
        let bits = live.len().min(8).ilog2();
        let stride = 1 << bits;
        let (batch, tail) = live.split_at(stride);
        let lanes = lane_evals_by(rw, stride, |i| batch[i & (stride - 1)].0[i >> bits].0, &mono_col);
        for ((_, scale), values) in batch.iter().zip(lanes.iter()) {
            mul_add_slice(*scale, values, &mut acc);
        }
        live = tail;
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
    if plan.direct() {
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

/// Open `claims` (+ optional [`WordClaim`]) against a hiding [`PrefixProverState`] in one
/// straightline pass via prefix-causal pad coupling and Diamond's virtual mask combination
/// (`Dsig.Crypto.PadCouplingZk`), with zero Gaussian elimination and zero retries.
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
    plan.validate()?;
    bind_prefix_statement(plan, &state.commitment, claims, words, &mut t_cand)?;
    let (proof, coins) = if let Some(accel) = &state.accel {
        accel.open_hiding_after_bind(plan, claims, words, &mut t_cand)?
    } else {
        let mut tape = derive_hiding_tape_from_coeffs(plan, &state.row_coeffs, &t_cand);
        open_prefix_hiding_core(
            plan,
            &state.row_coeffs,
            |q, out| out.extend_from_slice(state.stage0_fiber(q)),
            |queries| state.tree0.as_ref().expect("CPU tree0 present").open(queries),
            claims,
            words,
            &mut || tape.next_u64(),
            &mut t_cand,
        )?
    };
    *t = t_cand;
    Ok((proof, coins))
}

/// [`open_prefix_hiding`] driven by an explicit caller-supplied pad tape `uniform_tape`.
pub fn open_prefix_hiding_with_tape(
    state: &PrefixProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    mut uniform_tape: impl FnMut() -> u64,
    t: &mut BinTranscript,
) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), PrefixHidingError> {
    let plan = &state.plan;
    if plan.uniform_rows == 0 {
        return Err(BinPcsError::Shape.into());
    }
    if plan.check_hiding_shape(claims.len(), plan.params.queries).is_none() {
        return Err(PrefixHidingError::InfeasibleShape);
    }
    if state.accel.is_some() {
        return open_prefix_hiding(state, claims, words, t);
    }
    let mut t_cand = t.clone();
    plan.validate()?;
    bind_prefix_statement(plan, &state.commitment, claims, words, &mut t_cand)?;
    let (proof, coins) = open_prefix_hiding_core(
        plan,
        &state.row_coeffs,
        |q, out| out.extend_from_slice(state.stage0_fiber(q)),
        |queries| state.tree0.as_ref().expect("CPU tree0 present").open(queries),
        claims,
        words,
        &mut uniform_tape,
        &mut t_cand,
    )?;
    *t = t_cand;
    Ok((proof, coins))
}

/// Complete a straightline hiding [`PrefixBinPcs`] opening from device-downloaded active-row
/// novel-basis coefficients `row_coeffs` and a batched Stage-0 `(base_fibers, siblings)` opener.
pub fn open_prefix_hiding_from_accelerated_coeffs(
    plan: &PrefixBinPcs,
    row_coeffs: &[Vec<GF2_64>],
    gather_stage0: impl FnOnce(&[usize]) -> Result<(Vec<GF2_64>, Vec<BinDigest>), BinPcsError>,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    t: &mut BinTranscript,
) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
    let mut tape = derive_hiding_tape_from_coeffs(plan, row_coeffs, t);
    let mut gather_err: Option<BinPcsError> = None;
    let mut cached_fibers = Vec::new();
    let (mut proof, coins) = open_prefix_hiding_core(
        plan,
        row_coeffs,
        |_, _| {},
        |queries| match gather_stage0(queries) {
            Ok((fibers, sibs)) => {
                cached_fibers = fibers;
                sibs
            }
            Err(e) => {
                gather_err = Some(e);
                Vec::new()
            }
        },
        claims,
        words,
        &mut || tape.next_u64(),
        t,
    )?;
    if let Some(e) = gather_err {
        return Err(e);
    }
    proof.openings[0].base_fibers = cached_fibers;
    Ok((proof, coins))
}

// With just the high row live, only c2 is nonzero. Keep the weight
// differences in bounded scratch so we still do just one product per cell.
fn high_row_dot<T>(
    p: &[T], w0: &[BinExt], w1: &[BinExt],
    dot_row: impl Fn(&[BinExt], &[T]) -> BinExt,
) -> BinExt {
    const BLOCK: usize = 128;
    let mut diff = [BinExt::ZERO; BLOCK];
    let mut sum = BinExt::ZERO;
    for ((x, a), b) in p.chunks(BLOCK).zip(w0.chunks(BLOCK)).zip(w1.chunks(BLOCK)) {
        for i in 0..x.len() {
            diff[i] = a[i] ^ b[i];
        }
        sum ^= dot_row(&diff[..x.len()], x);
    }
    sum
}

/// Bind the low row bits before the first codeword fold. Transparent and
/// hiding openings differ here only in the two masks added before each draw.
fn prove_stage0(
    plan: &PrefixBinPcs,
    row_coeffs: &[Vec<GF2_64>],
    mut weights: Vec<Vec<BinExt>>,
    mut claim: BinExt,
    mask: impl Fn(usize, &[BinExt]) -> [BinExt; 2],
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt, Vec<BinExt>, Vec<BinExt>) {
    use crate::ext::{fold_pair_gf64_slice, fold_pair_slice, mul_gf64_add_slice, pair_dot_diff, pair_dot_diff_gf64};

    let rw = plan.row_words();
    let mut base = vec![None; plan.total_rows()];
    for (i, &u) in plan.active_rows.iter().enumerate() {
        base[u] = Some(row_coeffs[i].as_slice());
    }
    let mut rows: Vec<Option<Vec<BinExt>>> = Vec::new();
    let mut messages = Vec::with_capacity(plan.f0());
    let mut challenges = Vec::with_capacity(plan.f0());
    for round in 0..plan.f0() {
        let pairs = weights.len() / 2;
        let parts = par::map_range(pairs, 1, |u| {
            let i = 2 * u;
            let (w0, w1) = (&weights[i], &weights[i + 1]);
            if round == 0 {
                match (base[i], base[i + 1]) {
                    (None, None) => [BinExt::ZERO; 2],
                    (Some(p), None) => {
                        let c0 = dot_gf64(w0, p);
                        [c0, c0 ^ dot_gf64(w1, p)]
                    }
                    (None, Some(p)) => [BinExt::ZERO, high_row_dot(p, w0, w1, dot_gf64)],
                    (Some(a), Some(b)) => pair_dot_diff_gf64(w0, w1, a, b),
                }
            } else {
                match (rows[i].as_deref(), rows[i + 1].as_deref()) {
                    (None, None) => [BinExt::ZERO; 2],
                    (Some(p), None) => {
                        let [a, b] = dot2_shared_lhs(p, w0, w1);
                        [a, a ^ b]
                    }
                    (None, Some(p)) => [BinExt::ZERO, high_row_dot(p, w0, w1, dot)],
                    (Some(a), Some(b)) => pair_dot_diff(a, b, w0, w1),
                }
            }
        });
        let msg = parts.into_iter().fold(mask(round, &challenges), |[a, b], [x, y]| [a ^ x, b ^ y]);
        messages.push(msg);
        let r = sumcheck_challenge(t, &mut claim, msg);
        challenges.push(r);

        rows = par::map_range(pairs, 1, |u| {
            let i = 2 * u;
            if round == 0 {
                let pair = (base[i], base[i + 1]);
                if pair == (None, None) {
                    return None;
                }
                let mut out = vec![BinExt::ZERO; rw];
                match pair {
                    (Some(a), Some(b)) => fold_pair_gf64_slice(a, b, r, &mut out),
                    (Some(a), None) => mul_gf64_add_slice(BinExt::ONE ^ r, a, &mut out),
                    (None, Some(b)) => mul_gf64_add_slice(r, b, &mut out),
                    _ => unreachable!(),
                }
                Some(out)
            } else {
                let pair = (rows[i].as_deref(), rows[i + 1].as_deref());
                if pair == (None, None) {
                    return None;
                }
                let mut out = vec![BinExt::ZERO; rw];
                match pair {
                    (Some(a), Some(b)) => fold_pair_slice(a, b, r, &mut out),
                    (Some(a), None) => scale_slice(BinExt::ONE ^ r, a, &mut out),
                    (None, Some(b)) => scale_slice(r, b, &mut out),
                    _ => unreachable!(),
                }
                Some(out)
            }
        });
        weights = par::map_range(pairs, 1, |u| {
            let mut out = vec![BinExt::ZERO; rw];
            fold_pair_slice(&weights[2 * u], &weights[2 * u + 1], r, &mut out);
            out
        });
    }
    let p = rows.pop().flatten().unwrap_or_else(|| vec![BinExt::ZERO; rw]);
    (messages, challenges, claim, p, weights.pop().expect("one folded weight row"))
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
    let m = plan.row_word_vars();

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
    let mut sigma = ring_sigma(&combined_s, &pows);
    if let Some(wc) = words {
        sigma ^= cur_eta * wc.value;
    }

    // 2. Stage-0 pure multilinear row-binding sumcheck (`f0` rounds, skipping dead row pairs!).
    let w_rows = build_stage0_weights(plan, claims, &eta_pows, &phi, words.map(|wc| (wc, cur_eta)));
    let (stage0_sumcheck, r_row, claim, p_cur, w_table) =
        prove_stage0(plan, row_coeffs, w_rows, sigma, |_, _| [BinExt::ZERO; 2], t);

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
            zk_blind: None,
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

    let is_hiding = plan.uniform_rows > 0;
    if is_hiding != proof.zk_blind.is_some() {
        return Err(BinPcsError::Shape);
    }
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

    if let Some(blind) = &proof.zk_blind {
        return verify_prefix_hiding_core(plan, claims, words, proof, blind, t, verify_stage0);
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
    let mut sigma = ring_sigma(&combined_s, &pows);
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
    let mut queries = draw_queries(params.queries, d_row, t);
    queries.sort_unstable();
    queries.dedup();

    // Stage 0 Merkle + row-fold check.
    let eq_row_full = eq_table(&r_row);
    let eq_active: Vec<BinExt> = plan.active_rows.iter().map(|&u| eq_row_full[u]).collect();
    let folds = verify_stage0(&queries, &eq_active, &proof.openings[0])?;

    verify_prefix_tail(plan, proof, queries, folds, &fold_challenges)
}

// Both prefix modes have authenticated and combined stage zero. Subsequent
// trees open the same kind of extension-field fibers in either mode.
fn verify_prefix_tail(
    plan: &PrefixBinPcs,
    proof: &PrefixBinPcsProof,
    queries: Vec<usize>,
    mut folds: Vec<BinExt>,
    fold_challenges: &[(BinExt, BinExt)],
) -> Result<(), BinPcsError> {
    let params = &plan.params;
    let tail_schedule = &params.fold_schedule[1..];
    let subs_stage1 = plan.stage1_subspaces();
    let final_cw = prefix_final_codeword(plan, &proof.final_coeffs, &subs_stage1);
    let mut prev_q = queries;
    let mut d_cur = plan.row_code_bits();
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
        // The Merkle check has consumed the original symbols. Compact them in place.
        let challenges = &fold_challenges[step..step + k_fold];
        folds.clear();
        folds.extend(next_q.iter().zip(fibers.chunks_exact_mut(width)).map(|(&q, f)| {
            fold_opened_fiber(f, q, step, challenges, &subs_stage1)
        }));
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
// Straightline Pad-Coupling & Diamond Virtual-Combination Hiding Opening (`Dsig.Crypto.PadCouplingZk`)
// ------------------------------------------------------------------------------------------------

pub(crate) struct HidingTape {
    sponge: Sponge,
    counter: u64,
}

impl HidingTape {
    pub(crate) fn next_u64(&mut self) -> u64 {
        let mut sp = self.sponge.clone();
        sp.absorb_u64(self.counter);
        self.counter += 1;
        let mut out = [0u8; 8];
        sp.finalize_into(0x1F, &mut out);
        u64::from_le_bytes(out)
    }
}

pub(crate) fn derive_hiding_tape_from_coeffs(
    plan: &PrefixBinPcs,
    row_coeffs: &[Vec<GF2_64>],
    bound_transcript: &BinTranscript,
) -> HidingTape {
    let mut sp = Sponge::new(12);
    for c in b"prfpcs/pad-coupling-zk/v1\0\0\0\0\0\0\0".chunks_exact(8) {
        sp.absorb_u64(u64::from_le_bytes(c.try_into().unwrap()));
    }
    let tag_chal = bound_transcript.clone().challenge_ext();
    for limb in &tag_chal.0 {
        sp.absorb_u64(limb.0);
    }
    for (r_idx, &u) in plan.active_rows.iter().enumerate() {
        if plan.uniform_row_indices.binary_search(&u).is_ok() {
            for c in &row_coeffs[r_idx] {
                sp.absorb_u64(c.0);
            }
        }
    }
    HidingTape { sponge: sp, counter: 0 }
}

const TRACE_ONE_GF64: GF2_64 = GF2_64(1u64 << 63);

/// Bijective `GF(2)` transposition `GF(2^64)^{320} -> BinExt^{64}` (`ck(lanes)[k] == keys[k]`).
pub(crate) fn lanes_from_key_words(keys: &[GF2_64]) -> [BinExt; 64] {
    debug_assert_eq!(keys.len(), 320);
    let mut lanes = [BinExt::ZERO; 64];
    for (k, &kw) in keys.iter().enumerate() {
        let limb = k / 64;
        let bit_mask = GF2_64(1u64 << (k % 64));
        let mut bits = kw.0;
        while bits != 0 {
            let u = bits.trailing_zeros() as usize;
            lanes[u].0[limb] ^= bit_mask;
            bits &= bits - 1;
        }
    }
    lanes
}

/// Build the `320 x 320` `GF(2^64)` dual-basis trace matrix `Theta[r][k]` for `eq_lo = eq_table(&z[..6])`
/// such that `trace64(sum_{k < 320} Theta[r][k] * K[k]) == (sum_{u < 64} eq_lo[u] * m_lanes(K)[u]).bit(r)`.
fn build_lane_trace_matrix(eq_lo: &[BinExt]) -> Vec<[GF2_64; 320]> {
    debug_assert_eq!(eq_lo.len(), 64);
    let mut theta = vec![[GF2_64::ZERO; 320]; 320];
    for (u, &eu) in eq_lo.iter().enumerate() {
        let dual_u = GF2_64(crate::trace192::DUAL64[u]);
        for k in 0..320 {
            let prod = eu * BinExt::basis(k);
            for (limb_idx, limb) in prod.0.iter().enumerate() {
                let mut bits = limb.0;
                let base_r = 64 * limb_idx;
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    theta[base_r + b][k] ^= dual_u;
                    bits &= bits - 1;
                }
            }
        }
    }
    theta
}

#[inline]
fn add_ext_otp_slot(slot_w: &mut [BinExt], base: usize, coeff: BinExt) {
    let mut cur = coeff;
    for l in 0..5 {
        slot_w[base + l] ^= cur;
        cur = cur.mul_y();
    }
}

#[inline]
fn read_ext_otp_slot(slots: &[GF2_64], base: usize) -> BinExt {
    BinExt(core::array::from_fn(|l| slots[base + l]))
}

#[inline]
fn write_ext_otp_slot(slots: &mut [GF2_64], base: usize, val: BinExt) {
    for l in 0..5 {
        slots[base + l] = val.0[l];
    }
}

/// Monomial evaluation table `tab[c] = prod_{s : (c >> s) & 1 == 1} point[s]`.
fn monomial_weights(point: &[BinExt]) -> Vec<BinExt> {
    let mut tab = vec![BinExt::ONE; 1usize << point.len()];
    for (s, &r) in point.iter().enumerate() {
        let step = 1usize << s;
        for base in (0..tab.len()).step_by(step << 1) {
            for i in 0..step {
                tab[base + step + i] = tab[base + i] * r;
            }
        }
    }
    tab
}

/// Dual-monomial evaluation of `w` (`len == 2^m`) at `point` under `w <- (w_e ^ w_o) ^ r_s * w_e`.
fn dual_fold_eval(w: &[BinExt], point: &[BinExt]) -> BinExt {
    let mut cur = w.to_vec();
    for &r in point {
        let half = cur.len() / 2;
        for i in 0..half {
            let (we, wo) = (cur[2 * i], cur[2 * i + 1]);
            cur[i] = (we ^ wo) ^ (r * we);
        }
        cur.truncate(half);
    }
    cur[0]
}

fn dual_pair_msg(p: &[BinExt], w: &[BinExt]) -> [BinExt; 2] {
    let half = p.len() / 2;
    let mut c0 = BinExt::ZERO;
    let mut c2 = BinExt::ZERO;
    for i in 0..half {
        let (pe, po) = (p[2 * i], p[2 * i + 1]);
        let (we, wo) = (w[2 * i], w[2 * i + 1]);
        c0 ^= pe * (we ^ wo);
        c2 ^= po * we;
    }
    [c0, c2]
}

fn dual_pair_msg_gf64(p: &[GF2_64], w: &[BinExt]) -> [BinExt; 2] {
    let half = p.len() / 2;
    let mut c0 = BinExt::ZERO;
    let mut c2 = BinExt::ZERO;
    for i in 0..half {
        let (pe, po) = (p[2 * i], p[2 * i + 1]);
        let (we, wo) = (w[2 * i], w[2 * i + 1]);
        c0 ^= (we ^ wo).mul_gf64(pe);
        c2 ^= we.mul_gf64(po);
    }
    [c0, c2]
}

fn fold_poly_monomial(p: &[BinExt], r: BinExt) -> Vec<BinExt> {
    let half = p.len() / 2;
    (0..half).map(|i| p[2 * i] ^ (r * p[2 * i + 1])).collect()
}

fn fold_poly_monomial_gf64(p: &[GF2_64], r: BinExt) -> Vec<BinExt> {
    let half = p.len() / 2;
    (0..half).map(|i| BinExt::from_gf64(p[2 * i]) ^ r.mul_gf64(p[2 * i + 1])).collect()
}

fn fold_weight_dual(w: &[BinExt], r: BinExt) -> Vec<BinExt> {
    let half = w.len() / 2;
    (0..half).map(|i| (w[2 * i] ^ w[2 * i + 1]) ^ (r * w[2 * i])).collect()
}

fn build_sc_mask_weights(rw: usize, m: usize) -> (Vec<BinExt>, Vec<BinExt>) {
    let mut w0 = vec![BinExt::ZERO; rw];
    w0[rw - 1] = BinExt::ONE;
    let mut w1 = vec![BinExt::ZERO; rw];
    for t in 0..m {
        w1[(rw - 1) ^ (1usize << t)] ^= BinExt::ONE;
    }
    (w0, w1)
}

#[allow(clippy::too_many_arguments)]
fn build_otp_slot_weights_and_targets(
    direct: bool,
    k_claims: usize,
    f0: usize,
    thetas: &[Vec<[GF2_64; 320]>],
    delta_vs: &[BinExt],
    u_trace: &[GF2_64],
    deltas: &[BinExt],
    a_trace: BinExt,
    eta_pows: &[BinExt],
    pows: &[BinExt; 320],
    r_row: &[BinExt],
    masked_claim_f0: BinExt,
    c_data_masked: BinExt,
    gamma_otp: BinExt,
) -> (Vec<BinExt>, BinExt, usize) {
    let otp_words = 640 * k_claims + 10 * f0 + 15;
    let off_k = 0usize;
    let off_t = 320 * k_claims;
    let off_r = 640 * k_claims;
    let off_b = off_r + 5;
    let off_mu = off_b + 5;
    let off_sigma = off_mu + 10 * f0;

    let mut slot_w = vec![BinExt::ZERO; otp_words];

    // Equation 1 (weight 1): `r_tr ^ sum_{i, r} delta_{i, r} * t_{i, r} == a_trace`.
    add_ext_otp_slot(&mut slot_w, off_r, BinExt::ONE);
    for (idx, &d) in deltas.iter().enumerate() {
        slot_w[off_t + idx] ^= d;
    }
    let mut target_otp = a_trace;

    // Equation 2 (weight `gamma_otp`): Artin–Schreier squared trace check.
    add_ext_otp_slot(&mut slot_w, off_b, gamma_otp);
    let mut eq2_rhs = a_trace.square();
    for i in 0..k_claims {
        let dv = delta_vs[i];
        let theta_i = &thetas[i];
        for r in 0..320 {
            let idx = 320 * i + r;
            let d_sq = deltas[idx].square();
            let g_dsq = gamma_otp * d_sq;
            slot_w[off_t + idx] ^= g_dsq;
            let u_adj = u_trace[idx] ^ if dv.bit(r) != 0 { TRACE_ONE_GF64 } else { GF2_64::ZERO };
            eq2_rhs ^= d_sq.mul_gf64(u_adj);
            let th_row = &theta_i[r];
            for k in 0..320 {
                let th = th_row[k];
                if th != GF2_64::ZERO {
                    slot_w[off_k + 320 * i + k] ^= g_dsq.mul_gf64(th);
                }
            }
        }
    }
    target_otp ^= gamma_otp * eq2_rhs;

    // Equation 3 (weight `gamma_otp^2`): telescoping Stage-0 sumcheck pad unmasking.
    let g2 = gamma_otp.square();
    add_ext_otp_slot(&mut slot_w, off_sigma, g2);
    let mut cur_scale = g2;
    for round in (0..f0).rev() {
        let r = r_row[round];
        // The prefix and suffix together are exactly prod_{j != round} r_j.
        let scale = if direct { cur_scale * prefix_product(&r_row[..round]) } else { cur_scale };
        add_ext_otp_slot(&mut slot_w, off_mu + 10 * round, scale);
        add_ext_otp_slot(&mut slot_w, off_mu + 10 * round + 5, scale * (r ^ r.square()));
        cur_scale *= r;
    }
    let phi = PhiLut::new(pows);
    for (i, &ep) in eta_pows.iter().enumerate() {
        for k in 0..320 {
            let phi_ep_k = if i == 0 {
                pows[k]
            } else {
                phi.apply(ep * BinExt::basis(k))
            };
            slot_w[off_k + 320 * i + k] ^= cur_scale * phi_ep_k;
        }
    }
    target_otp ^= g2 * (masked_claim_f0 ^ c_data_masked);

    (slot_w, target_otp, off_sigma)
}

fn prefix_product(prior: &[BinExt]) -> BinExt {
    prior.iter().fold(BinExt::ONE, |a, &r| a * r)
}

/// The same constant matrix acts on every coefficient of any polynomial
/// vanishing on the opened columns. All six row indices have the high bits
/// set, hence their common nonzero scalar prod(r[3..]) can be dropped.
/// The low three bits select eq[2..8]. No table or witness enters.
pub fn direct_row_rank(r: &[BinExt]) -> bool {
    if r.len() < 3 || r.contains(&BinExt::ZERO) {
        return false;
    }
    let eq = eq_table(&r[..3]);
    let mut matrix = uniform::FlatMatrix::zeros(5, DIRECT_ROWS);
    for (j, weight) in eq[2..].iter().enumerate() {
        for (i, &limb) in weight.0.iter().enumerate() {
            matrix.data[i * DIRECT_ROWS + j] = limb;
        }
    }
    matrix.forward_rank(DIRECT_ROWS) == 5
}

pub(crate) struct HidingBlindProver {
    direct_mask: Option<Char2Mask>,
    l_otp: usize,
    l_blind: usize,
    blind_root: BinDigest,
    blind_coeffs: Vec<Vec<GF2_64>>,
    blind_fibers: Vec<GF2_64>,
    blind_tree: BinMerkleTree,
    otp_slots: Vec<GF2_64>,
    off_k: usize,
    off_t: usize,
    off_r: usize,
    off_mu: usize,
    off_sigma: usize,
    m_sc_0: Vec<BinExt>,
    m_sc_1: Vec<BinExt>,
    m_stage1: Vec<BinExt>,
    thetas: Vec<Vec<[GF2_64; 320]>>,
    delta_vs: Vec<BinExt>,
    u_trace: Vec<GF2_64>,
    deltas: Vec<BinExt>,
    a_trace: BinExt,
}

impl HidingBlindProver {
    pub(crate) fn sample(
        plan: &PrefixBinPcs,
        k_claims: usize,
        tape: &mut dyn FnMut() -> u64,
    ) -> Self {
        let f0 = plan.f0();
        let m = plan.row_word_vars();
        let rw = plan.row_words();
        let pad_words = 1usize << plan.pad_bits;
        let usable = rw - pad_words;
        let otp_words = 640 * k_claims + 10 * f0 + 15;
        let l_otp = otp_words.div_ceil(usable).max(1);
        let l_blind = l_otp + 15;

        let off_k = 0usize;
        let off_t = 320 * k_claims;
        let off_r = 640 * k_claims;
        let off_b = off_r + 5;
        let off_mu = off_b + 5;
        let off_sigma = off_mu + 10 * f0;

        let mut otp_slots: Vec<GF2_64> = (0..otp_words).map(|_| GF2_64(tape())).collect();
        let r_tr = read_ext_otp_slot(&otp_slots, off_r);
        write_ext_otp_slot(&mut otp_slots, off_b, r_tr.square());

        let mut blind_coeffs: Vec<Vec<GF2_64>> = Vec::with_capacity(l_blind);
        for j in 0..l_otp {
            let mut row = vec![GF2_64::ZERO; rw];
            for slot in &mut row[..pad_words] {
                *slot = GF2_64(tape());
            }
            let s0 = j * usable;
            let s1 = ((j + 1) * usable).min(otp_words);
            if s0 < s1 {
                row[pad_words..pad_words + (s1 - s0)].copy_from_slice(&otp_slots[s0..s1]);
            }
            blind_coeffs.push(row);
        }
        for _ in 0..15 {
            blind_coeffs.push((0..rw).map(|_| GF2_64(tape())).collect());
        }

        let assemble_ext_poly = |base_row: usize, coeffs: &[Vec<GF2_64>]| -> Vec<BinExt> {
            (0..rw)
                .map(|c| BinExt(core::array::from_fn(|l| coeffs[base_row + l][c])))
                .collect()
        };
        let m_sc_0 = assemble_ext_poly(l_otp, &blind_coeffs);
        let m_sc_1 = assemble_ext_poly(l_otp + 5, &blind_coeffs);
        let m_stage1 = assemble_ext_poly(l_otp + 10, &blind_coeffs);

        let d_row = plan.row_code_bits();
        let subs = plan.stage1_subspaces();
        let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| subs.byte_luts(s)).collect();
        let row_codes: Vec<Vec<GF2_64>> = par::map_range(l_blind, 1, |b_idx| {
            let rev = bit_reversed_seq(&blind_coeffs[b_idx]);
            additive_fft_row_seq(&rev, d_row, &luts)
        });
        let (blind_fibers, blind_tree) =
            transpose_and_build_tree_simd(plan.params.merkle_hash(), TREE_PREFIX_BLIND, &row_codes, 1usize << d_row);
        let blind_root = blind_tree.root();

        // Each factor a + b(X + X²) has sum zero. The two independent
        // coefficients are in the committed OTP tree before the lane draw.
        let direct_mask = plan.direct().then(|| Char2Mask {
            polys: (0..f0).map(|k| {
                let a = read_ext_otp_slot(&otp_slots, off_mu + 10 * k);
                let b = read_ext_otp_slot(&otp_slots, off_mu + 10 * k + 5);
                vec![a, b, b]
            }).collect(),
        });
        Self {
            direct_mask,
            l_otp,
            l_blind,
            blind_root,
            blind_coeffs,
            blind_fibers,
            blind_tree,
            otp_slots,
            off_k,
            off_t,
            off_r,
            off_mu,
            off_sigma,
            m_sc_0,
            m_sc_1,
            m_stage1,
            thetas: Vec::new(),
            delta_vs: Vec::new(),
            u_trace: Vec::new(),
            deltas: Vec::new(),
            a_trace: BinExt::ZERO,
        }
    }

    pub(crate) fn lane_mask(&self, claim_idx: usize) -> [BinExt; 64] {
        let base = self.off_k + 320 * claim_idx;
        lanes_from_key_words(&self.otp_slots[base..base + 320])
    }

    pub(crate) fn absorb_blinded_lanes(
        &mut self,
        claims: &[(Vec<BinExt>, BinExt)],
        blinded_lanes: &[[BinExt; 64]],
        t: &mut BinTranscript,
    ) {
        let k_claims = claims.len();
        t.absorb_digest(b"prfpcs/blind_root", &self.blind_root);
        let mut thetas = Vec::with_capacity(k_claims);
        let mut delta_vs = Vec::with_capacity(k_claims);
        let mut u_trace = Vec::with_capacity(320 * k_claims);

        for (i, (s_hat, (z, expected))) in blinded_lanes.iter().zip(claims).enumerate() {
            t.absorb_ext(b"prfpcs/lanes", s_hat);
            let eq_lo = eq_table(&z[..6]);
            let got = s_hat.iter().zip(&eq_lo).fold(BinExt::ZERO, |acc, (&su, &eu)| acc ^ (su * eu));
            let dv = *expected ^ got;
            let theta_i = build_lane_trace_matrix(&eq_lo);
            let keys_i = &self.otp_slots[self.off_k + 320 * i..self.off_k + 320 * (i + 1)];
            for (r, th_row) in theta_i.iter().enumerate() {
                let mut z_ir = GF2_64::ZERO;
                for (k, &th) in th_row.iter().enumerate() {
                    z_ir ^= th * keys_i[k];
                }
                let t_ir = self.otp_slots[self.off_t + 320 * i + r];
                let as_mask = (t_ir * t_ir) ^ t_ir;
                let bit_shift = if dv.bit(r) != 0 { TRACE_ONE_GF64 } else { GF2_64::ZERO };
                let u_ir = z_ir ^ bit_shift ^ as_mask;
                debug_assert!(!crate::trace192::trace64(u_ir), "Artin-Schreier masked trace word must lie in ker(trace64)");
                u_trace.push(u_ir);
            }
            thetas.push(theta_i);
            delta_vs.push(dv);
        }

        let u_words: Vec<u64> = u_trace.iter().map(|u| u.0).collect();
        t.absorb_words(b"prfpcs/u_trace", &u_words);
        let deltas: Vec<BinExt> = (0..320 * k_claims).map(|_| t.challenge_ext()).collect();
        let mut a_trace = read_ext_otp_slot(&self.otp_slots, self.off_r);
        for (idx, &d) in deltas.iter().enumerate() {
            a_trace ^= d.mul_gf64(self.otp_slots[self.off_t + idx]);
        }
        t.absorb_ext(b"prfpcs/a_trace", &[a_trace]);

        self.thetas = thetas;
        self.delta_vs = delta_vs;
        self.u_trace = u_trace;
        self.deltas = deltas;
        self.a_trace = a_trace;
    }

    #[inline]
    pub(crate) fn stage0_round_mask(&self, round: usize, prior: &[BinExt]) -> [BinExt; 2] {
        if let Some(mask) = &self.direct_mask {
            debug_assert_eq!(round, prior.len());
            let p = prefix_product(prior);
            // The linear coefficient is supplied by the running claim.
            return [p * mask.polys[round][0], p * mask.polys[round][2]];
        }
        [
            read_ext_otp_slot(&self.otp_slots, self.off_mu + 10 * round),
            read_ext_otp_slot(&self.otp_slots, self.off_mu + 10 * round + 5),
        ]
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn finish_stage1(
        self,
        plan: &PrefixBinPcs,
        eta: BinExt,
        alpha: BinExt,
        eta_pows: &[BinExt],
        pows: &[BinExt; 320],
        lane_evals: Vec<[BinExt; 64]>,
        stage0_sumcheck: Vec<[BinExt; 2]>,
        r_row: Vec<BinExt>,
        masked_claim_f0: BinExt,
        p_data: Vec<BinExt>,
        w_data: Vec<BinExt>,
        emit_stage0_fiber: impl FnMut(usize, &mut Vec<GF2_64>),
        open_stage0_siblings: impl FnOnce(&[usize]) -> Vec<BinDigest>,
        t: &mut BinTranscript,
    ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
        let f0 = plan.f0();
        let m = plan.row_word_vars();
        let rw = plan.row_words();
        let pad_words = 1usize << plan.pad_bits;
        let usable = rw - pad_words;
        let k_claims = eta_pows.len();

        if plan.direct() && !direct_row_rank(&r_row) {
            return Err(BinPcsError::Refused);
        }
        let sigma_pad = read_ext_otp_slot(&self.otp_slots, self.off_sigma);
        let c_data_masked = dot(&p_data, &w_data) ^ sigma_pad;
        t.absorb_ext(b"prfpcs/c_data", &[c_data_masked]);

        let gamma_otp = t.challenge_ext();
        let (slot_w, target_otp, off_sigma) = build_otp_slot_weights_and_targets(
            plan.direct(),
            k_claims,
            f0,
            &self.thetas,
            &self.delta_vs,
            &self.u_trace,
            &self.deltas,
            self.a_trace,
            eta_pows,
            pows,
            &r_row,
            masked_claim_f0,
            c_data_masked,
            gamma_otp,
        );

        let (mut w_sc_0, mut w_sc_1) = build_sc_mask_weights(rw, m);
        let sc_mask_sum = dot(&self.m_sc_0, &w_sc_0) ^ dot(&self.m_sc_1, &w_sc_1);
        t.absorb_ext(b"prfpcs/sc_mask", &[sc_mask_sum]);

        let gamma_unif = t.challenge_ext();
        let gamma_unif_sq = gamma_unif.square();
        let mut unif_claim = (gamma_unif * c_data_masked) ^ (gamma_unif_sq * target_otp) ^ sc_mask_sum;

        let mut w_data_cur: Vec<BinExt> = w_data.iter().map(|&w| gamma_unif * w).collect();
        let mut w_otp_rows: Vec<Vec<BinExt>> = (0..self.l_otp).map(|_| vec![BinExt::ZERO; rw]).collect();
        for (s, &sw) in slot_w.iter().enumerate() {
            if sw != BinExt::ZERO {
                w_otp_rows[s / usable][pad_words + (s % usable)] ^= gamma_unif_sq * sw;
            }
        }
        let mut cur_sig = gamma_unif;
        for l in 0..5 {
            let s = off_sigma + l;
            w_otp_rows[s / usable][pad_words + (s % usable)] ^= cur_sig;
            cur_sig = cur_sig.mul_y();
        }

        // Run `m`-round `(W_sc_0, W_sc_1)`-masked dual-monomial weight-unification sumcheck.
        let mut unif_sumcheck = Vec::with_capacity(m);
        let mut r_eval = Vec::with_capacity(m);
        let mut p_data_cur = p_data.clone();
        let mut p_otp_ext: Vec<Vec<BinExt>> = Vec::new();
        let mut m_sc0_cur = self.m_sc_0.clone();
        let mut m_sc1_cur = self.m_sc_1.clone();

        for round in 0..m {
            let mut msg = dual_pair_msg(&p_data_cur, &w_data_cur);
            if round == 0 {
                for j in 0..self.l_otp {
                    let m_j = dual_pair_msg_gf64(&self.blind_coeffs[j], &w_otp_rows[j]);
                    msg[0] ^= m_j[0];
                    msg[1] ^= m_j[1];
                }
            } else {
                for j in 0..self.l_otp {
                    let m_j = dual_pair_msg(&p_otp_ext[j], &w_otp_rows[j]);
                    msg[0] ^= m_j[0];
                    msg[1] ^= m_j[1];
                }
            }
            let m0 = dual_pair_msg(&m_sc0_cur, &w_sc_0);
            let m1 = dual_pair_msg(&m_sc1_cur, &w_sc_1);
            msg[0] ^= m0[0] ^ m1[0];
            msg[1] ^= m0[1] ^ m1[1];

            unif_sumcheck.push(msg);
            let r = sumcheck_challenge(t, &mut unif_claim, msg);
            r_eval.push(r);

            p_data_cur = fold_poly_monomial(&p_data_cur, r);
            w_data_cur = fold_weight_dual(&w_data_cur, r);
            if round == 0 {
                p_otp_ext = (0..self.l_otp)
                    .map(|j| fold_poly_monomial_gf64(&self.blind_coeffs[j], r))
                    .collect();
            } else {
                for p_j in &mut p_otp_ext {
                    *p_j = fold_poly_monomial(p_j, r);
                }
            }
            for w_j in &mut w_otp_rows {
                *w_j = fold_weight_dual(w_j, r);
            }
            m_sc0_cur = fold_poly_monomial(&m_sc0_cur, r);
            w_sc_0 = fold_weight_dual(&w_sc_0, r);
            m_sc1_cur = fold_poly_monomial(&m_sc1_cur, r);
            w_sc_1 = fold_weight_dual(&w_sc_1, r);
        }

        let alpha_data = w_data_cur[0];
        let alpha_otp: Vec<BinExt> = w_otp_rows.iter().map(|w| w[0]).collect();
        let alpha_sc1 = w_sc_1[0];
        debug_assert_eq!(w_sc_0[0], BinExt::ONE);

        // Diamond Construction 4.1 virtual combination on `P_comb` + `M_stage1` at `r_eval`.
        let w_stage1 = monomial_weights(&r_eval);
        let m_stage1_eval = dot(&self.m_stage1, &w_stage1);
        t.absorb_ext(b"prfpcs/m_st1", &[m_stage1_eval]);
        let beta_stage1 = t.challenge_ext();

        let mut p_stage1 = vec![BinExt::ZERO; rw];
        for c in 0..rw {
            let mut comb = (alpha_data * p_data[c]) ^ self.m_sc_0[c] ^ (alpha_sc1 * self.m_sc_1[c]);
            for (j, &ao) in alpha_otp.iter().enumerate() {
                if ao != BinExt::ZERO {
                    comb ^= ao.mul_gf64(self.blind_coeffs[j][c]);
                }
            }
            p_stage1[c] = (beta_stage1 * comb) ^ self.m_stage1[c];
        }
        let stage1_claim = (beta_stage1 * unif_claim) ^ m_stage1_eval;

        let (mut proof, coins) = finish_stage1_from_folded(
            plan,
            eta,
            alpha,
            lane_evals,
            stage0_sumcheck,
            r_row,
            stage1_claim,
            p_stage1,
            w_stage1,
            emit_stage0_fiber,
            open_stage0_siblings,
            t,
        )?;

        let mut blind_base_fibers = Vec::with_capacity(coins.queries.len() * self.l_blind);
        for &q in &coins.queries {
            blind_base_fibers.extend_from_slice(&self.blind_fibers[q * self.l_blind..(q + 1) * self.l_blind]);
        }
        let blind_siblings = self.blind_tree.open(&coins.queries);
        proof.zk_blind = Some(PrefixZkBlind {
            blind_root: self.blind_root,
            u_trace: self.u_trace,
            a_trace: self.a_trace,
            c_data_masked,
            sc_mask_sum,
            unif_sumcheck,
            m_stage1_eval,
            blind_opening: TreeOpening {
                base_fibers: blind_base_fibers,
                ext_fibers: Vec::new(),
                siblings: blind_siblings,
            },
        });
        Ok((proof, coins))
    }
}

#[allow(clippy::too_many_arguments)]
fn open_prefix_hiding_core(
    plan: &PrefixBinPcs,
    row_coeffs: &[Vec<GF2_64>],
    emit_stage0_fiber: impl FnMut(usize, &mut Vec<GF2_64>),
    open_stage0_siblings: impl FnOnce(&[usize]) -> Vec<BinDigest>,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    tape: &mut dyn FnMut() -> u64,
    t: &mut BinTranscript,
) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
    let m = plan.row_word_vars();

    let mut blind = HidingBlindProver::sample(plan, claims.len(), tape);

    let mut lane_evals = Vec::with_capacity(claims.len());
    for (i, (z, _)) in claims.iter().enumerate() {
        let mut s_vec = prefix_lane_evals(plan, row_coeffs, &z[6..6 + m], &z[6 + m..]);
        let mask = blind.lane_mask(i);
        for (dst, &m_u) in s_vec.iter_mut().zip(&mask) {
            *dst ^= m_u;
        }
        lane_evals.push(s_vec);
    }
    blind.absorb_blinded_lanes(claims, &lane_evals, t);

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
    let mut sigma = ring_sigma(&combined_s, &pows);
    if let Some(wc) = words {
        sigma ^= cur_eta * wc.value;
    }

    let w_rows = build_stage0_weights(plan, claims, &eta_pows, &phi, words.map(|wc| (wc, cur_eta)));
    let (stage0_sumcheck, r_row, claim, p_data, w_data) =
        prove_stage0(plan, row_coeffs, w_rows, sigma, |round, prior| blind.stage0_round_mask(round, prior), t);

    blind.finish_stage1(
        plan,
        eta,
        alpha,
        &eta_pows,
        &pows,
        lane_evals,
        stage0_sumcheck,
        r_row,
        claim,
        p_data,
        w_data,
        emit_stage0_fiber,
        open_stage0_siblings,
        t,
    )
}

fn verify_prefix_hiding_core(
    plan: &PrefixBinPcs,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    proof: &PrefixBinPcsProof,
    blind: &PrefixZkBlind,
    t: &mut BinTranscript,
    verify_stage0: impl FnOnce(&[usize], &[BinExt], &TreeOpening) -> Result<Vec<BinExt>, BinPcsError>,
) -> Result<(), BinPcsError> {
    let params = &plan.params;
    let f0 = plan.f0();
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let pad_words = 1usize << plan.pad_bits;
    if pad_words >= rw {
        return Err(BinPcsError::Shape);
    }
    let usable = rw - pad_words;
    let tail_schedule = &params.fold_schedule[1..];
    let col_folds = m - params.final_vars;
    let k_claims = claims.len();

    if blind.u_trace.len() != 320 * k_claims || blind.unif_sumcheck.len() != m {
        return Err(BinPcsError::Shape);
    }
    if blind.u_trace.iter().any(|&u| crate::trace192::trace64(u)) {
        return Err(BinPcsError::RingSwitch);
    }

    let otp_words = 640 * k_claims + 10 * f0 + 15;
    let l_otp = otp_words.div_ceil(usable).max(1);
    let l_blind = l_otp + 15;

    t.absorb_digest(b"prfpcs/blind_root", &blind.blind_root);
    let mut thetas = Vec::with_capacity(k_claims);
    let mut delta_vs = Vec::with_capacity(k_claims);
    for (s_hat, (z, expected)) in proof.lane_evals.iter().zip(claims) {
        t.absorb_ext(b"prfpcs/lanes", s_hat);
        let eq_lo = eq_table(&z[..6]);
        let got = s_hat.iter().zip(&eq_lo).fold(BinExt::ZERO, |acc, (&su, &eu)| acc ^ (su * eu));
        delta_vs.push(*expected ^ got);
        thetas.push(build_lane_trace_matrix(&eq_lo));
    }
    let u_words: Vec<u64> = blind.u_trace.iter().map(|u| u.0).collect();
    t.absorb_words(b"prfpcs/u_trace", &u_words);
    let deltas: Vec<BinExt> = (0..320 * k_claims).map(|_| t.challenge_ext()).collect();
    t.absorb_ext(b"prfpcs/a_trace", &[blind.a_trace]);

    let eta = t.challenge_ext();
    let alpha = t.challenge_ext();
    let pows = powers_alpha(alpha);
    let mut eta_pows = Vec::with_capacity(k_claims);
    let mut cur_eta = BinExt::ONE;
    for _ in 0..k_claims {
        eta_pows.push(cur_eta);
        cur_eta *= eta;
    }
    let mut combined_s = [BinExt::ZERO; 64];
    for (s, &ep) in proof.lane_evals.iter().zip(&eta_pows) {
        for u in 0..64 {
            combined_s[u] ^= ep * s[u];
        }
    }
    let mut sigma = ring_sigma(&combined_s, &pows);
    if let Some(wc) = words {
        sigma ^= cur_eta * wc.value;
    }

    let mut masked_claim = sigma;
    let mut r_row = Vec::with_capacity(f0);
    for &msg in &proof.stage0_sumcheck {
        r_row.push(sumcheck_challenge(t, &mut masked_claim, msg));
    }

    if plan.direct() && !direct_row_rank(&r_row) {
        return Err(BinPcsError::Refused);
    }
    t.absorb_ext(b"prfpcs/c_data", &[blind.c_data_masked]);
    let gamma_otp = t.challenge_ext();
    let (slot_w, target_otp, off_sigma) = build_otp_slot_weights_and_targets(
        plan.direct(),
        k_claims,
        f0,
        &thetas,
        &delta_vs,
        &blind.u_trace,
        &deltas,
        blind.a_trace,
        &eta_pows,
        &pows,
        &r_row,
        masked_claim,
        blind.c_data_masked,
        gamma_otp,
    );

    t.absorb_ext(b"prfpcs/sc_mask", &[blind.sc_mask_sum]);
    let gamma_unif = t.challenge_ext();
    let gamma_unif_sq = gamma_unif.square();
    let mut unif_claim = (gamma_unif * blind.c_data_masked) ^ (gamma_unif_sq * target_otp) ^ blind.sc_mask_sum;
    let mut r_eval = Vec::with_capacity(m);
    for &msg in &blind.unif_sumcheck {
        r_eval.push(sumcheck_challenge(t, &mut unif_claim, msg));
    }

    t.absorb_ext(b"prfpcs/m_st1", &[blind.m_stage1_eval]);
    let beta_stage1 = t.challenge_ext();
    let mut claim = (beta_stage1 * unif_claim) ^ blind.m_stage1_eval;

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

    // Final Stage-1 BaseFold check: `claim == final_mle * prod_{s < m} (1 ^ r_eval[s] ^ r_col[s])`.
    let low = 1usize << params.final_vars;
    let mut final_hyp = proof.final_coeffs[..low].to_vec();
    hypercube_monomial_transform(&mut final_hyp);
    let final_mle = crate::poly::mle_eval(&final_hyp, &r_col[col_folds..]);
    let w_stage1_eval = r_eval
        .iter()
        .zip(&r_col)
        .fold(BinExt::ONE, |acc, (&re, &rc)| acc * (BinExt::ONE ^ re ^ rc));
    if claim != final_mle * w_stage1_eval {
        return Err(BinPcsError::Sumcheck);
    }

    // Verify pre-query PoW grinding.
    if params.pow_bits == 0 && proof.pow_nonce != 0 {
        return Err(BinPcsError::Shape);
    }
    t.absorb_word(b"prfpcs/pow", proof.pow_nonce);
    let w_pow = t.draw_word();
    if params.pow_bits > 0 && (w_pow & ((1u64 << params.pow_bits) - 1)) != 0 {
        return Err(BinPcsError::Pow);
    }

    // Query phase on `0..2^{d_row}`: verify BOTH `tree0` (`verify_stage0`) and `blind_root`.
    let d_row = plan.row_code_bits();
    let mut queries = draw_queries(params.queries, d_row, t);
    queries.sort_unstable();
    queries.dedup();

    let eq_row_full = eq_table(&r_row);
    let eq_active: Vec<BinExt> = plan.active_rows.iter().map(|&u| eq_row_full[u]).collect();
    let data_folds = verify_stage0(&queries, &eq_active, &proof.openings[0])?;

    if blind.blind_opening.base_fibers.len() != queries.len() * l_blind
        || !blind.blind_opening.ext_fibers.is_empty()
    {
        return Err(BinPcsError::Shape);
    }
    MerkleOpeningCheck {
        params,
        tree_id: TREE_PREFIX_BLIND,
        height: d_row,
        positions: &queries,
        width: l_blind,
        siblings: &blind.blind_opening.siblings,
        root: blind.blind_root,
    }
    .verify_gf64(&blind.blind_opening.base_fibers)?;

    // Evaluate `(alpha_data, alpha_otp[0..l_otp], alpha_sc1)` at `(r_eval, r_row)` to form virtual Stage-1 folds!
    let mut r_eval_full = Vec::with_capacity(params.word_vars);
    r_eval_full.extend_from_slice(&r_eval);
    r_eval_full.extend_from_slice(&r_row);
    let frob = RingFrobCoeffs::new(&pows);
    let mut w_data_at_reval = frob.eval_sum(
        &r_eval_full,
        claims.iter().zip(&eta_pows).map(|((z, _), &ep)| (&z[6..], ep)),
    );
    if let Some(wc) = words {
        w_data_at_reval ^= cur_eta * wc.mle(&r_eval_full);
    }
    let alpha_data = gamma_unif * w_data_at_reval;

    let mut w_otp_rows: Vec<Vec<BinExt>> = (0..l_otp).map(|_| vec![BinExt::ZERO; rw]).collect();
    for (s, &sw) in slot_w.iter().enumerate() {
        if sw != BinExt::ZERO {
            w_otp_rows[s / usable][pad_words + (s % usable)] ^= gamma_unif_sq * sw;
        }
    }
    let mut cur_sig = gamma_unif;
    for l in 0..5 {
        let s = off_sigma + l;
        w_otp_rows[s / usable][pad_words + (s % usable)] ^= cur_sig;
        cur_sig = cur_sig.mul_y();
    }
    let alpha_otp: Vec<BinExt> = w_otp_rows.iter().map(|w| dual_fold_eval(w, &r_eval)).collect();
    let alpha_sc1 = r_eval.iter().fold(BinExt::ZERO, |acc, &re| acc ^ (BinExt::ONE ^ re));

    let pack5 = |s: &[GF2_64]| BinExt([s[0], s[1], s[2], s[3], s[4]]);
    let folds: Vec<BinExt> = data_folds
        .iter()
        .zip(blind.blind_opening.base_fibers.chunks_exact(l_blind))
        .map(|(&df, bf)| {
            let mut comb = (alpha_data * df)
                ^ pack5(&bf[l_otp..l_otp + 5])
                ^ (alpha_sc1 * pack5(&bf[l_otp + 5..l_otp + 10]));
            for (j, &ao) in alpha_otp.iter().enumerate() {
                if ao != BinExt::ZERO {
                    comb ^= ao.mul_gf64(bf[j]);
                }
            }
            (beta_stage1 * comb) ^ pack5(&bf[l_otp + 10..l_otp + 15])
        })
        .collect();

    verify_prefix_tail(plan, proof, queries, folds, &fold_challenges)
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
        }.verify_gf64(&trace_fibers)?;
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
    fn stage0_matches_dense_scalar_rounds() {
        let mut rng = SplitMix64::new(7341);
        let mut plan = PrefixBinPcs::for_target(16, 4, BinTarget::Classical128).unwrap();
        // Include both lone sides, dead pairs and a dense pair.
        plan.active_rows = vec![0, 1, 4, 11];
        let width = plan.row_words();
        let coeffs: Vec<Vec<_>> = plan.active_rows.iter()
            .map(|_| (0..width).map(|_| GF2_64(rng.next_u64())).collect()).collect();
        let mut w: Vec<Vec<_>> = (0..plan.total_rows())
            .map(|_| (0..width).map(|_| rand_ext(&mut rng)).collect()).collect();
        let mut p = vec![vec![BinExt::ZERO; width]; plan.total_rows()];
        for (&u, row) in plan.active_rows.iter().zip(&coeffs) {
            for (dst, &x) in p[u].iter_mut().zip(row) {
                *dst = BinExt::from_gf64(x);
            }
        }
        let masks: Vec<_> = (0..plan.f0()).map(|_| [rand_ext(&mut rng), rand_ext(&mut rng)]).collect();
        let mut claim = rand_ext(&mut rng);
        let mut tp = BinTranscript::new(b"stage0");
        let mut tv = BinTranscript::new(b"stage0");
        let (messages, draws, end, a, b) = prove_stage0(&plan, &coeffs, w.clone(), claim, |i, _| masks[i], &mut tp);
        for (round, mut msg) in masks.into_iter().enumerate() {
            for (ps, ws) in p.chunks_exact(2).zip(w.chunks_exact(2)) {
                for i in 0..width {
                    msg[0] ^= ps[0][i] * ws[0][i];
                    msg[1] ^= (ps[0][i] ^ ps[1][i]) * (ws[0][i] ^ ws[1][i]);
                }
            }
            assert_eq!(messages[round], msg);
            let r = sumcheck_challenge(&mut tv, &mut claim, msg);
            assert_eq!(r, draws[round]);
            for rows in [&mut p, &mut w] {
                *rows = rows.chunks_exact(2).map(|pair| {
                    (0..width).map(|i| pair[0][i] ^ r * (pair[0][i] ^ pair[1][i])).collect()
                }).collect();
            }
        }
        assert_eq!((a, b, end), (p.remove(0), w.remove(0), claim));
        assert_eq!(tp.challenge_ext(), tv.challenge_ext());
    }

    #[test]
    fn batched_prefix_lanes_match_individual_live_rows() {
        let mut rng = SplitMix64::new(0x5052_4546);
        let plan = PrefixBinPcs::for_target(16, 11, BinTarget::Qrom128).unwrap();
        let rows: Vec<Vec<_>> = (0..plan.active_row_count())
            .map(|_| (0..plan.row_words()).map(|_| GF2_64(rng.next_u64())).collect())
            .collect();
        let z_col: Vec<_> = (0..plan.row_word_vars()).map(|_| rand_ext(&mut rng)).collect();
        let mono = StreamingEq::new_monomial(&z_col);
        let mut z_row: Vec<_> = (0..plan.params.fold_schedule[0]).map(|_| rand_ext(&mut rng)).collect();
        for fixed in 0..=z_row.len() {
            if fixed > 0 {
                z_row[fixed - 1] = BinExt::ONE;
            }
            let eq = eq_table(&z_row);
            let mut expected = [BinExt::ZERO; 64];
            for (&u, row) in plan.active_rows.iter().zip(&rows) {
                let lanes = lane_evals_by(row.len(), 1, |i| row[i].0, &mono);
                mul_add_slice(eq[u], &lanes[0], &mut expected);
            }
            assert_eq!(prefix_lane_evals(&plan, &rows, &z_col, &z_row), expected);
        }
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
        assert!(proof.zk_blind.is_some());
        verify_prefix(&plan, &comm, &claims, &proof, &mut BinTranscript::new(b"prf-hide")).unwrap();

        // Also verify straightline hiding with an explicit pad tape and a valid data-word `WordClaim`.
        let valid_data_idx = plan.data_rows()[0] * rw + pad_words + 3;
        let wc_w = rand_ext(&mut rng);
        let valid_wc = WordClaim {
            terms: vec![(valid_data_idx, wc_w)],
            value: wc_w.mul_gf64(GF2_64(full_words[valid_data_idx])),
        };
        let mut tape_rng = SplitMix64::new(0x5441_5045_0001);
        let (proof_wc, _) = open_prefix_hiding_with_tape(
            &state,
            &claims,
            Some(&valid_wc),
            || tape_rng.next_u64(),
            &mut BinTranscript::new(b"prf-hide-wc"),
        )
        .unwrap();
        verify_prefix_with_words(
            &plan,
            &comm,
            &claims,
            Some(&valid_wc),
            &proof_wc,
            &mut BinTranscript::new(b"prf-hide-wc"),
        )
        .unwrap();

        // Negative teeth: stripping `zk_blind`, trace-1 `u_trace`, or corrupting `blind_opening` rejected!
        let mut stripped = proof.clone();
        stripped.zk_blind = None;
        assert_eq!(
            verify_prefix(&plan, &comm, &claims, &stripped, &mut BinTranscript::new(b"prf-hide")),
            Err(BinPcsError::Shape)
        );
        let mut bad_trace = proof.clone();
        bad_trace.zk_blind.as_mut().unwrap().u_trace[0] ^= TRACE_ONE_GF64;
        assert_eq!(
            verify_prefix(&plan, &comm, &claims, &bad_trace, &mut BinTranscript::new(b"prf-hide")),
            Err(BinPcsError::RingSwitch)
        );
        let mut bad_blind_fiber = proof.clone();
        bad_blind_fiber.zk_blind.as_mut().unwrap().blind_opening.base_fibers[0] ^= GF2_64::ONE;
        assert_eq!(
            verify_prefix(&plan, &comm, &claims, &bad_blind_fiber, &mut BinTranscript::new(b"prf-hide")),
            Err(BinPcsError::Merkle { tree: TREE_PREFIX_BLIND as usize })
        );

        // WordClaim reading a uniform word MUST be rejected!
        let bad_idx = plan.uniform_row_indices()[0] * rw;
        let bad_wc = WordClaim { terms: vec![(bad_idx, BinExt::ONE)], value: BinExt::ZERO };
        assert_eq!(
            verify_prefix_with_words(&plan, &comm, &claims, Some(&bad_wc), &proof, &mut BinTranscript::new(b"prf-hide")),
            Err(BinPcsError::Claims)
        );
    }

    /// Multi-claim (`claims.len() >= 2`) straightline hiding opening must apply the `F_2`-linear
    /// ring-switching map `phi(eta^i * basis(k))` (not `eta^i * pows[k]`) for every claim `i >= 1`,
    /// and reject tampering on any claim, blinded lane, or trace word (`#tooth`).
    #[test]
    fn prefix_hiding_multi_claim_ring_switch_roundtrip_and_tamper_tooth() {
        let mut rng = SplitMix64::new(0x5041_444D_554C_5449);
        let params = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
        let plan = PrefixBinPcs::new_hiding(params, 10, 16).unwrap();
        let rw = plan.row_words();
        let pad_words = 1usize << plan.pad_bits();
        let data_words: Vec<u64> = (0..10 * rw).map(|_| rng.next_u64()).collect();
        let mut seed_rng = SplitMix64::new(0xCAFE_5EED_1234);
        let mut drawn_uniform = Vec::new();
        let (comm, state) = commit_prefix_hiding(&plan, &data_words, || {
            let v = seed_rng.next_u64();
            drawn_uniform.push(v);
            v
        })
        .unwrap();

        let mut full_words = vec![0u64; 1usize << plan.params().word_vars];
        let mut u_pos = 0usize;
        let mut data_cursor = 0usize;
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

        let claims: Vec<(Vec<BinExt>, BinExt)> = (0..3)
            .map(|_| {
                let z: Vec<BinExt> = (0..20).map(|_| rand_ext(&mut rng)).collect();
                let v = mle_eval_bits(&full_words, &z);
                (z, v)
            })
            .collect();
        let wc_idx = plan.data_rows()[2] * rw + pad_words + 5;
        let wc_weight = rand_ext(&mut rng);
        let wc = WordClaim {
            terms: vec![(wc_idx, wc_weight)],
            value: wc_weight.mul_gf64(GF2_64(full_words[wc_idx])),
        };

        let (proof, _) = open_prefix_hiding(
            &state,
            &claims,
            Some(&wc),
            &mut BinTranscript::new(b"prf-hide-multi"),
        )
        .unwrap();
        verify_prefix_with_words(
            &plan,
            &comm,
            &claims,
            Some(&wc),
            &proof,
            &mut BinTranscript::new(b"prf-hide-multi"),
        )
        .unwrap();

        // Tampering any of the 3 claimed values, a higher-claim blinded lane, or a higher-claim trace word fails.
        for ci in 0..3 {
            let mut bad_claims = claims.clone();
            bad_claims[ci].1 ^= BinExt::ONE;
            assert!(
                verify_prefix_with_words(
                    &plan,
                    &comm,
                    &bad_claims,
                    Some(&wc),
                    &proof,
                    &mut BinTranscript::new(b"prf-hide-multi"),
                )
                .is_err()
            );
        }
        let mut bad_lane = proof.clone();
        bad_lane.lane_evals[2][7] ^= BinExt::ONE;
        assert!(
            verify_prefix_with_words(
                &plan,
                &comm,
                &claims,
                Some(&wc),
                &bad_lane,
                &mut BinTranscript::new(b"prf-hide-multi"),
            )
            .is_err()
        );
        let mut bad_utrace = proof;
        bad_utrace.zk_blind.as_mut().unwrap().u_trace[320 * 2 + 13] ^= TRACE_ONE_GF64;
        assert_eq!(
            verify_prefix_with_words(
                &plan,
                &comm,
                &claims,
                Some(&wc),
                &bad_utrace,
                &mut BinTranscript::new(b"prf-hide-multi"),
            ),
            Err(BinPcsError::RingSwitch)
        );
    }

    /// Low-degree novel-basis pad columns `[0..2^pad_bits)` in `HidingBlindProver`'s `blind_tree`
    /// have full row rank `|Q|` on all queried fiber positions, so opened `blind_opening` fibers
    /// leak zero linear combinations of `otp_slots` (`[2^pad_bits..2^m)`).
    #[test]
    fn prefix_hiding_blind_tree_otp_pads_have_full_rank_on_queried_fibers() {
        for (bits, target) in [(20usize, BinTarget::Classical128), (22, BinTarget::Qrom128)] {
            let params = BinPcsParams::for_target(bits, target).unwrap();
            let plan = PrefixBinPcs::new_hiding(params.clone(), 1, uniform::MIN_UNIFORM_ROWS_128).unwrap();
            let q = params.queries;
            let rw = plan.row_words();
            let pad_words = 1usize << plan.pad_bits();
            let d_row = plan.row_code_bits();
            let n = 1usize << d_row;
            let subs = plan.stage1_subspaces();
            let luts: Vec<[[GF2_64; 256]; 4]> = (0..plan.row_word_vars()).map(|s| subs.byte_luts(s)).collect();
            let cols: Vec<Vec<GF2_64>> = (0..pad_words)
                .map(|c| {
                    let mut row = vec![GF2_64::ZERO; rw];
                    row[c] = GF2_64::ONE;
                    let rev = bit_reversed_seq(&row);
                    additive_fft_row_seq(&rev, d_row, &luts)
                })
                .collect();

            let mut rng = SplitMix64::new(0x424C_4E44_524B_0000 ^ bits as u64);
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
                assert_eq!(rank_gf64(m), s.len(), "bits {bits}: blind_tree pad rank on {} queries", s.len());
            }
        }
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

        // A wrong path is reported under its own tree.
        let check = |p: &SplitPrefixBinPcsProof| verify_prefix_split(&plan, da_rows, &com, &claims, p, &mut BinTranscript::new(b"split-test"));
        let mut bad = proof.clone();
        bad.inner.openings[0].siblings[0][0] ^= 1;
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: 0 }));
        let mut bad = proof.clone();
        bad.trace_siblings[0][0] ^= 1;
        assert_eq!(check(&bad), Err(BinPcsError::Merkle { tree: TREE_SPLIT_TRACE as usize }));
    }

    /// A hiding plan has at least sixteen uniform rows, when it is made and when it is used.
    #[test]
    fn a_hiding_plan_below_the_uniform_row_floor_is_refused() {
        let params = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
        let floor = uniform::MIN_UNIFORM_ROWS_128;
        for j in 1..floor {
            assert_eq!(PrefixBinPcs::new_hiding(params.clone(), 10, j).unwrap_err(), BinPcsError::Size, "{j}");
        }
        let plan = PrefixBinPcs::new_hiding(params, 10, floor).unwrap();
        plan.validate().unwrap();
        // The same plan less one uniform row, consistent in every other field.
        let mut low = plan;
        low.uniform_rows -= 1;
        let dropped = low.uniform_row_indices.pop().unwrap();
        low.active_rows.retain(|&u| u != dropped);
        assert_eq!(low.validate(), Err(BinPcsError::Size));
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


    #[test]
    fn direct_prefix_char2_rounds_match_the_product_mask_and_rank() {
        use crate::zk_sumcheck::MaskedProver;
        use dsig_field::Field;
        let params = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
        let plan = PrefixBinPcs::new_direct_hiding(params, 10).unwrap();
        let mut rng = SplitMix64::new(0x5052_4644_4952);
        let blind = HidingBlindProver::sample(&plan, 1, &mut || rng.next_u64());
        let mask = blind.direct_mask.as_ref().unwrap();
        assert_eq!(mask.hypercube_sum(), BinExt::ZERO);
        let mut reference = MaskedProver::new(mask, BinExt::ONE);
        let mut prior = Vec::new();
        let mut delta = BinExt::ZERO;
        for k in 0..plan.f0() {
            let [a, b] = blind.stage0_round_mask(k, &prior);
            let eval = |x: BinExt| a ^ x * (delta ^ b ^ x * b);
            for (i, y) in reference.round_evals().into_iter().enumerate() {
                assert_eq!(eval(BinExt::domain_node(i as u64)), y);
            }
            let r = rand_ext(&mut rng);
            delta = eval(r);
            reference.bind(r);
            prior.push(r);
        }
        assert_eq!(delta, mask.value(&prior));
        assert!(direct_row_rank(&prior));
        assert!(!direct_row_rank(&[BinExt::ONE; 5]));
        prior[3] = BinExt::ZERO;
        assert!(!direct_row_rank(&prior));
        for f0 in [3, 4, 5, 6, 8, 10] {
            let r: Vec<_> = (0..f0).map(|_| rand_ext(&mut rng)).collect();
            let eq = eq_table(&r);
            let matrix = (0..5).map(|i| eq[eq.len() - 6..].iter().map(|w| w.0[i]).collect()).collect();
            assert_eq!(direct_row_rank(&r), rank_gf64(matrix) == 5);
        }
    }

    #[test]
    fn direct_prefix_six_rows_open_and_bind_lanes_rounds_and_mask_tree() {
        let mut rng = SplitMix64::new(0x5349_5852_4f57);
        let params = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
        let plan = PrefixBinPcs::new_direct_hiding(params.clone(), 10).unwrap();
        let old = PrefixBinPcs::new_hiding(params.clone(), 10, 16).unwrap();
        assert_eq!((plan.active_row_count(), old.active_row_count()), (16, 26));
        assert_ne!(plan.descriptor_words()[0], old.descriptor_words()[0]);
        assert!(PrefixBinPcs::new_hiding(params.clone(), 10, 6).is_err());
        assert!(PrefixBinPcs::new_direct_hiding(params, plan.total_rows() - 5).is_err());
        let data: Vec<_> = (0..plan.live_data_words()).map(|_| rng.next_u64()).collect();
        let (comm, st) = commit_prefix_hiding(&plan, &data, || rng.next_u64()).unwrap();
        let tx = || BinTranscript::new(b"direct-prefix");
        let z: Vec<_> = (0..plan.params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
        let claims = [(z.clone(), hiding_state_eval(&plan, &st, &z))];
        let i = 1 << plan.pad_bits();
        let wc = WordClaim { terms: vec![(i, BinExt::ONE)], value: BinExt::from_gf64(GF2_64(data[i])) };
        let mut tp = tx();
        let (proof, coins) = open_prefix_hiding_with_tape(&st, &claims, Some(&wc), || rng.next_u64(), &mut tp).unwrap();
        assert_eq!(proof.openings[0].base_fibers.len(), 16 * coins.queries.len());
        assert!(direct_row_rank(&coins.r_row));
        let check = |p: &PrefixBinPcsProof, t: &mut BinTranscript| verify_prefix_with_words(&plan, &comm, &claims, Some(&wc), p, t);
        let mut tv = tx();
        check(&proof, &mut tv).unwrap();
        assert_eq!(tp.challenge_ext(), tv.challenge_ext());
        assert!(verify_prefix_with_words(&old, &comm, &claims, Some(&wc), &proof, &mut tx()).is_err());
        for i in 0..5 {
            let mut bad = proof.clone();
            match i {
                0 => bad.lane_evals[0][0] ^= BinExt::ONE,
                1 => bad.stage0_sumcheck[1][1] ^= BinExt::ONE,
                2 => bad.zk_blind.as_mut().unwrap().blind_opening.base_fibers[0] ^= GF2_64::ONE,
                3 => bad.zk_blind.as_mut().unwrap().c_data_masked ^= BinExt::ONE,
                _ => bad.zk_blind = None,
            }
            assert!(check(&bad, &mut tx()).is_err(), "changed coordinate {i}");
        }
        let mut wrong = claims;
        wrong[0].1 ^= BinExt::ONE;
        assert!(verify_prefix_with_words(&plan, &comm, &wrong, Some(&wc), &proof, &mut tx()).is_err());
        let start = std::time::Instant::now();
        for _ in 0..1000 {
            assert!(direct_row_rank(std::hint::black_box(&coins.r_row)));
        }
        eprintln!("direct 5x6 rank incl. eq: {:?} per check on one thread", start.elapsed() / 1000);
    }

    fn hiding_state_eval(plan: &PrefixBinPcs, st: &PrefixProverState, z: &[BinExt]) -> BinExt {
        let m = plan.row_word_vars();
        let lanes = prefix_lane_evals(plan, st.row_coeffs(), &z[6..6 + m], &z[6 + m..]);
        let eq_lo = crate::poly::eq_table(&z[..6]);
        lanes.iter().zip(&eq_lo).fold(BinExt::ZERO, |acc, (&l, &e)| acc ^ (l * e))
    }

    /// **The key-word weights of equation 3 are `ring_sigma`'s.** `sigma` of the blinded lanes is
    /// `sigma` of the true lanes plus `ring_sigma` of the masks scaled by `eta^i`, and equation 3
    /// has to remove exactly that from the masked claim. On the key word `k` of claim `i` that
    /// is the weight `phi(eta^i * basis(k))`: `phi` is `F_2`-linear and not `BinExt`-linear, so
    /// `eta^i * alpha^k` is that weight for the first claim alone (the control).
    #[test]
    fn hiding_key_weights_remove_the_masks_from_sigma_for_one_two_and_three_claims() {
        let mut rng = SplitMix64::new(0x4F54_504B_5747);
        for k_claims in 1..=3usize {
            let (eta, alpha, gamma) = (rand_ext(&mut rng), rand_ext(&mut rng), rand_ext(&mut rng));
            let pows = powers_alpha(alpha);
            let mut eta_pows = vec![BinExt::ONE];
            for i in 1..k_claims {
                eta_pows.push(eta_pows[i - 1] * eta);
            }
            let keys: Vec<GF2_64> = (0..320 * k_claims).map(|_| GF2_64(rng.next_u64())).collect();
            let mut scaled_masks = [BinExt::ZERO; 64];
            for (i, &ep) in eta_pows.iter().enumerate() {
                let mask = lanes_from_key_words(&keys[320 * i..320 * (i + 1)]);
                for u in 0..64 {
                    scaled_masks[u] ^= ep * mask[u];
                }
            }
            let want = ring_sigma(&scaled_masks, &pows);

            // No row rounds and zero trace challenges: the key slots carry equation 3 alone,
            // at `gamma^2`.
            let thetas = vec![vec![[GF2_64::ZERO; 320]; 320]; k_claims];
            let (slot_w, _, _) = build_otp_slot_weights_and_targets(
                false,
                k_claims,
                0,
                &thetas,
                &vec![BinExt::ZERO; k_claims],
                &vec![GF2_64::ZERO; 320 * k_claims],
                &vec![BinExt::ZERO; 320 * k_claims],
                BinExt::ZERO,
                &eta_pows,
                &pows,
                &[],
                BinExt::ZERO,
                BinExt::ZERO,
                gamma,
            );
            let mut got = BinExt::ZERO;
            let mut scalar_weights = BinExt::ZERO;
            for i in 0..k_claims {
                for k in 0..320 {
                    let key = keys[320 * i + k];
                    got ^= slot_w[320 * i + k].mul_gf64(key);
                    scalar_weights ^= (eta_pows[i] * pows[k]).mul_gf64(key);
                }
            }
            assert_eq!(got, gamma.square() * want, "{k_claims} claims");
            assert_eq!(scalar_weights == want, k_claims == 1, "{k_claims} claims: the control");
        }
    }

    /// **One, two and three claims, one of them false.** The honest opening verifies. Then one
    /// claim is false of the committed table and true of a table that differs from it in one
    /// data bit, the other claims being true of both (their points have a zero at the one
    /// coordinate where the two tables differ). A prover that runs the whole opening on that other
    /// table, under the commitment's own stage-0 tree, satisfies the ring-switching equations
    /// and every sumcheck, and is refused where the opened stage-0 symbols meet the stage-1 word.
    #[test]
    fn prefix_hiding_one_false_claim_among_one_two_and_three_is_refused() {
        let params = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
        let plan = PrefixBinPcs::new_hiding(params, 10, uniform::MIN_UNIFORM_ROWS_128).unwrap();
        let (m, rw) = (plan.row_word_vars(), plan.row_words());
        let mut rng = SplitMix64::new(0x4641_4C53_4543_4C4D);
        let data: Vec<u64> = (0..10 * rw).map(|_| rng.next_u64()).collect();
        // The other table: one bit of the top column word of a data row.
        let mut other = data.clone();
        other[3 * rw + rw - 1] ^= 1 << 17;
        let commit = |words: &[u64]| {
            let mut pads = SplitMix64::new(0x5041_4453);
            commit_prefix_hiding(&plan, words, || pads.next_u64()).unwrap()
        };
        let (comm, state) = commit(&data);
        let (_, state_other) = commit(&other);
        let label = b"prf-hide-false";

        let mut cases = Vec::new();
        for k_claims in 1..=3usize {
            for bad in 0..k_claims {
                let points: Vec<Vec<BinExt>> = (0..k_claims)
                    .map(|i| {
                        let mut z: Vec<BinExt> = (0..20).map(|_| rand_ext(&mut rng)).collect();
                        if i != bad {
                            z[6 + m - 1] = BinExt::ZERO;
                        }
                        z
                    })
                    .collect();
                let claims_of = |st: &PrefixProverState| -> Vec<(Vec<BinExt>, BinExt)> {
                    points.iter().map(|z| (z.clone(), hiding_state_eval(&plan, st, z))).collect()
                };
                let (honest, lie) = (claims_of(&state), claims_of(&state_other));
                for i in 0..k_claims {
                    assert_eq!(lie[i].1 == honest[i].1, i != bad, "{k_claims} claims, false {bad}, claim {i}");
                }
                let (proof, _) =
                    open_prefix_hiding(&state, &honest, None, &mut BinTranscript::new(label)).unwrap();
                verify_prefix(&plan, &comm, &honest, &proof, &mut BinTranscript::new(label)).unwrap();
                assert!(
                    verify_prefix(&plan, &comm, &lie, &proof, &mut BinTranscript::new(label)).is_err(),
                    "{k_claims} claims, false {bad}: the honest proof under the false statement"
                );
                cases.push((k_claims, bad, lie));
            }
        }

        // The commitment's symbols and tree, the other table's coefficients.
        let mut forger = state;
        forger.row_coeffs = state_other.row_coeffs;
        for (k_claims, bad, lie) in cases {
            let (forged, _) =
                open_prefix_hiding(&forger, &lie, None, &mut BinTranscript::new(label)).unwrap();
            let refused = verify_prefix(&plan, &comm, &lie, &forged, &mut BinTranscript::new(label));
            assert!(
                matches!(refused, Err(BinPcsError::FinalPoly) | Err(BinPcsError::Merkle { .. })),
                "{k_claims} claims, false {bad}: {refused:?}"
            );
        }
    }
}

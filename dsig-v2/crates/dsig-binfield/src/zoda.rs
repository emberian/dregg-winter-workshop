//! Zero-Overhead Tensor `ZODA` (`ePrint 2025/034` & `2025/918` *The Accidental Computer*)
//! Fused With `BinPcs` over `(GF2_64, BinExt = GF(2^320), TurboSHAKE256)`.
//!
//! # Architecture & Cryptographic Soundness
//!
//! Any 2D state-diff or witness matrix `X~ in GF(2^64)^{n_r x n_c}` (`n_r = 2^{k_r}`, `n_c = 2^{k_c}`)
//! is encoded along columns by the Lin–Chung–Han additive Reed–Solomon code `G` (rate `2^{-R_r}`,
//! length `m_r = 2^{k_r + R_r}`, MDS distance `d_r = m_r - n_r + 1`) and along rows by `G'` (rate
//! `2^{-R_c}`, length `m_c = 2^{k_c + R_c}`, MDS distance `d_c = m_c - n_c + 1`) on the canonical
//! `BinPcs` coset domains:
//!
//! * `X_enc = G * X~` (`m_r x n_c`, committed row-wise into addressed 48-byte Merkle root `rt_x`),
//! * `Y_enc = X~ * G'^T` (`n_r x m_c`, committed column-wise into addressed 48-byte Merkle root `rt_y`),
//! * `Z = G * X~ * G'^T = X_enc * G'^T = G * Y_enc` (`m_r x m_c`, committed row-wise into `rt_z`).
//!
//! The complete commitment `ZodaCommitment = (rt_x, rt_y, rt_z)` is **`144` bytes** (`3 x 48 B`
//! addressed `BinDigest` roots with distinct tree IDs `TREE_ZODA_{X,Y,Z}`, zero pairings, zero
//! challenge dependency — safe to freeze at block-header construction before PoW or GKR!).
//!
//! # Zero-Overhead Multilinear GKR Fusion (*The Accidental Computer*, `2025/918` §4)
//!
//! Drawing ZODA's logarithmic-randomness check vectors as multilinear equality tensors
//! `g_r = eq_table(r_col) in GF(2^320)^{n_c}` and `g'_{r'} = eq_table(r_row) in GF(2^320)^{n_r}`
//! yields partial evaluations `y_r = X~ * g_r` and `w_{r'} = X~^T * g'_{r'}`. Any verifier checking:
//!
//! 1. Merkle membership of sampled rows `X_{enc, S}` under `rt_x` and their re-encodings
//!    `Z_S = X_{enc, S} * G'^T` under `rt_z`,
//! 2. Merkle membership of sampled columns `Y_{enc, S'}` under `rt_y` and cross-intersection
//!    agreement `(G * Y_{enc, S'})_S = Z_{S, S'}`,
//! 3. Column-code consistency `X_{enc, S} * g_r = (G * y_r)_S`,
//! 4. Row-code consistency `(Y_{enc, S'})^T * g'_{r'} = (G' * w_{r'})_{S'}`, and
//! 5. Bilinear consistency `g'_{r'}^T y_r = w_{r'}^T g_r`,
//!
//! directly obtains the authenticated multilinear evaluation
//! `X~(r_row, r_col) = mle_eval_gf64(flat_row_major(X~), [r_col || r_row]) in GF(2^320)` with
//! zero duplicate `BinPcs` commitment!
//!
//! # Security-Tier Discipline (DAS vs Inductive IVC)
//!
//! * [`ZodaSecurityTarget::Das80`] / [`ZodaSecurityTarget::Das128`] provide light-client
//!   withholding detection (`<= 2^-80` / `<= 2^-128` classical). Ephemeral `2^-80` DAS MUST NOT
//!   alone carry `128`-bit post-quantum recursive IVC soundness once shards are pruned.
//! * [`ZodaSecurityTarget::Qrom128`] sizes row/column proximity samples (with optional `[HKKTW26]`
//!   pre-query PoW grinding) to satisfy the full `t = 2^64` multi-round QROM envelope (`>= 128`
//!   QROM bits via [`crate::accounting::qrom_bits`]) so an algebraic verifier gets unconditional
//!   128-bit post-quantum inductive soundness even after shards are pruned. Alternatively, callers
//!   may use split-commitment [`crate::pcs_prefix::commit_prefix_split`] to freeze a Stage-0 DA
//!   tree early and fold it with the execution trace in one shared `Qrom128` `BinPcs` opening.

use dsig_field::par;

use crate::accounting;
use crate::ext::{BinExt, dot, dot_gf64};
use crate::gf64::GF2_64;
use crate::merkle::{
    BIN_DIGEST_BYTES, BinDigest, BinMerkleTree, bin_root_from_opening, hash_leaf_gf64,
    tree_of_gf64_fibers,
};
use crate::pcs::{Subspaces, additive_fft_luts, bit_reversed};
use crate::poly::{eq_table, mobius_gf64};
use crate::transcript::BinTranscript;

/// Serialized size of [`ZodaCommitment`]: three 48-byte addressed `BinDigest` roots (`144 B`).
pub const ZODA_COMMITMENT_BYTES: usize = 3 * BIN_DIGEST_BYTES;

/// Domain-separated tree IDs for addressed 48-byte `BinMerkleTree` commitments (distinct from
/// `BinPcs` stage IDs `0..64`).
pub const TREE_ZODA_X: u64 = 0xD0;
pub const TREE_ZODA_Y: u64 = 0xD1;
pub const TREE_ZODA_Z: u64 = 0xD2;

const DESCRIPTOR_VERSION: u64 = u64::from_le_bytes(*b"tzoda/01");

/// Security regime for Tensor ZODA sampling & tensor proximity testing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZodaSecurityTarget {
    /// Ephemeral light-client Data Availability Sampling: `<= 2^-80` withholding/corrupted-encoding
    /// error (classical). Suitable for transient network DAS; not sufficient alone for `Qrom128`
    /// recursive IVC after shard pruning.
    Das80,
    /// High-assurance classical DAS & tensor proximity: `<= 2^-128` error.
    Das128,
    /// Full post-quantum `t = 2^64` QROM inductive soundness (`>= 128` QROM bits via `[CDHZ25]`),
    /// suitable for standalone in-circuit / recursive verification after shard pruning.
    Qrom128,
}

impl ZodaSecurityTarget {
    pub const fn tag(self) -> u64 {
        match self {
            ZodaSecurityTarget::Das80 => 0,
            ZodaSecurityTarget::Das128 => 1,
            ZodaSecurityTarget::Qrom128 => 2,
        }
    }
}

/// Proximity radius bound for the logarithmic-randomness subspace distance check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZodaRadiusMode {
    /// Unconditional general-code bound `q = floor((d - 1) / 3)` (`3q < d`, `[DP24b, AER24, 2025/918]`).
    GeneralCodeThird,
    /// Reed–Solomon unique-decoding bound `q = floor((d - 1) / 2)` (`2q < d`, `[DG24]`).
    ReedSolomonHalf,
}

impl ZodaRadiusMode {
    pub const fn tag(self) -> u64 {
        match self {
            ZodaRadiusMode::GeneralCodeThird => 0,
            ZodaRadiusMode::ReedSolomonHalf => 1,
        }
    }

    pub const fn radius_for_distance(self, d: usize) -> usize {
        match self {
            ZodaRadiusMode::GeneralCodeThird => d.saturating_sub(1) / 3,
            ZodaRadiusMode::ReedSolomonHalf => d.saturating_sub(1) / 2,
        }
    }
}

/// Parameters of a Tensor ZODA commitment and sampling/fusion verifier over `GF(2^64) subset GF(2^320)`.
#[derive(Clone, Debug, PartialEq)]
pub struct TensorZodaPlan {
    /// `log2` of data rows `n_r = 2^{row_vars}`.
    pub row_vars: usize,
    /// `log2` of data columns `n_c = 2^{col_vars}`.
    pub col_vars: usize,
    /// Column-code `log2(1 / rho_r)` (`m_r = 2^{row_vars + log_inv_rate_r}`).
    pub log_inv_rate_r: usize,
    /// Row-code `log2(1 / rho_c)` (`m_c = 2^{col_vars + log_inv_rate_c}`).
    pub log_inv_rate_c: usize,
    pub target: ZodaSecurityTarget,
    pub radius_mode: ZodaRadiusMode,
    /// Pre-query `[HKKTW26]` PoW grinding bits (`0..=32`, credited at `pow_bits / 2` under `Qrom128`).
    pub pow_bits: u32,
    /// Number of row samples `|S|` drawn with replacement from `0..m_r`.
    pub sample_rows: usize,
    /// Number of column samples `|S'|` drawn with replacement from `0..m_c`.
    pub sample_cols: usize,
    /// Certified soundness level in bits (classical for `Das80`/`Das128`; QROM for `Qrom128`).
    pub soundness_bits: f64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZodaError {
    Params,
    DataLength,
    PointLength,
    Shape,
    Pow,
    MerkleX,
    MerkleY,
    MerkleZ,
    IntersectionMismatch,
    ColumnCodeConsistency,
    RowCodeConsistency,
    BilinearConsistency,
    InsufficientShares,
    DuplicateIndex,
    IndexOutOfRange,
}

impl TensorZodaPlan {
    /// Construct a conservative Tensor ZODA plan (`GeneralCodeThird` `q < d/3`, `pow_bits = 0`).
    pub fn new(
        row_vars: usize,
        col_vars: usize,
        log_inv_rate_r: usize,
        log_inv_rate_c: usize,
        target: ZodaSecurityTarget,
    ) -> Result<Self, ZodaError> {
        Self::with_options(
            row_vars,
            col_vars,
            log_inv_rate_r,
            log_inv_rate_c,
            target,
            ZodaRadiusMode::GeneralCodeThird,
            0,
        )
    }

    /// Construct a Tensor ZODA plan for a flat packed word table of `2^word_vars` `GF2_64` words,
    /// splitting dimensions near-square (`row_vars = word_vars / 2`, `col_vars = word_vars - row_vars`).
    pub fn for_word_table(
        word_vars: usize,
        log_inv_rate: usize,
        target: ZodaSecurityTarget,
    ) -> Result<Self, ZodaError> {
        if word_vars < 2 {
            return Err(ZodaError::Params);
        }
        let row_vars = word_vars / 2;
        let col_vars = word_vars - row_vars;
        Self::new(row_vars, col_vars, log_inv_rate, log_inv_rate, target)
    }

    /// Construct a Tensor ZODA plan with explicit radius mode and optional PoW grinding.
    pub fn with_options(
        row_vars: usize,
        col_vars: usize,
        log_inv_rate_r: usize,
        log_inv_rate_c: usize,
        target: ZodaSecurityTarget,
        radius_mode: ZodaRadiusMode,
        pow_bits: u32,
    ) -> Result<Self, ZodaError> {
        if !(1..=20).contains(&row_vars)
            || !(1..=20).contains(&col_vars)
            || !(1..=4).contains(&log_inv_rate_r)
            || !(1..=4).contains(&log_inv_rate_c)
            || row_vars + log_inv_rate_r >= 64
            || col_vars + log_inv_rate_c >= 64
            || pow_bits > 32
        {
            return Err(ZodaError::Params);
        }
        let n_r = 1usize << row_vars;
        let n_c = 1usize << col_vars;
        let m_r = 1usize << (row_vars + log_inv_rate_r);
        let m_c = 1usize << (col_vars + log_inv_rate_c);
        let d_r = m_r - n_r + 1;
        let d_c = m_c - n_c + 1;
        let q_r = radius_mode.radius_for_distance(d_r);
        let q_c = radius_mode.radius_for_distance(d_c);
        if q_r == 0 || q_c == 0 {
            return Err(ZodaError::Params);
        }

        // Field error term over `GF(2^320)`:
        // `(k_c * (q_r + 1) + k_r * (q_c + 1) + k_r + k_c) / 2^320`.
        let field_num = (col_vars as f64) * ((q_r + 1) as f64)
            + (row_vars as f64) * ((q_c + 1) as f64)
            + (row_vars + col_vars) as f64;
        let field_err_log2 = field_num.log2() - 320.0; // ~ -295 bits

        // Required RBR bits per side (leaving >1.5 bits of union-bound margin across row + col + field).
        let challenge_rounds = 3usize + usize::from(pow_bits > 0);
        let target_total_rbr = match target {
            ZodaSecurityTarget::Das80 => 80.0,
            ZodaSecurityTarget::Das128 => 128.0,
            ZodaSecurityTarget::Qrom128 => {
                // Find minimum `rbr` such that `accounting::qrom_bits(rbr, challenge_rounds, 64.0, 384.0) >= 128.0`.
                let mut rbr = 256.0f64;
                while accounting::qrom_bits(rbr, challenge_rounds, 64.0, 384.0) < 128.0 {
                    rbr += 0.25;
                }
                rbr
            }
        };
        let pow_credit = match target {
            ZodaSecurityTarget::Qrom128 => (pow_bits / 2) as f64,
            _ => pow_bits as f64,
        };
        // Need `p_row + p_col + p_field <= 2^{-(target_total_rbr - pow_credit)}`.
        let need_sample_rbr = (target_total_rbr - pow_credit).max(1.0) + 1.05;
        let bits_per_row_sample = -(1.0 - (q_r as f64) / (m_r as f64)).log2();
        let bits_per_col_sample = -(1.0 - (q_c as f64) / (m_c as f64)).log2();

        let mut sample_rows = (need_sample_rbr / bits_per_row_sample).ceil().max(1.0) as usize;
        let mut sample_cols = (need_sample_rbr / bits_per_col_sample).ceil().max(1.0) as usize;

        // Exact verification loop ensuring the actual summed union bound clears the target.
        let compute_bits = |sr: usize, sc: usize| -> f64 {
            let log2_row = -(sr as f64) * bits_per_row_sample;
            let log2_col = -(sc as f64) * bits_per_col_sample;
            let max_l = log2_row.max(log2_col).max(field_err_log2);
            let sum_scaled = (log2_row - max_l).exp2()
                + (log2_col - max_l).exp2()
                + (field_err_log2 - max_l).exp2();
            let total_rbr = -(max_l + sum_scaled.log2()) + pow_credit;
            match target {
                ZodaSecurityTarget::Das80 | ZodaSecurityTarget::Das128 => total_rbr,
                ZodaSecurityTarget::Qrom128 => {
                    accounting::qrom_bits(total_rbr, challenge_rounds, 64.0, 384.0)
                }
            }
        };
        let goal = match target {
            ZodaSecurityTarget::Das80 => 80.0,
            ZodaSecurityTarget::Das128 | ZodaSecurityTarget::Qrom128 => 128.0,
        };
        while compute_bits(sample_rows, sample_cols) < goal {
            sample_rows += 1;
            sample_cols += 1;
        }
        let soundness_bits = compute_bits(sample_rows, sample_cols);
        Ok(Self {
            row_vars,
            col_vars,
            log_inv_rate_r,
            log_inv_rate_c,
            target,
            radius_mode,
            pow_bits,
            sample_rows,
            sample_cols,
            soundness_bits,
        })
    }

    #[inline]
    pub const fn rows(&self) -> usize {
        1usize << self.row_vars
    }

    #[inline]
    pub const fn cols(&self) -> usize {
        1usize << self.col_vars
    }

    #[inline]
    pub const fn encoded_rows(&self) -> usize {
        1usize << (self.row_vars + self.log_inv_rate_r)
    }

    #[inline]
    pub const fn encoded_cols(&self) -> usize {
        1usize << (self.col_vars + self.log_inv_rate_c)
    }

    #[inline]
    pub const fn row_distance(&self) -> usize {
        self.encoded_rows() - self.rows() + 1
    }

    #[inline]
    pub const fn col_distance(&self) -> usize {
        self.encoded_cols() - self.cols() + 1
    }

    #[inline]
    pub const fn row_radius(&self) -> usize {
        self.radius_mode.radius_for_distance(self.row_distance())
    }

    #[inline]
    pub const fn col_radius(&self) -> usize {
        self.radius_mode.radius_for_distance(self.col_distance())
    }

    #[inline]
    pub const fn total_data_words(&self) -> usize {
        self.rows() * self.cols()
    }

    /// Recompute canonical plan from `(row_vars, col_vars, log_inv_rate_r, log_inv_rate_c, target,
    /// radius_mode, pow_bits)` to validate verifier-supplied parameters.
    pub fn canonical(&self) -> Result<Self, ZodaError> {
        Self::with_options(
            self.row_vars,
            self.col_vars,
            self.log_inv_rate_r,
            self.log_inv_rate_c,
            self.target,
            self.radius_mode,
            self.pow_bits,
        )
    }

    /// Canonical 64-bit descriptor words bound into Fiat–Shamir transcripts.
    pub fn descriptor_words(&self) -> [u64; 10] {
        [
            DESCRIPTOR_VERSION,
            self.row_vars as u64,
            self.col_vars as u64,
            self.log_inv_rate_r as u64,
            self.log_inv_rate_c as u64,
            self.target.tag(),
            self.radius_mode.tag(),
            self.pow_bits as u64,
            self.sample_rows as u64,
            self.sample_cols as u64,
        ]
    }
}

/// 144-byte Tensor ZODA commitment (`3 x 48 B` addressed `BinDigest` roots).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZodaCommitment {
    /// Addressed Merkle root over the `m_r` rows of `X_enc = G * X~` (`TREE_ZODA_X`).
    pub rt_x: BinDigest,
    /// Addressed Merkle root over the `m_c` columns of `Y_enc = X~ * G'^T` (`TREE_ZODA_Y`).
    pub rt_y: BinDigest,
    /// Addressed Merkle root over the `m_r` rows of `Z = G * X~ * G'^T` (`TREE_ZODA_Z`).
    pub rt_z: BinDigest,
}

impl ZodaCommitment {
    pub fn to_bytes(&self) -> [u8; ZODA_COMMITMENT_BYTES] {
        let mut out = [0u8; ZODA_COMMITMENT_BYTES];
        out[..BIN_DIGEST_BYTES].copy_from_slice(&self.rt_x);
        out[BIN_DIGEST_BYTES..2 * BIN_DIGEST_BYTES].copy_from_slice(&self.rt_y);
        out[2 * BIN_DIGEST_BYTES..].copy_from_slice(&self.rt_z);
        out
    }

    pub fn from_bytes(bytes: &[u8; ZODA_COMMITMENT_BYTES]) -> Self {
        let mut rt_x = [0u8; BIN_DIGEST_BYTES];
        let mut rt_y = [0u8; BIN_DIGEST_BYTES];
        let mut rt_z = [0u8; BIN_DIGEST_BYTES];
        rt_x.copy_from_slice(&bytes[..BIN_DIGEST_BYTES]);
        rt_y.copy_from_slice(&bytes[BIN_DIGEST_BYTES..2 * BIN_DIGEST_BYTES]);
        rt_z.copy_from_slice(&bytes[2 * BIN_DIGEST_BYTES..]);
        Self { rt_x, rt_y, rt_z }
    }
}

/// Encoder/prover state holding the 2D tensor codewords and all three addressed Merkle trees.
pub struct ZodaProverState {
    plan: TensorZodaPlan,
    commitment: ZodaCommitment,
    /// Original row-major `n_r x n_c` data matrix `X~`.
    data: Vec<GF2_64>,
    /// Row-major `m_r x n_c` column-encoded matrix `X_enc = G * X~`.
    x_enc: Vec<GF2_64>,
    /// Column-major `m_c x n_r` row-encoded matrix `Y_enc^T = G' * X~^T`.
    y_enc_cols: Vec<GF2_64>,
    tree_x: BinMerkleTree,
    tree_y: BinMerkleTree,
    tree_z: BinMerkleTree,
}

impl ZodaProverState {
    /// The prover state of `plan` from its matrices and trees, wherever they were computed (here by
    /// [`commit_zoda`], or by an accelerator that encodes and hashes on a device): `data` is `X~`
    /// row-major (`n_r x n_c`), `x_enc` is `X_enc = G * X~` row-major (`m_r x n_c`), `y_enc_cols` is
    /// `Y_enc = X~ * G'^T` column-major (`m_c x n_r`), and the trees are `tree_x` over the rows of
    /// `X_enc`, `tree_y` over the columns of `Y_enc` and `tree_z` over the rows of `Z`. The shapes
    /// and tree identifiers are checked; that the trees commit to these matrices is the caller's
    /// construction. The commitment is the three roots.
    #[allow(clippy::too_many_arguments)]
    pub fn from_parts(
        plan: &TensorZodaPlan,
        data: Vec<GF2_64>,
        x_enc: Vec<GF2_64>,
        y_enc_cols: Vec<GF2_64>,
        tree_x: BinMerkleTree,
        tree_y: BinMerkleTree,
        tree_z: BinMerkleTree,
    ) -> Result<(ZodaCommitment, Self), ZodaError> {
        if *plan != plan.canonical()? {
            return Err(ZodaError::Params);
        }
        let (nr, nc, mr, mc) = (plan.rows(), plan.cols(), plan.encoded_rows(), plan.encoded_cols());
        if data.len() != nr * nc {
            return Err(ZodaError::DataLength);
        }
        let tree_ok = |t: &BinMerkleTree, id: u64, leaves: usize| t.tree() == id && t.num_leaves() == leaves;
        if x_enc.len() != mr * nc
            || y_enc_cols.len() != mc * nr
            || !tree_ok(&tree_x, TREE_ZODA_X, mr)
            || !tree_ok(&tree_y, TREE_ZODA_Y, mc)
            || !tree_ok(&tree_z, TREE_ZODA_Z, mr)
        {
            return Err(ZodaError::Shape);
        }
        let commitment = ZodaCommitment {
            rt_x: tree_x.root(),
            rt_y: tree_y.root(),
            rt_z: tree_z.root(),
        };
        let state = Self {
            plan: plan.clone(),
            commitment,
            data,
            x_enc,
            y_enc_cols,
            tree_x,
            tree_y,
            tree_z,
        };
        Ok((commitment, state))
    }

    #[inline]
    pub fn plan(&self) -> &TensorZodaPlan {
        &self.plan
    }

    #[inline]
    pub fn commitment(&self) -> &ZodaCommitment {
        &self.commitment
    }

    #[inline]
    pub fn data(&self) -> &[GF2_64] {
        &self.data
    }

    /// X and Z use the same row samples. Y is committed by column.
    /// Reuse the three trees retained by the committing seat.
    pub(crate) fn sample_siblings(
        &self,
        rows: &[usize],
        cols: &[usize],
    ) -> (Vec<BinDigest>, Vec<BinDigest>, Vec<BinDigest>) {
        (self.tree_x.open(rows), self.tree_y.open(cols), self.tree_z.open(rows))
    }

    /// A single addressed X opening, leaf to root, using the tree built at publication.
    pub fn x_path(&self, row: usize) -> Option<Vec<BinDigest>> {
        (row < self.plan.encoded_rows()).then(|| self.tree_x.open(&[row]))
    }

    #[inline]
    pub fn x_row(&self, row: usize) -> &[GF2_64] {
        let nc = self.plan.cols();
        &self.x_enc[row * nc..(row + 1) * nc]
    }

    #[inline]
    pub fn y_col(&self, col: usize) -> &[GF2_64] {
        let nr = self.plan.rows();
        &self.y_enc_cols[col * nr..(col + 1) * nr]
    }
}

/// Light-client DAS + Accidental Computer multilinear evaluation proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZodaSampleProof {
    /// Partial column-folded evaluation `y_r = X~ * g_r in GF(2^320)^{n_r}`.
    pub y_r: Vec<BinExt>,
    /// Partial row-folded evaluation `w_{r'} = X~^T * g'_{r'} in GF(2^320)^{n_c}`.
    pub w_r_prime: Vec<BinExt>,
    /// Opened rows of `X_enc = G * X~` at sorted deduplicated sampled indices `S`.
    pub x_rows: Vec<Vec<GF2_64>>,
    /// Opened columns of `Y_enc = X~ * G'^T` at sorted deduplicated sampled indices `S'`.
    pub y_cols: Vec<Vec<GF2_64>>,
    /// Octopus-deduplicated Merkle siblings against `rt_x` (`TREE_ZODA_X`).
    pub siblings_x: Vec<BinDigest>,
    /// Octopus-deduplicated Merkle siblings against `rt_y` (`TREE_ZODA_Y`).
    pub siblings_y: Vec<BinDigest>,
    /// Octopus-deduplicated Merkle siblings against `rt_z` (`TREE_ZODA_Z`).
    /// Zero `Z` symbols are sent on the wire: the verifier recomputes `Z_s = G' * X_{enc}[s]`.
    pub siblings_z: Vec<BinDigest>,
    /// Pre-query `[HKKTW26]` PoW grinding nonce (`0` when `plan.pow_bits == 0`).
    pub pow_nonce: u64,
}

impl ZodaSampleProof {
    /// Exact payload size in bytes (excluding framing overhead).
    pub fn byte_len(&self) -> usize {
        let partial = (self.y_r.len() + self.w_r_prime.len()) * crate::ext::BIN_EXT_BYTES;
        let rows: usize = self.x_rows.iter().map(|r| r.len() * 8).sum();
        let cols: usize = self.y_cols.iter().map(|c| c.len() * 8).sum();
        let sibs = (self.siblings_x.len() + self.siblings_y.len() + self.siblings_z.len()) * BIN_DIGEST_BYTES;
        partial + rows + cols + sibs + 8
    }

    /// The proof as bytes: `y_r`, `w_{r'}`, the opened rows and columns, the three lists of siblings and the nonce. Lists whose
    /// length the plan does not fix have it in front, four bytes little-endian.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len() + 20);
        self.y_r.iter().chain(&self.w_r_prime).for_each(|e| out.extend(e.to_bytes()));
        for lines in [&self.x_rows, &self.y_cols] {
            out.extend((lines.len() as u32).to_le_bytes());
            lines.iter().flatten().for_each(|w| out.extend(w.0.to_le_bytes()));
        }
        for siblings in [&self.siblings_x, &self.siblings_y, &self.siblings_z] {
            out.extend((siblings.len() as u32).to_le_bytes());
            siblings.iter().for_each(|d| out.extend(d));
        }
        out.extend(self.pow_nonce.to_le_bytes());
        out
    }

    /// Read [`Self::to_bytes`], whole, of a proof under `plan`. Nothing is allocated that `b` does not have the bytes for.
    pub fn from_bytes(plan: &TensorZodaPlan, mut b: &[u8]) -> Option<Self> {
        fn items<'a>(b: &mut &'a [u8], n: usize, size: usize) -> Option<core::slice::ChunksExact<'a, u8>> {
            let (head, rest) = b.split_at_checked(n.checked_mul(size)?)?;
            *b = rest;
            Some(head.chunks_exact(size))
        }
        fn count(b: &mut &[u8]) -> Option<usize> {
            let (n, rest) = b.split_first_chunk::<4>()?;
            *b = rest;
            Some(u32::from_le_bytes(*n) as usize)
        }
        fn exts(b: &mut &[u8], n: usize) -> Option<Vec<BinExt>> {
            Some(items(b, n, crate::ext::BIN_EXT_BYTES)?.map(|c| BinExt::from_bytes(c.try_into().expect("a chunk"))).collect())
        }
        fn lines(b: &mut &[u8], width: usize) -> Option<Vec<Vec<GF2_64>>> {
            let n = count(b)?;
            let word = |c: &[u8]| GF2_64(u64::from_le_bytes(c.try_into().expect("a chunk")));
            Some(items(b, n, 8 * width)?.map(|l| l.chunks_exact(8).map(word).collect()).collect())
        }
        fn siblings(b: &mut &[u8]) -> Option<Vec<BinDigest>> {
            let n = count(b)?;
            Some(items(b, n, BIN_DIGEST_BYTES)?.map(|c| c.try_into().expect("a chunk")).collect())
        }
        let b = &mut b;
        let proof = Self {
            y_r: exts(b, plan.rows())?,
            w_r_prime: exts(b, plan.cols())?,
            x_rows: lines(b, plan.cols())?,
            y_cols: lines(b, plan.rows())?,
            siblings_x: siblings(b)?,
            siblings_y: siblings(b)?,
            siblings_z: siblings(b)?,
            pow_nonce: u64::from_le_bytes((*b).try_into().ok()?),
        };
        Some(proof)
    }
}

// ------------------------------------------------------------------------------------------------
// Lin–Chung–Han Additive Reed–Solomon Encoder / Limbwise Ext Encoder / Erasure Decoder
// ------------------------------------------------------------------------------------------------

/// Lin–Chung–Han additive Reed–Solomon encode `msg` (`2^k` `GF2_64` symbols) onto the canonical
/// coset domain `X^{k + R} + span(1, X, ..., X^{k + R - 1})` of length `2^{k + R}` (exact `BinPcs`
/// code, MDS distance `2^{k + R} - 2^k + 1`).
pub fn lch_encode_gf64(msg: &[GF2_64], log_inv_rate: usize) -> Vec<GF2_64> {
    assert!(msg.len().is_power_of_two() && !msg.is_empty(), "message length must be a power of two");
    let k = msg.len().trailing_zeros() as usize;
    let d = k + log_inv_rate;
    let mut coeffs = msg.to_vec();
    mobius_gf64(&mut coeffs);
    crate::pcs::additive_fft(&bit_reversed(&coeffs), d, &Subspaces::coset(d, k))
}

/// Exact linear extension of [`lch_encode_gf64`] across the five base-field limbs.
pub fn lch_encode_ext(msg: &[BinExt], log_inv_rate: usize) -> Vec<BinExt> {
    assert!(msg.len().is_power_of_two(), "message length must be a power of two");
    AxisEncoder::new(msg.len().trailing_zeros() as usize, log_inv_rate).encode_ext(msg)
}

/// Every line along an axis uses the same coset and the same byte tables.
pub(crate) struct AxisEncoder {
    d: usize,
    luts: Vec<[[GF2_64; 256]; 4]>,
}

impl AxisEncoder {
    fn new(k: usize, log_inv_rate: usize) -> Self {
        let d = k + log_inv_rate;
        let subs = Subspaces::coset(d, k);
        Self { d, luts: (0..k).map(|s| subs.byte_luts(s)).collect() }
    }

    fn transform(&self, coeffs: &mut [GF2_64]) -> Vec<GF2_64> {
        assert_eq!(coeffs.len(), 1usize << self.luts.len());
        mobius_gf64(coeffs);
        additive_fft_luts(&bit_reversed(coeffs), self.d, &self.luts, 0)
    }

    pub(crate) fn encode(&self, msg: &[GF2_64]) -> Vec<GF2_64> {
        self.transform(&mut msg.to_vec())
    }

    pub(crate) fn encode_ext(&self, msg: &[BinExt]) -> Vec<BinExt> {
        let mut out = vec![BinExt::ZERO; 1usize << self.d];
        let mut limb_in = vec![GF2_64::ZERO; msg.len()];
        for limb in 0..5 {
            for (dst, src) in limb_in.iter_mut().zip(msg) {
                *dst = src.0[limb];
            }
            let code = self.transform(&mut limb_in);
            for (dst, &val) in out.iter_mut().zip(&code) {
                dst.0[limb] = val;
            }
        }
        out
    }
}

/// Exact `O(n log n)` inverse Lin–Chung–Han transform from the first `n = 2^k` evaluations on the
/// coset `X^domain_log + span(1, X, ..., X^{k - 1})` back to the `2^k` hypercube message words.
pub fn lch_inverse_prefix(evals_prefix: &[GF2_64], domain_log: usize) -> Vec<GF2_64> {
    assert!(evals_prefix.len().is_power_of_two() && !evals_prefix.is_empty());
    let k = evals_prefix.len().trailing_zeros() as usize;
    assert!(domain_log >= k && domain_log < 64);
    let n = 1usize << k;
    let subs = Subspaces::on_coset(k, k, GF2_64(1u64 << domain_log));
    let mut cur = evals_prefix.to_vec();
    let mut next = vec![GF2_64::ZERO; n];
    // Reverse each forward butterfly layer `s = 0..k`:
    // forward:  lo = a ^ tw * b,  hi = lo ^ b
    // inverse:  b = lo ^ hi,      a = lo ^ tw * b
    for s in 0..k {
        let half = 1usize << (k - s - 1);
        let block = half << 1;
        for b in 0..(1usize << s) {
            let base = b * block;
            for j in 0..half {
                let tw = subs.twiddle(s, j);
                let lo = cur[base + 2 * j];
                let hi = cur[base + 2 * j + 1];
                let o = lo ^ hi;
                next[base + j] = lo ^ (o * tw);
                next[base + half + j] = o;
            }
        }
        core::mem::swap(&mut cur, &mut next);
    }
    let mut coeffs = bit_reversed(&cur);
    mobius_gf64(&mut coeffs);
    coeffs
}

/// Erasure-decode a degree-`< 2^msg_log` LCH codeword over `GF(2^64)` from ANY `2^msg_log`
/// distinct `(code_index, symbol)` samples in `0..2^(msg_log + log_inv_rate)`.
pub fn lch_erasure_decode(
    msg_log: usize,
    log_inv_rate: usize,
    known: &[(usize, GF2_64)],
) -> Result<Vec<GF2_64>, ZodaError> {
    let n = 1usize << msg_log;
    let d = msg_log + log_inv_rate;
    let m = 1usize << d;
    if known.len() < n {
        return Err(ZodaError::InsufficientShares);
    }
    let pts = &known[..n];
    // Validate bounds and distinctness.
    let mut sorted_idx: Vec<usize> = pts.iter().map(|&(idx, _)| idx).collect();
    sorted_idx.sort_unstable();
    if sorted_idx.last().copied().unwrap_or(0) >= m {
        return Err(ZodaError::IndexOutOfRange);
    }
    if sorted_idx.windows(2).any(|w| w[0] == w[1]) {
        return Err(ZodaError::DuplicateIndex);
    }

    // Fast path: exact prefix `0..n` already present in order.
    if pts.iter().enumerate().all(|(i, &(idx, _))| i == idx) {
        let vals: Vec<GF2_64> = pts.iter().map(|&(_, v)| v).collect();
        return Ok(lch_inverse_prefix(&vals, d));
    }

    // General erasure path: Newton divided differences over `GF2_64` on coset points
    // `x_i = X^d ^ GF2_64(idx_i)`, then evaluate on `0..n` and invert the LCH transform.
    let offset = GF2_64(1u64 << d);
    let xs: Vec<GF2_64> = pts.iter().map(|&(idx, _)| offset ^ GF2_64(idx as u64)).collect();
    let mut dd: Vec<GF2_64> = pts.iter().map(|&(_, v)| v).collect();
    for step in 1..n {
        for i in (step..n).rev() {
            let denom = xs[i] ^ xs[i - step];
            dd[i] = (dd[i] ^ dd[i - 1]) * denom.inverse();
        }
    }
    let mut prefix_evals = vec![GF2_64::ZERO; n];
    for (j, slot) in prefix_evals.iter_mut().enumerate() {
        let x = offset ^ GF2_64(j as u64);
        let mut acc = dd[n - 1];
        for i in (0..n - 1).rev() {
            acc = dd[i] ^ (acc * (x ^ xs[i]));
        }
        *slot = acc;
    }
    Ok(lch_inverse_prefix(&prefix_evals, d))
}

// ------------------------------------------------------------------------------------------------
// Commit, Sample, Verify, Accidental Computer Fusion, & Reconstruction
// ------------------------------------------------------------------------------------------------

/// Commit a 2D `n_r x n_c` matrix `data` (row-major flat slice of `GF2_64`) under Tensor ZODA,
/// producing the 144-byte deterministic commitment `(rt_x, rt_y, rt_z)` and prover state.
pub fn commit_zoda(
    plan: &TensorZodaPlan,
    data: &[GF2_64],
) -> Result<(ZodaCommitment, ZodaProverState), ZodaError> {
    TensorEncoder::new(plan)?.commit(data.into())
}

/// Like [`commit_zoda`], retaining the input allocation as the prover state's data matrix.
pub fn commit_zoda_owned(
    plan: &TensorZodaPlan,
    data: Vec<GF2_64>,
) -> Result<(ZodaCommitment, ZodaProverState), ZodaError> {
    TensorEncoder::new(plan)?.commit(data.into())
}

/// Transpose encoded lines into disjoint strips of complete destination rows.
/// In each 64-row strip a source line contributes up to 64 contiguous words.
fn transpose_lines(lines: Vec<Vec<GF2_64>>, height: usize) -> Vec<GF2_64> {
    let width = lines.len();
    par::fill_vec_aligned(height * width, GF2_64::ZERO, width, 16, |off, dst| {
        for (tile, rows) in dst.chunks_mut(64 * width).enumerate() {
            let first = off / width + tile * 64;
            for (c, line) in lines.iter().enumerate() {
                for (row, &x) in rows.chunks_exact_mut(width).zip(&line[first..]) {
                    row[c] = x;
                }
            }
        }
    })
}

pub(crate) struct TensorEncoder<'a> {
    pub(crate) plan: &'a TensorZodaPlan,
    pub(crate) rows: AxisEncoder,
    pub(crate) cols: AxisEncoder,
}

impl<'a> TensorEncoder<'a> {
    pub(crate) fn new(plan: &'a TensorZodaPlan) -> Result<Self, ZodaError> {
        if *plan != plan.canonical()? {
            return Err(ZodaError::Params);
        }
        Ok(Self {
            plan,
            rows: AxisEncoder::new(plan.row_vars, plan.log_inv_rate_r),
            cols: AxisEncoder::new(plan.col_vars, plan.log_inv_rate_c),
        })
    }

    pub(crate) fn commit(
        &self,
        data: std::borrow::Cow<'_, [GF2_64]>,
    ) -> Result<(ZodaCommitment, ZodaProverState), ZodaError> {
        let plan = self.plan;
        let (nr, nc) = (plan.rows(), plan.cols());
        if data.len() != nr * nc {
            return Err(ZodaError::DataLength);
        }
        let (mr, mc) = (plan.encoded_rows(), plan.encoded_cols());

        // X = G * data, committed by row.
        let columns = par::map_range(nc, 1, |c| {
            let mut col: Vec<_> = data.chunks_exact(nc).map(|row| row[c]).collect();
            self.rows.transform(&mut col)
        });
        let x_enc = transpose_lines(columns, mr);
        let tree_x = tree_of_gf64_fibers(TREE_ZODA_X, &x_enc, nc);

        // Y = data * G'^T, committed by column.
        let rows = par::map_range(nr, 1, |r| self.cols.encode(&data[r * nc..(r + 1) * nc]));
        let y_enc_cols = transpose_lines(rows, mc);
        let tree_y = tree_of_gf64_fibers(TREE_ZODA_Y, &y_enc_cols, nr);

        // Z = X * G'^T. Hash each row immediately without retaining the tensor.
        let leaves = par::map_range(mr, 1, |r| {
            let z_row = self.cols.encode(&x_enc[r * nc..(r + 1) * nc]);
            hash_leaf_gf64(TREE_ZODA_Z, r as u64, &z_row)
        });
        let tree_z = BinMerkleTree::new(TREE_ZODA_Z, leaves);
        ZodaProverState::from_parts(plan, data.into_owned(), x_enc, y_enc_cols, tree_x, tree_y, tree_z)
    }
}

fn absorb_zoda_header(plan: &TensorZodaPlan, com: &ZodaCommitment, t: &mut BinTranscript) {
    t.absorb_words(b"tzoda/plan", &plan.descriptor_words());
    t.absorb_digest(b"tzoda/rt_x", &com.rt_x);
    t.absorb_digest(b"tzoda/rt_y", &com.rt_y);
    t.absorb_digest(b"tzoda/rt_z", &com.rt_z);
}

fn draw_unique_samples(count: usize, domain_bits: usize, t: &mut BinTranscript) -> Vec<usize> {
    let mut idxs: Vec<usize> = (0..count).map(|_| t.challenge_index(domain_bits)).collect();
    idxs.sort_unstable();
    idxs.dedup();
    idxs
}

/// Standalone light-client Data Availability Sampling (draws multilinear tensor challenges `(r', r)`
/// from Fiat–Shamir after committing `(rt_x, rt_y, rt_z)`). Returns `(proof, authenticated_mle_eval)`.
pub fn sample_zoda_das(
    state: &ZodaProverState,
    t: &mut BinTranscript,
) -> Result<(ZodaSampleProof, BinExt), ZodaError> {
    absorb_zoda_header(&state.plan, &state.commitment, t);
    let r_col: Vec<BinExt> = (0..state.plan.col_vars).map(|_| t.challenge_ext()).collect();
    let r_row: Vec<BinExt> = (0..state.plan.row_vars).map(|_| t.challenge_ext()).collect();
    prove_zoda_at_point_inner(state, &r_row, &r_col, false, t)
}

/// Verify a standalone light-client DAS sample proof from [`sample_zoda_das`], returning the
/// authenticated multilinear evaluation `X~(r', r) in GF(2^320)`.
pub fn verify_zoda_sample(
    plan: &TensorZodaPlan,
    com: &ZodaCommitment,
    proof: &ZodaSampleProof,
    t: &mut BinTranscript,
) -> Result<BinExt, ZodaError> {
    if *plan != plan.canonical()? {
        return Err(ZodaError::Params);
    }
    absorb_zoda_header(plan, com, t);
    let r_col: Vec<BinExt> = (0..plan.col_vars).map(|_| t.challenge_ext()).collect();
    let r_row: Vec<BinExt> = (0..plan.row_vars).map(|_| t.challenge_ext()).collect();
    verify_zoda_at_point_inner(plan, com, &r_row, &r_col, proof, false, t)
}

/// Zero-Overhead Multilinear GKR Fusion (*The Accidental Computer*, `2025/918` §4.1):
/// open a pre-committed `ZodaProverState` at an external GKR / `dsig-sheetpan` / `sem_vm`
/// evaluation point `(r_row, r_col)` (`r_row.len() == row_vars`, `r_col.len() == col_vars`),
/// returning `(proof, X~(r_row, r_col))` with zero duplicate commitment!
///
/// **Causality requirement**: callers MUST have absorbed `state.commitment()` into the outer
/// protocol transcript *before* drawing `(r_row, r_col)` from GKR!
pub fn open_zoda_mle(
    state: &ZodaProverState,
    r_row: &[BinExt],
    r_col: &[BinExt],
    t: &mut BinTranscript,
) -> Result<(ZodaSampleProof, BinExt), ZodaError> {
    if r_row.len() != state.plan.row_vars || r_col.len() != state.plan.col_vars {
        return Err(ZodaError::PointLength);
    }
    absorb_zoda_header(&state.plan, &state.commitment, t);
    prove_zoda_at_point_inner(state, r_row, r_col, true, t)
}

/// Verify an Accidental Computer fused MLE opening from [`open_zoda_mle`], returning the
/// authenticated multilinear evaluation `X~(r_row, r_col) = mle_eval_gf64(data, [r_col || r_row])`.
pub fn verify_zoda_mle(
    plan: &TensorZodaPlan,
    com: &ZodaCommitment,
    r_row: &[BinExt],
    r_col: &[BinExt],
    proof: &ZodaSampleProof,
    t: &mut BinTranscript,
) -> Result<BinExt, ZodaError> {
    if *plan != plan.canonical()? {
        return Err(ZodaError::Params);
    }
    if r_row.len() != plan.row_vars || r_col.len() != plan.col_vars {
        return Err(ZodaError::PointLength);
    }
    absorb_zoda_header(plan, com, t);
    verify_zoda_at_point_inner(plan, com, r_row, r_col, proof, true, t)
}

fn prove_zoda_at_point_inner(
    state: &ZodaProverState,
    r_row: &[BinExt],
    r_col: &[BinExt],
    absorb_point: bool,
    t: &mut BinTranscript,
) -> Result<(ZodaSampleProof, BinExt), ZodaError> {
    let plan = &state.plan;
    let nr = plan.rows();
    let nc = plan.cols();
    if absorb_point {
        t.absorb_ext(b"tzoda/r_col", r_col);
        t.absorb_ext(b"tzoda/r_row", r_row);
    }
    let g_r = eq_table(r_col);
    let g_r_prime = eq_table(r_row);

    // Partial evaluations: `y_r = X~ * g_r` (`n_r` elements) and `w_{r'} = X~^T * g'_{r'}` (`n_c`).
    let y_r: Vec<BinExt> = par::map_range(nr, 16, |r| {
        dot_gf64(&g_r, &state.data[r * nc..(r + 1) * nc])
    });
    let w_r_prime = par::fill_vec(nc, BinExt::ZERO, 32, |off, cols| {
        for (tile, strip) in cols.chunks_mut(256).enumerate() {
            let start = off + tile * 256;
            for (row, &weight) in state.data.chunks_exact(nc).zip(&g_r_prime) {
                crate::ext::mul_gf64_add_slice(weight, &row[start..start + strip.len()], strip);
            }
        }
    });
    let mle_eval = dot(&g_r_prime, &y_r);
    debug_assert_eq!(mle_eval, dot(&w_r_prime, &g_r), "Accidental Computer bilinear identity");

    t.absorb_ext(b"tzoda/y_r", &y_r);
    t.absorb_ext(b"tzoda/w_r_prime", &w_r_prime);

    let pow_nonce = if plan.pow_bits > 0 {
        let nonce = t.find_pow_nonce(b"tzoda/pow", plan.pow_bits, None);
        t.absorb_word(b"tzoda/pow", nonce);
        let w = t.draw_word();
        if (w & ((1u64 << plan.pow_bits) - 1)) != 0 {
            return Err(ZodaError::Pow);
        }
        nonce
    } else {
        0
    };

    let row_indices = draw_unique_samples(plan.sample_rows, plan.row_vars + plan.log_inv_rate_r, t);
    let col_indices = draw_unique_samples(plan.sample_cols, plan.col_vars + plan.log_inv_rate_c, t);

    let x_rows: Vec<Vec<GF2_64>> = row_indices.iter().map(|&r| state.x_row(r).to_vec()).collect();
    let y_cols: Vec<Vec<GF2_64>> = col_indices.iter().map(|&c| state.y_col(c).to_vec()).collect();
    let (siblings_x, siblings_y, siblings_z) = state.sample_siblings(&row_indices, &col_indices);

    Ok((
        ZodaSampleProof {
            y_r,
            w_r_prime,
            x_rows,
            y_cols,
            siblings_x,
            siblings_y,
            siblings_z,
            pow_nonce,
        },
        mle_eval,
    ))
}

fn verified_query_indices(
    plan: &TensorZodaPlan,
    r_row: &[BinExt],
    r_col: &[BinExt],
    proof: &ZodaSampleProof,
    absorb_point: bool,
    t: &mut BinTranscript,
) -> Result<(Vec<usize>, Vec<usize>), ZodaError> {
    let nr = plan.rows();
    let nc = plan.cols();
    if proof.y_r.len() != nr || proof.w_r_prime.len() != nc {
        return Err(ZodaError::Shape);
    }
    if absorb_point {
        t.absorb_ext(b"tzoda/r_col", r_col);
        t.absorb_ext(b"tzoda/r_row", r_row);
    }
    t.absorb_ext(b"tzoda/y_r", &proof.y_r);
    t.absorb_ext(b"tzoda/w_r_prime", &proof.w_r_prime);

    if plan.pow_bits > 0 {
        t.absorb_word(b"tzoda/pow", proof.pow_nonce);
        let w = t.draw_word();
        if (w & ((1u64 << plan.pow_bits) - 1)) != 0 {
            return Err(ZodaError::Pow);
        }
    } else if proof.pow_nonce != 0 {
        return Err(ZodaError::Shape);
    }

    let hr = plan.row_vars + plan.log_inv_rate_r;
    let hc = plan.col_vars + plan.log_inv_rate_c;
    let row_indices = draw_unique_samples(plan.sample_rows, hr, t);
    let col_indices = draw_unique_samples(plan.sample_cols, hc, t);

    Ok((row_indices, col_indices))
}

fn verify_zoda_at_point_inner(
    plan: &TensorZodaPlan,
    com: &ZodaCommitment,
    r_row: &[BinExt],
    r_col: &[BinExt],
    proof: &ZodaSampleProof,
    absorb_point: bool,
    t: &mut BinTranscript,
) -> Result<BinExt, ZodaError> {
    let (row_indices, col_indices) = verified_query_indices(plan, r_row, r_col, proof, absorb_point, t)?;
    let nr = plan.rows();
    let nc = plan.cols();
    let hr = plan.row_vars + plan.log_inv_rate_r;
    let hc = plan.col_vars + plan.log_inv_rate_c;
    if proof.x_rows.len() != row_indices.len()
        || proof.y_cols.len() != col_indices.len()
        || proof.x_rows.iter().any(|r| r.len() != nc)
        || proof.y_cols.iter().any(|c| c.len() != nr)
    {
        return Err(ZodaError::Shape);
    }

    // 1. Check Merkle openings of `X_{enc, S}` against `rt_x`, re-encode each row via `G'`, and
    //    check Merkle openings of `Z_S = X_{enc, S} * G'^T` against `rt_z`.
    let encoder = TensorEncoder::new(plan)?;
    let mut x_leaves = Vec::with_capacity(row_indices.len());
    let mut z_leaves = Vec::with_capacity(row_indices.len());
    let mut z_rows_at_cols = Vec::with_capacity(row_indices.len());
    for (&r_idx, x_row) in row_indices.iter().zip(&proof.x_rows) {
        x_leaves.push((r_idx, hash_leaf_gf64(TREE_ZODA_X, r_idx as u64, x_row)));
        let z_row = encoder.cols.encode(x_row);
        z_leaves.push((r_idx, hash_leaf_gf64(TREE_ZODA_Z, r_idx as u64, &z_row)));
        let sub: Vec<GF2_64> = col_indices.iter().map(|&c_idx| z_row[c_idx]).collect();
        z_rows_at_cols.push(sub);
    }
    if bin_root_from_opening(TREE_ZODA_X, hr, &x_leaves, &proof.siblings_x).as_ref() != Some(&com.rt_x) {
        return Err(ZodaError::MerkleX);
    }
    if bin_root_from_opening(TREE_ZODA_Z, hr, &z_leaves, &proof.siblings_z).as_ref() != Some(&com.rt_z) {
        return Err(ZodaError::MerkleZ);
    }

    // 2. Check Merkle openings of `Y_{enc, S'}` against `rt_y` and cross-intersection consistency
    //    `(G * Y_{enc}[:, s'])[s] == Z[s, s']` for every `(s, s') in S x S'`.
    let mut y_leaves = Vec::with_capacity(col_indices.len());
    for (ci, (&c_idx, y_col)) in col_indices.iter().zip(&proof.y_cols).enumerate() {
        y_leaves.push((c_idx, hash_leaf_gf64(TREE_ZODA_Y, c_idx as u64, y_col)));
        let z_col = encoder.rows.encode(y_col);
        for (ri, &r_idx) in row_indices.iter().enumerate() {
            if z_col[r_idx] != z_rows_at_cols[ri][ci] {
                return Err(ZodaError::IntersectionMismatch);
            }
        }
    }
    if bin_root_from_opening(TREE_ZODA_Y, hc, &y_leaves, &proof.siblings_y).as_ref() != Some(&com.rt_y) {
        return Err(ZodaError::MerkleY);
    }

    // 3. Column-code consistency: `X_{enc, S} * g_r == (G * y_r)_S`.
    let g_r = eq_table(r_col);
    let g_y_r = encoder.rows.encode_ext(&proof.y_r);
    for (&r_idx, x_row) in row_indices.iter().zip(&proof.x_rows) {
        if dot_gf64(&g_r, x_row) != g_y_r[r_idx] {
            return Err(ZodaError::ColumnCodeConsistency);
        }
    }

    // 4. Row-code consistency: `(Y_{enc, S'})^T * g'_{r'} == (G' * w_{r'})_{S'}`.
    let g_r_prime = eq_table(r_row);
    let g_w_rp = encoder.cols.encode_ext(&proof.w_r_prime);
    for (&c_idx, y_col) in col_indices.iter().zip(&proof.y_cols) {
        if dot_gf64(&g_r_prime, y_col) != g_w_rp[c_idx] {
            return Err(ZodaError::RowCodeConsistency);
        }
    }

    // 5. Accidental Computer bilinear identity: `g'_{r'}^T y_r == w_{r'}^T g_r == X~(r', r)`.
    let lhs = dot(&g_r_prime, &proof.y_r);
    let rhs = dot(&proof.w_r_prime, &g_r);
    if lhs != rhs {
        return Err(ZodaError::BilinearConsistency);
    }
    Ok(lhs)
}

/// Reconstruct the unique `n_r x n_c` data matrix `X~` from any `n_r` verified rows of `X_enc = G * X~`.
pub fn reconstruct_from_rows(
    plan: &TensorZodaPlan,
    verified_rows: &[(usize, Vec<GF2_64>)],
) -> Result<Vec<GF2_64>, ZodaError> {
    let nr = plan.rows();
    let nc = plan.cols();
    if verified_rows.len() < nr {
        return Err(ZodaError::InsufficientShares);
    }
    if verified_rows[..nr].iter().any(|(_, r)| r.len() != nc) {
        return Err(ZodaError::Shape);
    }
    let mut data = vec![GF2_64::ZERO; nr * nc];
    let mut col_shares = Vec::with_capacity(nr);
    for c in 0..nc {
        col_shares.clear();
        for (r_idx, row) in &verified_rows[..nr] {
            col_shares.push((*r_idx, row[c]));
        }
        let col_msg = lch_erasure_decode(plan.row_vars, plan.log_inv_rate_r, &col_shares)?;
        for r in 0..nr {
            data[r * nc + c] = col_msg[r];
        }
    }
    Ok(data)
}

/// Reconstruct the unique `n_r x n_c` data matrix `X~` from any `n_c` verified columns of `Y_enc = X~ * G'^T`.
pub fn reconstruct_from_cols(
    plan: &TensorZodaPlan,
    verified_cols: &[(usize, Vec<GF2_64>)],
) -> Result<Vec<GF2_64>, ZodaError> {
    let nr = plan.rows();
    let nc = plan.cols();
    if verified_cols.len() < nc {
        return Err(ZodaError::InsufficientShares);
    }
    if verified_cols[..nc].iter().any(|(_, c)| c.len() != nr) {
        return Err(ZodaError::Shape);
    }
    let mut data = vec![GF2_64::ZERO; nr * nc];
    let mut row_shares = Vec::with_capacity(nc);
    for r in 0..nr {
        row_shares.clear();
        for (c_idx, col) in &verified_cols[..nc] {
            row_shares.push((*c_idx, col[r]));
        }
        let row_msg = lch_erasure_decode(plan.col_vars, plan.log_inv_rate_c, &row_shares)?;
        data[r * nc..(r + 1) * nc].copy_from_slice(&row_msg);
    }
    Ok(data)
}

#[cfg(test)]
mod intersection;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::mle_eval_gf64;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    #[test]
    fn lch_erasure_decode_recovers_arbitrary_subset() {
        let mut rng = SplitMix64::new(0x20DA_0001);
        for msg_log in [2usize, 4, 6] {
            let n = 1usize << msg_log;
            let r = 2usize;
            let msg: Vec<GF2_64> = (0..n).map(|_| GF2_64(rng.next_u64())).collect();
            let code = lch_encode_gf64(&msg, r);
            // Prefix fast path.
            let prefix_shares: Vec<(usize, GF2_64)> = (0..n).map(|i| (i, code[i])).collect();
            assert_eq!(lch_erasure_decode(msg_log, r, &prefix_shares).unwrap(), msg);
            // Non-contiguous stride/suffix erasure subset.
            let odd_shares: Vec<(usize, GF2_64)> = (0..n).map(|i| (3 * i + 1, code[3 * i + 1])).collect();
            assert_eq!(lch_erasure_decode(msg_log, r, &odd_shares).unwrap(), msg);
        }
    }

    #[test]
    fn owned_commit_keeps_the_matrix_and_matches_borrowed_openings() {
        let plan = TensorZodaPlan::new(4, 6, 2, 1, ZodaSecurityTarget::Das128).unwrap();
        let mut rng = SplitMix64::new(0x20DA_0A12);
        let data: Vec<_> = (0..plan.total_data_words()).map(|_| GF2_64(rng.next_u64())).collect();
        let ptr = data.as_ptr();
        let (expected, borrowed) = commit_zoda(&plan, &data).unwrap();
        let (com, owned) = commit_zoda_owned(&plan, data).unwrap();
        assert_eq!(owned.data().as_ptr(), ptr);
        assert_eq!(owned.data(), borrowed.data());
        assert_eq!(com.to_bytes(), expected.to_bytes());
        let sample = |state| {
            let mut t = BinTranscript::new(b"owned-zoda");
            let (proof, value) = sample_zoda_das(state, &mut t).unwrap();
            (proof.to_bytes(), value, t.draw_word())
        };
        assert_eq!(sample(&owned), sample(&borrowed));
        assert!(matches!(commit_zoda_owned(&plan, Vec::new()), Err(ZodaError::DataLength)));
        let mut bad = plan;
        bad.sample_cols += 1;
        assert!(matches!(commit_zoda_owned(&bad, Vec::new()), Err(ZodaError::Params)));
    }

    #[test]
    fn tiled_rectangles_match_independent_line_encodings() {
        let mut rng = SplitMix64::new(0x20DA_0A11);
        for (r, c) in [(4, 7), (7, 4)] {
            let plan = TensorZodaPlan::new(r, c, 1, 2, ZodaSecurityTarget::Das80).unwrap();
            let (nr, nc) = (plan.rows(), plan.cols());
            let data: Vec<_> = (0..nr * nc).map(|_| GF2_64(rng.next_u64())).collect();
            let (com, st) = commit_zoda(&plan, &data).unwrap();
            let mut x = vec![GF2_64::ZERO; plan.encoded_rows() * nc];
            let mut y = vec![GF2_64::ZERO; plan.encoded_cols() * nr];
            for j in 0..nc {
                let col: Vec<_> = data.chunks_exact(nc).map(|row| row[j]).collect();
                for (i, v) in lch_encode_gf64(&col, 1).into_iter().enumerate() {
                    x[i * nc + j] = v;
                }
            }
            for (i, row) in data.chunks_exact(nc).enumerate() {
                for (j, v) in lch_encode_gf64(row, 2).into_iter().enumerate() {
                    y[j * nr + i] = v;
                }
            }
            let leaves = x.chunks_exact(nc).enumerate().map(|(i, row)| {
                hash_leaf_gf64(TREE_ZODA_Z, i as u64, &lch_encode_gf64(row, 2))
            }).collect();
            assert_eq!(st.x_enc, x);
            assert_eq!(st.y_enc_cols, y);
            assert_eq!(com.rt_x, tree_of_gf64_fibers(TREE_ZODA_X, &x, nc).root());
            assert_eq!(com.rt_y, tree_of_gf64_fibers(TREE_ZODA_Y, &y, nr).root());
            assert_eq!(com.rt_z, BinMerkleTree::new(TREE_ZODA_Z, leaves).root());
            let row: Vec<_> = (0..r).map(|_| rand_ext(&mut rng)).collect();
            let col: Vec<_> = (0..c).map(|_| rand_ext(&mut rng)).collect();
            let (proof, _) = open_zoda_mle(&st, &row, &col, &mut BinTranscript::new(b"rectangle")).unwrap();
            let weights = eq_table(&row);
            for j in 0..nc {
                let column: Vec<_> = data.chunks_exact(nc).map(|line| line[j]).collect();
                assert_eq!(proof.w_r_prime[j], dot_gf64(&weights, &column));
            }
        }
    }

    #[test]
    fn zoda_das_and_accidental_computer_mle_fusion_all_targets() {
        let mut rng = SplitMix64::new(0x20DA_0002);
        let data: Vec<GF2_64> = (0..(1usize << 8)).map(|_| GF2_64(rng.next_u64())).collect();
        for target in [ZodaSecurityTarget::Das80, ZodaSecurityTarget::Das128, ZodaSecurityTarget::Qrom128] {
            let plan = TensorZodaPlan::new(4, 4, 2, 2, target).unwrap();
            let min_bits = if target == ZodaSecurityTarget::Das80 { 80.0 } else { 128.0 };
            assert!(
                plan.soundness_bits >= min_bits,
                "{target:?}: soundness {} < {min_bits}",
                plan.soundness_bits
            );

            let (com, state) = commit_zoda(&plan, &data).unwrap();
            assert_eq!(com.to_bytes().len(), 144);
            assert_eq!(ZodaCommitment::from_bytes(&com.to_bytes()), com);

            // 1. Standalone light-client DAS.
            let (das_proof, das_eval) = sample_zoda_das(&state, &mut BinTranscript::new(b"zoda-das")).unwrap();
            let verified_eval = verify_zoda_sample(&plan, &com, &das_proof, &mut BinTranscript::new(b"zoda-das")).unwrap();
            assert_eq!(das_eval, verified_eval);

            // 2. Accidental Computer zero-overhead GKR fusion at an arbitrary point `(r_row, r_col)`.
            let r_row: Vec<BinExt> = (0..4).map(|_| rand_ext(&mut rng)).collect();
            let r_col: Vec<BinExt> = (0..4).map(|_| rand_ext(&mut rng)).collect();
            let (mle_proof, open_eval) = open_zoda_mle(&state, &r_row, &r_col, &mut BinTranscript::new(b"zoda-mle")).unwrap();
            let got_eval = verify_zoda_mle(&plan, &com, &r_row, &r_col, &mle_proof, &mut BinTranscript::new(b"zoda-mle")).unwrap();
            let flat_point = [r_col.as_slice(), r_row.as_slice()].concat();
            let expected_mle = mle_eval_gf64(&data, &flat_point);
            assert_eq!(open_eval, expected_mle, "open_zoda_mle != mle_eval_gf64");
            assert_eq!(got_eval, expected_mle, "verify_zoda_mle != mle_eval_gf64");

            // 3. Distributed erasure reconstruction from arbitrary `n_r` rows and `n_c` columns.
            let some_rows: Vec<(usize, Vec<GF2_64>)> = (0..16).map(|i| (3 * i + 2, state.x_row(3 * i + 2).to_vec())).collect();
            assert_eq!(reconstruct_from_rows(&plan, &some_rows).unwrap(), data);
            let some_cols: Vec<(usize, Vec<GF2_64>)> = (0..16).map(|i| (4 * i + 1, state.y_col(4 * i + 1).to_vec())).collect();
            assert_eq!(reconstruct_from_cols(&plan, &some_cols).unwrap(), data);
        }
    }

    #[test]
    fn a_proof_is_its_bytes() {
        let plan = TensorZodaPlan::new(3, 4, 2, 2, ZodaSecurityTarget::Das80).unwrap();
        let data: Vec<GF2_64> = (0..1 << 7).map(GF2_64).collect();
        let (_, state) = commit_zoda(&plan, &data).unwrap();
        let (proof, _) = sample_zoda_das(&state, &mut BinTranscript::new(b"bytes")).unwrap();
        let bytes = proof.to_bytes();
        assert_eq!(bytes.len(), proof.byte_len() + 20);
        assert_eq!(ZodaSampleProof::from_bytes(&plan, &bytes), Some(proof));
        assert!((0..bytes.len()).all(|n| ZodaSampleProof::from_bytes(&plan, &bytes[..n]).is_none()));
        assert!(ZodaSampleProof::from_bytes(&plan, &[&bytes[..], &[0]].concat()).is_none());
        // A count of more rows than there are bytes for.
        let at = (plan.rows() + plan.cols()) * 40;
        let huge = [&bytes[..at], &[0xff; 4], &bytes[at + 4..]].concat();
        assert!(ZodaSampleProof::from_bytes(&plan, &huge).is_none());
    }

    #[test]
    fn zoda_rejects_corrupted_rows_cols_partials_and_roots() {
        let mut rng = SplitMix64::new(0x20DA_0BAD);
        let plan = TensorZodaPlan::new(3, 4, 2, 2, ZodaSecurityTarget::Das80).unwrap();
        let data: Vec<GF2_64> = (0..(1usize << 7)).map(|_| GF2_64(rng.next_u64())).collect();
        let (com, state) = commit_zoda(&plan, &data).unwrap();
        let r_row: Vec<BinExt> = (0..3).map(|_| rand_ext(&mut rng)).collect();
        let r_col: Vec<BinExt> = (0..4).map(|_| rand_ext(&mut rng)).collect();
        let (proof, _) = open_zoda_mle(&state, &r_row, &r_col, &mut BinTranscript::new(b"zoda-neg")).unwrap();

        // Corrupt a row of `X_enc` -> rejected at MerkleX.
        let mut bad_x = proof.clone();
        bad_x.x_rows[0][0] ^= GF2_64::ONE;
        assert_eq!(
            verify_zoda_mle(&plan, &com, &r_row, &r_col, &bad_x, &mut BinTranscript::new(b"zoda-neg")),
            Err(ZodaError::MerkleX)
        );

        // Corrupt `rt_z` -> rejected at MerkleZ.
        let mut bad_com_z = com;
        bad_com_z.rt_z[0] ^= 1;
        assert_eq!(
            verify_zoda_mle(&plan, &bad_com_z, &r_row, &r_col, &proof, &mut BinTranscript::new(b"zoda-neg")),
            Err(ZodaError::MerkleZ)
        );

        // Corrupt a column of `Y_enc` -> rejected at IntersectionMismatch or MerkleY.
        let mut bad_y = proof.clone();
        bad_y.y_cols[0][0] ^= GF2_64::ONE;
        assert!(matches!(
            verify_zoda_mle(&plan, &com, &r_row, &r_col, &bad_y, &mut BinTranscript::new(b"zoda-neg")),
            Err(ZodaError::IntersectionMismatch | ZodaError::MerkleY)
        ));

        // Forged `y_r` with valid Merkle proofs for the forged transcript -> rejected at ColumnCodeConsistency.
        {
            let mut t_f = BinTranscript::new(b"zoda-neg");
            absorb_zoda_header(&plan, &com, &mut t_f);
            t_f.absorb_ext(b"tzoda/r_col", &r_col);
            t_f.absorb_ext(b"tzoda/r_row", &r_row);
            let mut bad_yr = proof.y_r.clone();
            bad_yr[0] ^= BinExt::ONE;
            t_f.absorb_ext(b"tzoda/y_r", &bad_yr);
            t_f.absorb_ext(b"tzoda/w_r_prime", &proof.w_r_prime);
            let hr = plan.row_vars + plan.log_inv_rate_r;
            let hc = plan.col_vars + plan.log_inv_rate_c;
            let ri = draw_unique_samples(plan.sample_rows, hr, &mut t_f);
            let ci = draw_unique_samples(plan.sample_cols, hc, &mut t_f);
            let forged = ZodaSampleProof {
                y_r: bad_yr,
                w_r_prime: proof.w_r_prime.clone(),
                x_rows: ri.iter().map(|&r| state.x_row(r).to_vec()).collect(),
                y_cols: ci.iter().map(|&c| state.y_col(c).to_vec()).collect(),
                siblings_x: state.tree_x.open(&ri),
                siblings_y: state.tree_y.open(&ci),
                siblings_z: state.tree_z.open(&ri),
                pow_nonce: 0,
            };
            assert_eq!(
                verify_zoda_mle(&plan, &com, &r_row, &r_col, &forged, &mut BinTranscript::new(b"zoda-neg")),
                Err(ZodaError::ColumnCodeConsistency)
            );
        }

        // Forged `w_{r'}` with valid Merkle proofs -> rejected at RowCodeConsistency.
        {
            let mut t_f = BinTranscript::new(b"zoda-neg");
            absorb_zoda_header(&plan, &com, &mut t_f);
            t_f.absorb_ext(b"tzoda/r_col", &r_col);
            t_f.absorb_ext(b"tzoda/r_row", &r_row);
            let mut bad_wr = proof.w_r_prime.clone();
            bad_wr[0] ^= BinExt::ONE;
            t_f.absorb_ext(b"tzoda/y_r", &proof.y_r);
            t_f.absorb_ext(b"tzoda/w_r_prime", &bad_wr);
            let hr = plan.row_vars + plan.log_inv_rate_r;
            let hc = plan.col_vars + plan.log_inv_rate_c;
            let ri = draw_unique_samples(plan.sample_rows, hr, &mut t_f);
            let ci = draw_unique_samples(plan.sample_cols, hc, &mut t_f);
            let forged = ZodaSampleProof {
                y_r: proof.y_r.clone(),
                w_r_prime: bad_wr,
                x_rows: ri.iter().map(|&r| state.x_row(r).to_vec()).collect(),
                y_cols: ci.iter().map(|&c| state.y_col(c).to_vec()).collect(),
                siblings_x: state.tree_x.open(&ri),
                siblings_y: state.tree_y.open(&ci),
                siblings_z: state.tree_z.open(&ri),
                pow_nonce: 0,
            };
            assert_eq!(
                verify_zoda_mle(&plan, &com, &r_row, &r_col, &forged, &mut BinTranscript::new(b"zoda-neg")),
                Err(ZodaError::RowCodeConsistency)
            );
        }
    }
}

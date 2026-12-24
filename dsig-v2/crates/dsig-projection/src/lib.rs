// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proofs that `Y = X W^T` over the integers, for weights `W` that are committed once and stored packed.
//!
//! One sumcheck over the inner dimension takes a claim on `Y~` to one on `W~`, whatever the number of
//! rows of `X`. What a weight is stored as is a [`WeightFormat`]: it decodes a tile of blocks and folds
//! the tile's rows by a table of challenges ([`Tile::bind_rows`]), which is the only pass over the
//! weights the prover makes. [`mxfp4`] is the OCP microscaling format; `bonsai_model` has `PTQ1_0`.
//! [`mxfp4_dot`] has the rows of `X` in that format too, and the products rounded to BF16.
//!
//! * [`release`]: a Merkle tree over the tiles of a release, proofs one tile at a time, and routed
//!   mixture-of-experts blocks that touch only the experts some token was routed to.
//! * [`folded`]: a group of matrices in one WHIR table, all its claims opened together, for a verifier
//!   without the weights.
//!
//! The rows of `X` may belong to different requests: a window of `K` requests costs one pass over the
//! weights and one opening (`Dreggference.Moe.Window` in Lean).

#![deny(warnings)]

pub mod folded;
pub mod mxfp4;
pub mod mxfp4_dot;
pub mod release;

use dsig_field::fp::reduce128;
use dsig_field::keccak::{TurboShake256, turboshake256};
use dsig_field::transcript::Transcript as DsigTranscript;
pub use dsig_field::{ext5::Ext5 as B61Ext5, fp::Fp};
use dsig_whir::WhirParams;

/// `p = 2^61 - 2^54 + 1`.
pub const P61: u64 = dsig_field::fp::P;
const MASK61: u64 = (1 << 61) - 1;
/// Terms below `p` that can be added to a residue in a `u64` before [`reduce_p61_lt_8p`].
pub const LAZY_ADDS: usize = 7;

pub type Result<T> = std::result::Result<T, SumcheckVerifyError>;

/// How a release stores its weights: rows of blocks, each block `ELEMS` consecutive columns in `BYTES` bytes.
/// A decoded weight is an integer in a unit the format fixes.
pub trait WeightFormat {
    const NAME: &'static [u8];
    const ELEMS: usize;
    const BYTES: usize;
    type Tile: Tile;

    /// `raw` is `rows` whole rows. Refuses blocks that are not weights.
    fn decode(rows: usize, cols: usize, raw: &[u8]) -> Result<Self::Tile>;

    /// The bytes of `rows` rows of a matrix with `cols` columns.
    fn block_bytes(rows: usize, cols: usize) -> usize {
        rows * (cols / Self::ELEMS) * Self::BYTES
    }
}

/// Some rows of a weight matrix.
pub trait Tile: Sync {
    fn rows(&self) -> usize;
    fn cols(&self) -> usize;
    /// `sum_r eq[r] W[r][c]` for every column `c`.
    fn bind_rows(&self, eq: &[B61Ext5]) -> Vec<B61Ext5>;
    /// Write the weights row-major into `region`, `2^col_vars` cells to a row. The cells are zero before.
    fn fill(&self, region: &mut [Fp], col_vars: usize);
    /// A bound on `|W[r][c]|`.
    fn magnitude(&self) -> u64;
}

/// Structured error returned by Four-Russians sumcheck, stapled window, and VRF inverse-CDF verifiers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SumcheckVerifyError {
    InvalidShape(String),
    WeightCommitmentMismatch,
    ActivationCommitmentMismatch,
    OutputCommitmentMismatch,
    InitialClaimMismatch,
    RoundSumMismatch { round: usize },
    FinalEvaluationMismatch,
    WeightOpeningMismatch,
    ActivationOpeningMismatch,
    VrfServerCommitMismatch,
    VrfUniformMismatch,
    VrfCdfBoundViolation { c_lo: u64, c_hi: u64, u_t: u64 },
    VrfMerkleRootMismatch,
    VrfZeroProbabilityToken,
    VrfTotalMassMismatch,
    VrfPathLengthMismatch,
    VrfPaddingMassNonZero,
    VrfOverflow,
    /// The proof omits its `PTQ1_0` group-scale table and the verifier holds no table for that
    /// `scale_commit`.
    ScaleTableUnavailable,
}

impl std::fmt::Display for SumcheckVerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for SumcheckVerifyError {}


#[inline(always)]
pub fn reduce_p61_lt_8p(x: u64) -> u64 {
    let q = x >> 61;
    let r = (x & MASK61) + (q << 54) - q;
    if r >= P61 { r - P61 } else { r }
}


#[inline(always)]
fn ext5_to_bytes(e: B61Ext5) -> [u8; 40] {
    let limbs = e.to_raw_u64s();
    let mut out = [0u8; 40];
    for i in 0..5 {
        out[8 * i..8 * i + 8].copy_from_slice(&limbs[i].to_le_bytes());
    }
    out
}

/// Convert a signed `i64` activation or dot-product scalar into canonical `Fp` (`Fp61`).
#[inline(always)]
pub fn fp_from_i64(v: i64) -> Fp {
    Fp::from_i64(v)
}

/// Convert an arbitrary `i128` into canonical `Fp` (`Fp61`).
#[inline(always)]
pub fn fp_from_i128(v: i128) -> Fp {
    let r = reduce128(v.unsigned_abs());
    let c = if v < 0 && r != 0 { P61 - r } else { r };
    Fp::from_canonical(c).expect("reduced mod P61")
}

/// Convert a canonical `Fp` element back into centered signed `i64` in `[-(P61-1)/2, +(P61-1)/2]`.
#[inline(always)]
pub fn fp_to_centered_i64(v: Fp) -> i64 {
    let raw = v.value();
    if raw > P61 / 2 {
        -((P61 - raw) as i64)
    } else {
        raw as i64
    }
}


// =================================================================================================
// Domain-Separated TurboSHAKE256 Fiat-Shamir Transcript
// =================================================================================================

/// Running `TurboSHAKE256` Fiat-Shamir sponge transcript for Four-Russians sumchecks and stapled proofs.
#[derive(Clone, Debug)]
pub struct Transcript {
    state: [u8; 32],
    counter: u64,
}

impl Transcript {
    pub fn new(domain: &[u8]) -> Self {
        let mut state = [0u8; 32];
        let mut buf = Vec::with_capacity(24 + domain.len());
        buf.extend_from_slice(b"dww/4r-sumcheck/v2");
        buf.extend_from_slice(&(domain.len() as u32).to_le_bytes());
        buf.extend_from_slice(domain);
        turboshake256(&buf, 0x1F, &mut state);
        Self { state, counter: 0 }
    }

    pub fn absorb_bytes(&mut self, tag: &[u8], data: &[u8]) {
        let mut buf = Vec::with_capacity(44 + tag.len() + data.len());
        buf.extend_from_slice(&self.state);
        buf.extend_from_slice(&(tag.len() as u32).to_le_bytes());
        buf.extend_from_slice(tag);
        buf.extend_from_slice(&(data.len() as u64).to_le_bytes());
        buf.extend_from_slice(data);
        turboshake256(&buf, 0x1F, &mut self.state);
    }

    pub fn absorb_u64(&mut self, tag: &[u8], v: u64) {
        self.absorb_bytes(tag, &v.to_le_bytes());
    }

    pub fn absorb_ext5(&mut self, tag: &[u8], e: B61Ext5) {
        self.absorb_bytes(tag, &ext5_to_bytes(e));
    }

    /// Squeeze one canonical `B61Ext5` challenge via rejection-free 128-bit reduction (`bias < 2^-67`).
    pub fn challenge_ext5(&mut self, label: &[u8]) -> B61Ext5 {
        let ctr = self.counter;
        self.counter += 1;
        let mut inp = Vec::with_capacity(48 + label.len());
        inp.extend_from_slice(&self.state);
        inp.extend_from_slice(&(label.len() as u32).to_le_bytes());
        inp.extend_from_slice(label);
        inp.extend_from_slice(&ctr.to_le_bytes());
        let mut raw = [0u8; 80];
        turboshake256(&inp, 0x1F, &mut raw);
        let mut limbs = [0u64; 5];
        for i in 0..5 {
            let w = u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap());
            limbs[i] = reduce128(w);
        }
        self.absorb_bytes(b"chal", &raw);
        B61Ext5::from_raw_u64s(limbs).expect("canonical P61 limbs")
    }

    pub fn challenge_vec(&mut self, label: &[u8], n: usize) -> Vec<B61Ext5> {
        (0..n).map(|_| self.challenge_ext5(label)).collect()
    }

    pub fn digest(&self) -> [u8; 32] {
        self.state
    }
}


/// Expand the multilinear equality table `eq(r, i) = prod_b ((1 - r_b)(1 - i_b) + r_b * i_b)`
/// for `i = 0 .. (1 << r.len())` (LSB-first indexing: bit `b` of `i` matches `r[b]`).
pub fn eq_evals(r: &[B61Ext5]) -> Vec<B61Ext5> {
    assert!(r.len() < usize::BITS as usize, "equality table too large");
    let mut table = vec![B61Ext5::ZERO; 1usize << r.len()];
    table[0] = B61Ext5::ONE;
    for (bit, &ri) in r.iter().enumerate() {
        let (lo, hi) = table.split_at_mut(1usize << bit);
        for (v, next) in lo.iter_mut().zip(hi) {
            // v * (1 - ri) = v - v * ri. Reuse the high branch product.
            *next = *v * ri;
            *v = *v - *next;
        }
    }
    table
}


// Keep the canonical little-endian representation independent of host
// layout. Eight rate blocks amortize absorption without staging a full matrix.
pub fn absorb_le_words<T>(hash: &mut TurboShake256, values: &[T], encode: impl Fn(&T) -> [u8; 8]) {
    let mut buf = [0u8; 8 * dsig_field::keccak::RATE];
    for chunk in values.chunks(buf.len() / 8) {
        let bytes = &mut buf[..chunk.len() * 8];
        for (dst, value) in bytes.chunks_exact_mut(8).zip(chunk) {
            dst.copy_from_slice(&encode(value));
        }
        hash.absorb(bytes);
    }
}

/// Commit to an `Fp61` matrix/vector slice (`rows x cols`) using `TurboSHAKE256`.
pub fn commit_fp_matrix(tag: &[u8], rows: usize, cols: usize, data: &[Fp]) -> [u8; 32] {
    assert_eq!(data.len(), rows * cols);
    let mut hash = TurboShake256::new(0x1F);
    hash.absorb(tag).absorb_u64(rows as u64).absorb_u64(cols as u64);
    absorb_le_words(&mut hash, data, |x| x.value().to_le_bytes());
    hash.digest32()
}


#[inline]
pub fn eval_deg2_at(q0: B61Ext5, q1: B61Ext5, q2: B61Ext5, r: B61Ext5) -> B61Ext5 {
    let one = B61Ext5::ONE;
    let two = B61Ext5::from_u64(2);
    let inv2 = Fp::INV_2;
    let l0 = ((r - one) * (r - two)).mul_base(inv2);
    let l1 = B61Ext5::ZERO - (r * (r - two));
    let l2 = (r * (r - one)).mul_base(inv2);
    q0 * l0 + q1 * l1 + q2 * l2
}


/// Compute `log2(n.next_power_of_two())` (returns `0` for `n <= 1`).
#[inline]
pub fn log2_ceil(n: usize) -> usize {
    if n <= 1 {
        0
    } else {
        n.next_power_of_two().trailing_zeros() as usize
    }
}

pub fn bind_x_rows(x: &[Fp], t_tok: usize, cols: usize, r1: &[B61Ext5]) -> Vec<B61Ext5> {
    let k_pad = cols.next_power_of_two();
    let mut f = vec![B61Ext5::ZERO; k_pad];
    if t_tok == 1 {
        for k in 0..cols {
            f[k] = B61Ext5::from_base(x[k]);
        }
        return f;
    }
    let eq1 = eq_evals(r1);
    for t in 0..t_tok {
        let et = eq1[t];
        let row = &x[t * cols..(t + 1) * cols];
        for k in 0..cols {
            f[k] = f[k] + et.mul_base(row[k]);
        }
    }
    f
}

pub fn eval_y_mle(y: &[Fp], t_tok: usize, rows: usize, r1: &[B61Ext5], r2: &[B61Ext5]) -> B61Ext5 {
    let eq1 = if t_tok <= 1 { vec![B61Ext5::ONE] } else { eq_evals(r1) };
    let eq2 = eq_evals(r2);
    let mut total = B61Ext5::ZERO;
    for t in 0..t_tok {
        let row = &y[t * rows..(t + 1) * rows];
        let mut inner = B61Ext5::ZERO;
        for j in 0..rows {
            inner = inner + eq2[j].mul_base(row[j]);
        }
        total = total + eq1[t] * inner;
    }
    total
}

pub fn eval_x_mle(x: &[Fp], t_tok: usize, cols: usize, r1: &[B61Ext5], r3: &[B61Ext5]) -> B61Ext5 {
    let eq3 = eq_evals(r3);
    let fx = bind_x_rows(x, t_tok, cols, r1);
    fx.iter()
        .zip(eq3.iter())
        .fold(B61Ext5::ZERO, |acc, (&fk, &ek)| acc + fk * ek)
}


/// Domain of [`commit_fp_matrix`] for activations.
pub const ACTIVATION_COMMIT_DOMAIN: &[u8] = b"dww/4r-act/v1";

/// Smallest table WHIR has a shipped schedule for in both modes.
pub const MIN_WHIR_TABLE_VARS: usize = 8;
/// Largest shipped WHIR schedule (`2^30` cells).
pub const MAX_WHIR_TABLE_VARS: usize = 30;
/// Largest token count of one projection.
pub const MAX_PREFILL_TOKENS: usize = 1 << 16;


// =================================================================================================
// Table layout: power-of-two slots aligned to their own size
// =================================================================================================

/// One `rows x cols` matrix in a [`TableLayout`]: cell `(r, c)` is table index
/// `offset + r * 2^col_vars + c`, and `offset` is a multiple of `2^(row_vars + col_vars)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableSlot {
    pub rows: usize,
    pub cols: usize,
    pub row_vars: usize,
    pub col_vars: usize,
    pub offset: usize,
}

impl TableSlot {
    pub fn vars(&self) -> usize {
        self.row_vars + self.col_vars
    }
}

/// Several matrices in one multilinear table of `2^num_vars` cells. Slots are placed largest
/// first, so each lands on a multiple of its own size and a claim on matrix `i` at `(r_row, r_col)`
/// is a claim on the table at [`TableLayout::point`] (the slot's high variables fixed to the bits
/// of `offset >> vars`). Cells outside every slot are zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableLayout {
    pub num_vars: usize,
    pub slots: Vec<TableSlot>,
}

impl TableLayout {
    /// The layout of `shapes` (`(rows, cols)` each), in the given order.
    pub fn plan(shapes: &[(usize, usize)]) -> Result<Self> {
        if shapes.is_empty() || shapes.iter().any(|&(r, c)| r == 0 || c == 0) {
            return Err(SumcheckVerifyError::InvalidShape("table layout needs non-empty matrices".into()));
        }
        let mut slots: Vec<TableSlot> = shapes
            .iter()
            .map(|&(rows, cols)| TableSlot { rows, cols, row_vars: log2_ceil(rows), col_vars: log2_ceil(cols), offset: 0 })
            .collect();
        if slots.iter().any(|s| s.vars() > MAX_WHIR_TABLE_VARS) {
            return Err(SumcheckVerifyError::InvalidShape("matrix exceeds the largest WHIR table".into()));
        }
        let mut order: Vec<usize> = (0..slots.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(slots[i].vars()));
        let mut next = 0usize;
        for i in order {
            slots[i].offset = next;
            next += 1usize << slots[i].vars();
        }
        let num_vars = log2_ceil(next).max(MIN_WHIR_TABLE_VARS);
        if num_vars > MAX_WHIR_TABLE_VARS {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "joint table needs 2^{num_vars} cells (> 2^{MAX_WHIR_TABLE_VARS})"
            )));
        }
        Ok(Self { num_vars, slots })
    }

    /// The table point of matrix `slot` at row point `r_row` and column point `r_col`.
    pub fn point(&self, slot: usize, r_row: &[B61Ext5], r_col: &[B61Ext5]) -> Vec<B61Ext5> {
        let s = &self.slots[slot];
        assert!(r_row.len() == s.row_vars && r_col.len() == s.col_vars, "slot point arity");
        let mut pt = Vec::with_capacity(self.num_vars);
        pt.extend_from_slice(r_col);
        pt.extend_from_slice(r_row);
        let hi = s.offset >> s.vars();
        pt.extend((0..self.num_vars - s.vars()).map(|b| B61Ext5::from_u64(((hi >> b) & 1) as u64)));
        pt
    }

    /// Canonical bytes: `num_vars`, slot count, then `(rows, cols, offset)` per slot.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 + 24 * self.slots.len());
        out.extend_from_slice(&(self.num_vars as u64).to_le_bytes());
        out.extend_from_slice(&(self.slots.len() as u64).to_le_bytes());
        for s in &self.slots {
            out.extend_from_slice(&(s.rows as u64).to_le_bytes());
            out.extend_from_slice(&(s.cols as u64).to_le_bytes());
            out.extend_from_slice(&(s.offset as u64).to_le_bytes());
        }
        out
    }

    pub fn zero_table(&self) -> Vec<Fp> {
        vec![Fp::ZERO; 1usize << self.num_vars]
    }

    /// Copy a row-major `rows x cols` matrix into its slot.
    pub fn fill_dense(&self, table: &mut [Fp], slot: usize, data: &[Fp]) {
        let s = &self.slots[slot];
        debug_assert_eq!(data.len(), s.rows * s.cols);
        let stride = 1usize << s.col_vars;
        for (r, row) in data.chunks_exact(s.cols).enumerate() {
            let at = s.offset + r * stride;
            table[at..at + s.cols].copy_from_slice(row);
        }
    }
}

pub fn whir_params(num_vars: usize, zk: bool) -> Result<WhirParams> {
    WhirParams::new(num_vars, zk)
        .map_err(|e| SumcheckVerifyError::InvalidShape(format!("no shipped WHIR schedule for 2^{num_vars} (zk={zk}): {e:?}")))
}


/// A WHIR transcript chained to the current state of the outer transcript.
pub fn chained_whir_transcript(tr: &Transcript, domain: &[u8]) -> DsigTranscript {
    let mut t = DsigTranscript::new(domain);
    t.absorb(b"4r-state", &tr.digest());
    t
}


/// One inner-dimension sumcheck over `f(k) = X~(r_t, k)`, `g(k) = W~(r_n, k)` (both `2^log_k`).
pub fn prove_inner_sumcheck(
    tr: &mut Transcript,
    mut f: Vec<B61Ext5>,
    mut g: Vec<B61Ext5>,
    log_k: usize,
) -> (Vec<(B61Ext5, B61Ext5, B61Ext5)>, Vec<B61Ext5>, B61Ext5, B61Ext5) {
    let mut round_polys = Vec::with_capacity(log_k);
    let mut r_k = Vec::with_capacity(log_k);
    let mut len = f.len();
    for _ in 0..log_k {
        let half = len / 2;
        let (mut q0, mut q1, mut q2) = (B61Ext5::ZERO, B61Ext5::ZERO, B61Ext5::ZERO);
        for b in 0..half {
            let (f0, f1, g0, g1) = (f[2 * b], f[2 * b + 1], g[2 * b], g[2 * b + 1]);
            q0 = q0 + f0 * g0;
            q1 = q1 + f1 * g1;
            q2 = q2 + (f1 + f1 - f0) * (g1 + g1 - g0);
        }
        tr.absorb_ext5(b"q0", q0);
        tr.absorb_ext5(b"q1", q1);
        tr.absorb_ext5(b"q2", q2);
        let r = tr.challenge_ext5(b"r_k");
        round_polys.push((q0, q1, q2));
        r_k.push(r);
        for b in 0..half {
            f[b] = f[2 * b] + (f[2 * b + 1] - f[2 * b]) * r;
            g[b] = g[2 * b] + (g[2 * b + 1] - g[2 * b]) * r;
        }
        len = half;
    }
    (round_polys, r_k, f[0], g[0])
}


#[cfg(test)]
mod tests;

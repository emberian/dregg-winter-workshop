//! Zero-extra-column multiplicative char-2 multiset channel ([`ChannelCo`]).
//!
//! In characteristic 2, additive LogUp (`sum 1 / (gamma + x)`) cancels duplicated elements modulo 2
//! (`1 + 1 = 0`), making multiset balance unsound. Over the UFD `GF(2^320)[gamma]`, the grand
//! product
//!
//! ```text
//!   prod_{a in Emit} (gamma + a) == prod_{b in Recv} (gamma + b)
//! ```
//!
//! enforces exact `N`-multiset equality (with soundness error `<= max(|Emit|, |Recv|) / 2^320`)
//! using **zero** extra committed table columns and **zero** Twist columns.
//!
//! Each [`ChannelPort`] points directly into an existing committed segment `seg`: row `r` carries an
//! enable bit `en(r) in {0, 1}` at `(r << row_stride_vars) | en_bit_offset` and `W` 64-bit tuple
//! words `w_t(r)` at `(r << row_stride_vars) | (word_offsets[t] + j)` (`j in 0..64`). Inactive
//! regions (`num_rows == 0`) contribute the empty product `BinExt::ONE` with 0 prover work and 0
//! segment claims.
//!
//! On the boolean hypercube `r in {0, 1}^{row_vars}`, the leaf factor
//!
//! ```text
//!   L_p(r) = 1 ^ en(r) * (gamma ^ 1 ^ T_p(r)),   T_p(r) = sum_{t=0}^{W-1} alpha^{t+1} * w_t(r)
//! ```
//!
//! equals `1` when `en(r) == 0` and `gamma ^ T_p(r)` when `en(r) == 1`. Its multilinear extension
//! at the GKR leaf challenge `rho_r` is reduced by ONE degree-3 sumcheck to `(en~(r*), T_p~(r*))`
//! at the SAME row point `r*`, which then batch into ONE linear claim against the committed bits:
//!
//! * [`ChannelCo`] (transparent, aliased as [`RaggedChannelCo`]): batches ALL active emit and receive
//!   ports of unequal depths `k_u <= n_max` into **one shared `n_max`-layer `OnePad_ν` ragged
//!   grand-product GKR walk** (Binius64 Appendix C, low-bit `OnePad_ν(f)[(i', i)] = 1 ^ (f[i] ^ 1)
//!   * eq_ν(0^ν, i')` in characteristic 2, zero padded array materialization, `O(sum_u 2^{k_u})`
//!   prover RAM & work), followed by per-port degree-3 row sumcheck + `row_stride_vars`-round
//!   degree-2 column sumcheck, emitting one [`Claim`] per active port and `0` claims for inactive
//!   ports.

use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL_CHANNEL: &[u8] = b"dsig-spine/channel/v2";
const LABEL_PRODS: &[u8] = b"dsig-spine/channel/prods";
const LABEL_GKR: &[u8] = b"dsig-spine/channel/ragged-gkr";
const LABEL_LEAF_SC: &[u8] = b"dsig-spine/channel/leaf-sc";
const LABEL_LEAF_FINALS: &[u8] = b"dsig-spine/channel/leaf-finals";
const LABEL_COL_SC: &[u8] = b"dsig-spine/channel/col-sc";
const LABEL_COL_FINAL: &[u8] = b"dsig-spine/channel/col-final";

const PROOF_MAGIC: &[u8; 4] = b"CHN2";
const MAX_ROW_STRIDE_VARS: usize = 30;
const MAX_ROW_VARS: usize = 30;

/// Errors returned by [`ChannelCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ChannelError {
    /// A port's segment, row count, stride, or bit offsets are invalid or out of bounds.
    PortShape,
    /// The emit and receive grand products disagree (unbalanced multiset or multiplicity tamper).
    ProductMismatch,
    /// A blinded grand-product output vanished (`U * P == 0`).
    ZeroProduct,
    /// Proof structure or round count does not match the public channel geometry.
    ProofShape,
    /// Grand-product GKR verification failed.
    Gkr,
    /// Degree-3 row leaf sumcheck failed its final evaluation check.
    LeafFinal,
    /// Degree-2 column or linear reduction failed its final evaluation check.
    LinearFinal,
    /// A zero-knowledge blinding non-degeneracy condition failed.
    Blinding,
}

/// Endpoint descriptor reading a batch of rows from a committed segment `seg`.
///
/// Row `r in 0..num_rows` lives at bit base `r << row_stride_vars` inside `seg`:
/// * enable bit `en(r)` at bit offset `(r << row_stride_vars) | en_bit_offset`;
/// * `W` 64-bit little-endian tuple words `w_0(r), ..., w_{W-1}(r)` at
///   `(r << row_stride_vars) | (word_offsets[t] + j)` for `j in 0..64`.
///
/// Setting `num_rows = 0` marks an inactive region that contributes `BinExt::ONE` with 0 prover
/// work and 0 segment claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelPort {
    pub seg: SegId,
    /// `0` (inactive region) or a power of two `1 << row_vars`.
    pub num_rows: usize,
    /// Log2 bit stride between consecutive rows inside `seg`.
    pub row_stride_vars: usize,
    /// Bit offset of `en(r)` within a row (`< 1 << row_stride_vars`).
    pub en_bit_offset: usize,
    /// Bit offsets within a row of the `W` 64-bit tuple words (each `off + 64 <= 1 << row_stride_vars`).
    pub word_offsets: Vec<usize>,
}

impl ChannelPort {
    /// Construct and validate a [`ChannelPort`].
    pub fn new(
        seg: SegId,
        num_rows: usize,
        row_stride_vars: usize,
        en_bit_offset: usize,
        word_offsets: Vec<usize>,
    ) -> Result<Self, ChannelError> {
        let port = Self { seg, num_rows, row_stride_vars, en_bit_offset, word_offsets };
        port.validate_geometry()?;
        Ok(port)
    }

    /// Construct a control-flow-oblivious [`ChannelPort`] padded to the fixed public `CondSClk`
    /// envelope `1 << row_vars_envelope` (`>= 1` rows; disabled/untaken rows carry `en(r) = 0` and
    /// contribute multiplicative factor `1` without revealing active row counts).
    pub fn with_envelope(
        seg: SegId,
        row_vars_envelope: usize,
        row_stride_vars: usize,
        en_bit_offset: usize,
        word_offsets: Vec<usize>,
    ) -> Result<Self, ChannelError> {
        if row_vars_envelope > MAX_ROW_VARS {
            return Err(ChannelError::PortShape);
        }
        Self::new(seg, 1usize << row_vars_envelope, row_stride_vars, en_bit_offset, word_offsets)
    }

    /// Convenience constructor for an inactive region (`num_rows == 0`, 0 prover work, 0 claims).
    pub fn inactive(seg: SegId) -> Self {
        Self { seg, num_rows: 0, row_stride_vars: 0, en_bit_offset: 0, word_offsets: Vec::new() }
    }

    /// Convenience constructor for a word-aligned segment (such as [`crate::word_ops::SimdWordAndCo`])
    /// where each row has `2^word_vars` 64-bit words, the enable bit is bit `en_bit` (`0..64`) of
    /// word `en_word`, and tuple words are at indices `tuple_words`.
    pub fn from_word_layout(
        seg: SegId,
        num_rows: usize,
        word_vars: usize,
        en_word: usize,
        en_bit: usize,
        tuple_words: &[usize],
    ) -> Result<Self, ChannelError> {
        if en_bit >= 64 {
            return Err(ChannelError::PortShape);
        }
        let row_stride_vars = 6usize.checked_add(word_vars).ok_or(ChannelError::PortShape)?;
        let en_bit_offset = en_word.checked_shl(6).and_then(|b| b.checked_add(en_bit)).ok_or(ChannelError::PortShape)?;
        let mut word_offsets = Vec::with_capacity(tuple_words.len());
        for &w in tuple_words {
            word_offsets.push(w.checked_shl(6).ok_or(ChannelError::PortShape)?);
        }
        Self::new(seg, num_rows, row_stride_vars, en_bit_offset, word_offsets)
    }

    /// Word-aligned control-flow-oblivious [`ChannelPort`] fixed to public `row_vars_envelope`
    /// (`num_rows = 1 << row_vars_envelope >= 1`).
    pub fn from_word_layout_envelope(
        seg: SegId,
        row_vars_envelope: usize,
        word_vars: usize,
        en_word: usize,
        en_bit: usize,
        tuple_words: &[usize],
    ) -> Result<Self, ChannelError> {
        if row_vars_envelope > MAX_ROW_VARS {
            return Err(ChannelError::PortShape);
        }
        Self::from_word_layout(seg, 1usize << row_vars_envelope, word_vars, en_word, en_bit, tuple_words)
    }

    #[inline]
    pub fn is_active(&self) -> bool {
        self.num_rows > 0
    }

    #[inline]
    pub fn row_vars(&self) -> usize {
        if self.num_rows == 0 { 0 } else { self.num_rows.trailing_zeros() as usize }
    }

    fn validate_geometry(&self) -> Result<(), ChannelError> {
        if self.row_stride_vars > MAX_ROW_STRIDE_VARS {
            return Err(ChannelError::PortShape);
        }
        if self.num_rows == 0 {
            return Ok(());
        }
        if !self.num_rows.is_power_of_two() {
            return Err(ChannelError::PortShape);
        }
        let stride_bits = 1usize << self.row_stride_vars;
        if self.en_bit_offset >= stride_bits {
            return Err(ChannelError::PortShape);
        }
        for &off in &self.word_offsets {
            if off.checked_add(64).is_none_or(|end| end > stride_bits) {
                return Err(ChannelError::PortShape);
            }
        }
        Ok(())
    }

    fn validate_in_layout(&self, layout: &Layout) -> Result<(), ChannelError> {
        self.validate_geometry()?;
        if self.num_rows == 0 {
            return Ok(());
        }
        let Some(seg) = layout.segments().get(self.seg.0) else {
            return Err(ChannelError::PortShape);
        };
        let need_vars = self.row_stride_vars.checked_add(self.row_vars()).ok_or(ChannelError::PortShape)?;
        if seg.vars < need_vars {
            return Err(ChannelError::PortShape);
        }
        Ok(())
    }

    fn absorb(&self, label: &[u8], t: &mut BinTranscript) {
        t.absorb_word(label, self.seg.0 as u64);
        t.absorb_count(label, self.num_rows);
        t.absorb_word(label, self.row_stride_vars as u64);
        t.absorb_word(label, self.en_bit_offset as u64);
        t.absorb_count(label, self.word_offsets.len());
        for &off in &self.word_offsets {
            t.absorb_word(label, off as u64);
        }
    }
}

#[inline]
fn read_bit(words: &[u64], idx: usize) -> bool {
    ((words[idx >> 6] >> (idx & 63)) & 1) == 1
}

#[inline]
fn read_u64_at(words: &[u64], bit_off: usize) -> u64 {
    let w = bit_off >> 6;
    let shift = bit_off & 63;
    if shift == 0 {
        words[w]
    } else {
        (words[w] >> shift) | (words[w + 1] << (64 - shift))
    }
}

fn alpha_powers(alpha: BinExt, count: usize) -> Vec<BinExt> {
    let mut out = Vec::with_capacity(count);
    let mut cur = alpha;
    for _ in 0..count {
        out.push(cur);
        cur *= alpha;
    }
    out
}

fn max_tuple_width(emit: &[ChannelPort], recv: &[ChannelPort]) -> usize {
    emit.iter()
        .chain(recv.iter())
        .filter(|p| p.is_active())
        .map(|p| p.word_offsets.len())
        .max()
        .unwrap_or(0)
}

/// Evaluate row tuples `(en(r), T_p(r), L_p(r))` for an active port (transparent mode).
fn eval_port_rows(
    port: &ChannelPort,
    seg_words: &[u64],
    alpha_pows: &[BinExt],
    gamma: BinExt,
) -> (Vec<bool>, Vec<BinExt>, Vec<BinExt>, BinExt) {
    let n = port.num_rows;
    let stride = port.row_stride_vars;
    let mut ens = Vec::with_capacity(n);
    let mut ts = Vec::with_capacity(n);
    let mut leaves = Vec::with_capacity(n);
    let mut prod = BinExt::ONE;
    for r in 0..n {
        let row_base = r << stride;
        let en = read_bit(seg_words, row_base | port.en_bit_offset);
        let mut t_val = BinExt::ZERO;
        for (idx, &off) in port.word_offsets.iter().enumerate() {
            let w = read_u64_at(seg_words, row_base | off);
            if w != 0 {
                t_val ^= alpha_pows[idx].mul_gf64(GF2_64(w));
            }
        }
        let leaf = if en { gamma ^ t_val } else { BinExt::ONE };
        ens.push(en);
        ts.push(t_val);
        leaves.push(leaf);
        prod *= leaf;
    }
    (ens, ts, leaves, prod)
}

/// Evaluate the column linear weight `W_col~(rho_col)` for `en(r) ^ beta * T_p(r)` in
/// `O(W * row_stride_vars)`.
fn eval_col_weight(rho_col: &[BinExt], beta: BinExt, alpha_pows: &[BinExt], port: &ChannelPort) -> BinExt {
    let mut acc = eq_at_index(rho_col, port.en_bit_offset);
    if port.word_offsets.is_empty() {
        return acc;
    }
    let aligned_basis_dot = if rho_col.len() >= 6 {
        let eq_lo = eq_table(&rho_col[..6]);
        Some((0..64usize).fold(BinExt::ZERO, |sum, j| sum ^ eq_lo[j].mul_gf64(GF2_64(1u64 << j))))
    } else {
        None
    };
    let mut tuple_sum = BinExt::ZERO;
    for (idx, &off) in port.word_offsets.iter().enumerate() {
        let w_eval = if (off & 63) == 0 {
            if let Some(dot) = aligned_basis_dot {
                eq_at_index(&rho_col[6..], off >> 6) * dot
            } else {
                BinExt::ZERO
            }
        } else {
            (0..64usize).fold(BinExt::ZERO, |sum, j| sum ^ eq_at_index(rho_col, off + j).mul_gf64(GF2_64(1u64 << j)))
        };
        tuple_sum ^= alpha_pows[idx] * w_eval;
    }
    acc ^= beta * tuple_sum;
    acc
}

/// Degree-3 sumcheck oracle for `sum_x e[x] * a[x] * b[x]`.
struct BilinearOracle {
    e: Vec<BinExt>,
    a: Vec<BinExt>,
    b: Vec<BinExt>,
}

impl BilinearOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 3);
        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);
        let half = self.e.len() / 2;
        let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for k in 0..half {
            let (e0, e1) = (self.e[2 * k], self.e[2 * k + 1]);
            let (a0, a1) = (self.a[2 * k], self.a[2 * k + 1]);
            let (b0, b1) = (self.b[2 * k], self.b[2 * k + 1]);
            s0 ^= e0 * a0 * b0;
            s1 ^= e1 * a1 * b1;
            let (de, da, db) = (e0 ^ e1, a0 ^ a1, b0 ^ b1);
            s2 ^= (e0 ^ (x2 * de)) * (a0 ^ (x2 * da)) * (b0 ^ (x2 * db));
            s3 ^= (e0 ^ (x3 * de)) * (a0 ^ (x3 * da)) * (b0 ^ (x3 * db));
        }
        vec![s0, s1, s2, s3]
    }

    fn bind(&mut self, r: BinExt) {
        self.e = fold(&self.e, r);
        self.a = fold(&self.a, r);
        self.b = fold(&self.b, r);
    }
}

#[inline]
fn quad_next_claim(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

fn prove_quad(
    mut w: Vec<BinExt>,
    mut m: Vec<BinExt>,
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let size = w.len();
    debug_assert!(size.is_power_of_two() && m.len() == size);
    let vars = size.trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let [c0, c2] = BinExt::pair_products_c02(&w, &m);
        let msg = [c0, c2];
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

fn verify_quad(
    mut claim: BinExt,
    rounds: &[[BinExt; 2]],
    vars: usize,
    label: &[u8],
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, BinExt)> {
    if rounds.len() != vars {
        return None;
    }
    let mut point = Vec::with_capacity(vars);
    for &msg in rounds {
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        claim = quad_next_claim(claim, msg, r);
        point.push(r);
    }
    Some((point, claim))
}

/// Fold `seg_words` across `eq_r_star` over `r in 0..num_rows` into a column vector of length
/// `1 << row_stride_vars` using zero field multiplications (XOR accumulation on set bits).
fn fold_rows_to_cols(port: &ChannelPort, seg_words: &[u64], eq_r_star: &[BinExt]) -> Vec<BinExt> {
    let stride = port.row_stride_vars;
    let col_size = 1usize << stride;
    let mut m_col = vec![BinExt::ZERO; col_size];
    if stride >= 6 {
        let words_per_row = col_size >> 6;
        for (r, &eq_r) in eq_r_star.iter().enumerate() {
            if eq_r == BinExt::ZERO {
                continue;
            }
            let row_word_base = r * words_per_row;
            for w_idx in 0..words_per_row {
                let mut rem = seg_words[row_word_base + w_idx];
                let col_base = w_idx << 6;
                while rem != 0 {
                    let b = rem.trailing_zeros() as usize;
                    m_col[col_base | b] ^= eq_r;
                    rem &= rem - 1;
                }
            }
        }
    } else {
        for (r, &eq_r) in eq_r_star.iter().enumerate() {
            if eq_r == BinExt::ZERO {
                continue;
            }
            let row_base = r << stride;
            for c in 0..col_size {
                if read_bit(seg_words, row_base | c) {
                    m_col[c] ^= eq_r;
                }
            }
        }
    }
    m_col
}

// ------------------------------------------------------------------------------------------------
// Batched unequal-depth `OnePad_ν` grand-product GKR (Binius64 Appendix C, char 2)
// ------------------------------------------------------------------------------------------------

/// One layer of a batched unequal-depth `OnePad_ν` grand-product GKR walk.
///
/// Layer `j` (counting from root `j = n_max` down to `j = 1`) runs `(n_max - j)` node MLE-check
/// rounds (binding high-to-low node bits) followed by `kappa` selector MLE-check rounds (binding
/// high-to-low port selector bits). Each MLE-check round sends `2` field elements (`[r0, r2]` when
/// the claim coordinate is nonzero, or `[r1, r2]` when it is zero), followed by the two folded
/// child evaluations `[beta_0, beta_1]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaggedGpLayer {
    pub rounds: Vec<[BinExt; 2]>,
    pub children: [BinExt; 2],
}

impl RaggedGpLayer {
    pub fn byte_len(&self) -> usize {
        BIN_EXT_BYTES * (2 * self.rounds.len() + 2)
    }
}

/// Shared `n_max`-layer `OnePad_ν` ragged grand-product GKR proof across `N >= 1` ports of
/// unequal depths `k_u <= n_max`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaggedGrandProductProof {
    pub layers: Vec<RaggedGpLayer>,
    /// Padded leaf evaluations `alpha'_u = L'_u~(rho^(0))` (`len == N` when `n_max > 0`, empty when `n_max == 0`).
    pub padded_leaf_evals: Vec<BinExt>,
}

impl RaggedGrandProductProof {
    pub fn byte_len(&self) -> usize {
        self.layers.iter().map(RaggedGpLayer::byte_len).sum::<usize>()
            + BIN_EXT_BYTES * self.padded_leaf_evals.len()
    }

    fn write_to(&self, w: &mut Writer) {
        w.count(self.layers.len());
        for layer in &self.layers {
            w.count(layer.rounds.len());
            for r in &layer.rounds {
                w.exts(r);
            }
            w.exts(&layer.children);
        }
        w.count(self.padded_leaf_evals.len());
        w.exts(&self.padded_leaf_evals);
    }

    fn read_from(r: &mut Reader<'_>) -> Option<Self> {
        let n_layers = r.count_within(usize::MAX, 2 * BIN_EXT_BYTES)?;
        let mut layers = Vec::with_capacity(n_layers);
        for _ in 0..n_layers {
            let n_rounds = r.count()?;
            let round_elems = r.exts(n_rounds.checked_mul(2)?)?;
            let rounds = round_elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
            let children: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
            layers.push(RaggedGpLayer { rounds, children });
        }
        let n_evals = r.count()?;
        let padded_leaf_evals = r.exts(n_evals)?;
        Some(Self { layers, padded_leaf_evals })
    }
}

/// Fold the high bit of `v` (length `2 * half`) in-place at `r`: `v[k] <- v[k] ^ r * (v[k] ^ v[k + half])`.
#[inline]
fn fold_high_in_place(v: &mut Vec<BinExt>, r: BinExt) {
    let half = v.len() / 2;
    for k in 0..half {
        let lo = v[k];
        let diff = lo ^ v[k + half];
        v[k] = if diff == BinExt::ZERO { lo } else { lo ^ (r * diff) };
    }
    v.truncate(half);
}

/// Shrink `eq_table(&pt[0..s])` to `eq_table(&pt[0..s-1])` in-place with zero multiplications:
/// `(1 ^ pt[s-1]) * E_{s-1}[k] ^ pt[s-1] * E_{s-1}[k] == E_{s-1}[k]`.
#[inline]
fn shrink_eq_high_in_place(e: &mut Vec<BinExt>) {
    let half = e.len() / 2;
    for k in 0..half {
        let hi = e[k + half];
        e[k] ^= hi;
    }
    e.truncate(half);
}

/// Advance one Gruen degree-2 MLE-check round in characteristic 2.
///
/// The claim is `claim = (1 ^ coord) * R(0) ^ coord * R(1) = r0 ^ coord * (r1 ^ r2)` for
/// `R(X) = r0 ^ r1 * X ^ r2 * X^2`. When `coord != 0`, `msg = [r0, r2]` uniquely determines
/// `r1 = (claim ^ r0) * coord^{-1} ^ r2`; when `coord == 0`, `msg = [r1, r2]` and `r0 = claim`.
#[inline]
fn verify_mle_round(claim: BinExt, coord: BinExt, msg: [BinExt; 2], r: BinExt) -> BinExt {
    let (r0, r1, r2) = if coord != BinExt::ZERO {
        let [r0, r2] = msg;
        let r1 = ((claim ^ r0) * coord.inverse()) ^ r2;
        (r0, r1, r2)
    } else {
        let [r1, r2] = msg;
        (claim, r1, r2)
    };
    r0 ^ (r * (r1 ^ (r * r2)))
}

fn bind_ragged_gkr_header(depths: &[usize], outputs: &[BinExt], label: &[u8], t: &mut BinTranscript) -> usize {
    let n_max = depths.iter().copied().max().unwrap_or(0);
    t.absorb_count(label, depths.len());
    t.absorb_word(label, n_max as u64);
    for &k in depths {
        t.absorb_word(label, k as u64);
    }
    t.absorb_ext(label, outputs);
    n_max
}

enum PortLayerState {
    Real {
        eta: usize,
        q_u: BinExt,
        rem_real: usize,
        e_real: Vec<BinExt>,
        a: Vec<BinExt>,
        b: Vec<BinExt>,
    },
    Pad {
        g0: BinExt,
        g1: BinExt,
        sum_g: BinExt,
        prod_d: BinExt,
        e_bound: BinExt,
        rem_pad: usize,
    },
}

/// Prove the grand products of `port_leaves` (`N >= 1` ports of unequal power-of-two lengths
/// `2^{k_u}`, `k_u <= n_max`) in **one shared `n_max`-layer `OnePad_ν` GKR walk**.
///
/// Zero padded arrays are materialized: each port `u` allocates only its unpadded `O(2^{k_u})`
/// product tree and executes `O(1)` scalar updates during its top `eta_u = n_max - k_u`
/// pure-padding layers and padding rounds. Returns the proof and the unpadded per-port leaf claims
/// `(rho_u, L_u~(rho_u))` where `rho_u = rho^(0)[eta_u..n_max]` are nested suffixes of the common
/// leaf point `rho^(0)`.
pub fn prove_ragged_grand_product(
    port_leaves: Vec<Vec<BinExt>>,
    outputs: &[BinExt],
    label: &[u8],
    t: &mut BinTranscript,
) -> Result<(RaggedGrandProductProof, Vec<(Vec<BinExt>, BinExt)>), ChannelError> {
    let n_ports = port_leaves.len();
    if n_ports == 0 || outputs.len() != n_ports {
        return Err(ChannelError::PortShape);
    }
    let mut depths = Vec::with_capacity(n_ports);
    for leaves in &port_leaves {
        if leaves.is_empty() || !leaves.len().is_power_of_two() {
            return Err(ChannelError::PortShape);
        }
        depths.push(leaves.len().trailing_zeros() as usize);
    }
    let n_max = bind_ragged_gkr_header(&depths, outputs, label, t);
    if n_max == 0 {
        let claims = outputs.iter().map(|&p| (Vec::new(), p)).collect();
        return Ok((RaggedGrandProductProof { layers: Vec::new(), padded_leaf_evals: Vec::new() }, claims));
    }

    // Build ONLY the unpadded product trees `L_u^(0) .. L_u^(k_u - 1)` using high-bit pairing
    // `L_u^(j)[i] = L_u^(j-1)[i] * L_u^(j-1)[i + half]`, matching low-bit `OnePad_ν` (Lemma C.1).
    let mut port_trees: Vec<Vec<Vec<BinExt>>> = Vec::with_capacity(n_ports);
    let mut actual_prods: Vec<BinExt> = Vec::with_capacity(n_ports);
    for (leaves, &k_u) in port_leaves.into_iter().zip(&depths) {
        if k_u == 0 {
            actual_prods.push(leaves[0]);
            port_trees.push(Vec::new());
            continue;
        }
        let mut tree = Vec::with_capacity(k_u);
        tree.push(leaves);
        for _ in 1..k_u {
            let prev = tree.last().expect("prev layer");
            let half = prev.len() / 2;
            let mut next = Vec::with_capacity(half);
            for i in 0..half {
                let a = prev[i];
                let b = prev[i + half];
                next.push(if a == BinExt::ONE {
                    b
                } else if b == BinExt::ONE {
                    a
                } else {
                    a * b
                });
            }
            tree.push(next);
        }
        let top = tree.last().expect("top layer");
        debug_assert_eq!(top.len(), 2);
        actual_prods.push(top[0] * top[1]);
        port_trees.push(tree);
    }

    let kappa = n_ports.next_power_of_two().trailing_zeros() as usize;
    let mut sigma = t.challenge_exts(kappa);
    let eq_sigma_init = eq_table(&sigma);
    let mut claim = BinExt::ZERO;
    for u in 0..n_ports {
        claim ^= eq_sigma_init[u] * outputs[u];
    }
    let mut rho: Vec<BinExt> = Vec::with_capacity(n_max);
    let mut layers = Vec::with_capacity(n_max);
    let mut padded_leaf_evals = Vec::new();

    for j in (1..=n_max).rev() {
        let d = n_max - j;
        debug_assert_eq!(rho.len(), d);
        let eq_sigma = eq_table(&sigma);
        let mut pref_zero = Vec::with_capacity(d + 1);
        pref_zero.push(BinExt::ONE);
        for &rc in &rho {
            pref_zero.push(*pref_zero.last().unwrap() * (BinExt::ONE ^ rc));
        }

        let mut states = Vec::with_capacity(n_ports);
        for u in 0..n_ports {
            let k_u = depths[u];
            if j > k_u {
                let g0 = actual_prods[u];
                states.push(PortLayerState::Pad {
                    g0,
                    g1: BinExt::ONE,
                    sum_g: g0 ^ BinExt::ONE,
                    prod_d: BinExt::ZERO,
                    e_bound: BinExt::ONE,
                    rem_pad: d,
                });
            } else {
                let eta = n_max - k_u;
                let m = k_u - j;
                let mut layer_vec = port_trees[u].pop().expect("real layer");
                let half = 1usize << m;
                debug_assert_eq!(layer_vec.len(), 2 * half);
                let b = layer_vec.split_off(half);
                let a = layer_vec;
                if m == 0 {
                    let (g0, g1) = (a[0], b[0]);
                    states.push(PortLayerState::Pad {
                        g0,
                        g1,
                        sum_g: g0 ^ g1,
                        prod_d: (g0 ^ BinExt::ONE) * (g1 ^ BinExt::ONE),
                        e_bound: BinExt::ONE,
                        rem_pad: eta,
                    });
                } else {
                    states.push(PortLayerState::Real {
                        eta,
                        q_u: pref_zero[eta],
                        rem_real: m,
                        e_real: eq_table(&rho[eta..eta + m - 1]),
                        a,
                        b,
                    });
                }
            }
        }

        let mut rounds = Vec::with_capacity(d + kappa);
        let mut rho_prime_rev = Vec::with_capacity(d);

        // Node rounds `t = 0 .. d` binding high-to-low bits `bit_idx = d - 1 - t`.
        for t_idx in 0..d {
            let bit_idx = d - 1 - t_idx;
            let coord = rho[bit_idx];
            let e_unb = pref_zero[bit_idx];
            let (mut total_r0, mut total_r1, mut total_r2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);

            for (u, st) in states.iter().enumerate() {
                let wu = eq_sigma[u];
                if wu == BinExt::ZERO {
                    continue;
                }
                let (r0, r1, r2) = match st {
                    PortLayerState::Real { q_u, e_real, a, b, .. } => {
                        let half = a.len() / 2;
                        let (mut br0, mut be1, mut br2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                        for k in 0..half {
                            let e = e_real[k];
                            let (a0, a1) = (a[k], a[k + half]);
                            let (b0, b1) = (b[k], b[k + half]);
                            br0 ^= e * (a0 * b0);
                            be1 ^= e * (a1 * b1);
                            br2 ^= e * ((a0 ^ a1) * (b0 ^ b1));
                        }
                        let br1 = br0 ^ be1 ^ br2;
                        (BinExt::ONE ^ (*q_u * (br0 ^ BinExt::ONE)), *q_u * br1, *q_u * br2)
                    }
                    PortLayerState::Pad { sum_g, prod_d, e_bound, .. } => {
                        let c_lin = e_unb * *sum_g * *e_bound;
                        let c_quad = if *prod_d == BinExt::ZERO {
                            BinExt::ZERO
                        } else {
                            e_unb * *prod_d * e_bound.square()
                        };
                        (BinExt::ONE ^ c_lin ^ c_quad, c_lin, c_quad)
                    }
                };
                total_r0 ^= wu * r0;
                total_r1 ^= wu * r1;
                total_r2 ^= wu * r2;
            }

            let msg = if coord != BinExt::ZERO { [total_r0, total_r2] } else { [total_r1, total_r2] };
            t.absorb_ext(label, &msg);
            let r = t.challenge_ext();
            claim = verify_mle_round(claim, coord, msg, r);
            rounds.push(msg);
            rho_prime_rev.push(r);

            for st in &mut states {
                match st {
                    PortLayerState::Real { eta, rem_real, e_real, a, b, .. } => {
                        fold_high_in_place(a, r);
                        fold_high_in_place(b, r);
                        *rem_real -= 1;
                        if *rem_real == 0 {
                            let (g0, g1) = (a[0], b[0]);
                            *st = PortLayerState::Pad {
                                g0,
                                g1,
                                sum_g: g0 ^ g1,
                                prod_d: (g0 ^ BinExt::ONE) * (g1 ^ BinExt::ONE),
                                e_bound: BinExt::ONE,
                                rem_pad: *eta,
                            };
                        } else {
                            shrink_eq_high_in_place(e_real);
                        }
                    }
                    PortLayerState::Pad { e_bound, rem_pad, .. } => {
                        *e_bound *= BinExt::ONE ^ r;
                        *rem_pad -= 1;
                    }
                }
            }
        }

        // Collect per-port padded child evaluations for the selector rounds (length `2^kappa`).
        let mut a_sel = vec![BinExt::ZERO; 1usize << kappa];
        let mut b_sel = vec![BinExt::ZERO; 1usize << kappa];
        for (u, st) in states.into_iter().enumerate() {
            match st {
                PortLayerState::Pad { g0, g1, e_bound, rem_pad, .. } => {
                    debug_assert_eq!(rem_pad, 0);
                    a_sel[u] = BinExt::ONE ^ ((g0 ^ BinExt::ONE) * e_bound);
                    b_sel[u] = BinExt::ONE ^ ((g1 ^ BinExt::ONE) * e_bound);
                }
                PortLayerState::Real { .. } => unreachable!("all real rounds bound"),
            }
        }
        // Keep layer-1 per-port padded child evaluations to compute `padded_leaf_evals` in O(N).
        let final_layer_children = if j == 1 {
            Some((a_sel[..n_ports].to_vec(), b_sel[..n_ports].to_vec()))
        } else {
            None
        };

        // `kappa` selector rounds binding high-to-low bits of `u in B^kappa`.
        let mut sigma_next_rev = Vec::with_capacity(kappa);
        if kappa > 0 {
            let mut e_sel = eq_table(&sigma[..kappa - 1]);
            for s in (0..kappa).rev() {
                let coord = sigma[s];
                let half = a_sel.len() / 2;
                let (mut r0, mut eval1, mut r2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                for k in 0..half {
                    let e = e_sel[k];
                    let (a0, a1) = (a_sel[k], a_sel[k + half]);
                    let (b0, b1) = (b_sel[k], b_sel[k + half]);
                    r0 ^= e * (a0 * b0);
                    eval1 ^= e * (a1 * b1);
                    r2 ^= e * ((a0 ^ a1) * (b0 ^ b1));
                }
                let r1 = r0 ^ eval1 ^ r2;
                let msg = if coord != BinExt::ZERO { [r0, r2] } else { [r1, r2] };
                t.absorb_ext(label, &msg);
                let r = t.challenge_ext();
                claim = verify_mle_round(claim, coord, msg, r);
                rounds.push(msg);
                sigma_next_rev.push(r);
                fold_high_in_place(&mut a_sel, r);
                fold_high_in_place(&mut b_sel, r);
                if s > 0 {
                    shrink_eq_high_in_place(&mut e_sel);
                }
            }
        }

        let children = [a_sel[0], b_sel[0]];
        t.absorb_ext(label, &children);
        let r_b = t.challenge_ext();
        claim = children[0] ^ (r_b * (children[0] ^ children[1]));

        rho_prime_rev.reverse();
        rho_prime_rev.push(r_b);
        rho = rho_prime_rev;
        sigma_next_rev.reverse();
        sigma = sigma_next_rev;
        layers.push(RaggedGpLayer { rounds, children });

        if let Some((a1, b1)) = final_layer_children {
            padded_leaf_evals = a1
                .into_iter()
                .zip(b1)
                .map(|(x0, x1)| x0 ^ (r_b * (x0 ^ x1)))
                .collect();
        }
    }

    // Claim separation and unpadding.
    t.absorb_ext(label, &padded_leaf_evals);
    let mut claims = Vec::with_capacity(n_ports);
    for u in 0..n_ports {
        let eta_u = n_max - depths[u];
        let e_u = eq_at_index(&rho[..eta_u], 0);
        if e_u == BinExt::ZERO {
            return Err(ChannelError::Gkr);
        }
        let alpha_u = BinExt::ONE ^ ((padded_leaf_evals[u] ^ BinExt::ONE) * e_u.inverse());
        claims.push((rho[eta_u..].to_vec(), alpha_u));
    }

    Ok((RaggedGrandProductProof { layers, padded_leaf_evals }, claims))
}

/// Verify a batched unequal-depth `OnePad_ν` grand-product GKR proof and return the unpadded
/// nested per-port leaf claims `(rho_u, alpha_u)`.
///
/// # Soundness obligation on callers
/// `proof.padded_leaf_evals` are prover-supplied evaluations at the shared GKR leaf challenge
/// `rho`: this function checks their linear combination `sum_u eq(sigma, u) * padded_leaf_evals[u]`
/// against the final GKR claim and strips each port's public `OnePad_ν` factor
/// `e_u = eq(0^{n_max - k_u}, rho[..n_max - k_u])` to produce `(rho_u, alpha_u)`. Callers MUST
/// discharge EVERY returned `(rho_u, alpha_u)` against the committed witness tables (in
/// [`ChannelCo::verify`], this soundness obligation is discharged for every active emit and
/// receive port by [`ChannelCo::verify_port_leaf`], which runs the per-port degree-3 row sumcheck
/// and degree-2 column sumcheck into a committed [`Claim`]).
#[must_use = "every returned (rho_u, alpha_u) discharges proof.padded_leaf_evals and must be verified against committed leaves"]
pub fn verify_ragged_grand_product(
    depths: &[usize],
    outputs: &[BinExt],
    label: &[u8],
    proof: &RaggedGrandProductProof,
    t: &mut BinTranscript,
) -> Result<Vec<(Vec<BinExt>, BinExt)>, ChannelError> {
    let n_ports = depths.len();
    if n_ports == 0 || outputs.len() != n_ports {
        return Err(ChannelError::PortShape);
    }
    let n_max = bind_ragged_gkr_header(depths, outputs, label, t);
    if n_max == 0 {
        if !proof.layers.is_empty() || !proof.padded_leaf_evals.is_empty() {
            return Err(ChannelError::ProofShape);
        }
        return Ok(outputs.iter().map(|&p| (Vec::new(), p)).collect());
    }
    if proof.layers.len() != n_max || proof.padded_leaf_evals.len() != n_ports {
        return Err(ChannelError::ProofShape);
    }

    let kappa = n_ports.next_power_of_two().trailing_zeros() as usize;
    let mut sigma = t.challenge_exts(kappa);
    let eq_sigma_init = eq_table(&sigma);
    let mut claim = BinExt::ZERO;
    for u in 0..n_ports {
        claim ^= eq_sigma_init[u] * outputs[u];
    }
    let mut rho: Vec<BinExt> = Vec::with_capacity(n_max);

    for (layer_idx, layer) in proof.layers.iter().enumerate() {
        let d = layer_idx;
        if layer.rounds.len() != d + kappa {
            return Err(ChannelError::ProofShape);
        }
        let mut rho_prime_rev = Vec::with_capacity(d);
        for t_idx in 0..d {
            let coord = rho[d - 1 - t_idx];
            let msg = layer.rounds[t_idx];
            t.absorb_ext(label, &msg);
            let r = t.challenge_ext();
            claim = verify_mle_round(claim, coord, msg, r);
            rho_prime_rev.push(r);
        }
        let mut sigma_next_rev = Vec::with_capacity(kappa);
        for s_idx in 0..kappa {
            let coord = sigma[kappa - 1 - s_idx];
            let msg = layer.rounds[d + s_idx];
            t.absorb_ext(label, &msg);
            let r = t.challenge_ext();
            claim = verify_mle_round(claim, coord, msg, r);
            sigma_next_rev.push(r);
        }
        let [beta0, beta1] = layer.children;
        if beta0 * beta1 != claim {
            return Err(ChannelError::Gkr);
        }
        t.absorb_ext(label, &layer.children);
        let r_b = t.challenge_ext();
        claim = beta0 ^ (r_b * (beta0 ^ beta1));
        rho_prime_rev.reverse();
        rho_prime_rev.push(r_b);
        rho = rho_prime_rev;
        sigma_next_rev.reverse();
        sigma = sigma_next_rev;
    }

    t.absorb_ext(label, &proof.padded_leaf_evals);
    let eq_sigma_final = eq_table(&sigma);
    let mut interp = BinExt::ZERO;
    for u in 0..n_ports {
        interp ^= eq_sigma_final[u] * proof.padded_leaf_evals[u];
    }
    if interp != claim {
        return Err(ChannelError::Gkr);
    }

    let mut claims = Vec::with_capacity(n_ports);
    for u in 0..n_ports {
        let eta_u = n_max - depths[u];
        let e_u = eq_at_index(&rho[..eta_u], 0);
        if e_u == BinExt::ZERO {
            return Err(ChannelError::Gkr);
        }
        let alpha_u = BinExt::ONE ^ ((proof.padded_leaf_evals[u] ^ BinExt::ONE) * e_u.inverse());
        claims.push((rho[eta_u..].to_vec(), alpha_u));
    }
    Ok(claims)
}

// ------------------------------------------------------------------------------------------------
// Transparent coprocessor (`ChannelCo` / `RaggedChannelCo`)
// ------------------------------------------------------------------------------------------------

/// Proof for one active [`ChannelPort`] inside [`ChannelProof`] (leaf + column reductions after
/// the shared `OnePad_ν` ragged grand-product GKR).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelPortProof {
    /// Grand-product of this port's rows (`prod_{r} L_p(r)`).
    pub port_prod: BinExt,
    /// `row_vars` degree-3 leaf sumcheck rounds (`3` elements per round).
    pub leaf_rounds: Vec<Vec<BinExt>>,
    /// Final row evaluations `[en~(r*), T_p~(r*)]`.
    pub leaf_finals: [BinExt; 2],
    /// `row_stride_vars` degree-2 column reduction rounds (`[c0, c2]` per round).
    pub col_rounds: Vec<[BinExt; 2]>,
    /// Final segment evaluation `m_seg~(rho_col || r* || 0..0)`.
    pub seg_val: BinExt,
}

impl ChannelPortProof {
    pub fn byte_len(&self) -> usize {
        let leaf_elems: usize = self.leaf_rounds.iter().map(Vec::len).sum();
        BIN_EXT_BYTES * (1 + leaf_elems + 2 + 2 * self.col_rounds.len() + 1)
    }

    fn write_to(&self, w: &mut Writer) {
        w.ext(self.port_prod);
        w.rounds(&self.leaf_rounds);
        w.exts(&self.leaf_finals);
        w.count(self.col_rounds.len());
        for pair in &self.col_rounds {
            w.exts(pair);
        }
        w.ext(self.seg_val);
    }

    fn read_from(r: &mut Reader<'_>) -> Option<Self> {
        let port_prod = r.ext()?;
        let leaf_rounds = r.rounds()?;
        let leaf_finals: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
        let n_col = r.count()?;
        let col_elems = r.exts(n_col.checked_mul(2)?)?;
        let col_rounds = col_elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        let seg_val = r.ext()?;
        Some(Self { port_prod, leaf_rounds, leaf_finals, col_rounds, seg_val })
    }
}

/// Transparent proof emitted by [`ChannelCo`] (`OnePad_ν` batched ragged GKR + per-port leaf/col reductions).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelProof {
    /// Single shared `OnePad_ν` ragged grand-product GKR across all active emit & receive ports
    /// (`None` when all ports are inactive).
    pub gkr: Option<RaggedGrandProductProof>,
    /// One leaf/column reduction proof per active emit port (in descriptor order).
    pub emit: Vec<ChannelPortProof>,
    /// One leaf/column reduction proof per active receive port (in descriptor order).
    pub recv: Vec<ChannelPortProof>,
}

impl ChannelProof {
    pub fn byte_len(&self) -> usize {
        self.gkr.as_ref().map_or(0, RaggedGrandProductProof::byte_len)
            + self.emit.iter().map(ChannelPortProof::byte_len).sum::<usize>()
            + self.recv.iter().map(ChannelPortProof::byte_len).sum::<usize>()
    }

    /// Canonical little-endian binary encoding (`b"CHN2"` magic).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(PROOF_MAGIC);
        match &self.gkr {
            None => w.flag(0),
            Some(g) => {
                w.flag(1);
                g.write_to(&mut w);
            }
        }
        w.count(self.emit.len());
        for p in &self.emit {
            p.write_to(&mut w);
        }
        w.count(self.recv.len());
        for p in &self.recv {
            p.write_to(&mut w);
        }
        w.finish()
    }

    /// Decode from canonical bytes (`None` on bad magic, truncation, or trailing bytes).
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(PROOF_MAGIC)?;
        let gkr = match r.flag()? {
            0 => None,
            1 => Some(RaggedGrandProductProof::read_from(&mut r)?),
            _ => return None,
        };
        let n_emit = r.count_within(usize::MAX, 4 * BIN_EXT_BYTES)?;
        let mut emit = Vec::with_capacity(n_emit);
        for _ in 0..n_emit {
            emit.push(ChannelPortProof::read_from(&mut r)?);
        }
        let n_recv = r.count_within(usize::MAX, 4 * BIN_EXT_BYTES)?;
        let mut recv = Vec::with_capacity(n_recv);
        for _ in 0..n_recv {
            recv.push(ChannelPortProof::read_from(&mut r)?);
        }
        r.finish()?;
        Some(Self { gkr, emit, recv })
    }
}

/// Transparent zero-extra-column char-2 UFD multiplicative multiset channel coprocessor with
/// batched unequal-depth `OnePad_ν` grand-product GKR.
#[derive(Clone, Debug)]
pub struct ChannelCo {
    pub emit: Vec<ChannelPort>,
    pub recv: Vec<ChannelPort>,
}

/// Alias highlighting that [`ChannelCo`] runs one batched `OnePad_ν` ragged grand-product GKR
/// across all active emit and receive ports of unequal depths.
pub type RaggedChannelCo = ChannelCo;

impl ChannelCo {
    /// Construct and validate a [`ChannelCo`] over `emit` and `recv` ports.
    pub fn new(emit: Vec<ChannelPort>, recv: Vec<ChannelPort>) -> Result<Self, ChannelError> {
        for p in emit.iter().chain(recv.iter()) {
            p.validate_geometry()?;
        }
        Ok(Self { emit, recv })
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, BinExt), ChannelError> {
        for p in self.emit.iter().chain(self.recv.iter()) {
            p.validate_in_layout(layout)?;
        }
        t.absorb_count(LABEL_CHANNEL, self.emit.len());
        for p in &self.emit {
            p.absorb(LABEL_CHANNEL, t);
        }
        t.absorb_count(LABEL_CHANNEL, self.recv.len());
        for p in &self.recv {
            p.absorb(LABEL_CHANNEL, t);
        }
        let alpha = t.challenge_ext();
        let gamma = t.challenge_ext();
        let alpha_pows = alpha_powers(alpha, max_tuple_width(&self.emit, &self.recv));
        Ok((alpha_pows, gamma))
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_port_leaf(
        port: &ChannelPort,
        table: &Bits<'_>,
        alpha_pows: &[BinExt],
        gamma: BinExt,
        ens: Vec<bool>,
        ts: Vec<BinExt>,
        port_prod: BinExt,
        rho_r: &[BinExt],
        leaf_val: BinExt,
        t: &mut BinTranscript,
    ) -> Result<(ChannelPortProof, Claim), ChannelError> {
        let seg_words = table.segment(port.seg);
        let row_vars = port.row_vars();
        debug_assert_eq!(rho_r.len(), row_vars);

        let g1 = gamma ^ BinExt::ONE;
        let eq_rho_r = eq_table(rho_r);
        let a_vec: Vec<BinExt> = ens.into_iter().map(BinExt::from_bit).collect();
        let b_vec: Vec<BinExt> = ts.into_iter().map(|tv| g1 ^ tv).collect();
        let mut leaf_oracle = BilinearOracle { e: eq_rho_r, a: a_vec, b: b_vec };
        let mut leaf_rounds = Vec::with_capacity(row_vars);
        let mut r_star = Vec::with_capacity(row_vars);
        for _ in 0..row_vars {
            let evals = leaf_oracle.round_evals(3);
            let msg = encode_round_evals(&evals);
            t.absorb_ext(LABEL_LEAF_SC, &msg);
            let r = t.challenge_ext();
            leaf_rounds.push(msg);
            r_star.push(r);
            leaf_oracle.bind(r);
        }
        let en_val = leaf_oracle.a[0];
        let t_val = leaf_oracle.b[0] ^ g1;
        let leaf_finals = [en_val, t_val];
        t.absorb_ext(LABEL_LEAF_FINALS, &leaf_finals);
        debug_assert_eq!(
            eq_eval(rho_r, &r_star) * en_val * (g1 ^ t_val),
            if row_vars == 0 { leaf_val ^ BinExt::ONE } else { eq_eval(rho_r, &r_star) * en_val * (g1 ^ t_val) }
        );

        let beta = t.challenge_ext();
        let eq_r_star = eq_table(&r_star);
        let m_col = fold_rows_to_cols(port, seg_words, &eq_r_star);
        let col_size = 1usize << port.row_stride_vars;
        let mut w_col = vec![BinExt::ZERO; col_size];
        w_col[port.en_bit_offset] ^= BinExt::ONE;
        for (idx, &off) in port.word_offsets.iter().enumerate() {
            let ba = beta * alpha_pows[idx];
            for j in 0..64usize {
                w_col[off + j] ^= ba.mul_gf64(GF2_64(1u64 << j));
            }
        }
        let (col_rounds, rho_col, seg_val) = prove_quad(w_col, m_col, LABEL_COL_SC, t);
        t.absorb_ext(LABEL_COL_FINAL, &[seg_val]);

        let seg_vars = table.layout.segment(port.seg).vars;
        let mut seg_point = Vec::with_capacity(seg_vars);
        seg_point.extend_from_slice(&rho_col);
        seg_point.extend_from_slice(&r_star);
        seg_point.resize(seg_vars, BinExt::ZERO);
        let claim = (table.layout.lift(port.seg, &seg_point), seg_val);

        Ok((ChannelPortProof { port_prod, leaf_rounds, leaf_finals, col_rounds, seg_val }, claim))
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_port_leaf(
        port: &ChannelPort,
        layout: &Layout,
        alpha_pows: &[BinExt],
        gamma: BinExt,
        rho_r: &[BinExt],
        leaf_val: BinExt,
        proof: &ChannelPortProof,
        t: &mut BinTranscript,
    ) -> Result<Claim, ChannelError> {
        let row_vars = port.row_vars();
        let g1 = gamma ^ BinExt::ONE;
        let target = leaf_val ^ BinExt::ONE;
        let (r_star, f_leaf) =
            verify_rounds(t, LABEL_LEAF_SC, target, &proof.leaf_rounds, row_vars, 3)
                .ok_or(ChannelError::ProofShape)?;
        t.absorb_ext(LABEL_LEAF_FINALS, &proof.leaf_finals);
        let [en_val, t_val] = proof.leaf_finals;
        if eq_eval(rho_r, &r_star) * en_val * (g1 ^ t_val) != f_leaf {
            return Err(ChannelError::LeafFinal);
        }

        let beta = t.challenge_ext();
        let col_target = en_val ^ (beta * t_val);
        let (rho_col, f_col) = verify_quad(col_target, &proof.col_rounds, port.row_stride_vars, LABEL_COL_SC, t)
            .ok_or(ChannelError::ProofShape)?;
        t.absorb_ext(LABEL_COL_FINAL, &[proof.seg_val]);
        let w_at_rho = eval_col_weight(&rho_col, beta, alpha_pows, port);
        if w_at_rho * proof.seg_val != f_col {
            return Err(ChannelError::LinearFinal);
        }

        let seg_vars = layout.segment(port.seg).vars;
        let mut seg_point = Vec::with_capacity(seg_vars);
        seg_point.extend_from_slice(&rho_col);
        seg_point.extend_from_slice(&r_star);
        seg_point.resize(seg_vars, BinExt::ZERO);
        Ok((layout.lift(port.seg, &seg_point), proof.seg_val))
    }
}

impl CoProver for ChannelCo {
    type Proof = ChannelProof;
    type Error = ChannelError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(ChannelProof, Vec<Claim>), ChannelError> {
        let (alpha_pows, gamma) = self.bind(table.layout, t)?;
        let active_emit: Vec<&ChannelPort> = self.emit.iter().filter(|p| p.is_active()).collect();
        let active_recv: Vec<&ChannelPort> = self.recv.iter().filter(|p| p.is_active()).collect();

        let mut emit_data = Vec::with_capacity(active_emit.len());
        let mut emit_prods = Vec::with_capacity(active_emit.len());
        let mut emit_total = BinExt::ONE;
        let mut all_leaves = Vec::with_capacity(active_emit.len() + active_recv.len());
        let mut all_prods = Vec::with_capacity(active_emit.len() + active_recv.len());
        for &port in &active_emit {
            let (ens, ts, leaves, prod) = eval_port_rows(port, table.segment(port.seg), &alpha_pows, gamma);
            emit_total *= prod;
            emit_prods.push(prod);
            all_leaves.push(leaves);
            all_prods.push(prod);
            emit_data.push((ens, ts, prod));
        }

        let mut recv_data = Vec::with_capacity(active_recv.len());
        let mut recv_prods = Vec::with_capacity(active_recv.len());
        let mut recv_total = BinExt::ONE;
        for &port in &active_recv {
            let (ens, ts, leaves, prod) = eval_port_rows(port, table.segment(port.seg), &alpha_pows, gamma);
            recv_total *= prod;
            recv_prods.push(prod);
            all_leaves.push(leaves);
            all_prods.push(prod);
            recv_data.push((ens, ts, prod));
        }

        t.absorb_ext(LABEL_PRODS, &emit_prods);
        t.absorb_ext(LABEL_PRODS, &recv_prods);
        if emit_total != recv_total {
            return Err(ChannelError::ProductMismatch);
        }

        if all_leaves.is_empty() {
            return Ok((ChannelProof { gkr: None, emit: Vec::new(), recv: Vec::new() }, Vec::new()));
        }

        let all_depths: Vec<usize> = active_emit
            .iter()
            .chain(active_recv.iter())
            .map(|p| p.row_vars())
            .collect();
        let mut tv_gkr = t.clone();
        let (gkr, leaf_claims) = prove_ragged_grand_product(all_leaves, &all_prods, LABEL_GKR, t)?;
        let checked_claims = verify_ragged_grand_product(&all_depths, &all_prods, LABEL_GKR, &gkr, &mut tv_gkr)?;
        debug_assert_eq!(leaf_claims, checked_claims);

        let mut emit_proofs = Vec::with_capacity(active_emit.len());
        let mut recv_proofs = Vec::with_capacity(active_recv.len());
        let mut claims = Vec::with_capacity(active_emit.len() + active_recv.len());

        let (emit_leaf_claims, recv_leaf_claims) = leaf_claims.split_at(active_emit.len());
        for ((&port, (ens, ts, prod)), (rho_r, leaf_val)) in active_emit.iter().zip(emit_data).zip(emit_leaf_claims) {
            let (pp, claim) =
                Self::prove_port_leaf(port, table, &alpha_pows, gamma, ens, ts, prod, rho_r, *leaf_val, t)?;
            emit_proofs.push(pp);
            claims.push(claim);
        }
        for ((&port, (ens, ts, prod)), (rho_r, leaf_val)) in active_recv.iter().zip(recv_data).zip(recv_leaf_claims) {
            let (pp, claim) =
                Self::prove_port_leaf(port, table, &alpha_pows, gamma, ens, ts, prod, rho_r, *leaf_val, t)?;
            recv_proofs.push(pp);
            claims.push(claim);
        }

        Ok((ChannelProof { gkr: Some(gkr), emit: emit_proofs, recv: recv_proofs }, claims))
    }
}

impl CoVerifier for ChannelCo {
    type Proof = ChannelProof;
    type Error = ChannelError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &ChannelProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, ChannelError> {
        let (alpha_pows, gamma) = self.bind(layout, t)?;
        let active_emit: Vec<&ChannelPort> = self.emit.iter().filter(|p| p.is_active()).collect();
        let active_recv: Vec<&ChannelPort> = self.recv.iter().filter(|p| p.is_active()).collect();
        if proof.emit.len() != active_emit.len() || proof.recv.len() != active_recv.len() {
            return Err(ChannelError::ProofShape);
        }

        let emit_prods: Vec<BinExt> = proof.emit.iter().map(|p| p.port_prod).collect();
        let recv_prods: Vec<BinExt> = proof.recv.iter().map(|p| p.port_prod).collect();
        t.absorb_ext(LABEL_PRODS, &emit_prods);
        t.absorb_ext(LABEL_PRODS, &recv_prods);

        let emit_total = emit_prods.iter().copied().fold(BinExt::ONE, |a, b| a * b);
        let recv_total = recv_prods.iter().copied().fold(BinExt::ONE, |a, b| a * b);
        if emit_total != recv_total {
            return Err(ChannelError::ProductMismatch);
        }

        if active_emit.is_empty() && active_recv.is_empty() {
            if proof.gkr.is_some() {
                return Err(ChannelError::ProofShape);
            }
            return Ok(Vec::new());
        }
        let Some(gkr) = &proof.gkr else {
            return Err(ChannelError::ProofShape);
        };

        let all_depths: Vec<usize> = active_emit
            .iter()
            .chain(active_recv.iter())
            .map(|p| p.row_vars())
            .collect();
        let mut all_prods = Vec::with_capacity(emit_prods.len() + recv_prods.len());
        all_prods.extend_from_slice(&emit_prods);
        all_prods.extend_from_slice(&recv_prods);

        // Soundness of the prover-supplied `gkr.padded_leaf_evals` is discharged below: every
        // returned `(rho_r, leaf_val)` claim is checked against its committed segment via
        // `verify_port_leaf` (degree-3 row sumcheck + degree-2 column sumcheck -> `SlabVerifier` claim).
        let leaf_claims = verify_ragged_grand_product(&all_depths, &all_prods, LABEL_GKR, gkr, t)?;
        let (emit_leaf_claims, recv_leaf_claims) = leaf_claims.split_at(active_emit.len());

        let mut claims = Vec::with_capacity(active_emit.len() + active_recv.len());
        for ((&port, pp), (rho_r, leaf_val)) in active_emit.iter().zip(&proof.emit).zip(emit_leaf_claims) {
            claims.push(Self::verify_port_leaf(port, layout, &alpha_pows, gamma, rho_r, *leaf_val, pp, t)?);
        }
        for ((&port, pp), (rho_r, leaf_val)) in active_recv.iter().zip(&proof.recv).zip(recv_leaf_claims) {
            claims.push(Self::verify_port_leaf(port, layout, &alpha_pows, gamma, rho_r, *leaf_val, pp, t)?);
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTarget;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};

    fn set_word_row(
        table: &mut [u64],
        layout: &Layout,
        seg: SegId,
        word_vars: usize,
        row: usize,
        en: bool,
        words: &[u64],
    ) {
        let base = layout.word_range(seg).start + (row << word_vars);
        table[base] = u64::from(en);
        for (i, &w) in words.iter().enumerate() {
            table[base + 1 + i] = w;
        }
    }

    fn run_transparent(co: &ChannelCo, layout: &Layout, table: &[u64]) -> Result<ChannelProof, ChannelError> {
        let mut rng = XofRng::from_seed([0xA1; 32]);
        let mut tp = BinTranscript::new(b"channel-test");
        let mut p =
            SlabProver::commit(layout.clone(), table.to_vec(), BinTarget::Classical128, b"ch", &mut tp).unwrap();
        let proof = match p.run(co, &mut rng, &mut tp) {
            Ok(pr) => pr,
            Err(SlabError::Coprocessor(e)) => return Err(e),
            Err(other) => panic!("unexpected prover SlabError: {other:?}"),
        };
        let opening = p.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"channel-test");
        let mut v =
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"ch", &mut tv).unwrap();
        match v.run(co, &proof, &mut tv) {
            Ok(()) => {}
            Err(SlabError::Coprocessor(e)) => return Err(e),
            Err(other) => panic!("unexpected verifier SlabError: {other:?}"),
        }
        v.finish(&opening, &mut tv).unwrap();
        Ok(proof)
    }

    #[test]
    fn channel_co_multi_region_permuted_inactive_codec_and_adversarial_rejections() {
        let layout = Layout::new(&[("e0", 10), ("e1", 9), ("e2", 8), ("off", 6), ("r0", 11)]).unwrap();
        let seg_e0 = layout.id("e0").unwrap();
        let seg_e1 = layout.id("e1").unwrap();
        let seg_e2 = layout.id("e2").unwrap();
        let seg_off = layout.id("off").unwrap();
        let seg_r0 = layout.id("r0").unwrap();

        let p_e0 = ChannelPort::from_word_layout(seg_e0, 4, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_e1 = ChannelPort::from_word_layout(seg_e1, 2, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_e2 = ChannelPort::from_word_layout(seg_e2, 1, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_e_off = ChannelPort::inactive(seg_off);
        let p_r0 = ChannelPort::from_word_layout(seg_r0, 8, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_r_off = ChannelPort::inactive(seg_off);
        let co = ChannelCo::new(vec![p_e0, p_e1, p_e2, p_e_off], vec![p_r0, p_r_off]).unwrap();

        let tuples: [[u64; 3]; 6] = [
            [1, 100, 0xdead_beef_cafe_0001],
            [2, 101, 0x1234_5678_9abc_def0],
            [1, 100, 0xdead_beef_cafe_0001], // duplicate tuple (multiplicity 2!)
            [3, 102, 0xfeed_face_0000_0042],
            [7, 999, 0x0102_0304_0506_0708],
            [42, 777, 0xaaaa_bbbb_cccc_dddd],
        ];
        let mut table = vec![0u64; layout.words()];
        set_word_row(&mut table, &layout, seg_e0, 2, 0, true, &tuples[0]);
        set_word_row(&mut table, &layout, seg_e0, 2, 1, false, &[9, 9, 9]);
        set_word_row(&mut table, &layout, seg_e0, 2, 2, true, &tuples[1]);
        set_word_row(&mut table, &layout, seg_e0, 2, 3, true, &tuples[2]);
        set_word_row(&mut table, &layout, seg_e1, 2, 0, true, &tuples[3]);
        set_word_row(&mut table, &layout, seg_e1, 2, 1, true, &tuples[4]);
        set_word_row(&mut table, &layout, seg_e2, 2, 0, true, &tuples[5]);

        set_word_row(&mut table, &layout, seg_r0, 2, 0, false, &[77, 88, 99]);
        set_word_row(&mut table, &layout, seg_r0, 2, 1, true, &tuples[4]);
        set_word_row(&mut table, &layout, seg_r0, 2, 2, true, &tuples[2]);
        set_word_row(&mut table, &layout, seg_r0, 2, 3, true, &tuples[5]);
        set_word_row(&mut table, &layout, seg_r0, 2, 4, true, &tuples[0]);
        set_word_row(&mut table, &layout, seg_r0, 2, 5, true, &tuples[3]);
        set_word_row(&mut table, &layout, seg_r0, 2, 6, true, &tuples[1]);
        set_word_row(&mut table, &layout, seg_r0, 2, 7, false, &[44, 55, 66]);

        let proof = run_transparent(&co, &layout, &table).unwrap();
        assert_eq!(proof.emit.len(), 3);
        assert_eq!(proof.recv.len(), 1);
        // All 4 active ports (depths 2, 1, 0, 3) fold in ONE shared 3-layer OnePad_ν GKR walk!
        let gkr = proof.gkr.as_ref().expect("shared ragged GKR proof");
        assert_eq!(gkr.layers.len(), 3);
        assert_eq!(gkr.padded_leaf_evals.len(), 4);

        // Canonical codec roundtrip + malformed rejection.
        let bytes = proof.to_bytes();
        assert_eq!(ChannelProof::from_bytes(&bytes).unwrap(), proof);
        assert!(ChannelProof::from_bytes(&bytes[..bytes.len() - 1]).is_none());
        let mut with_tail = bytes.clone();
        with_tail.push(0);
        assert!(ChannelProof::from_bytes(&with_tail).is_none());
        let mut bad_magic = bytes;
        bad_magic[0] ^= 1;
        assert!(ChannelProof::from_bytes(&bad_magic).is_none());

        // 1-bit arg tamper rejected.
        let mut bad_arg = table.clone();
        bad_arg[layout.word_range(seg_r0).start + (6 << 2) + 3] ^= 1 << 19;
        assert_eq!(run_transparent(&co, &layout, &bad_arg), Err(ChannelError::ProductMismatch));

        // Dropped return (enable bit flipped 1 -> 0) rejected.
        let mut dropped = table.clone();
        dropped[layout.word_range(seg_r0).start + (5 << 2)] = 0;
        assert_eq!(run_transparent(&co, &layout, &dropped), Err(ChannelError::ProductMismatch));

        // Duplicated `1 + 1` char-2 multiplicity tamper: disable BOTH copies of `tuples[0]` on recv
        // (emit has `{t0, t0, ...}` while recv has `{...}` — additive char-2 LogUp would cancel
        // `1/(g+t0) + 1/(g+t0) = 0` and accept, whereas multiplicative UFD MUST reject!).
        let mut dup_tamper = table.clone();
        dup_tamper[layout.word_range(seg_r0).start + (2 << 2)] = 0;
        dup_tamper[layout.word_range(seg_r0).start + (4 << 2)] = 0;
        assert_eq!(run_transparent(&co, &layout, &dup_tamper), Err(ChannelError::ProductMismatch));

        // Forged proof evaluation against honest commitment rejected by verifier.
        let mut forged = proof.clone();
        forged.emit[0].seg_val ^= BinExt::ONE;
        let mut tp = BinTranscript::new(b"channel-test");
        let p = SlabProver::commit(layout.clone(), table.clone(), BinTarget::Classical128, b"ch", &mut tp).unwrap();
        let mut tv = BinTranscript::new(b"channel-test");
        let mut v =
            SlabVerifier::new(layout.clone(), p.commitment(), BinTarget::Classical128, b"ch", &mut tv).unwrap();
        assert_eq!(v.run(&co, &forged, &mut tv), Err(SlabError::Coprocessor(ChannelError::LinearFinal)));

        // All-inactive channel succeeds directly with 0 claims and 0 port proofs, and composes cleanly in a spine.
        let idle = ChannelCo::new(vec![ChannelPort::inactive(seg_off)], vec![]).unwrap();
        let mut rng = XofRng::from_seed([0xB1; 32]);
        let bits = Bits { layout: &layout, words: &table };
        let (idle_proof, idle_claims) = idle.prove(&bits, &mut rng, &mut BinTranscript::new(b"idle")).unwrap();
        assert!(idle_proof.gkr.is_none() && idle_proof.emit.is_empty() && idle_proof.recv.is_empty() && idle_claims.is_empty());
        let idle_v_claims = idle.verify(&layout, &idle_proof, &mut BinTranscript::new(b"idle")).unwrap();
        assert!(idle_v_claims.is_empty());
        assert_eq!(ChannelProof::from_bytes(&idle_proof.to_bytes()).unwrap(), idle_proof);

        // Non-64-bit-aligned bit offsets (`en_bit_offset = 3`, `word_offsets = [11, 75]`) roundtrip + reject tamper.
        let p_ue = ChannelPort::new(seg_e0, 4, 8, 3, vec![11, 75]).unwrap();
        let p_ur = ChannelPort::new(seg_r0, 4, 8, 5, vec![13, 77]).unwrap();
        let uco = ChannelCo::new(vec![p_ue], vec![p_ur]).unwrap();
        let mut utable = vec![0u64; layout.words()];
        let write_bits = |tbl: &mut [u64], base: usize, val: u64, nbits: usize| {
            for b in 0..nbits {
                let pos = base + b;
                if ((val >> b) & 1) == 1 {
                    tbl[pos >> 6] |= 1u64 << (pos & 63);
                }
            }
        };
        let e_base = layout.segment(seg_e0).offset;
        let r_base = layout.segment(seg_r0).offset;
        // Row 0 & 2 enabled on emit; rows 3 & 1 enabled on recv (swapped order).
        write_bits(&mut utable, e_base + 3, 1, 1);
        write_bits(&mut utable, e_base + 11, 0x1122_3344_5566_7788, 64);
        write_bits(&mut utable, e_base + 75, 0x99aa_bbcc_ddee_ff00, 64);
        write_bits(&mut utable, e_base + (2 << 8) + 3, 1, 1);
        write_bits(&mut utable, e_base + (2 << 8) + 11, 0xdead_beef_0000_0001, 64);
        write_bits(&mut utable, e_base + (2 << 8) + 75, 0xcafe_babe_1234_5678, 64);

        write_bits(&mut utable, r_base + (3 << 8) + 5, 1, 1);
        write_bits(&mut utable, r_base + (3 << 8) + 13, 0x1122_3344_5566_7788, 64);
        write_bits(&mut utable, r_base + (3 << 8) + 77, 0x99aa_bbcc_ddee_ff00, 64);
        write_bits(&mut utable, r_base + (1 << 8) + 5, 1, 1);
        write_bits(&mut utable, r_base + (1 << 8) + 13, 0xdead_beef_0000_0001, 64);
        write_bits(&mut utable, r_base + (1 << 8) + 77, 0xcafe_babe_1234_5678, 64);
        run_transparent(&uco, &layout, &utable).unwrap();
        let mut utable_bad = utable.clone();
        utable_bad[(r_base + (1 << 8) + 77) >> 6] ^= 1u64 << ((r_base + (1 << 8) + 77) & 63);
        assert_eq!(run_transparent(&uco, &layout, &utable_bad), Err(ChannelError::ProductMismatch));
    }

    #[test]
    fn onepad_ragged_gkr_matches_dense_mle_and_rejects_tampering() {
        use dsig_binfield::poly::mle_eval;

        let mut rng = XofRng::from_seed([0x99; 32]);
        let mut sample_ext = || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));

        // Test unequal depths with non-power-of-two port count, single port, and all-depth-0.
        for depths in [
            vec![0usize, 1, 2, 5, 3],
            vec![4usize],
            vec![0usize, 0, 0],
            vec![0usize, 6, 1],
        ] {
            let leaves: Vec<Vec<BinExt>> = depths
                .iter()
                .map(|&k| (0..(1usize << k)).map(|_| sample_ext()).collect())
                .collect();
            let outputs: Vec<BinExt> = leaves
                .iter()
                .map(|v| v.iter().copied().fold(BinExt::ONE, |a, b| a * b))
                .collect();

            let mut tp = BinTranscript::new(b"onepad-gkr-test");
            let (proof, p_claims) =
                prove_ragged_grand_product(leaves.clone(), &outputs, b"onepad", &mut tp).unwrap();
            let n_max = depths.iter().copied().max().unwrap();
            assert_eq!(proof.layers.len(), n_max);
            assert_eq!(proof.padded_leaf_evals.len(), if n_max == 0 { 0 } else { depths.len() });

            let mut tv = BinTranscript::new(b"onepad-gkr-test");
            let v_claims = verify_ragged_grand_product(&depths, &outputs, b"onepad", &proof, &mut tv).unwrap();
            assert_eq!(v_claims, p_claims);

            // Check every returned leaf claim matches the exact unpadded MLE and nested suffix property!
            let deepest_idx = depths.iter().enumerate().max_by_key(|&(_, &k)| k).unwrap().0;
            let common_rho = &v_claims[deepest_idx].0;
            assert_eq!(common_rho.len(), n_max);
            for (u, (&k_u, (rho_u, alpha_u))) in depths.iter().zip(&v_claims).enumerate() {
                let eta_u = n_max - k_u;
                assert_eq!(rho_u.as_slice(), &common_rho[eta_u..], "port {u} evaluation point must be nested suffix");
                assert_eq!(*alpha_u, mle_eval(&leaves[u], rho_u), "port {u} unpadded MLE mismatch");
            }

            // Adversarial falsifiers when `n_max > 0`: wrong output, tampered round, tampered child, tampered leaf eval.
            if n_max > 0 {
                let mut bad_out = outputs.clone();
                bad_out[0] ^= BinExt::ONE;
                let (bad_p, _) = prove_ragged_grand_product(leaves.clone(), &bad_out, b"onepad", &mut BinTranscript::new(b"onepad-gkr-test")).unwrap();
                assert_eq!(
                    verify_ragged_grand_product(&depths, &bad_out, b"onepad", &bad_p, &mut BinTranscript::new(b"onepad-gkr-test")),
                    Err(ChannelError::Gkr)
                );

                let mut bad_child = proof.clone();
                bad_child.layers[0].children[0] ^= BinExt::ONE;
                assert_eq!(
                    verify_ragged_grand_product(&depths, &outputs, b"onepad", &bad_child, &mut BinTranscript::new(b"onepad-gkr-test")),
                    Err(ChannelError::Gkr)
                );

                let mut bad_leaf = proof.clone();
                bad_leaf.padded_leaf_evals[0] ^= BinExt::ONE;
                assert_eq!(
                    verify_ragged_grand_product(&depths, &outputs, b"onepad", &bad_leaf, &mut BinTranscript::new(b"onepad-gkr-test")),
                    Err(ChannelError::Gkr)
                );

                if !proof.layers[n_max - 1].rounds.is_empty() {
                    let mut bad_round = proof.clone();
                    bad_round.layers[n_max - 1].rounds[0][0] ^= BinExt::ONE;
                    assert_eq!(
                        verify_ragged_grand_product(&depths, &outputs, b"onepad", &bad_round, &mut BinTranscript::new(b"onepad-gkr-test")),
                        Err(ChannelError::Gkr)
                    );
                }
            }
        }
    }

}

//! Zero-extra-column multiplicative char-2 multiset channel (`ChannelCo` and `ChannelZkCo`).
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
//! * [`ChannelZkCo`] (hiding, [`ZkCoProver`] / [`ZkCoVerifier`]): folds all active emit and
//!   receive ports of unequal depths `k_u <= n_max` in ONE zero-knowledge `OnePad_ν` ragged
//!   grand-product GKR walk ([`bitz_gkr::prove_zk_from_layers`], `batch_vars = 2`, depth
//!   `s_side + n_max`, `O(sum_u 2^{k_u} + 2^{s_side})` prover RAM and work with zero padded leaf
//!   materialization), blinded by a committed random factor `U = R_U(0, 0)`, followed by one
//!   ragged masked degree-3 leaf sumcheck (`OnePadBilinearOracle`) and one masked degree-2 linear
//!   sumcheck over [`ZkBits`], emitting ONE `Blinding::Table` [`ZkClaim`] without requiring any
//!   extra per-segment blinding halves. The linear sumcheck's weight is nonzero only on the ports'
//!   rows; it is streamed word by word in constant time ([`WordStreamOracle::new_ct`],
//!   `ChannelWeights`), so the prover holds one field element per table word, not per bit, once
//!   the six in-word rounds are bound. In oblivious mode ([`ChannelZkCo::new_oblivious`]), every
//!   port is fixed to its public `CondSClk` bucket (`row_vars_envelope`, never `num_rows == 0`) so
//!   private branch counts never leak through the public `OnePad_ν` pad weight `e_u`, disabled and
//!   untaken rows contribute factor `1`, and all prover operations execute in constant time with
//!   zero branches on `en == 0`, witness bits, or `== ONE`.

use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};
use dsig_ring_switch::bitz_gkr::{
    self, DenseOracle, LayerProdOracle, ZkGkrMasks, ZkGrandProductProof, fold_in_place_ct,
    lde_mask_eval, pair_cubic, pair_cubic_right_one_ct, zk_layer_degrees,
};

use crate::bit_stream::{PackedBits, WordStreamOracle, WordWeights, piece_range};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};
use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};

const LABEL_CHANNEL: &[u8] = b"dsig-spine/channel/v2";
const LABEL_PRODS: &[u8] = b"dsig-spine/channel/prods";
const LABEL_GKR: &[u8] = b"dsig-spine/channel/ragged-gkr";
const LABEL_LEAF_SC: &[u8] = b"dsig-spine/channel/leaf-sc";
const LABEL_LEAF_FINALS: &[u8] = b"dsig-spine/channel/leaf-finals";
const LABEL_COL_SC: &[u8] = b"dsig-spine/channel/col-sc";
const LABEL_COL_FINAL: &[u8] = b"dsig-spine/channel/col-final";

const LABEL_ZK: &[u8] = b"dsig-spine/channel-zk/v2";
const LABEL_ZK_OUT: &[u8] = b"dsig-spine/channel-zk/out";
const LABEL_ZK_GKR: &[u8] = b"dsig-spine/channel-zk/gkr";
const LABEL_ZK_QHAT: &[u8] = b"dsig-spine/channel-zk/qhat";
const LABEL_ZK_LEAF: &[u8] = b"dsig-spine/channel-zk/leaf";
const LABEL_ZK_LEAF_FINALS: &[u8] = b"dsig-spine/channel-zk/leaf-finals";
const LABEL_ZK_LINEAR: &[u8] = b"dsig-spine/channel-zk/linear";
const LABEL_ZK_FINAL: &[u8] = b"dsig-spine/channel-zk/final";

const PROOF_MAGIC: &[u8; 4] = b"CHN2";
const MAX_ROW_STRIDE_VARS: usize = 30;
const MAX_ROW_VARS: usize = 30;

/// Errors returned by [`ChannelCo`] and [`ChannelZkCo`].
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
    ///
    /// Note: only for transparent channels or public-control-flow schedules; oblivious
    /// [`ChannelZkCo::new_oblivious`] rejects `num_rows == 0` ports and requires [`Self::with_envelope`]
    /// or [`Self::from_word_layout_envelope`].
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
        t.absorb(label, &(self.seg.0 as u64).to_le_bytes());
        t.absorb(label, &(self.num_rows as u64).to_le_bytes());
        t.absorb(label, &(self.row_stride_vars as u64).to_le_bytes());
        t.absorb(label, &(self.en_bit_offset as u64).to_le_bytes());
        t.absorb(label, &(self.word_offsets.len() as u64).to_le_bytes());
        for &off in &self.word_offsets {
            t.absorb(label, &(off as u64).to_le_bytes());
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

#[inline]
fn eq1(a: BinExt, b_one: bool) -> BinExt {
    if b_one { a } else { BinExt::ONE ^ a }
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

#[inline(always)]
fn ct_mask_ext(bit: u64, v: BinExt) -> BinExt {
    let m = 0u64.wrapping_sub(bit & 1);
    BinExt(core::array::from_fn(|k| GF2_64(v.0[k].0 & m)))
}

/// Constant-time low-bit fold `out[j] = v[2j] ^ r * (v[2j] ^ v[2j+1])` with zero secret branches.
fn fold_ct(v: &[BinExt], r: BinExt) -> Vec<BinExt> {
    let half = v.len() / 2;
    let mut out = Vec::with_capacity(half);
    for j in 0..half {
        let lo = v[2 * j];
        let hi = v[2 * j + 1];
        out.push(lo ^ (r * (lo ^ hi)));
    }
    out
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

/// Constant-time row evaluation for [`ChannelZkCo`]: executes every word multiplication and
/// leaf factor `1 ^ en * (gamma ^ 1 ^ T_p(r))` unconditionally without branching on `en == 0`
/// or secret witness words.
fn eval_port_rows_ct(
    port: &ChannelPort,
    seg_words: &[u64],
    alpha_pows: &[BinExt],
    gamma: BinExt,
) -> (Vec<u64>, Vec<BinExt>, Vec<BinExt>, BinExt) {
    let n = port.num_rows;
    let stride = port.row_stride_vars;
    let g1 = gamma ^ BinExt::ONE;
    let mut ens = Vec::with_capacity(n);
    let mut ts = Vec::with_capacity(n);
    let mut leaves = Vec::with_capacity(n);
    let mut prod = BinExt::ONE;
    for r in 0..n {
        let row_base = r << stride;
        let en = u64::from(read_bit(seg_words, row_base | port.en_bit_offset));
        let mut t_val = BinExt::ZERO;
        for (idx, &off) in port.word_offsets.iter().enumerate() {
            let w = read_u64_at(seg_words, row_base | off);
            t_val ^= alpha_pows[idx].mul_gf64(GF2_64(w));
        }
        let leaf = BinExt::ONE ^ ct_mask_ext(en, g1 ^ t_val);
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
    constant_time: bool,
}

impl RoundOracle for BilinearOracle {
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
        if self.constant_time {
            self.e = fold_ct(&self.e, r);
            self.a = fold_ct(&self.a, r);
            self.b = fold_ct(&self.b, r);
        } else {
            self.e = fold(&self.e, r);
            self.a = fold(&self.a, r);
            self.b = fold(&self.b, r);
        }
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
        w.u32(self.layers.len());
        for layer in &self.layers {
            w.u32(layer.rounds.len());
            for r in &layer.rounds {
                w.exts(r);
            }
            w.exts(&layer.children);
        }
        w.u32(self.padded_leaf_evals.len());
        w.exts(&self.padded_leaf_evals);
    }

    fn read_from(r: &mut Reader<'_>) -> Option<Self> {
        let n_layers = r.u32()?;
        if r.0.len() < n_layers.checked_mul(2 * BIN_EXT_BYTES)? {
            return None;
        }
        let mut layers = Vec::with_capacity(n_layers);
        for _ in 0..n_layers {
            let n_rounds = r.u32()?;
            let round_elems = r.exts(n_rounds.checked_mul(2)?)?;
            let rounds = round_elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
            let children: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
            layers.push(RaggedGpLayer { rounds, children });
        }
        let n_evals = r.u32()?;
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
    t.absorb(label, &(depths.len() as u64).to_le_bytes());
    t.absorb(label, &(n_max as u64).to_le_bytes());
    for &k in depths {
        t.absorb(label, &(k as u64).to_le_bytes());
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
        w.u32(self.col_rounds.len());
        for pair in &self.col_rounds {
            w.exts(pair);
        }
        w.ext(self.seg_val);
    }

    fn read_from(r: &mut Reader<'_>) -> Option<Self> {
        let port_prod = r.ext()?;
        let leaf_rounds = r.rounds()?;
        let leaf_finals: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
        let n_col = r.u32()?;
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
        let mut w = Writer::default();
        w.0.extend_from_slice(PROOF_MAGIC);
        match &self.gkr {
            None => w.0.push(0),
            Some(g) => {
                w.0.push(1);
                g.write_to(&mut w);
            }
        }
        w.u32(self.emit.len());
        for p in &self.emit {
            p.write_to(&mut w);
        }
        w.u32(self.recv.len());
        for p in &self.recv {
            p.write_to(&mut w);
        }
        w.0
    }

    /// Decode from canonical bytes (`None` on bad magic, truncation, or trailing bytes).
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 5 || &bytes[..4] != PROOF_MAGIC {
            return None;
        }
        let has_gkr = bytes[4];
        let mut r = Reader(&bytes[5..]);
        let gkr = match has_gkr {
            0 => None,
            1 => Some(RaggedGrandProductProof::read_from(&mut r)?),
            _ => return None,
        };
        let n_emit = r.u32()?;
        if r.0.len() < n_emit.checked_mul(4 * BIN_EXT_BYTES)? {
            return None;
        }
        let mut emit = Vec::with_capacity(n_emit);
        for _ in 0..n_emit {
            emit.push(ChannelPortProof::read_from(&mut r)?);
        }
        let n_recv = r.u32()?;
        if r.0.len() < n_recv.checked_mul(4 * BIN_EXT_BYTES)? {
            return None;
        }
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
        t.absorb(LABEL_CHANNEL, &(self.emit.len() as u64).to_le_bytes());
        for p in &self.emit {
            p.absorb(LABEL_CHANNEL, t);
        }
        t.absorb(LABEL_CHANNEL, &(self.recv.len() as u64).to_le_bytes());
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
        let mut leaf_oracle = BilinearOracle { e: eq_rho_r, a: a_vec, b: b_vec, constant_time: false };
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
            verify_rounds(t.inner_mut(), LABEL_LEAF_SC, target, &proof.leaf_rounds, row_vars, 3)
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

// ------------------------------------------------------------------------------------------------
// Zero-knowledge coprocessor (`ChannelZkCo`) — `OnePad_ν` ragged multi-depth folding
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct ZkRaggedPort {
    /// `0` = Emit, `1` = Recv.
    side: usize,
    /// Index into `self.emit` (if `side == 0`) or `self.recv` (if `side == 1`).
    port_idx: usize,
    /// Port slot inside its side (`1..=M_side`; slot `0` is reserved for blinding factor `U`).
    slot: usize,
    num_rows: usize,
    row_vars: usize,
}

/// Public `OnePad_ν` ragged geometry for [`ChannelZkCo`].
///
/// Each active emit port gets `(side = 0, slot = 1..=M_emit)`, each active recv port gets
/// `(side = 1, slot = 1..=M_recv)`, and slot `0` on both sides holds the blinding factor
/// `U = R_U(0, 0)` (depth `0`, `OnePad`-padded to `2^{n_max}`).
///
/// The virtual leaf table has coordinates `(r: n_max, slot: s_side, b0: 1, b1: 1)`, so:
/// * `gkr_depth = s_side + n_max >= 1` (`s_side >= 1` whenever at least one port is active, even
///   when `n_max == 0`);
/// * the prover never materializes padded length-`2^{n_max}` leaf arrays — both GKR
///   ([`OnePadZkLayerOracle`]) and the masked degree-3 leaf sumcheck ([`OnePadBilinearOracle`])
///   run in `O(sum_u 2^{k_u} + 2^{s_side})` RAM and constant time with zero witness-dependent
///   branches;
/// * in oblivious mode, every `k_u = port.row_vars_envelope` is fixed by the public `CondSClk`
///   bucket so `e_u = eq(z_node[k_u..n_max], 0)` depends strictly on public bucket geometry.
#[derive(Clone, Debug)]
struct ZkChannelPlan {
    ports: Vec<ZkRaggedPort>,
    /// `max_u k_u` across all active ports (`0` when all active ports have 1 row or none active).
    n_max: usize,
    /// Slot bits per side: `ceil(log2(max(M_emit, M_recv) + 1))` (`>= 1` when non-empty).
    s_side: usize,
    /// Total ZK GKR depth `s_side + n_max` (`0` when all ports are inactive, `>= 1` otherwise).
    gkr_depth: usize,
    /// Port-index bits in the Step-2 ragged leaf sumcheck: `ceil(log2(max(N, 2)))` (`>= 1`).
    leaf_port_vars: usize,
}

impl ZkChannelPlan {
    fn build(emit: &[ChannelPort], recv: &[ChannelPort]) -> Self {
        let mut ports = Vec::new();
        let mut n_emit = 0usize;
        let mut n_recv = 0usize;
        let mut n_max = 0usize;
        for (idx, p) in emit.iter().enumerate() {
            if p.is_active() {
                n_emit += 1;
                let k = p.row_vars();
                n_max = n_max.max(k);
                ports.push(ZkRaggedPort { side: 0, port_idx: idx, slot: n_emit, num_rows: p.num_rows, row_vars: k });
            }
        }
        for (idx, p) in recv.iter().enumerate() {
            if p.is_active() {
                n_recv += 1;
                let k = p.row_vars();
                n_max = n_max.max(k);
                ports.push(ZkRaggedPort { side: 1, port_idx: idx, slot: n_recv, num_rows: p.num_rows, row_vars: k });
            }
        }
        if ports.is_empty() {
            return Self { ports, n_max: 0, s_side: 0, gkr_depth: 0, leaf_port_vars: 0 };
        }
        let s_side = (n_emit.max(n_recv) + 1).max(2).next_power_of_two().trailing_zeros() as usize;
        let leaf_port_vars = ports.len().max(2).next_power_of_two().trailing_zeros() as usize;
        Self { ports, n_max, s_side, gkr_depth: s_side + n_max, leaf_port_vars }
    }

    #[inline]
    fn leaf_vars(&self) -> usize {
        self.n_max + self.leaf_port_vars + 1
    }
}

/// Build an unpadded LSB-paired product tree for one port in constant time (`O(2^{k_u})` entries).
/// `tree[0]` is the length-`2^{k_u}` leaf layer; `tree[k_u]` is `[port_prod]`.
fn build_port_tree_ct(leaves: Vec<BinExt>) -> Vec<Vec<BinExt>> {
    debug_assert!(leaves.len().is_power_of_two());
    let k = leaves.len().trailing_zeros() as usize;
    let mut tree = Vec::with_capacity(k + 1);
    tree.push(leaves);
    for _ in 0..k {
        let prev = tree.last().expect("prev level");
        let half = prev.len() / 2;
        let mut next = Vec::with_capacity(half);
        for j in 0..half {
            next.push(prev[2 * j] * prev[2 * j + 1]);
        }
        tree.push(next);
    }
    tree
}

/// Per-slot state during the `d` node-binding rounds of a ragged `OnePad_ν` ZK GKR layer.
enum RaggedSlotState {
    /// Slot still has `rem_real >= 1` unpadded real node variables (`len = 2^{rem_real}`),
    /// with `j_hi != 0` entries identically `(1, 1)` (weight `1 ^ suf_zero[m_u]`).
    Real { sel: usize, m_u: usize, rem_real: usize, e_real: Vec<BinExt>, a: Vec<BinExt>, b: Vec<BinExt> },
    /// Slot has folded all real variables down to `(a_cur, b_cur)` at `j_rem = 0`, while all
    /// `j_rem >= 1` entries are structurally `(1, 1)`.
    Pad { sel: usize, a_cur: BinExt, b_cur: BinExt },
}

/// Constant-time [`LayerProdOracle`] implementing one layer of a ragged `OnePad_ν` ZK GKR walk.
///
/// * For top selector layers (`m = 1..=s_side`) and the first node layer (`d = 0`), uses
///   [`DenseOracle::new_ct`] over the compact `4 * 2^{s_side}` selector table.
/// * For node layers `d = 1..n_max` (`m = s_side + 1 + d`), folds each active port's unpadded
///   `2^{m_u}` real prefix in-place without materializing `2^d`-length `ONE`-padded arrays,
///   transitions to [`DenseOracle::new_ct`] of size `4 * 2^{s_side}` once all `d` node rounds are
///   bound, and runs the remaining `s_side + 2` selector rounds (including the degree-5 final
///   round) through `DenseOracle`.
enum OnePadZkLayerOracle {
    Dense(DenseOracle),
    Ragged {
        vars: usize,
        d: usize,
        r_idx: usize,
        z_node: Vec<BinExt>,
        suf_zero: Vec<BinExt>,
        eq_sel: Vec<BinExt>,
        w_dummy: BinExt,
        eq_prefix: BinExt,
        slots: Vec<RaggedSlotState>,
    },
}

impl OnePadZkLayerOracle {
    /// Construct layer `m = s_side + 1 + d` (`d in 0..n_max`, `t = n_max - 1 - d`) directly from
    /// unpadded per-port product trees `port_trees[u]` and blinding factor `u_val`.
    fn for_node_layer(
        plan: &ZkChannelPlan,
        d: usize,
        point: &[BinExt],
        u_val: BinExt,
        port_trees: &[Vec<Vec<BinExt>>],
    ) -> Self {
        let s_side = plan.s_side;
        let n_max = plan.n_max;
        let t = n_max - 1 - d;
        debug_assert_eq!(point.len(), d + s_side + 2);
        let z_node = &point[..d];
        let eq_sel = eq_table(&point[d..]);
        let num_sel = eq_sel.len();
        debug_assert_eq!(num_sel, 4usize << s_side);

        if d == 0 {
            let mut a_sel = vec![BinExt::ONE; num_sel];
            let mut b_sel = vec![BinExt::ONE; num_sel];
            a_sel[0] = u_val;
            a_sel[1usize << s_side] = u_val;
            for (u, p) in plan.ports.iter().enumerate() {
                let sel = (p.side << s_side) | p.slot;
                if t < p.row_vars {
                    let level = &port_trees[u][t];
                    debug_assert_eq!(level.len(), 2);
                    a_sel[sel] = level[0];
                    b_sel[sel] = level[1];
                } else {
                    a_sel[sel] = port_trees[u][p.row_vars][0];
                }
            }
            return Self::Dense(DenseOracle::new_ct(eq_sel, a_sel, b_sel));
        }

        let mut suf_zero = vec![BinExt::ONE; d + 1];
        for i in (0..d).rev() {
            suf_zero[i] = (BinExt::ONE ^ z_node[i]) * suf_zero[i + 1];
        }

        // Cache `eq_table(&z_node[..m])` per distinct `m_u` encountered.
        let mut eq_node_cache: Vec<Option<Vec<BinExt>>> = vec![None; d + 1];
        let mut slots = Vec::with_capacity(plan.ports.len() + 2);
        let mut tracked_sel_sum = eq_sel[0] ^ eq_sel[1usize << s_side];
        slots.push(RaggedSlotState::Pad { sel: 0, a_cur: u_val, b_cur: BinExt::ONE });
        slots.push(RaggedSlotState::Pad { sel: 1usize << s_side, a_cur: u_val, b_cur: BinExt::ONE });

        for (u, p) in plan.ports.iter().enumerate() {
            let sel = (p.side << s_side) | p.slot;
            tracked_sel_sum ^= eq_sel[sel];
            if t < p.row_vars {
                let m_u = p.row_vars - t - 1;
                debug_assert!(m_u <= d);
                let level = &port_trees[u][t];
                debug_assert_eq!(level.len(), 2usize << m_u);
                if m_u == 0 {
                    slots.push(RaggedSlotState::Pad { sel, a_cur: level[0], b_cur: level[1] });
                } else {
                    let eq_m = eq_node_cache[m_u].get_or_insert_with(|| eq_table(&z_node[..m_u]));
                    let scale = eq_sel[sel] * suf_zero[m_u];
                    let e_real: Vec<BinExt> = eq_m.iter().map(|&v| scale * v).collect();
                    let len = 1usize << m_u;
                    let mut a = Vec::with_capacity(len);
                    let mut b = Vec::with_capacity(len);
                    for j in 0..len {
                        a.push(level[2 * j]);
                        b.push(level[2 * j + 1]);
                    }
                    slots.push(RaggedSlotState::Real { sel, m_u, rem_real: m_u, e_real, a, b });
                }
            } else {
                let prod = port_trees[u][p.row_vars][0];
                slots.push(RaggedSlotState::Pad { sel, a_cur: prod, b_cur: BinExt::ONE });
            }
        }

        // `sum_{all sel} eq_sel[sel] == 1` in char 2, so `1 ^ tracked_sel_sum` is the exact
        // total `eq_sel` weight of all untracked (structurally `(1, 1)`) selector slots.
        let w_dummy = BinExt::ONE ^ tracked_sel_sum;
        Self::Ragged {
            vars: d + s_side + 2,
            d,
            r_idx: 0,
            z_node: z_node.to_vec(),
            suf_zero,
            eq_sel,
            w_dummy,
            eq_prefix: BinExt::ONE,
            slots,
        }
    }
}

impl LayerProdOracle for OnePadZkLayerOracle {
    fn vars(&self) -> usize {
        match self {
            Self::Dense(dense) => dense.vars(),
            Self::Ragged { vars, .. } => *vars,
        }
    }

    fn round_cubic(&mut self) -> [BinExt; 4] {
        match self {
            Self::Dense(dense) => dense.round_cubic(),
            Self::Ragged { r_idx, z_node, suf_zero, eq_sel, w_dummy, eq_prefix, slots, .. } => {
                let z_cur = z_node[*r_idx];
                let one_z = BinExt::ONE ^ z_cur;
                let suf_next = suf_zero[*r_idx + 1];
                let one_suf_next = BinExt::ONE ^ suf_next;

                let mut acc = [BinExt::ZERO; 4];
                let mut pad_sel_weight = *w_dummy;

                for slot in slots.iter() {
                    match slot {
                        RaggedSlotState::Real { sel, m_u, e_real, a, b, .. } => {
                            let half = e_real.len() / 2;
                            for j in 0..half {
                                let p = pair_cubic(
                                    e_real[2 * j],
                                    e_real[2 * j + 1],
                                    a[2 * j],
                                    a[2 * j + 1],
                                    b[2 * j],
                                    b[2 * j + 1],
                                );
                                acc[0] ^= p[0];
                                acc[1] ^= p[1];
                                acc[2] ^= p[2];
                                acc[3] ^= p[3];
                            }
                            pad_sel_weight ^= eq_sel[*sel] * (BinExt::ONE ^ suf_zero[*m_u]);
                        }
                        RaggedSlotState::Pad { sel, a_cur, b_cur } => {
                            let base = *eq_prefix * eq_sel[*sel] * suf_next;
                            let p = pair_cubic_right_one_ct(base * one_z, base * z_cur, *a_cur, *b_cur);
                            acc[0] ^= p[0];
                            acc[1] ^= p[1];
                            acc[2] ^= p[2];
                            acc[3] ^= p[3];
                            pad_sel_weight ^= eq_sel[*sel] * one_suf_next;
                        }
                    }
                }

                let pad_total = *eq_prefix * pad_sel_weight;
                acc[0] ^= pad_total * one_z;
                acc[1] ^= pad_total * z_cur;
                acc
            }
        }
    }

    fn bind(&mut self, r: BinExt) {
        let transition_dense = match self {
            Self::Dense(dense) => {
                dense.bind(r);
                None
            }
            Self::Ragged { d, r_idx, z_node, eq_sel, eq_prefix, slots, .. } => {
                let z_cur = z_node[*r_idx];
                *eq_prefix *= bitz_gkr::eq1(z_cur, r);
                for slot in slots.iter_mut() {
                    match slot {
                        RaggedSlotState::Real { sel, rem_real, e_real, a, b, .. } => {
                            fold_in_place_ct(e_real, r);
                            fold_in_place_ct(a, r);
                            fold_in_place_ct(b, r);
                            *rem_real -= 1;
                            if *rem_real == 0 {
                                *slot = RaggedSlotState::Pad { sel: *sel, a_cur: a[0], b_cur: b[0] };
                            }
                        }
                        RaggedSlotState::Pad { a_cur, b_cur, .. } => {
                            *a_cur ^= r * (*a_cur ^ BinExt::ONE);
                            *b_cur ^= r * (*b_cur ^ BinExt::ONE);
                        }
                    }
                }
                *r_idx += 1;
                if *r_idx == *d {
                    let num_sel = eq_sel.len();
                    let e_next: Vec<BinExt> = eq_sel.iter().map(|&v| *eq_prefix * v).collect();
                    let mut a_sel = vec![BinExt::ONE; num_sel];
                    let mut b_sel = vec![BinExt::ONE; num_sel];
                    for slot in slots.iter() {
                        match *slot {
                            RaggedSlotState::Pad { sel, a_cur, b_cur } => {
                                a_sel[sel] = a_cur;
                                b_sel[sel] = b_cur;
                            }
                            RaggedSlotState::Real { .. } => {
                                unreachable!("every real prefix satisfies m_u <= d");
                            }
                        }
                    }
                    Some(DenseOracle::new_ct(e_next, a_sel, b_sel))
                } else {
                    None
                }
            }
        };
        if let Some(dense) = transition_dense {
            *self = Self::Dense(dense);
        }
    }

    fn last_round_pairs(&self) -> ([BinExt; 2], [BinExt; 2], [BinExt; 2]) {
        match self {
            Self::Dense(dense) => dense.last_round_pairs(),
            Self::Ragged { .. } => unreachable!("final round always executes inside selector DenseOracle"),
        }
    }

    fn final_children(&self) -> [BinExt; 2] {
        match self {
            Self::Dense(dense) => dense.final_children(),
            Self::Ragged { .. } => unreachable!("final_children always executes inside selector DenseOracle"),
        }
    }
}

/// Constant-time ragged degree-3 sumcheck oracle for Step 2 over `(r: n_max, u: leaf_port_vars, rb: 1)`.
///
/// Stores only `O(sum_u 2^{k_u})` unpadded per-port `(e, a, b)` arrays during the first `n_max`
/// row-folding rounds (zero-padded structurally for `r >= 2^{k_u}`), then materializes a compact
/// `2 << leaf_port_vars` [`BilinearOracle`] for the final `leaf_port_vars + 1` selector rounds.
struct OnePadBilinearOracle {
    n_max: usize,
    leaf_port_vars: usize,
    round: usize,
    ports: Vec<(usize, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>)>,
    /// `rb = 1, u = 0, r = 0` blinding entry `(e = 1, a = r_q, b = 1)` scaled by `(1 ^ r_i)`.
    rb1_u0: [BinExt; 3],
    /// `rb = 1, u = 1, r = 0` blinding entry `(a = r_en, b = r_t)` scaled by `(1 ^ r_i)` (`e = 0`).
    rb1_u1: [BinExt; 2],
    dense: Option<BilinearOracle>,
}

impl OnePadBilinearOracle {
    fn new(
        n_max: usize,
        leaf_port_vars: usize,
        ports: Vec<(usize, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>)>,
        r_q: BinExt,
        r_en: BinExt,
        r_t: BinExt,
    ) -> Self {
        let mut oracle = Self {
            n_max,
            leaf_port_vars,
            round: 0,
            ports,
            rb1_u0: [BinExt::ONE, r_q, BinExt::ONE],
            rb1_u1: [r_en, r_t],
            dense: None,
        };
        if n_max == 0 {
            oracle.materialize_dense();
        }
        oracle
    }

    fn materialize_dense(&mut self) {
        let half = 1usize << self.leaf_port_vars;
        let len = half << 1;
        let mut e = vec![BinExt::ZERO; len];
        let mut a = vec![BinExt::ZERO; len];
        let mut b = vec![BinExt::ZERO; len];
        for (u, (_, eu, au, bu)) in self.ports.iter().enumerate() {
            debug_assert_eq!((eu.len(), au.len(), bu.len()), (1, 1, 1));
            e[u] = eu[0];
            a[u] = au[0];
            b[u] = bu[0];
        }
        // `rb = 1`: `(u = 0, r = 0)` blinds `q_hat`; `(u = 1, r = 0)` blinds `[v_a, v_b]`.
        e[half] = self.rb1_u0[0];
        a[half] = self.rb1_u0[1];
        b[half] = self.rb1_u0[2];
        a[half + 1] = self.rb1_u1[0];
        b[half + 1] = self.rb1_u1[1];
        self.ports.clear();
        self.dense = Some(BilinearOracle { e, a, b, constant_time: true });
    }

    fn finals(&self) -> [BinExt; 2] {
        let dense = self.dense.as_ref().expect("dense finalized");
        [dense.a[0], dense.b[0]]
    }
}

impl RoundOracle for OnePadBilinearOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 3);
        if let Some(dense) = &mut self.dense {
            return dense.round_evals(degree);
        }
        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);
        let ox2 = BinExt::ONE ^ x2;
        let ox3 = BinExt::ONE ^ x3;
        let ox2_cube = ox2 * ox2 * ox2;
        let ox3_cube = ox3 * ox3 * ox3;

        let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        let mut zero_pad_sum = self.rb1_u0[0] * self.rb1_u0[1] * self.rb1_u0[2];

        for (k_u, eu, au, bu) in &self.ports {
            if self.round < *k_u {
                let half = eu.len() / 2;
                for j in 0..half {
                    let (e0, e1) = (eu[2 * j], eu[2 * j + 1]);
                    let (a0, a1) = (au[2 * j], au[2 * j + 1]);
                    let (b0, b1) = (bu[2 * j], bu[2 * j + 1]);
                    s0 ^= e0 * a0 * b0;
                    s1 ^= e1 * a1 * b1;
                    let (de, da, db) = (e0 ^ e1, a0 ^ a1, b0 ^ b1);
                    s2 ^= (e0 ^ (x2 * de)) * (a0 ^ (x2 * da)) * (b0 ^ (x2 * db));
                    s3 ^= (e0 ^ (x3 * de)) * (a0 ^ (x3 * da)) * (b0 ^ (x3 * db));
                }
            } else {
                zero_pad_sum ^= eu[0] * au[0] * bu[0];
            }
        }

        s0 ^= zero_pad_sum;
        s2 ^= zero_pad_sum * ox2_cube;
        s3 ^= zero_pad_sum * ox3_cube;
        vec![s0, s1, s2, s3]
    }

    fn bind(&mut self, r: BinExt) {
        if let Some(dense) = &mut self.dense {
            dense.bind(r);
            return;
        }
        let one_r = BinExt::ONE ^ r;
        for (k_u, eu, au, bu) in &mut self.ports {
            if self.round < *k_u {
                *eu = fold_ct(eu, r);
                *au = fold_ct(au, r);
                *bu = fold_ct(bu, r);
            } else {
                eu[0] *= one_r;
                au[0] *= one_r;
                bu[0] *= one_r;
            }
        }
        self.rb1_u0[0] *= one_r;
        self.rb1_u0[1] *= one_r;
        self.rb1_u0[2] *= one_r;
        self.rb1_u1[0] *= one_r;
        self.rb1_u1[1] *= one_r;
        self.round += 1;
        if self.round == self.n_max {
            self.materialize_dense();
        }
    }
}

fn lde_from_mask(mask: &Char2Mask) -> [BinExt; 3] {
    debug_assert_eq!(mask.polys.len(), 2);
    debug_assert_eq!(mask.polys[0].len(), 2);
    debug_assert_eq!(mask.polys[1].len(), 2);
    [mask.polys[0][0] ^ mask.polys[1][0], mask.polys[0][1], mask.polys[1][1]]
}

fn lde_split_from_mask(mask: &Char2Mask, u: BinExt) -> BinExt {
    mask.polys[0][0] ^ (mask.polys[0][1] * u)
}

fn lde_mask_query(u: BinExt, v: BinExt, val: BinExt, split_e0: BinExt) -> MaskQueries {
    MaskQueries { point: vec![u, v], evals: vec![split_e0, val ^ split_e0] }
}

/// Compact 2-variable LDE mask summand `scale * eq(point[0..2], x[0..2]) * R(x_0, x_1) * prod_{k>=2} (1 ^ x_k)`.
struct LdeTerm {
    wr: Vec<BinExt>,
    rt: Vec<BinExt>,
}

impl LdeTerm {
    fn new(point01: &[BinExt], scale: BinExt, abc: [BinExt; 3]) -> Self {
        let e = eq_table(point01);
        let wr = e.into_iter().map(|v| scale * v).collect();
        let rt = (0..4)
            .map(|x| lde_mask_eval(abc, BinExt::from_bit(x & 1 == 1), BinExt::from_bit(x & 2 == 2)))
            .collect();
        Self { wr, rt }
    }

    fn evals(&self) -> [BinExt; 3] {
        let x2 = BinExt::domain_node(2);
        if self.wr.len() > 1 {
            let mut out = [BinExt::ZERO; 3];
            for j in 0..self.wr.len() / 2 {
                let (w0, w1) = (self.wr[2 * j], self.wr[2 * j + 1]);
                let (r0, r1) = (self.rt[2 * j], self.rt[2 * j + 1]);
                out[0] ^= w0 * r0;
                out[1] ^= w1 * r1;
                out[2] ^= (w0 ^ (x2 * (w0 ^ w1))) * (r0 ^ (x2 * (r0 ^ r1)));
            }
            out
        } else {
            let p0 = self.wr[0] * self.rt[0];
            [p0, BinExt::ZERO, p0 * (BinExt::ONE ^ x2)]
        }
    }

    fn bind(&mut self, r: BinExt) {
        if self.wr.len() > 1 {
            self.wr = fold(&self.wr, r);
            self.rt = fold(&self.rt, r);
        } else {
            self.wr[0] *= BinExt::ONE ^ r;
        }
    }
}

/// Rows per piece of [`ChannelWeights`].
const ROWS_PER_PIECE: usize = 1 << 10;

/// One `en` bit or tuple word of a port's rows in [`ChannelWeights`].
struct WeightItem {
    /// Bit offset inside a row.
    off: usize,
    /// Profile of the item's (first) word, by the bit shift `pos & 63` of its start.
    lo: [u32; 64],
    /// Profile of the following word for a tuple word that straddles two words (`u32::MAX` otherwise).
    hi: [u32; 64],
}

struct PortWeights {
    /// Table bit of row 0.
    base: usize,
    stride_vars: usize,
    /// `c_u eq(z_r, r)` per row.
    row_w: Vec<BinExt>,
    items: Vec<WeightItem>,
}

/// The weight of [`ChannelZkCo`]'s linear sum-check, `beta en(r) + beta^2 T_p(r)` on the rows of
/// every port scaled by `c_u eq(z_r, r)`, as word entries for [`WordStreamOracle`]. A row's entry
/// coefficient is its row weight; the item's scalar (`beta`, or `beta^2 alpha^(t+1)` times the
/// word's bit basis) lives in its profile.
struct ChannelWeights {
    profiles: Vec<[BinExt; 64]>,
    ports: Vec<PortWeights>,
    /// `(port, rows)` per piece.
    pieces: Vec<(usize, core::ops::Range<usize>)>,
}

impl ChannelWeights {
    fn new(ports: Vec<(usize, usize, Vec<BinExt>, &ChannelPort)>, beta: BinExt, alpha_pows: &[BinExt]) -> Self {
        let basis: [BinExt; 64] = core::array::from_fn(|j| BinExt::ONE.mul_gf64(GF2_64(1u64 << j)));
        let mut profiles: Vec<[BinExt; 64]> = Vec::new();
        let mut keyed: std::collections::HashMap<(usize, usize, usize), u32> = std::collections::HashMap::new();
        // Profile kinds: 0 = `en` unit at bit `s`; 1 / 2 = low / high word of tuple word `t` at shift `s`.
        let mut profile = |kind: usize, t: usize, sh: usize| -> u32 {
            *keyed.entry((kind, t, sh)).or_insert_with(|| {
                let mut p = [BinExt::ZERO; 64];
                match kind {
                    0 => p[sh] = beta,
                    1 => {
                        let k = beta * beta * alpha_pows[t];
                        for b in sh..64 {
                            p[b] = k * basis[b - sh];
                        }
                    }
                    _ => {
                        let k = beta * beta * alpha_pows[t];
                        for b in 0..sh {
                            p[b] = k * basis[64 - sh + b];
                        }
                    }
                }
                profiles.push(p);
                (profiles.len() - 1) as u32
            })
        };
        let mut out_ports = Vec::with_capacity(ports.len());
        let mut pieces = Vec::new();
        for (base, stride_vars, row_w, port) in ports {
            // The shifts an item takes over the rows (one when rows are whole words).
            let shifts = |off: usize| -> Vec<usize> {
                let n = row_w.len().min(64);
                let mut v: Vec<usize> = (0..n).map(|r| (base + (r << stride_vars) + off) & 63).collect();
                v.sort_unstable();
                v.dedup();
                v
            };
            let mut items = Vec::with_capacity(1 + port.word_offsets.len());
            let mut en = WeightItem { off: port.en_bit_offset, lo: [u32::MAX; 64], hi: [u32::MAX; 64] };
            for sh in shifts(port.en_bit_offset) {
                en.lo[sh] = profile(0, 0, sh);
            }
            items.push(en);
            for (t, &off) in port.word_offsets.iter().enumerate() {
                let mut it = WeightItem { off, lo: [u32::MAX; 64], hi: [u32::MAX; 64] };
                for sh in shifts(off) {
                    it.lo[sh] = profile(1, t, sh);
                    if sh != 0 {
                        it.hi[sh] = profile(2, t, sh);
                    }
                }
                items.push(it);
            }
            let u = out_ports.len();
            for c in 0..row_w.len().div_ceil(ROWS_PER_PIECE) {
                pieces.push((u, piece_range(c, ROWS_PER_PIECE, row_w.len())));
            }
            out_ports.push(PortWeights { base, stride_vars, row_w, items });
        }
        Self { profiles, ports: out_ports, pieces }
    }
}

impl WordWeights for ChannelWeights {
    fn profiles(&self) -> &[[BinExt; 64]] {
        &self.profiles
    }

    fn pieces(&self) -> usize {
        self.pieces.len()
    }

    fn visit(&self, piece: usize, mut f: impl FnMut(usize, usize, BinExt)) {
        let (u, rows) = &self.pieces[piece];
        let pw = &self.ports[*u];
        for r in rows.clone() {
            let c = pw.row_w[r];
            let row = pw.base + (r << pw.stride_vars);
            for it in &pw.items {
                let pos = row + it.off;
                let sh = pos & 63;
                f(pos >> 6, it.lo[sh] as usize, c);
                if it.hi[sh] != u32::MAX {
                    f((pos >> 6) + 1, it.hi[sh] as usize, c);
                }
            }
        }
    }
}

/// Degree-2 oracle of [`ChannelZkCo`]'s linear sum-check: `sum_x W(x) m(x)` over the table and its
/// blinding half (where `W` vanishes), streamed word by word in constant time
/// ([`WordStreamOracle::new_ct`]), plus the five LDE mask terms.
struct ChannelLinearOracle<'a> {
    stream: WordStreamOracle<'a, ChannelWeights>,
    ldes: [LdeTerm; 5],
}

impl RoundOracle for ChannelLinearOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let mut s = self.stream.round_evals(degree);
        for lde in &self.ldes {
            for (x, e) in s.iter_mut().zip(lde.evals()) {
                *x ^= e;
            }
        }
        s
    }

    fn bind(&mut self, r: BinExt) {
        self.stream.bind(r);
        for lde in &mut self.ldes {
            lde.bind(r);
        }
    }
}

/// Active payload of a [`ChannelZkProof`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelZkActiveProof {
    /// Blinded grand-product output `o_blind = U * P_emit = U * P_recv` (`!= 0`).
    pub o_blind: BinExt,
    /// Zero-knowledge `OnePad_ν` ragged GKR over the 4-batch (`Emit, Recv, 1, 1`) grand product.
    pub gkr: ZkGrandProductProof,
    /// First-coordinate mask splits `e_0` for the `gkr_depth = s_side + n_max` GKR LDE masks.
    pub gkr_lde_splits: Vec<BinExt>,
    /// Masked degree-3 leaf sum `q_hat = Q_all ^ R_Q(0, 0)`.
    pub q_hat: BinExt,
    /// Masked degree-3 ragged leaf sumcheck over `(r: n_max, u: leaf_port_vars, rb: 1)`.
    pub leaf_sc: ZkSumcheckProof,
    /// Masked final evaluations `[v_a, v_b]` of the degree-3 leaf sumcheck.
    pub leaf_finals: [BinExt; 2],
    /// Masked degree-2 final linear sumcheck over full `ZkBits` (`layout.bit_vars() + 1` vars).
    pub linear_sc: ZkSumcheckProof,
    /// Final table-blinded evaluation `m_table~(rho)`.
    pub table_val: BinExt,
    /// Opened evaluations at `(rho[0], rho[1])` of `[R_d, R_U, R_Q, R_en, R_t]`.
    pub opened_ldes: [BinExt; 5],
    /// First-coordinate mask splits `e_0` at `rho[0]` for `[R_U, R_Q, R_en, R_t]`.
    pub extra_lde_splits: [BinExt; 4],
}

impl ChannelZkActiveProof {
    pub fn byte_len(&self) -> usize {
        self.gkr.byte_len()
            + self.leaf_sc.byte_len()
            + self.linear_sc.byte_len()
            + BIN_EXT_BYTES * (1 + self.gkr_lde_splits.len() + 1 + 2 + 1 + 5 + 4)
    }
}

/// Hiding proof emitted by [`ChannelZkCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelZkProof {
    /// `None` when all emit and receive ports are inactive (`num_rows == 0`).
    pub active: Option<ChannelZkActiveProof>,
}

impl ChannelZkProof {
    pub fn byte_len(&self) -> usize {
        self.active.as_ref().map_or(0, ChannelZkActiveProof::byte_len)
    }
}

/// Zero-knowledge zero-extra-column char-2 UFD multiplicative multiset channel coprocessor.
///
/// Use [`ChannelZkCo::new_oblivious`] to enforce a control-flow-oblivious public `CondSClk`
/// envelope: every emit and receive port must carry a non-zero fixed public `1 << row_vars_envelope`
/// (`num_rows >= 1`), untaken regions / disabled rows carry `en(r) = 0` (contributing factor `1`
/// to the grand product), and all prover operations execute in constant time with zero branches on
/// `en == 0` or witness bits.
#[derive(Clone, Debug)]
pub struct ChannelZkCo {
    pub emit: Vec<ChannelPort>,
    pub recv: Vec<ChannelPort>,
    oblivious: bool,
}

impl ChannelZkCo {
    /// Construct and validate a [`ChannelZkCo`] over `emit` and `recv` ports.
    pub fn new(emit: Vec<ChannelPort>, recv: Vec<ChannelPort>) -> Result<Self, ChannelError> {
        for p in emit.iter().chain(recv.iter()) {
            p.validate_geometry()?;
        }
        Ok(Self { emit, recv, oblivious: false })
    }

    /// Construct a control-flow-oblivious [`ChannelZkCo`] pinned to fixed public `CondSClk`
    /// envelopes (`row_vars_envelope` per port). Rejects any `num_rows == 0` port (which would
    /// leak untaken branch arms) and requires at least one port.
    pub fn new_oblivious(emit: Vec<ChannelPort>, recv: Vec<ChannelPort>) -> Result<Self, ChannelError> {
        if emit.is_empty() && recv.is_empty() {
            return Err(ChannelError::PortShape);
        }
        for p in emit.iter().chain(recv.iter()) {
            p.validate_geometry()?;
            if !p.is_active() {
                return Err(ChannelError::PortShape);
            }
        }
        Ok(Self { emit, recv, oblivious: true })
    }

    /// Whether this channel enforces strict control-flow-oblivious public envelopes.
    #[inline]
    pub fn is_oblivious(&self) -> bool {
        self.oblivious
    }

    fn port(&self, p: &ZkRaggedPort) -> &ChannelPort {
        if p.side == 0 { &self.emit[p.port_idx] } else { &self.recv[p.port_idx] }
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, BinExt), ChannelError> {
        for p in self.emit.iter().chain(self.recv.iter()) {
            p.validate_in_layout(layout)?;
            if self.oblivious && !p.is_active() {
                return Err(ChannelError::PortShape);
            }
        }
        t.absorb(LABEL_ZK, &[u8::from(self.oblivious)]);
        t.absorb(LABEL_ZK, &(self.emit.len() as u64).to_le_bytes());
        for p in &self.emit {
            p.absorb(LABEL_ZK, t);
        }
        t.absorb(LABEL_ZK, &(self.recv.len() as u64).to_le_bytes());
        for p in &self.recv {
            p.absorb(LABEL_ZK, t);
        }
        let alpha = t.challenge_ext();
        let gamma = t.challenge_ext();
        let alpha_pows = alpha_powers(alpha, max_tuple_width(&self.emit, &self.recv));
        Ok((alpha_pows, gamma))
    }

    fn plan_mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        let plan = ZkChannelPlan::build(&self.emit, &self.recv);
        if plan.ports.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(2 * plan.gkr_depth + 6);
        for m in 1..=plan.gkr_depth {
            out.push(zk_layer_degrees(2, m));
        }
        for _ in 0..plan.gkr_depth {
            out.push(vec![1, 1]);
        }
        for _ in 0..4 {
            out.push(vec![1, 1]);
        }
        out.push(vec![3; plan.leaf_vars()]);
        out.push(vec![2; layout.bit_vars() + 1]);
        out
    }

    fn eval_active_const(plan: &ZkChannelPlan, z_l_r: &[BinExt], z_l_u: &[BinExt]) -> BinExt {
        let mut acc = BinExt::ZERO;
        for (u, p) in plan.ports.iter().enumerate() {
            acc ^= eq_at_index(z_l_u, u) * eq_at_index(&z_l_r[p.row_vars..plan.n_max], 0);
        }
        acc
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_e_at_leaf(
        plan: &ZkChannelPlan,
        z_node: &[BinExt],
        z_slot: &[BinExt],
        z_b0: BinExt,
        z_b1: BinExt,
        z_l_r: &[BinExt],
        z_l_u: &[BinExt],
        z_l_rb: BinExt,
    ) -> BinExt {
        let mut dot = BinExt::ZERO;
        for (u, p) in plan.ports.iter().enumerate() {
            let e_u = eq_at_index(&z_node[p.row_vars..plan.n_max], 0);
            let term = eq_at_index(z_l_u, u)
                * eq1(z_b0, p.side == 1)
                * eq_at_index(z_slot, p.slot)
                * e_u
                * eq_at_index(&z_l_r[p.row_vars..plan.n_max], 0)
                * eq_eval(&z_node[..p.row_vars], &z_l_r[..p.row_vars]);
            dot ^= term;
        }
        let data_part = (BinExt::ONE ^ z_l_rb) * (BinExt::ONE ^ z_b1) * dot;
        let blind_part = z_l_rb * eq_at_index(z_l_u, 0) * eq_at_index(z_l_r, 0);
        data_part ^ blind_part
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_data_weight(
        &self,
        plan: &ZkChannelPlan,
        layout: &Layout,
        alpha_pows: &[BinExt],
        z_l_r: &[BinExt],
        z_l_u: &[BinExt],
        z_l_rb: BinExt,
        beta: BinExt,
        rho_data: &[BinExt],
    ) -> BinExt {
        let data_vars = layout.bit_vars();
        let scale_0 = BinExt::ONE ^ z_l_rb;
        let mut acc = BinExt::ZERO;
        for (u, p) in plan.ports.iter().enumerate() {
            let port = self.port(p);
            let seg = layout.segment(port.seg);
            let c_u = scale_0 * eq_at_index(z_l_u, u) * eq_at_index(&z_l_r[p.row_vars..plan.n_max], 0);
            let seg_hi = eq_at_index(&rho_data[seg.vars..data_vars], seg.offset >> seg.vars);
            let pad_hi = eq_at_index(&rho_data[port.row_stride_vars + p.row_vars..seg.vars], 0);
            let row_w = eq_eval(&z_l_r[..p.row_vars], &rho_data[port.row_stride_vars..port.row_stride_vars + p.row_vars]);
            let col_w = eval_col_weight(&rho_data[..port.row_stride_vars], beta, alpha_pows, port);
            acc ^= c_u * seg_hi * pad_hi * row_w * col_w;
        }
        beta * acc
    }
}

impl ZkCoProver for ChannelZkCo {
    type Proof = ChannelZkProof;
    type Error = ChannelError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        self.plan_mask_degrees(layout)
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<ChannelZkProof>, ChannelError> {
        let plan = ZkChannelPlan::build(&self.emit, &self.recv);
        let (alpha_pows, gamma) = self.bind(table.layout, t)?;
        if plan.ports.is_empty() {
            if !masks.is_empty() {
                return Err(ChannelError::ProofShape);
            }
            return Ok((ChannelZkProof { active: None }, Vec::new(), Vec::new()));
        }

        let gkr_depth = plan.gkr_depth;
        let want_masks = 2 * gkr_depth + 6;
        if masks.len() != want_masks {
            return Err(ChannelError::ProofShape);
        }
        let (gkr_sc_masks, rest) = masks.split_at(gkr_depth);
        let (gkr_lde_masks, rest) = rest.split_at(gkr_depth);
        let (extra_lde_masks, rest) = rest.split_at(4);
        let leaf_sc_mask = &rest[0];
        let linear_sc_mask = &rest[1];

        let gkr_masks = ZkGkrMasks {
            sumcheck: gkr_sc_masks.to_vec(),
            lde: gkr_lde_masks.iter().map(lde_from_mask).collect(),
        };
        let extra_abcs: [[BinExt; 3]; 4] = [
            lde_from_mask(&extra_lde_masks[0]), // R_U
            lde_from_mask(&extra_lde_masks[1]), // R_Q
            lde_from_mask(&extra_lde_masks[2]), // R_en
            lde_from_mask(&extra_lde_masks[3]), // R_t
        ];
        let u_val = lde_mask_eval(extra_abcs[0], BinExt::ZERO, BinExt::ZERO);
        let r_q = lde_mask_eval(extra_abcs[1], BinExt::ZERO, BinExt::ZERO);
        let r_en = lde_mask_eval(extra_abcs[2], BinExt::ZERO, BinExt::ZERO);
        let r_t = lde_mask_eval(extra_abcs[3], BinExt::ZERO, BinExt::ZERO);

        // Step 1: Build unpadded per-port product trees (`O(sum_u 2^{k_u})`) and compact top
        // selector layers (`O(2^{s_side})`), then run ONE zero-knowledge `OnePad_ν` ragged GKR.
        let mut port_rows: Vec<(Vec<u64>, Vec<BinExt>)> = Vec::with_capacity(plan.ports.len());
        let mut port_trees: Vec<Vec<Vec<BinExt>>> = Vec::with_capacity(plan.ports.len());
        let mut port_prods_table = vec![BinExt::ONE; 4usize << plan.s_side];
        port_prods_table[0] = u_val;
        port_prods_table[1usize << plan.s_side] = u_val;

        let mut emit_prod = BinExt::ONE;
        let mut recv_prod = BinExt::ONE;
        for p in &plan.ports {
            let port = self.port(p);
            let seg_words = &table.data_words[table.layout.word_range(port.seg)];
            let (ens, ts, p_leaves, prod) = eval_port_rows_ct(port, seg_words, &alpha_pows, gamma);
            port_prods_table[(p.side << plan.s_side) | p.slot] = prod;
            if p.side == 0 {
                emit_prod *= prod;
            } else {
                recv_prod *= prod;
            }
            port_trees.push(build_port_tree_ct(p_leaves));
            port_rows.push((ens, ts));
        }

        if emit_prod != recv_prod {
            return Err(ChannelError::ProductMismatch);
        }
        let o_blind = u_val * emit_prod;
        if o_blind == BinExt::ZERO {
            return Err(ChannelError::ZeroProduct);
        }
        t.absorb_ext(LABEL_ZK_OUT, &[o_blind]);

        // Precompute the `s_side` top selector levels from `port_prods_table` (constant-time).
        let mut top_layers: Vec<Vec<BinExt>> = Vec::with_capacity(plan.s_side);
        top_layers.push(port_prods_table);
        for _ in 1..plan.s_side {
            let prev = top_layers.last().expect("top layer");
            let half = prev.len() / 2;
            let mut next = Vec::with_capacity(half);
            for j in 0..half {
                next.push(prev[2 * j] * prev[2 * j + 1]);
            }
            top_layers.push(next);
        }

        let outputs = vec![o_blind, o_blind, BinExt::ONE, BinExt::ONE];
        let mut tv_gkr = t.clone();
        let (_, gkr_proof, gkr_leaf) = bitz_gkr::prove_zk_from_layers(
            outputs.clone(),
            2,
            gkr_depth,
            &gkr_masks,
            LABEL_ZK_GKR,
            t,
            |m, point| {
                if m <= plan.s_side {
                    let level = &top_layers[plan.s_side - m];
                    let half = level.len() / 2;
                    let mut a = Vec::with_capacity(half);
                    let mut b = Vec::with_capacity(half);
                    for j in 0..half {
                        a.push(level[2 * j]);
                        b.push(level[2 * j + 1]);
                    }
                    OnePadZkLayerOracle::Dense(DenseOracle::new_ct(eq_table(point), a, b))
                } else {
                    let d = m - plan.s_side - 1;
                    OnePadZkLayerOracle::for_node_layer(&plan, d, point, u_val, &port_trees)
                }
            },
        );
        let (_, gkr_q) =
            bitz_gkr::verify_zk(&outputs, 2, gkr_depth, LABEL_ZK_GKR, &gkr_proof, &mut tv_gkr)
                .ok_or(ChannelError::Gkr)?;

        // Step 2: Constant-time ragged masked degree-3 leaf sumcheck over
        // `(r: n_max, u: leaf_port_vars, rb: 1)` in `O(sum_u 2^{k_u})` memory.
        let z_node = &gkr_leaf.point[..plan.n_max];
        let z_slot = &gkr_leaf.point[plan.n_max..gkr_depth];
        let z_b0 = gkr_leaf.point[gkr_depth];
        let z_b1 = gkr_leaf.point[gkr_depth + 1];
        let g1 = gamma ^ BinExt::ONE;

        let mut eq_node_cache: Vec<Option<Vec<BinExt>>> = vec![None; plan.n_max + 1];
        let mut ragged_leaf_ports = Vec::with_capacity(plan.ports.len());
        let mut q_all = BinExt::ZERO;

        for (p, (ens, ts)) in plan.ports.iter().zip(port_rows.iter()) {
            let e_u = eq_at_index(&z_node[p.row_vars..plan.n_max], 0);
            let port_scale = (BinExt::ONE ^ z_b1) * eq1(z_b0, p.side == 1) * eq_at_index(z_slot, p.slot) * e_u;
            let eq_k = eq_node_cache[p.row_vars].get_or_insert_with(|| eq_table(&z_node[..p.row_vars]));
            let mut e_vec = Vec::with_capacity(p.num_rows);
            let mut a_vec = Vec::with_capacity(p.num_rows);
            let mut b_vec = Vec::with_capacity(p.num_rows);
            for r in 0..p.num_rows {
                let e_val = port_scale * eq_k[r];
                let en_bit = ens[r];
                let a_val = ct_mask_ext(en_bit, BinExt::ONE);
                let b_val = g1 ^ ts[r];
                e_vec.push(e_val);
                a_vec.push(a_val);
                b_vec.push(b_val);
                q_all ^= ct_mask_ext(en_bit, e_val * b_val);
            }
            ragged_leaf_ports.push((p.row_vars, e_vec, a_vec, b_vec));
        }

        let q_hat = q_all ^ r_q;
        t.absorb_ext(LABEL_ZK_QHAT, &[q_hat]);

        let mut leaf_oracle =
            OnePadBilinearOracle::new(plan.n_max, plan.leaf_port_vars, ragged_leaf_ports, r_q, r_en, r_t);
        let leaf_deg = vec![3; plan.leaf_vars()];
        let (leaf_sc, z_leaf) = zk_sumcheck::prove(q_hat, &mut leaf_oracle, &leaf_deg, leaf_sc_mask, LABEL_ZK_LEAF, t);
        let leaf_finals = leaf_oracle.finals();
        t.absorb_ext(LABEL_ZK_LEAF_FINALS, &leaf_finals);

        let z_l_r = &z_leaf[..plan.n_max];
        let z_l_u = &z_leaf[plan.n_max..plan.n_max + plan.leaf_port_vars];
        let z_l_rb = z_leaf[plan.n_max + plan.leaf_port_vars];
        let eq_zlr_0 = eq_at_index(z_l_r, 0);
        let scale_rb1_u0 = z_l_rb * eq_at_index(z_l_u, 0) * eq_zlr_0;
        let scale_rb1_u1 = z_l_rb * eq_at_index(z_l_u, 1) * eq_zlr_0;
        if scale_rb1_u1 == BinExt::ZERO {
            return Err(ChannelError::Blinding);
        }

        // Step 3: Batch GKR leaf equation + `[v_a, v_b]` into ONE degree-2 sumcheck on `ZkBits`.
        let beta = t.challenge_ext();
        let beta2 = beta * beta;
        let scale_0 = BinExt::ONE ^ z_l_rb;
        let scale_u = (BinExt::ONE ^ z_b1) * eq_at_index(&gkr_leaf.point[..gkr_depth], 0);
        let active_const = Self::eval_active_const(&plan, z_l_r, z_l_u);

        let lhs0 = gkr_leaf.value ^ BinExt::ONE ^ q_hat ^ scale_u;
        let lhs1 = leaf_finals[0];
        let lhs2 = leaf_finals[1] ^ (scale_0 * g1 * active_const) ^ scale_rb1_u0;
        let linear_target = lhs0 ^ (beta * lhs1) ^ (beta2 * lhs2);

        let data_vars = table.layout.bit_vars();
        let weight_ports = plan
            .ports
            .iter()
            .enumerate()
            .map(|(u, p)| {
                let port = self.port(p);
                let c_u = scale_0 * eq_at_index(z_l_u, u) * eq_at_index(&z_l_r[p.row_vars..plan.n_max], 0);
                let row_w: Vec<BinExt> = eq_table(&z_l_r[..p.row_vars]).into_iter().map(|e| c_u * e).collect();
                (table.layout.segment(port.seg).offset, port.row_stride_vars, row_w, port)
            })
            .collect();
        let weights = ChannelWeights::new(weight_ports, beta, &alpha_pows);

        let last_lde_abc = gkr_masks.lde[gkr_depth - 1];
        let scale_q = BinExt::ONE ^ (beta * scale_rb1_u0);
        let scale_en = beta * scale_rb1_u1;
        let scale_t = beta2 * scale_rb1_u1;
        let zero01 = [BinExt::ZERO, BinExt::ZERO];
        let ldes = [
            LdeTerm::new(&gkr_leaf.point[..2], gkr_leaf.kappa, last_lde_abc),
            LdeTerm::new(&zero01, scale_u, extra_abcs[0]),
            LdeTerm::new(&zero01, scale_q, extra_abcs[1]),
            LdeTerm::new(&zero01, scale_en, extra_abcs[2]),
            LdeTerm::new(&zero01, scale_t, extra_abcs[3]),
        ];

        let n_words = table.data_words.len();
        let bits = PackedBits::with_tail(table.data_words, n_words, table.blind_prefix, 2 * n_words);
        let mut linear_oracle = ChannelLinearOracle { stream: WordStreamOracle::new_ct(bits, weights), ldes };
        let linear_deg = vec![2; data_vars + 1];
        let (linear_sc, rho) =
            zk_sumcheck::prove(linear_target, &mut linear_oracle, &linear_deg, linear_sc_mask, LABEL_ZK_LINEAR, t);
        let table_val = linear_oracle.stream.final_m();
        if rho[1] == gkr_leaf.point[1] || rho[1] == BinExt::ZERO || rho[data_vars] == BinExt::ZERO {
            return Err(ChannelError::Blinding);
        }

        let opened_ldes = [
            lde_mask_eval(last_lde_abc, rho[0], rho[1]),
            lde_mask_eval(extra_abcs[0], rho[0], rho[1]),
            lde_mask_eval(extra_abcs[1], rho[0], rho[1]),
            lde_mask_eval(extra_abcs[2], rho[0], rho[1]),
            lde_mask_eval(extra_abcs[3], rho[0], rho[1]),
        ];

        let mut gkr_lde_splits = vec![BinExt::ZERO; gkr_depth];
        let mut gkr_lde_queries = Vec::with_capacity(gkr_depth);
        for &(m, u, v, val) in &gkr_q.lde {
            let e0 = lde_split_from_mask(&gkr_lde_masks[m], u);
            gkr_lde_splits[m] = e0;
            gkr_lde_queries.push(lde_mask_query(u, v, val, e0));
        }
        let last_e0 = lde_split_from_mask(&gkr_lde_masks[gkr_depth - 1], rho[0]);
        gkr_lde_splits[gkr_depth - 1] = last_e0;
        gkr_lde_queries.push(lde_mask_query(rho[0], rho[1], opened_ldes[0], last_e0));

        let mut extra_lde_splits = [BinExt::ZERO; 4];
        let mut extra_lde_queries = Vec::with_capacity(4);
        for i in 0..4 {
            let e0 = lde_split_from_mask(&extra_lde_masks[i], rho[0]);
            extra_lde_splits[i] = e0;
            extra_lde_queries.push(lde_mask_query(rho[0], rho[1], opened_ldes[i + 1], e0));
        }

        t.absorb_ext(LABEL_ZK_FINAL, &[table_val]);
        t.absorb_ext(LABEL_ZK_FINAL, &opened_ldes);
        t.absorb_ext(LABEL_ZK_FINAL, &gkr_lde_splits);
        t.absorb_ext(LABEL_ZK_FINAL, &extra_lde_splits);

        let mut all_queries = Vec::with_capacity(want_masks);
        all_queries.extend(gkr_q.sumcheck);
        all_queries.extend(gkr_lde_queries);
        all_queries.extend(extra_lde_queries);
        all_queries.push(MaskQueries { point: z_leaf, evals: leaf_sc.mask_evals.clone() });
        all_queries.push(MaskQueries { point: rho.clone(), evals: linear_sc.mask_evals.clone() });

        let claim = ZkClaim { point: rho, value: table_val, blind: Blinding::Table };
        Ok((
            ChannelZkProof {
                active: Some(ChannelZkActiveProof {
                    o_blind,
                    gkr: gkr_proof,
                    gkr_lde_splits,
                    q_hat,
                    leaf_sc,
                    leaf_finals,
                    linear_sc,
                    table_val,
                    opened_ldes,
                    extra_lde_splits,
                }),
            },
            vec![claim],
            all_queries,
        ))
    }
}

impl ZkCoVerifier for ChannelZkCo {
    type Proof = ChannelZkProof;
    type Error = ChannelError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        self.plan_mask_degrees(layout)
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &ChannelZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), ChannelError> {
        let plan = ZkChannelPlan::build(&self.emit, &self.recv);
        let (alpha_pows, gamma) = self.bind(layout, t)?;
        if plan.ports.is_empty() {
            if proof.active.is_some() {
                return Err(ChannelError::ProofShape);
            }
            return Ok((Vec::new(), Vec::new()));
        }
        let Some(p) = &proof.active else {
            return Err(ChannelError::ProofShape);
        };

        let gkr_depth = plan.gkr_depth;
        if p.gkr_lde_splits.len() != gkr_depth {
            return Err(ChannelError::ProofShape);
        }
        if p.o_blind == BinExt::ZERO {
            return Err(ChannelError::ZeroProduct);
        }
        t.absorb_ext(LABEL_ZK_OUT, &[p.o_blind]);

        let outputs = [p.o_blind, p.o_blind, BinExt::ONE, BinExt::ONE];
        let (gkr_leaf, gkr_q) =
            bitz_gkr::verify_zk(&outputs, 2, gkr_depth, LABEL_ZK_GKR, &p.gkr, t).ok_or(ChannelError::Gkr)?;

        let z_node = &gkr_leaf.point[..plan.n_max];
        let z_slot = &gkr_leaf.point[plan.n_max..gkr_depth];
        let z_b0 = gkr_leaf.point[gkr_depth];
        let z_b1 = gkr_leaf.point[gkr_depth + 1];
        let g1 = gamma ^ BinExt::ONE;

        t.absorb_ext(LABEL_ZK_QHAT, &[p.q_hat]);
        let leaf_deg = vec![3; plan.leaf_vars()];
        let (z_leaf, f_leaf, leaf_mq) =
            zk_sumcheck::verify(p.q_hat, &p.leaf_sc, &leaf_deg, LABEL_ZK_LEAF, t).ok_or(ChannelError::ProofShape)?;
        t.absorb_ext(LABEL_ZK_LEAF_FINALS, &p.leaf_finals);

        let z_l_r = &z_leaf[..plan.n_max];
        let z_l_u = &z_leaf[plan.n_max..plan.n_max + plan.leaf_port_vars];
        let z_l_rb = z_leaf[plan.n_max + plan.leaf_port_vars];
        let eq_zlr_0 = eq_at_index(z_l_r, 0);
        let scale_rb1_u0 = z_l_rb * eq_at_index(z_l_u, 0) * eq_zlr_0;
        let scale_rb1_u1 = z_l_rb * eq_at_index(z_l_u, 1) * eq_zlr_0;
        if scale_rb1_u1 == BinExt::ZERO {
            return Err(ChannelError::Blinding);
        }
        let e_at_leaf = Self::eval_e_at_leaf(&plan, z_node, z_slot, z_b0, z_b1, z_l_r, z_l_u, z_l_rb);
        if e_at_leaf * p.leaf_finals[0] * p.leaf_finals[1] != f_leaf {
            return Err(ChannelError::LeafFinal);
        }

        let beta = t.challenge_ext();
        let beta2 = beta * beta;
        let scale_0 = BinExt::ONE ^ z_l_rb;
        let scale_u = (BinExt::ONE ^ z_b1) * eq_at_index(&gkr_leaf.point[..gkr_depth], 0);
        let active_const = Self::eval_active_const(&plan, z_l_r, z_l_u);

        let lhs0 = gkr_leaf.value ^ BinExt::ONE ^ p.q_hat ^ scale_u;
        let lhs1 = p.leaf_finals[0];
        let lhs2 = p.leaf_finals[1] ^ (scale_0 * g1 * active_const) ^ scale_rb1_u0;
        let linear_target = lhs0 ^ (beta * lhs1) ^ (beta2 * lhs2);

        let data_vars = layout.bit_vars();
        let linear_deg = vec![2; data_vars + 1];
        let (rho, f_lin, linear_mq) =
            zk_sumcheck::verify(linear_target, &p.linear_sc, &linear_deg, LABEL_ZK_LINEAR, t)
                .ok_or(ChannelError::ProofShape)?;
        if rho[1] == gkr_leaf.point[1] || rho[1] == BinExt::ZERO || rho[data_vars] == BinExt::ZERO {
            return Err(ChannelError::Blinding);
        }

        t.absorb_ext(LABEL_ZK_FINAL, &[p.table_val]);
        t.absorb_ext(LABEL_ZK_FINAL, &p.opened_ldes);
        t.absorb_ext(LABEL_ZK_FINAL, &p.gkr_lde_splits);
        t.absorb_ext(LABEL_ZK_FINAL, &p.extra_lde_splits);

        let w_data_val =
            self.eval_data_weight(&plan, layout, &alpha_pows, z_l_r, z_l_u, z_l_rb, beta, &rho[..data_vars]);
        let hi_zero = eq_at_index(&rho[2..], 0);
        let eq_rho_0 = eq_at_index(&rho, 0);
        let scale_q = BinExt::ONE ^ (beta * scale_rb1_u0);
        let scale_en = beta * scale_rb1_u1;
        let scale_t = beta2 * scale_rb1_u1;

        let expected_lin = ((BinExt::ONE ^ rho[data_vars]) * w_data_val * p.table_val)
            ^ (hi_zero * gkr_leaf.kappa * eq_eval(&gkr_leaf.point[..2], &rho[..2]) * p.opened_ldes[0])
            ^ (eq_rho_0
                * ((scale_u * p.opened_ldes[1])
                    ^ (scale_q * p.opened_ldes[2])
                    ^ (scale_en * p.opened_ldes[3])
                    ^ (scale_t * p.opened_ldes[4])));
        if expected_lin != f_lin {
            return Err(ChannelError::LinearFinal);
        }

        let mut gkr_lde_queries = Vec::with_capacity(gkr_depth);
        if gkr_q.lde.len() + 1 != gkr_depth {
            return Err(ChannelError::ProofShape);
        }
        for &(m, u, v, val) in &gkr_q.lde {
            gkr_lde_queries.push(lde_mask_query(u, v, val, p.gkr_lde_splits[m]));
        }
        gkr_lde_queries.push(lde_mask_query(rho[0], rho[1], p.opened_ldes[0], p.gkr_lde_splits[gkr_depth - 1]));

        let mut extra_lde_queries = Vec::with_capacity(4);
        for i in 0..4 {
            extra_lde_queries.push(lde_mask_query(rho[0], rho[1], p.opened_ldes[i + 1], p.extra_lde_splits[i]));
        }

        let mut all_queries = Vec::with_capacity(2 * gkr_depth + 6);
        all_queries.extend(gkr_q.sumcheck);
        all_queries.extend(gkr_lde_queries);
        all_queries.extend(extra_lde_queries);
        all_queries.push(leaf_mq);
        all_queries.push(linear_mq);

        let claim = ZkClaim { point: rho, value: p.table_val, blind: Blinding::Table };
        Ok((vec![claim], all_queries))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTarget;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use crate::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};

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
        v.finish(&opening.pcs, &mut tv).unwrap();
        Ok(proof)
    }

    fn run_zk(
        co: &ChannelZkCo,
        layout: &Layout,
        table: &[u64],
        seed: [u8; 32],
    ) -> Result<ChannelZkProof, ChannelError> {
        let mut rng = XofRng::from_seed(seed);
        let shapes = vec![ZkCoProver::mask_degrees(co, layout)];
        let mut tp = BinTranscript::new(b"channel-zk-test");
        let mut p = ZkSlabProver::commit(layout.clone(), table, &shapes, b"chzk", &mut rng, &mut tp).unwrap();
        let proof = match p.run(co, &mut rng, &mut tp) {
            Ok(pr) => pr,
            Err(ZkSlabError::Coprocessor(e)) => return Err(e),
            Err(other) => panic!("unexpected prover ZkSlabError: {other:?}"),
        };
        let opening = p.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"channel-zk-test");
        let mut v = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"chzk", &mut tv).unwrap();
        match v.run(co, &proof, &mut tv) {
            Ok(()) => {}
            Err(ZkSlabError::Coprocessor(e)) => return Err(e),
            Err(other) => panic!("unexpected verifier ZkSlabError: {other:?}"),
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
    fn channel_zk_co_permuted_hiding_inactive_and_char2_multiplicity_rejections() {
        let layout = Layout::new(&[("e0", 10), ("e1", 8), ("r0", 11), ("off", 6)]).unwrap();
        let seg_e0 = layout.id("e0").unwrap();
        let seg_e1 = layout.id("e1").unwrap();
        let seg_r0 = layout.id("r0").unwrap();
        let seg_off = layout.id("off").unwrap();

        let p_e0 = ChannelPort::from_word_layout(seg_e0, 4, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_e1 = ChannelPort::from_word_layout(seg_e1, 1, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_e_off = ChannelPort::inactive(seg_off);
        let p_r0 = ChannelPort::from_word_layout(seg_r0, 8, 2, 0, 0, &[1, 2, 3]).unwrap();
        let co = ChannelZkCo::new(vec![p_e0, p_e1, p_e_off], vec![p_r0]).unwrap();

        let dup = [0xaaaa_1111, 0xbbbb_2222, 0xcccc_3333];
        let u1 = [1, 2, 3];
        let u2 = [4, 5, 6];
        let mut table = vec![0u64; layout.words()];
        set_word_row(&mut table, &layout, seg_e0, 2, 0, true, &dup);
        set_word_row(&mut table, &layout, seg_e0, 2, 1, true, &dup);
        set_word_row(&mut table, &layout, seg_e0, 2, 2, false, &[99, 99, 99]);
        set_word_row(&mut table, &layout, seg_e0, 2, 3, true, &u1);
        set_word_row(&mut table, &layout, seg_e1, 2, 0, true, &u2);

        set_word_row(&mut table, &layout, seg_r0, 2, 0, true, &u2);
        set_word_row(&mut table, &layout, seg_r0, 2, 1, false, &[12, 34, 56]);
        set_word_row(&mut table, &layout, seg_r0, 2, 2, true, &dup);
        set_word_row(&mut table, &layout, seg_r0, 2, 3, true, &u1);
        set_word_row(&mut table, &layout, seg_r0, 2, 4, true, &dup);

        let p1 = run_zk(&co, &layout, &table, [0x11; 32]).unwrap();
        let p2 = run_zk(&co, &layout, &table, [0x22; 32]).unwrap();
        let a1 = p1.active.as_ref().unwrap();
        let a2 = p2.active.as_ref().unwrap();
        assert_ne!(a1.o_blind, a2.o_blind);
        assert_ne!(a1.q_hat, a2.q_hat);
        assert_ne!(a1.table_val, a2.table_val);

        // 1-bit arg tamper rejected.
        let mut bad_arg = table.clone();
        bad_arg[layout.word_range(seg_r0).start + (3 << 2) + 2] ^= 1 << 7;
        assert_eq!(run_zk(&co, &layout, &bad_arg, [0x33; 32]), Err(ChannelError::ProductMismatch));

        // Dropped return rejected.
        let mut dropped = table.clone();
        dropped[layout.word_range(seg_r0).start] = 0;
        assert_eq!(run_zk(&co, &layout, &dropped, [0x44; 32]), Err(ChannelError::ProductMismatch));

        // Char-2 `1 + 1` multiplicity tamper (`{dup, dup}` dropped from recv) rejected!
        let mut dup_tamper = table.clone();
        dup_tamper[layout.word_range(seg_r0).start + (2 << 2)] = 0;
        dup_tamper[layout.word_range(seg_r0).start + (4 << 2)] = 0;
        assert_eq!(run_zk(&co, &layout, &dup_tamper, [0x55; 32]), Err(ChannelError::ProductMismatch));

        // Forged zero `o_blind` rejected by verifier.
        let mut rng = XofRng::from_seed([0x66; 32]);
        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        let mut tp = BinTranscript::new(b"channel-zk-test");
        let mut sp = ZkSlabProver::commit(layout.clone(), &table, &shapes, b"chzk", &mut rng, &mut tp).unwrap();
        let mut forged = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        forged.active.as_mut().unwrap().o_blind = BinExt::ZERO;
        let mut tv = BinTranscript::new(b"channel-zk-test");
        let mut sv = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"chzk", &mut tv).unwrap();
        assert!(matches!(
            sv.run(&co, &forged, &mut tv),
            Err(ZkSlabError::Coprocessor(ChannelError::ZeroProduct))
        ));

        // All-inactive ZK channel succeeds with 0 masks and 0 claims, and composes alongside an active channel in ZkSpine!
        let idle = ChannelZkCo::new(vec![ChannelPort::inactive(seg_off)], vec![]).unwrap();
        assert!(ZkCoProver::mask_degrees(&idle, &layout).is_empty());
        let mut rng_i = XofRng::from_seed([0x77; 32]);
        let shapes2 = vec![ZkCoProver::mask_degrees(&co, &layout), ZkCoProver::mask_degrees(&idle, &layout)];
        let mut tp2 = BinTranscript::new(b"channel-zk-compose");
        let mut sp2 = ZkSlabProver::commit(layout.clone(), &table, &shapes2, b"cmp", &mut rng_i, &mut tp2).unwrap();
        let pr_act = sp2.run(&co, &mut rng_i, &mut tp2).unwrap();
        let pr_idle = sp2.run(&idle, &mut rng_i, &mut tp2).unwrap();
        assert!(pr_idle.active.is_none());
        let open2 = sp2.open(&mut tp2).unwrap();
        let mut tv2 = BinTranscript::new(b"channel-zk-compose");
        let mut sv2 = ZkSlabVerifier::new(layout.clone(), &shapes2, &open2, b"cmp", &mut tv2).unwrap();
        sv2.run(&co, &pr_act, &mut tv2).unwrap();
        sv2.run(&idle, &pr_idle, &mut tv2).unwrap();
        sv2.finish(&open2, &mut tv2).unwrap();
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

    #[test]
    fn channel_zk_co_oblivious_envelope_hides_branches_and_loop_trip_counts() {
        // Fixed public `CondSClk` envelopes:
        // * `br_a` (`row_vars_envelope = 2`, 4 rows): `if` branch arm A
        // * `br_b` (`row_vars_envelope = 2`, 4 rows): `else` branch arm B
        // * `loop_e` (`row_vars_envelope = 3`, 8 rows): variable-trip-count loop emitter
        // * `sink` (`row_vars_envelope = 4`, 16 rows): combined receiver
        let layout = Layout::new(&[("br_a", 10), ("br_b", 10), ("loop_e", 11), ("sink", 12)]).unwrap();
        let seg_a = layout.id("br_a").unwrap();
        let seg_b = layout.id("br_b").unwrap();
        let seg_l = layout.id("loop_e").unwrap();
        let seg_s = layout.id("sink").unwrap();

        // Oblivious constructor MUST reject `ChannelPort::inactive` (`num_rows == 0`).
        let p_a = ChannelPort::from_word_layout_envelope(seg_a, 2, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_b = ChannelPort::from_word_layout_envelope(seg_b, 2, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_l = ChannelPort::from_word_layout_envelope(seg_l, 3, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_s = ChannelPort::from_word_layout_envelope(seg_s, 4, 2, 0, 0, &[1, 2, 3]).unwrap();
        assert_eq!(
            ChannelZkCo::new_oblivious(vec![p_a.clone(), ChannelPort::inactive(seg_b)], vec![p_s.clone()]).unwrap_err(),
            ChannelError::PortShape
        );

        let co = ChannelZkCo::new_oblivious(vec![p_a, p_b, p_l], vec![p_s]).unwrap();
        assert!(co.is_oblivious());

        // Trace 1: Takes branch A (2 active rows), branch B UNTAKEN (0 active rows!), loop runs 1 iteration.
        let mut tbl1 = vec![0u64; layout.words()];
        let t1_a0 = [0xA0, 1, 1001];
        let t1_a1 = [0xA1, 2, 1002];
        let t1_l0 = [0x10, 3, 2001];
        set_word_row(&mut tbl1, &layout, seg_a, 2, 0, true, &t1_a0);
        set_word_row(&mut tbl1, &layout, seg_a, 2, 1, true, &t1_a1);
        // `br_b` has 0 active rows (all `en = 0` with non-zero garbage payloads to ensure payloads are masked!).
        set_word_row(&mut tbl1, &layout, seg_b, 2, 0, false, &[0xDEAD, 0xBEEF, 0xCAFE]);
        set_word_row(&mut tbl1, &layout, seg_l, 2, 0, true, &t1_l0);
        set_word_row(&mut tbl1, &layout, seg_s, 2, 0, true, &t1_l0);
        set_word_row(&mut tbl1, &layout, seg_s, 2, 1, true, &t1_a0);
        set_word_row(&mut tbl1, &layout, seg_s, 2, 2, true, &t1_a1);

        // Trace 2: Branch A UNTAKEN (0 active rows!), takes branch B (1 active row), loop runs 7 iterations!
        let mut tbl2 = vec![0u64; layout.words()];
        set_word_row(&mut tbl2, &layout, seg_a, 2, 0, false, &[0x1111, 0x2222, 0x3333]);
        let t2_b0 = [0xB0, 9, 9001];
        set_word_row(&mut tbl2, &layout, seg_b, 2, 0, true, &t2_b0);
        set_word_row(&mut tbl2, &layout, seg_s, 2, 0, true, &t2_b0);
        for it in 0..7usize {
            let tup = [0x20 + it as u64, 100 + it as u64, 5000 + it as u64];
            set_word_row(&mut tbl2, &layout, seg_l, 2, it, true, &tup);
            set_word_row(&mut tbl2, &layout, seg_s, 2, 1 + it, true, &tup);
        }

        let p1 = run_zk(&co, &layout, &tbl1, [0xA1; 32]).unwrap();
        let p2 = run_zk(&co, &layout, &tbl2, [0xB2; 32]).unwrap();
        let a1 = p1.active.as_ref().unwrap();
        let a2 = p2.active.as_ref().unwrap();

        // Identical proof geometry and byte length across completely different branches & loop counts!
        assert_eq!(p1.byte_len(), p2.byte_len());
        assert_eq!(a1.gkr.layers.len(), a2.gkr.layers.len());
        assert_eq!(a1.gkr_lde_splits.len(), a2.gkr_lde_splits.len());
        assert_eq!(a1.leaf_sc.rounds.len(), a2.leaf_sc.rounds.len());
        assert_eq!(a1.linear_sc.rounds.len(), a2.linear_sc.rounds.len());

        // Flipping an untaken branch row's `en` bit from `0` to `1` MUST be rejected!
        let mut bad_untaken = tbl1.clone();
        set_word_row(&mut bad_untaken, &layout, seg_b, 2, 0, true, &[0xDEAD, 0xBEEF, 0xCAFE]);
        assert_eq!(run_zk(&co, &layout, &bad_untaken, [0xC3; 32]), Err(ChannelError::ProductMismatch));

        // Statistical indistinguishability check over 240 independent random-coin ChannelZkCo transcripts
        // (120 per trace) across 6 revealed transcript elements (low nibble chi-squared, 15 dof, p > 1e-4 threshold 42.0).
        let trials = 120usize;
        let mut hist = [[[0u32; 16]; 6]; 2];
        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        for trial in 0..(2 * trials) {
            let w = trial & 1;
            let tbl = if w == 0 { &tbl1 } else { &tbl2 };
            let mut seed = [0u8; 32];
            seed[..8].copy_from_slice(&(trial as u64).to_le_bytes());
            seed[8..16].copy_from_slice(&0x5A5A_1234_9876_FEDCu64.to_le_bytes());
            let mut rng = XofRng::from_seed(seed);
            let mut tp = BinTranscript::new(b"oblivious-stat-test");
            let mut sp = ZkSlabProver::commit(layout.clone(), tbl, &shapes, b"obliv", &mut rng, &mut tp).unwrap();
            let pr = sp.run(&co, &mut rng, &mut tp).unwrap();
            let act = pr.active.as_ref().unwrap();
            let nib = |x: BinExt| (x.0[0].0 & 0xF) as usize;
            hist[w][0][nib(act.o_blind)] += 1;
            hist[w][1][nib(act.q_hat)] += 1;
            hist[w][2][nib(act.leaf_finals[0])] += 1;
            hist[w][3][nib(act.leaf_finals[1])] += 1;
            hist[w][4][nib(act.table_val)] += 1;
            hist[w][5][nib(act.gkr.layers.last().unwrap().children[0])] += 1;
        }
        for stat in 0..6 {
            let chi2: f64 = hist[0][stat]
                .iter()
                .zip(&hist[1][stat])
                .map(|(&x, &y)| {
                    let (x, y) = (x as f64, y as f64);
                    if x + y == 0.0 { 0.0 } else { (x - y).powi(2) / (x + y) }
                })
                .sum();
            assert!(
                chi2 < 42.0,
                "ChannelZkCo transcript statistic {stat} distinguished traces (chi2 = {chi2:.2})"
            );
        }
    }

    #[test]
    fn channel_zk_co_onepad_ragged_unequal_depths_and_zero_max_depth() {
        use dsig_binfield::BinZkProfile;

        // Skewed multi-depth emit ports: depths 0, 1, 2 (3 ports -> `s_side = 2`) vs 1 recv port of depth 4 (`n_max = 4`).
        // `OnePad_ν` ragged GKR depth is strictly `s_side + n_max = 2 + 4 = 6` and leaf sumcheck has
        // `n_max + leaf_port_vars + 1 = 4 + 2 + 1 = 7` rounds (independent of flat sum-of-rows packing).
        let layout = Layout::new(&[("e0", 8), ("e1", 9), ("e2", 10), ("r0", 12)]).unwrap();
        let (se0, se1, se2, sr0) = (
            layout.id("e0").unwrap(),
            layout.id("e1").unwrap(),
            layout.id("e2").unwrap(),
            layout.id("r0").unwrap(),
        );
        let co = ChannelZkCo::new_oblivious(
            vec![
                ChannelPort::from_word_layout_envelope(se0, 0, 2, 0, 0, &[1, 2, 3]).unwrap(),
                ChannelPort::from_word_layout_envelope(se1, 1, 2, 0, 0, &[1, 2, 3]).unwrap(),
                ChannelPort::from_word_layout_envelope(se2, 2, 2, 0, 0, &[1, 2, 3]).unwrap(),
            ],
            vec![ChannelPort::from_word_layout_envelope(sr0, 4, 2, 0, 0, &[1, 2, 3]).unwrap()],
        )
        .unwrap();

        let tuples: [[u64; 3]; 5] = [
            [0x10, 100, 0xAAAA_0001],
            [0x20, 200, 0xBBBB_0002],
            [0x30, 300, 0xCCCC_0003],
            [0x40, 400, 0xDDDD_0004],
            [0x50, 500, 0xEEEE_0005],
        ];
        let mut tbl = vec![0u64; layout.words()];
        set_word_row(&mut tbl, &layout, se0, 2, 0, true, &tuples[0]);
        set_word_row(&mut tbl, &layout, se1, 2, 0, true, &tuples[1]);
        set_word_row(&mut tbl, &layout, se1, 2, 1, false, &[9, 9, 9]);
        set_word_row(&mut tbl, &layout, se2, 2, 0, true, &tuples[2]);
        set_word_row(&mut tbl, &layout, se2, 2, 1, true, &tuples[3]);
        set_word_row(&mut tbl, &layout, se2, 2, 2, false, &[8, 8, 8]);
        set_word_row(&mut tbl, &layout, se2, 2, 3, true, &tuples[4]);

        set_word_row(&mut tbl, &layout, sr0, 2, 2, true, &tuples[4]);
        set_word_row(&mut tbl, &layout, sr0, 2, 5, true, &tuples[0]);
        set_word_row(&mut tbl, &layout, sr0, 2, 9, true, &tuples[2]);
        set_word_row(&mut tbl, &layout, sr0, 2, 11, true, &tuples[1]);
        set_word_row(&mut tbl, &layout, sr0, 2, 15, true, &tuples[3]);

        let pr = run_zk(&co, &layout, &tbl, [0x42; 32]).unwrap();
        let act = pr.active.as_ref().unwrap();
        assert_eq!(act.gkr.layers.len(), 6);
        assert_eq!(act.gkr_lde_splits.len(), 6);
        assert_eq!(act.leaf_sc.rounds.len(), 7);

        // Cross-check the exact same ragged ChannelZkCo over the CosetZkBaseFold PCS backend.
        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        let mut rng_bf = XofRng::from_seed([0x55; 32]);
        let mut tp_bf = BinTranscript::new(b"ragged-coset-bf");
        let mut sp_bf = ZkSlabProver::commit_coset_basefold(
            layout.clone(),
            &tbl,
            &shapes,
            b"rcbf",
            BinZkProfile::Everyday80,
            &mut rng_bf,
            &mut tp_bf,
        )
        .unwrap();
        let pr_bf = sp_bf.run(&co, &mut rng_bf, &mut tp_bf).unwrap();
        let open_bf = sp_bf.open_coset_basefold(&mut tp_bf).unwrap();
        let mut tv_bf = BinTranscript::new(b"ragged-coset-bf");
        let mut sv_bf = ZkSlabVerifier::new_coset_basefold(
            layout.clone(),
            &shapes,
            &open_bf,
            b"rcbf",
            BinZkProfile::Everyday80,
            &mut tv_bf,
        )
        .unwrap();
        sv_bf.run(&co, &pr_bf, &mut tv_bf).unwrap();
        sv_bf.finish_coset_basefold(&open_bf, &mut tv_bf).unwrap();

        // Degenerate all-depth-0 case (`n_max == 0`, 1 row per port, `s_side = 1`, `gkr_depth = 1`).
        let z_layout = Layout::new(&[("ze", 8), ("zr", 8)]).unwrap();
        let (ze, zr) = (z_layout.id("ze").unwrap(), z_layout.id("zr").unwrap());
        let z_co = ChannelZkCo::new_oblivious(
            vec![ChannelPort::from_word_layout_envelope(ze, 0, 2, 0, 0, &[1, 2, 3]).unwrap()],
            vec![ChannelPort::from_word_layout_envelope(zr, 0, 2, 0, 0, &[1, 2, 3]).unwrap()],
        )
        .unwrap();
        let mut z_tbl = vec![0u64; z_layout.words()];
        set_word_row(&mut z_tbl, &z_layout, ze, 2, 0, true, &tuples[0]);
        set_word_row(&mut z_tbl, &z_layout, zr, 2, 0, true, &tuples[0]);
        let z_pr = run_zk(&z_co, &z_layout, &z_tbl, [0x77; 32]).unwrap();
        let z_act = z_pr.active.as_ref().unwrap();
        assert_eq!(z_act.gkr.layers.len(), 1);
        assert_eq!(z_act.leaf_sc.rounds.len(), 2);

        let mut z_bad = z_tbl.clone();
        z_bad[z_layout.word_range(zr).start + 1] ^= 1;
        assert_eq!(run_zk(&z_co, &z_layout, &z_bad, [0x88; 32]), Err(ChannelError::ProductMismatch));
    }
}

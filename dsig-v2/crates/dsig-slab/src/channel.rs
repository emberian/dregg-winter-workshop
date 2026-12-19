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
//! words `w_t(r)` at `(r << row_stride_vars) | (word_offsets[t] + j)` (`j in 0..word_bits[t]`, 64 unless
//! the port names fewer: a field of a 32-bit half is Lean `SlabMemory.Sel`). Inactive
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

use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::poly::{WordBitMap, eq_at_index, eq_eval, eq_table, fold, transpose64};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::par;
use dsig_field::rng::XofRng;
#[cfg(test)]
use dsig_field::sumcheck::encode_round_evals;

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, Val};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL_CHANNEL: &[u8] = b"dsig-spine/channel/v2";
const LABEL_PRODS: &[u8] = b"dsig-spine/channel/prods";
const LABEL_GKR: &[u8] = b"dsig-spine/channel/ragged-gkr";
const LABEL_LEAF_SC: &[u8] = b"dsig-spine/channel/leaf-sc";
const LABEL_LEAF_FINALS: &[u8] = b"dsig-spine/channel/leaf-finals";
const LABEL_COL_SC: &[u8] = b"dsig-spine/channel/col-sc";
const LABEL_COL_FINAL: &[u8] = b"dsig-spine/channel/col-final";
const LABEL_BITS: &[u8] = b"dsig-spine/channel/field-bits";
const LABEL_BATCH: &[u8] = b"dsig-spine/channel/batch";
const LABEL_BATCH_SC: &[u8] = b"dsig-spine/channel/batch-sc";
const LABEL_BATCH_VALUES: &[u8] = b"dsig-spine/channel/batch-values";
const LABEL_RUN_SC: &[u8] = b"dsig-spine/channel/run-sc";
const LABEL_RUN_FINAL: &[u8] = b"dsig-spine/channel/run-final";
const LABEL_RUN_BITS: &[u8] = b"dsig-spine/channel/run-bits";
const LABEL_RUN_SEG: &[u8] = b"dsig-spine/channel/run-seg";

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
    /// Bit offsets within a row of the `W` tuple fields (each `off + bits <= 1 << row_stride_vars`).
    pub word_offsets: Vec<usize>,
    /// Bits of each tuple field, `1..=64`: field `t` is the bits `off_t .. off_t + bits_t`, read as a
    /// word whose higher bits are zero.
    pub word_bits: Vec<u8>,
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
        let word_bits = vec![64; word_offsets.len()];
        let port = Self { seg, num_rows, row_stride_vars, en_bit_offset, word_offsets, word_bits };
        port.validate_geometry()?;
        Ok(port)
    }

    /// The same port with fields of `bits` bits each (`1..=64`, one per tuple field).
    pub fn with_word_bits(mut self, bits: Vec<u8>) -> Result<Self, ChannelError> {
        self.word_bits = bits;
        self.validate_geometry()?;
        Ok(self)
    }

    /// A word-aligned port whose fields are `(word, first bit, bits)`: a whole word is
    /// `(word, 0, 64)`, its high half `(word, 32, 32)`.
    pub fn from_word_fields(
        seg: SegId,
        num_rows: usize,
        word_vars: usize,
        en_word: usize,
        en_bit: usize,
        fields: &[(usize, usize, u8)],
    ) -> Result<Self, ChannelError> {
        let port = Self::from_word_layout(seg, num_rows, word_vars, en_word, en_bit, &[])?;
        let mut word_offsets = Vec::with_capacity(fields.len());
        let mut word_bits = Vec::with_capacity(fields.len());
        for &(w, lo, bits) in fields {
            if lo + bits as usize > 64 {
                return Err(ChannelError::PortShape);
            }
            word_offsets.push(w.checked_shl(6).and_then(|b| b.checked_add(lo)).ok_or(ChannelError::PortShape)?);
            word_bits.push(bits);
        }
        let port = Self { word_offsets, word_bits, ..port };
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
        Self { seg, num_rows: 0, row_stride_vars: 0, en_bit_offset: 0, word_offsets: Vec::new(), word_bits: Vec::new() }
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
        if self.word_bits.len() != self.word_offsets.len() {
            return Err(ChannelError::PortShape);
        }
        for (&off, &bits) in self.word_offsets.iter().zip(&self.word_bits) {
            if bits == 0 || bits > 64 || off.checked_add(bits as usize).is_none_or(|end| end > stride_bits) {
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

    fn absorb(&self, label: &[u8], t: &mut PublicHeader<'_>) {
        t.absorb_word(label, self.seg.0 as u64);
        t.absorb_count(label, self.num_rows);
        t.absorb_word(label, self.row_stride_vars as u64);
        t.absorb_word(label, self.en_bit_offset as u64);
        t.absorb_count(label, self.word_offsets.len());
        for &off in &self.word_offsets {
            t.absorb_word(label, off as u64);
        }
        if self.word_bits.iter().any(|&b| b != 64) {
            t.absorb_count(LABEL_BITS, self.word_bits.len());
            for &b in &self.word_bits {
                t.absorb_word(LABEL_BITS, b as u64);
            }
        }
    }
}

#[inline]
fn read_bit(words: &[u64], idx: usize) -> bool {
    ((words[idx >> 6] >> (idx & 63)) & 1) == 1
}

/// The `bits` bits at `bit_off` as a word (higher bits zero); reads no word past the field.
#[inline]
fn read_field(words: &[u64], bit_off: usize, bits: u8) -> u64 {
    let w = bit_off >> 6;
    let shift = bit_off & 63;
    let raw = if shift + bits as usize <= 64 { words[w] >> shift } else { (words[w] >> shift) | (words[w + 1] << (64 - shift)) };
    if bits >= 64 { raw } else { raw & ((1u64 << bits) - 1) }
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

/// Evaluate row tuples `(en(r), T_p(r), L_p(r))` for an active port in parallel.
fn eval_port_rows(
    port: &ChannelPort,
    seg_words: &[u64],
    alpha_pows: &[BinExt],
    gamma: BinExt,
) -> (Vec<bool>, Vec<BinExt>, Vec<BinExt>, BinExt) {
    let n = port.num_rows;
    let stride = port.row_stride_vars;
    let mut ens = vec![false; n];
    let mut ts = vec![BinExt::ZERO; n];
    let mut leaves = vec![BinExt::ONE; n];
    let chunk = 512usize.min(n).max(1);
    let mut jobs: Vec<(&mut [bool], &mut [BinExt], &mut [BinExt], BinExt)> = ens
        .chunks_mut(chunk)
        .zip(ts.chunks_mut(chunk))
        .zip(leaves.chunks_mut(chunk))
        .map(|((e, t), l)| (e, t, l, BinExt::ONE))
        .collect();
    par::for_each_chunk_mut(&mut jobs, 1, |off, part| {
        for (j, (e_s, t_s, l_s, p_out)) in part.iter_mut().enumerate() {
            let base = (off + j) * chunk;
            let mut local_prod = BinExt::ONE;
            for i in 0..e_s.len() {
                let r = base + i;
                let row_base = r << stride;
                let en = read_bit(seg_words, row_base | port.en_bit_offset);
                let mut t_val = BinExt::ZERO;
                for (idx, (&word_off, &bits)) in port.word_offsets.iter().zip(&port.word_bits).enumerate() {
                    let w = read_field(seg_words, row_base | word_off, bits);
                    if w != 0 {
                        t_val ^= alpha_pows[idx].mul_gf64(GF2_64(w));
                    }
                }
                let leaf = if en { gamma ^ t_val } else { BinExt::ONE };
                e_s[i] = en;
                t_s[i] = t_val;
                l_s[i] = leaf;
                if en {
                    local_prod *= leaf;
                }
            }
            *p_out = local_prod;
        }
    });
    let prod = jobs.into_iter().fold(BinExt::ONE, |acc, (_, _, _, p)| acc * p);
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
    for (idx, (&off, &bits)) in port.word_offsets.iter().zip(&port.word_bits).enumerate() {
        let w_eval = if (off & 63) == 0 && bits == 64 {
            if let Some(dot) = aligned_basis_dot {
                eq_at_index(&rho_col[6..], off >> 6) * dot
            } else {
                BinExt::ZERO
            }
        } else {
            (0..bits as usize).fold(BinExt::ZERO, |sum, j| sum ^ eq_at_index(rho_col, off + j).mul_gf64(GF2_64(1u64 << j)))
        };
        tuple_sum ^= alpha_pows[idx] * w_eval;
    }
    acc ^= beta * tuple_sum;
    acc
}

/// The degree-3 sum-check `sum_x e[x] a[x] b[x]` on a materialized `e` table: the reference
/// [`prove_leaf`] is tested against.
#[cfg(test)]
struct BilinearOracle {
    e: Vec<BinExt>,
    a: Vec<BinExt>,
    b: Vec<BinExt>,
}

#[cfg(test)]
impl BilinearOracle {
    fn round_evals(&self) -> [BinExt; 4] {
        let half = self.e.len() / 2;
        par::fold_range(
            half,
            512,
            || [BinExt::ZERO; 4],
            |mut acc, k| {
                let (a0, a1) = (self.a[2 * k], self.a[2 * k + 1]);
                if a0 == BinExt::ZERO && a1 == BinExt::ZERO {
                    return acc;
                }
                let (e0, e1) = (self.e[2 * k], self.e[2 * k + 1]);
                if e0 == BinExt::ZERO && e1 == BinExt::ZERO {
                    return acc;
                }
                let (b0, b1) = (self.b[2 * k], self.b[2 * k + 1]);
                let p0 = a0 * b0;
                let p1 = a1 * b1;
                let pd = (a0 ^ a1) * (b0 ^ b1);
                let dp = p0 ^ p1;
                let p2 = p0 ^ dp.mul_node(2) ^ pd.mul_node(6);
                let p3 = p2 ^ dp;
                let de = e0 ^ e1;
                let e2 = e0 ^ de.mul_node(2);
                let e3 = e2 ^ de;
                acc[0] ^= e0 * p0;
                acc[1] ^= e1 * p1;
                acc[2] ^= e2 * p2;
                acc[3] ^= e3 * p3;
                acc
            },
            |x, y| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2], x[3] ^ y[3]],
        )
    }

    fn bind(&mut self, r: BinExt) {
        self.e = fold(&self.e, r);
        self.a = fold(&self.a, r);
        self.b = fold(&self.b, r);
    }
}

/// The leaf sum-check `sum_x eq(rho, x) a(x) b(x)` (`a` the enable bits, `b = gamma + 1 + T`),
/// low variable first: per round the evaluations `[s(0), s(node 2), s(node 3)]` that
/// [`BilinearOracle`] computes from the `eq(rho, .)` table, sent under `label`, from the factored
/// form `s(X) = K eq(rho_t, X) h(X)` with `h(X) = sum_k eq(rho[t + 1..], k) a(X, k) b(X, k)` of
/// degree two (Gruen): the `eq` table of the coordinates still free shrinks by summing pairs
/// (`(1 + rho_t) + rho_t = 1`), and while `a` holds bits its products are by small elements.
/// Returns the rounds as sent, the point and the finals `a~(r), b~(r)`.
fn prove_leaf(rho: &[BinExt], mut a: Vec<BinExt>, mut b: Vec<BinExt>, label: &[u8], tx: &mut Tx<'_>) -> (Vec<Vec<BinExt>>, Vec<BinExt>, BinExt, BinExt) {
    let vars = rho.len();
    let (n2, n3) = (2u64, 3u64);
    let mut rest = if vars == 0 { vec![BinExt::ONE] } else { eq_table(&rho[1..]) };
    let mut k_pref = BinExt::ONE;
    let mut a_bits = a.iter().all(|&x| x == BinExt::ZERO || x == BinExt::ONE);
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for t in 0..vars {
        let half = a.len() / 2;
        let (aa, bb, w) = (&a, &b, &rest);
        let h: [BinExt; 3] = par::fold_range(
            half,
            512,
            || [BinExt::ZERO; 3],
            |mut acc, k| {
                let (a0, a1) = (aa[2 * k], aa[2 * k + 1]);
                if a0 == BinExt::ZERO && a1 == BinExt::ZERO {
                    return acc;
                }
                let (b0, b1) = (bb[2 * k], bb[2 * k + 1]);
                let (da, db) = (a0 ^ a1, b0 ^ b1);
                let (b2, b3) = (b0 ^ db.mul_node(n2), b0 ^ db.mul_node(n3));
                let (p0, p2, p3) = if a_bits {
                    // `a` at a node is `a0 + da u` with `a0, da` bits: zero, one, `u` or `1 + u`.
                    let small = |u: u64, bu: BinExt| match (a0 == BinExt::ONE, da == BinExt::ONE) {
                        (false, false) => BinExt::ZERO,
                        (true, false) => bu,
                        (false, true) => bu.mul_node(u),
                        (true, true) => bu ^ bu.mul_node(u),
                    };
                    (if a0 == BinExt::ONE { b0 } else { BinExt::ZERO }, small(n2, b2), small(n3, b3))
                } else {
                    (a0 * b0, (a0 ^ da.mul_node(n2)) * b2, (a0 ^ da.mul_node(n3)) * b3)
                };
                let e = w[k];
                acc[0] ^= e * p0;
                acc[1] ^= e * p2;
                acc[2] ^= e * p3;
                acc
            },
            |x, y| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]],
        );
        let lin = |u: u64| BinExt::ONE ^ rho[t] ^ BinExt::domain_node(u);
        let msg = [k_pref * lin(0) * h[0], k_pref * lin(n2) * h[1], k_pref * lin(n3) * h[2]];
        rounds.push(tx.send(label, &msg));
        let r = tx.draw_challenge();
        point.push(r);
        k_pref *= lin(0) ^ (r * (lin(0) ^ lin(1)));
        a = fold(&a, r);
        b = fold(&b, r);
        a_bits = false;
        if t + 1 < vars {
            rest = (0..rest.len() / 2).map(|k| rest[2 * k] ^ rest[2 * k + 1]).collect();
        }
    }
    (rounds, point, a[0], b[0])
}

fn prove_quad_tx(
    mut w: Vec<BinExt>,
    mut m: Vec<BinExt>,
    label: &[u8],
    tx: &mut Tx<'_>,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let size = w.len();
    debug_assert!(size.is_power_of_two() && m.len() == size);
    let vars = size.trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let msg = pair_products_c02(&w, &m);
        let sent = tx.send_pair(label, msg);
        let r = tx.draw_challenge();
        rounds.push(sent);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

/// Fold `seg_words` across `eq_r_star` over `r in 0..num_rows` into a column vector of length
/// `1 << row_stride_vars` using 2.5 KiB L1-resident [`WordBitMap::eval8`] + `transpose64`.
fn fold_rows_to_cols(port: &ChannelPort, seg_words: &[u64], eq_r_star: &[BinExt]) -> Vec<BinExt> {
    let stride = port.row_stride_vars;
    let col_size = 1usize << stride;
    let n_rows = eq_r_star.len();
    if stride >= 6 && n_rows >= 8 {
        let words_per_row = col_size >> 6;
        let batches = n_rows.div_ceil(64);
        let row_maps: Vec<WordBitMap> = (0..batches)
            .map(|b| {
                let lo = b * 64;
                let take = (n_rows - lo).min(64);
                let mut wts = [BinExt::ZERO; 64];
                wts[..take].copy_from_slice(&eq_r_star[lo..lo + take]);
                WordBitMap::new(&wts)
            })
            .collect();
        let mut m_col = vec![BinExt::ZERO; col_size];
        par::for_each_aligned_chunk_mut(&mut m_col, 64, 4, |off, part| {
            for (k, out) in part.chunks_exact_mut(64).enumerate() {
                let w_idx = off / 64 + k;
                for (b, map) in row_maps.iter().enumerate() {
                    let lo = b * 64;
                    let take = (n_rows - lo).min(64);
                    let mut planes = [0u64; 64];
                    let mut or_all = 0u64;
                    for (i, dst) in planes.iter_mut().take(take).enumerate() {
                        let w = seg_words[(lo + i) * words_per_row + w_idx];
                        *dst = w;
                        or_all |= w;
                    }
                    if or_all == 0 {
                        continue;
                    }
                    transpose64(&mut planes);
                    for c in 0..8usize {
                        let chunk: &[u64; 8] = planes[8 * c..8 * c + 8].try_into().unwrap();
                        if chunk.iter().any(|&x| x != 0) {
                            let ev = map.eval8(chunk);
                            for i in 0..8 {
                                out[8 * c + i] ^= ev[i];
                            }
                        }
                    }
                }
            }
        });
        return m_col;
    }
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

/// Advance one Gruen degree-2 MLE-check round in characteristic 2 over any verifier [`Val`].
///
/// The claim is `claim = (1 ^ coord) * R(0) ^ coord * R(1) = r0 ^ coord * (r1 ^ r2)` for
/// `R(X) = r0 ^ r1 * X ^ r2 * X^2`. When `coord != 0`, `msg = [r0, r2]` uniquely determines
/// `r1 = (claim ^ r0) * coord^{-1} ^ r2`; when `coord == 0`, `msg = [r1, r2]` and `r0 = claim`.
#[inline]
fn verify_mle_round_val<V: Val>(claim: V, coord: BinExt, m0: V, m1: V, r: BinExt) -> V {
    let (r0, r1, r2) = if coord != BinExt::ZERO {
        let r1 = (claim + m0.clone()) * coord.inverse() + m1.clone();
        (m0, r1, m1)
    } else {
        (claim, m0, m1)
    };
    r0 + (r1 + r2 * r) * r
}

#[inline]
fn verify_mle_round(claim: BinExt, coord: BinExt, msg: [BinExt; 2], r: BinExt) -> BinExt {
    verify_mle_round_val(claim, coord, msg[0], msg[1], r)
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
    let _ = bind_ragged_gkr_header(&depths, outputs, label, t);
    prove_ragged_grand_product_in(port_leaves, outputs, label, &mut Tx::plain(t))
}

fn prove_ragged_grand_product_in(
    port_leaves: Vec<Vec<BinExt>>,
    outputs: &[BinExt],
    label: &[u8],
    tx: &mut Tx<'_>,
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
    let n_max = depths.iter().copied().max().unwrap_or(0);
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
            let mut next = vec![BinExt::ZERO; half];
            par::for_each_chunk_mut(&mut next, 512, |off, out| {
                for (i, slot) in out.iter_mut().enumerate() {
                    let a = prev[off + i];
                    let b = prev[off + i + half];
                    *slot = if a == BinExt::ONE {
                        b
                    } else if b == BinExt::ONE {
                        a
                    } else {
                        a * b
                    };
                }
            });
            tree.push(next);
        }
        let top = tree.last().expect("top layer");
        debug_assert_eq!(top.len(), 2);
        actual_prods.push(top[0] * top[1]);
        port_trees.push(tree);
    }

    let kappa = n_ports.next_power_of_two().trailing_zeros() as usize;
    let mut sigma = tx.draw_challenges(kappa);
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
                        let [br0, be1, br2] = par::fold_range(
                            half,
                            512,
                            || [BinExt::ZERO; 3],
                            |mut acc, k| {
                                let e = e_real[k];
                                let (a0, a1) = (a[k], a[k + half]);
                                let (b0, b1) = (b[k], b[k + half]);
                                acc[0] ^= e * (a0 * b0);
                                acc[1] ^= e * (a1 * b1);
                                acc[2] ^= e * ((a0 ^ a1) * (b0 ^ b1));
                                acc
                            },
                            |x, y| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]],
                        );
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
            let sent = tx.send_pair(label, msg);
            let r = tx.draw_challenge();
            claim = verify_mle_round(claim, coord, msg, r);
            rounds.push(sent);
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
                let sent = tx.send_pair(label, msg);
                let r = tx.draw_challenge();
                claim = verify_mle_round(claim, coord, msg, r);
                rounds.push(sent);
                sigma_next_rev.push(r);
                fold_high_in_place(&mut a_sel, r);
                fold_high_in_place(&mut b_sel, r);
                if s > 0 {
                    shrink_eq_high_in_place(&mut e_sel);
                }
            }
        }

        let children = [a_sel[0], b_sel[0]];
        let sent_children = tx.send_pair(label, children);
        let r_b = tx.draw_challenge();
        claim = children[0] ^ (r_b * (children[0] ^ children[1]));

        rho_prime_rev.reverse();
        rho_prime_rev.push(r_b);
        rho = rho_prime_rev;
        sigma_next_rev.reverse();
        sigma = sigma_next_rev;
        layers.push(RaggedGpLayer { rounds, children: sent_children });

        if let Some((a1, b1)) = final_layer_children {
            padded_leaf_evals = a1
                .into_iter()
                .zip(b1)
                .map(|(x0, x1)| x0 ^ (r_b * (x0 ^ x1)))
                .collect();
        }
    }

    // Claim separation and unpadding.
    let sent_leaves = tx.send(label, &padded_leaf_evals);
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

    Ok((RaggedGrandProductProof { layers, padded_leaf_evals: sent_leaves }, claims))
}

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
    let _ = bind_ragged_gkr_header(depths, outputs, label, t);
    verify_ragged_grand_product_in(depths, outputs, label, proof, &mut Plain, t)
}

#[allow(clippy::type_complexity)]
fn verify_ragged_grand_product_in<A: Algebra>(
    depths: &[usize],
    outputs: &[A::V],
    label: &[u8],
    proof: &RaggedGrandProductProof,
    a: &mut A,
    t: &mut BinTranscript,
) -> Result<Vec<(Vec<BinExt>, A::V)>, ChannelError> {
    let n_ports = depths.len();
    if n_ports == 0 || outputs.len() != n_ports {
        return Err(ChannelError::PortShape);
    }
    let n_max = depths.iter().copied().max().unwrap_or(0);
    if n_max == 0 {
        if !proof.layers.is_empty() || !proof.padded_leaf_evals.is_empty() {
            return Err(ChannelError::ProofShape);
        }
        return Ok(outputs.iter().cloned().map(|p| (Vec::new(), p)).collect());
    }
    if proof.layers.len() != n_max || proof.padded_leaf_evals.len() != n_ports {
        return Err(ChannelError::ProofShape);
    }

    let kappa = n_ports.next_power_of_two().trailing_zeros() as usize;
    let mut sigma = t.challenge_exts(kappa);
    let eq_sigma_init = eq_table(&sigma);
    let mut claim = A::V::from(BinExt::ZERO);
    for u in 0..n_ports {
        claim = claim + outputs[u].clone() * eq_sigma_init[u];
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
            let m = a.recv(t, label, &layer.rounds[t_idx]);
            let r = t.challenge_ext();
            claim = verify_mle_round_val(claim, coord, m[0].clone(), m[1].clone(), r);
            rho_prime_rev.push(r);
        }
        let mut sigma_next_rev = Vec::with_capacity(kappa);
        for s_idx in 0..kappa {
            let coord = sigma[kappa - 1 - s_idx];
            let m = a.recv(t, label, &layer.rounds[d + s_idx]);
            let r = t.challenge_ext();
            claim = verify_mle_round_val(claim, coord, m[0].clone(), m[1].clone(), r);
            sigma_next_rev.push(r);
        }
        let ch = a.recv(t, label, &layer.children);
        let prod = a.mul(ch[0].clone(), ch[1].clone());
        if !a.zero(prod + claim) {
            return Err(ChannelError::Gkr);
        }
        let r_b = t.challenge_ext();
        claim = ch[0].clone() + (ch[0].clone() + ch[1].clone()) * r_b;
        rho_prime_rev.reverse();
        rho_prime_rev.push(r_b);
        rho = rho_prime_rev;
        sigma_next_rev.reverse();
        sigma = sigma_next_rev;
    }

    let leaves = a.recv(t, label, &proof.padded_leaf_evals);
    let eq_sigma_final = eq_table(&sigma);
    let mut interp = A::V::from(BinExt::ZERO);
    for u in 0..n_ports {
        interp = interp + leaves[u].clone() * eq_sigma_final[u];
    }
    if !a.zero(interp + claim) {
        return Err(ChannelError::Gkr);
    }

    let mut claims = Vec::with_capacity(n_ports);
    for u in 0..n_ports {
        let eta_u = n_max - depths[u];
        let e_u = eq_at_index(&rho[..eta_u], 0);
        if e_u == BinExt::ZERO {
            return Err(ChannelError::Gkr);
        }
        let alpha_u = A::V::from(BinExt::ONE) + (leaves[u].clone() + A::V::from(BinExt::ONE)) * e_u.inverse();
        claims.push((rho[eta_u..].to_vec(), alpha_u));
    }
    Ok(claims)
}

// ------------------------------------------------------------------------------------------------
// Batch ports: rows whose fields are public keys, a broadcast word or a run's words
// ------------------------------------------------------------------------------------------------

/// A field of a batch port's rows (Lean `Dsig.Piop.MemBatch`, weights `Dsig.Piop.BatchWeights`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BatchField {
    /// Row `i` carries the public word `base + (i << stride_log)` (mod `2^64`).
    Key { base: u64, stride_log: u32 },
    /// Every row carries word `word` of segment `seg`.
    Word { seg: SegId, word: usize },
    /// Row `i` carries word `at + i` of segment `seg` (zero past the segment's end).
    Run { seg: SegId, at: usize },
}

/// A **batch port**: `2^row_vars` rows, enabled exactly below `n` (public), whose tuple fields
/// are [`BatchField`]s: a span's accesses as one port, with no committed tuple per row. The
/// verifier computes the enable and key fields' extensions itself (Lean `prefixW`, `keyDotP`);
/// a broadcast word and a run are linear claims on their segments, reduced per segment by one
/// sum-check over its words (weights `shiftEqP` for a run at any offset, Lean `mle_shift`) and
/// one over the 64 bits of a word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelBatch {
    pub n: usize,
    pub row_vars: usize,
    pub fields: Vec<BatchField>,
}

impl ChannelBatch {
    fn validate_in_layout(&self, layout: &Layout) -> Result<(), ChannelError> {
        if self.row_vars > MAX_ROW_VARS || self.n > 1usize << self.row_vars {
            return Err(ChannelError::PortShape);
        }
        for f in &self.fields {
            match *f {
                BatchField::Key { stride_log, .. } if stride_log >= 64 => return Err(ChannelError::PortShape),
                BatchField::Word { seg, word } => {
                    let s = layout.segments().get(seg.0).ok_or(ChannelError::PortShape)?;
                    if s.vars < 6 || word >= 1usize << (s.vars - 6) {
                        return Err(ChannelError::PortShape);
                    }
                }
                BatchField::Run { seg, .. } => {
                    let s = layout.segments().get(seg.0).ok_or(ChannelError::PortShape)?;
                    if s.vars < 6 {
                        return Err(ChannelError::PortShape);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn absorb(&self, t: &mut PublicHeader<'_>) {
        t.absorb_count(LABEL_BATCH, self.n);
        t.absorb_word(LABEL_BATCH, self.row_vars as u64);
        t.absorb_count(LABEL_BATCH, self.fields.len());
        for f in &self.fields {
            let (tag, a, b) = match *f {
                BatchField::Key { base, stride_log } => (0u64, base, stride_log as u64),
                BatchField::Word { seg, word } => (1, seg.0 as u64, word as u64),
                BatchField::Run { seg, at } => (2, seg.0 as u64, at as u64),
            };
            t.absorb_words(LABEL_BATCH, &[tag, a, b]);
        }
    }

    fn field_word(f: &BatchField, table: &Bits<'_>, i: usize) -> u64 {
        match *f {
            BatchField::Key { base, stride_log } => base.wrapping_add((i as u64).wrapping_shl(stride_log)),
            BatchField::Word { seg, word } => table.segment(seg)[word],
            BatchField::Run { seg, at } => table.segment(seg).get(at + i).copied().unwrap_or(0),
        }
    }

    /// The rows' enables, tuple values and leaves, and the product of the leaves.
    fn eval_rows(&self, table: &Bits<'_>, alpha_pows: &[BinExt], gamma: BinExt) -> (Vec<bool>, Vec<BinExt>, Vec<BinExt>, BinExt) {
        let rows = 1usize << self.row_vars;
        let mut ens = vec![false; rows];
        let mut ts = vec![BinExt::ZERO; rows];
        let mut leaves = vec![BinExt::ONE; rows];
        let mut prod = BinExt::ONE;
        for i in 0..rows {
            let mut t = BinExt::ZERO;
            for (idx, f) in self.fields.iter().enumerate() {
                let w = Self::field_word(f, table, i);
                if w != 0 {
                    t ^= alpha_pows[idx].mul_gf64(GF2_64(w));
                }
            }
            ts[i] = t;
            if i < self.n {
                ens[i] = true;
                leaves[i] = gamma ^ t;
                prod *= leaves[i];
            }
        }
        (ens, ts, leaves, prod)
    }
}

/// `x^j` in the extension: bit `j` of a word.
fn bit_ext(j: usize) -> BinExt {
    BinExt::ONE.mul_gf64(GF2_64(1u64 << j))
}

/// A word in the extension.
fn word_ext(w: u64) -> BinExt {
    BinExt::ONE.mul_gf64(GF2_64(w))
}

/// `eq(w, k)` at `k`'s bits (least significant first), zero for `k >= 2^|w|` (Lean `eqAt`).
fn eq_at(w: &[BinExt], k: u128) -> BinExt {
    if w.len() < 128 && k >> w.len() != 0 {
        return BinExt::ZERO;
    }
    w.iter().enumerate().fold(BinExt::ONE, |acc, (b, &wb)| acc * if (k >> b) & 1 == 1 { wb } else { BinExt::ONE ^ wb })
}

/// `Σ_{l < n} eq(z, l)` (Lean `Tiling.prefixW`).
fn eq_prefix(z: &[BinExt], n: u128) -> BinExt {
    match z.split_first() {
        None => if n == 0 { BinExt::ZERO } else { BinExt::ONE },
        Some((&z0, z)) => {
            let b = eq_prefix(z, n / 2);
            if n % 2 == 1 { b ^ ((BinExt::ONE ^ z0) * eq_at(z, n / 2)) } else { b }
        }
    }
}

/// `(W₀, W₁)`, `W_c = Σ_{i < 2^|z|} eq(z, i) eq(w, s + i + c)` (Lean `BatchWeights.shiftEqP`).
fn shift_eq_p(z: &[BinExt], w: &[BinExt], s: u128) -> (BinExt, BinExt) {
    match z.split_first() {
        None => (eq_at(w, s), eq_at(w, s + 1)),
        Some((&z0, z)) => {
            let (w0, wt) = match w.split_first() {
                Some((&a, t)) => (a, t),
                None => (BinExt::ZERO, w),
            };
            let g = shift_eq_p(z, wt, s / 2);
            let pick = |c: u128| if c == 0 { g.0 } else { g.1 };
            let eqb = |t: u128| if t % 2 == 1 { w0 } else { BinExt::ONE ^ w0 };
            let at = |c: u128| {
                let (t0, t1) = (s % 2 + c, s % 2 + 1 + c);
                ((BinExt::ONE ^ z0) * eqb(t0) * pick(t0 / 2)) ^ (z0 * eqb(t1) * pick(t1 / 2))
            };
            (at(0), at(1))
        }
    }
}

/// `Σ_j β_j bit_j(n)` (Lean `BatchWeights.bitDot`).
fn bit_dot(beta: &[BinExt], n: u128) -> BinExt {
    beta.iter().enumerate().fold(BinExt::ZERO, |acc, (j, &b)| if j < 128 && (n >> j) & 1 == 1 { acc ^ b } else { acc })
}

/// `(K₀, K₁)`, `K_c = Σ_{i < 2^|z|} eq(z, i) bitDot β (s + i + c)` (Lean `BatchWeights.keyDotP`).
fn key_dot_p(z: &[BinExt], beta: &[BinExt], s: u128) -> (BinExt, BinExt) {
    match (z.split_first(), beta.split_first()) {
        (None, _) => (bit_dot(beta, s), bit_dot(beta, s + 1)),
        (Some(_), None) => (BinExt::ZERO, BinExt::ZERO),
        (Some((&z0, z)), Some((&b0, beta))) => {
            let g = key_dot_p(z, beta, s / 2);
            let pick = |c: u128| if c == 0 { g.0 } else { g.1 };
            let bit = |t: u128| (if t % 2 == 1 { b0 } else { BinExt::ZERO }) ^ pick(t / 2);
            let at = |c: u128| ((BinExt::ONE ^ z0) * bit(s % 2 + c)) ^ (z0 * bit(s % 2 + 1 + c));
            (at(0), at(1))
        }
    }
}

/// The extension at `z` of the public keys `base + (i << stride_log)` as field elements: the low
/// `stride_log` bits are `base`'s, the rest `base >> stride_log` plus the row (Lean `mle_keys`).
fn key_weight(z: &[BinExt], base: u64, stride_log: u32) -> BinExt {
    let sl = stride_log as usize;
    let beta: Vec<BinExt> = (0..64).map(bit_ext).collect();
    let low = if sl == 0 { 0 } else { base & ((1u64 << sl) - 1) };
    bit_dot(&beta[..sl], low as u128) ^ key_dot_p(z, &beta[sl..], (base >> sl) as u128).0
}

/// One batch port's proof: its product, its leaf sum-check, and the value at the leaf point of
/// each field that is not a public key (in field order).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelBatchProof {
    pub prod: BinExt,
    pub leaf_rounds: Vec<Vec<BinExt>>,
    pub values: Vec<BinExt>,
}

/// One segment's reduction of the batch ports' linear claims on it: a sum-check over its words,
/// the words' extension at its point, a sum-check over the 64 bits, and the segment's value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunSegProof {
    pub word_rounds: Vec<[BinExt; 2]>,
    pub word_val: BinExt,
    pub bit_rounds: Vec<[BinExt; 2]>,
    pub seg_val: BinExt,
}

/// A linear claim of a batch port on a segment: a broadcast word, or a run at `at` read with the
/// row point `z`.
#[derive(Clone, Debug)]
enum SegClaim {
    Word(usize),
    Run(usize, Vec<BinExt>),
}

impl SegClaim {
    /// Its weight at the segment's word point `w` (Lean `eqAt`, `shiftEqP`).
    fn weight(&self, w: &[BinExt]) -> BinExt {
        match self {
            SegClaim::Word(k) => eq_at(w, *k as u128),
            SegClaim::Run(at, z) => shift_eq_p(z, w, *at as u128).0,
        }
    }
}

/// The segments the batches' claims are on, in order of first use, with each claim's index.
fn claim_segments(batches: &[&ChannelBatch]) -> Vec<SegId> {
    let mut segs: Vec<SegId> = Vec::new();
    for b in batches {
        for f in &b.fields {
            let s = match *f {
                BatchField::Word { seg, .. } | BatchField::Run { seg, .. } => seg,
                BatchField::Key { .. } => continue,
            };
            if !segs.contains(&s) {
                segs.push(s);
            }
        }
    }
    segs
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
    /// One proof per emit batch port and per receive batch port.
    pub emit_batches: Vec<ChannelBatchProof>,
    pub recv_batches: Vec<ChannelBatchProof>,
    /// One reduction per segment the batch ports' claims are on, in order of first use.
    pub runs: Vec<RunSegProof>,
}

impl ChannelProof {
    pub fn byte_len(&self) -> usize {
        self.gkr.as_ref().map_or(0, RaggedGrandProductProof::byte_len)
            + self.emit.iter().map(ChannelPortProof::byte_len).sum::<usize>()
            + self.recv.iter().map(ChannelPortProof::byte_len).sum::<usize>()
            + self
                .emit_batches
                .iter()
                .chain(&self.recv_batches)
                .map(|b| BIN_EXT_BYTES * (1 + b.leaf_rounds.iter().map(Vec::len).sum::<usize>() + b.values.len()))
                .sum::<usize>()
            + self.runs.iter().map(|r| BIN_EXT_BYTES * (2 * r.word_rounds.len() + 2 * r.bit_rounds.len() + 2)).sum::<usize>()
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
        // Batch ports are an optional section: a proof without them encodes as before.
        if !self.emit_batches.is_empty() || !self.recv_batches.is_empty() || !self.runs.is_empty() {
            for side in [&self.emit_batches, &self.recv_batches] {
                w.count(side.len());
                for b in side {
                    w.ext(b.prod);
                    w.rounds(&b.leaf_rounds);
                    w.count(b.values.len());
                    w.exts(&b.values);
                }
            }
            w.count(self.runs.len());
            for r in &self.runs {
                for rounds in [&r.word_rounds, &r.bit_rounds] {
                    w.count(rounds.len());
                    for pair in rounds {
                        w.exts(pair);
                    }
                }
                w.ext(r.word_val);
                w.ext(r.seg_val);
            }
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
        let (mut emit_batches, mut recv_batches, mut runs) = (Vec::new(), Vec::new(), Vec::new());
        if r.remaining() > 0 {
            for side in [&mut emit_batches, &mut recv_batches] {
                let n_b = r.count_within(usize::MAX, BIN_EXT_BYTES)?;
                for _ in 0..n_b {
                    let prod = r.ext()?;
                    let leaf_rounds = r.rounds()?;
                    let n_v = r.count()?;
                    let values = r.exts(n_v)?;
                    side.push(ChannelBatchProof { prod, leaf_rounds, values });
                }
            }
            let n_r = r.count_within(usize::MAX, 2 * BIN_EXT_BYTES)?;
            for _ in 0..n_r {
                let mut pairs = || -> Option<Vec<[BinExt; 2]>> {
                    let n = r.count()?;
                    Some(r.exts(n.checked_mul(2)?)?.chunks_exact(2).map(|c| [c[0], c[1]]).collect())
                };
                let word_rounds = pairs()?;
                let bit_rounds = pairs()?;
                let word_val = r.ext()?;
                let seg_val = r.ext()?;
                runs.push(RunSegProof { word_rounds, word_val, bit_rounds, seg_val });
            }
        }
        r.finish()?;
        Some(Self { gkr, emit, recv, emit_batches, recv_batches, runs })
    }
}

/// Transparent zero-extra-column char-2 UFD multiplicative multiset channel coprocessor with
/// batched unequal-depth `OnePad_ν` grand-product GKR.
#[derive(Clone, Debug)]
pub struct ChannelCo {
    pub emit: Vec<ChannelPort>,
    pub recv: Vec<ChannelPort>,
    /// Batch ports on the emit side and on the receive side ([`ChannelBatch`]).
    pub emit_batches: Vec<ChannelBatch>,
    pub recv_batches: Vec<ChannelBatch>,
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
        Ok(Self { emit, recv, emit_batches: Vec::new(), recv_batches: Vec::new() })
    }

    /// The same channel with batch ports on each side.
    pub fn with_batches(mut self, emit: Vec<ChannelBatch>, recv: Vec<ChannelBatch>) -> Self {
        self.emit_batches = emit;
        self.recv_batches = recv;
        self
    }

    fn batches(&self) -> Vec<&ChannelBatch> {
        self.emit_batches.iter().chain(&self.recv_batches).collect()
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(Vec<BinExt>, BinExt), ChannelError> {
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
        let batches = self.batches();
        if !batches.is_empty() {
            t.absorb_count(LABEL_BATCH, self.emit_batches.len());
            t.absorb_count(LABEL_BATCH, self.recv_batches.len());
            for b in &batches {
                b.validate_in_layout(layout)?;
                b.absorb(t);
            }
        }
        let alpha = t.draw_challenge();
        let gamma = t.draw_challenge();
        let width = batches.iter().map(|b| b.fields.len()).fold(max_tuple_width(&self.emit, &self.recv), usize::max);
        let alpha_pows = alpha_powers(alpha, width);
        Ok((alpha_pows, gamma))
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_port_leaf_in(
        port: &ChannelPort,
        table: &Bits<'_>,
        alpha_pows: &[BinExt],
        gamma: BinExt,
        ens: Vec<bool>,
        ts: Vec<BinExt>,
        sent_port_prod: BinExt,
        rho_r: &[BinExt],
        leaf_val: BinExt,
        tx: &mut Tx<'_>,
    ) -> Result<(ChannelPortProof, Claim), ChannelError> {
        let seg_words = table.segment(port.seg);
        let row_vars = port.row_vars();
        debug_assert_eq!(rho_r.len(), row_vars);

        let g1 = gamma ^ BinExt::ONE;
        let a_vec: Vec<BinExt> = ens.into_iter().map(BinExt::from_bit).collect();
        let b_vec: Vec<BinExt> = ts.into_iter().map(|tv| g1 ^ tv).collect();
        let (leaf_rounds, r_star, en_val, b_fin) = prove_leaf(rho_r, a_vec, b_vec, LABEL_LEAF_SC, tx);
        let t_val = b_fin ^ g1;
        let sent_leaf_finals = tx.send_pair(LABEL_LEAF_FINALS, [en_val, t_val]);
        debug_assert_eq!(
            eq_eval(rho_r, &r_star) * en_val * (g1 ^ t_val),
            if row_vars == 0 { leaf_val ^ BinExt::ONE } else { eq_eval(rho_r, &r_star) * en_val * (g1 ^ t_val) }
        );

        let beta = tx.draw_challenge();
        let eq_r_star = eq_table(&r_star);
        let m_col = fold_rows_to_cols(port, seg_words, &eq_r_star);
        let col_size = 1usize << port.row_stride_vars;
        let mut w_col = vec![BinExt::ZERO; col_size];
        w_col[port.en_bit_offset] ^= BinExt::ONE;
        for (idx, (&off, &bits)) in port.word_offsets.iter().zip(&port.word_bits).enumerate() {
            let ba = beta * alpha_pows[idx];
            for j in 0..bits as usize {
                w_col[off + j] ^= ba.mul_gf64(GF2_64(1u64 << j));
            }
        }
        let (col_rounds, rho_col, seg_val) = prove_quad_tx(w_col, m_col, LABEL_COL_SC, tx);
        let sent_seg_val = tx.send(LABEL_COL_FINAL, &[seg_val])[0];

        let seg_vars = table.layout.segment(port.seg).vars;
        let mut seg_point = Vec::with_capacity(seg_vars);
        seg_point.extend_from_slice(&rho_col);
        seg_point.extend_from_slice(&r_star);
        seg_point.resize(seg_vars, BinExt::ZERO);
        let claim = (table.layout.lift(port.seg, &seg_point), seg_val);

        Ok((
            ChannelPortProof {
                port_prod: sent_port_prod,
                leaf_rounds,
                leaf_finals: sent_leaf_finals,
                col_rounds,
                seg_val: sent_seg_val,
            },
            claim,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_port_leaf_in<A: Algebra>(
        port: &ChannelPort,
        layout: &Layout,
        alpha_pows: &[BinExt],
        gamma: BinExt,
        rho_r: &[BinExt],
        leaf_val: A::V,
        proof: &ChannelPortProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<(Vec<BinExt>, A::V), ChannelError> {
        let row_vars = port.row_vars();
        let g1 = gamma ^ BinExt::ONE;
        let target = leaf_val + A::V::from(BinExt::ONE);
        let (r_star, f_leaf) =
            hidden::verify_rounds(a, t, LABEL_LEAF_SC, target, &proof.leaf_rounds, row_vars, 3)
                .ok_or(ChannelError::ProofShape)?;
        let lf = a.recv(t, LABEL_LEAF_FINALS, &proof.leaf_finals);
        let en_val = lf[0].clone();
        let t_val = lf[1].clone();
        let prod = a.mul(en_val.clone(), t_val.clone() + A::V::from(g1));
        if !a.zero(prod * eq_eval(rho_r, &r_star) + f_leaf) {
            return Err(ChannelError::LeafFinal);
        }

        let beta = t.challenge_ext();
        let col_target = en_val + t_val * beta;
        let (rho_col, f_col) =
            hidden::verify_quad_rounds(a, t, LABEL_COL_SC, col_target, &proof.col_rounds, port.row_stride_vars)
                .ok_or(ChannelError::ProofShape)?;
        let seg_val = a.recv(t, LABEL_COL_FINAL, &[proof.seg_val]).remove(0);
        let w_at_rho = eval_col_weight(&rho_col, beta, alpha_pows, port);
        if !a.zero(seg_val.clone() * w_at_rho + f_col) {
            return Err(ChannelError::LinearFinal);
        }

        let seg_vars = layout.segment(port.seg).vars;
        let mut seg_point = Vec::with_capacity(seg_vars);
        seg_point.extend_from_slice(&rho_col);
        seg_point.extend_from_slice(&r_star);
        seg_point.resize(seg_vars, BinExt::ZERO);
        Ok((layout.lift(port.seg, &seg_point), seg_val))
    }
}

impl ChannelCo {
    /// A batch port's leaf sum-check from the GKR's leaf claim `(rho_r, leaf_val)`: the
    /// non-key fields' values at the leaf point are sent; their linear claims are returned.
    fn prove_batch_leaf_in(
        b: &ChannelBatch,
        table: &Bits<'_>,
        gamma: BinExt,
        ens: Vec<bool>,
        ts: Vec<BinExt>,
        prod: BinExt,
        rho_r: &[BinExt],
        tx: &mut Tx<'_>,
    ) -> (ChannelBatchProof, Vec<(SegId, SegClaim, BinExt)>) {
        let g1 = gamma ^ BinExt::ONE;
        let a_vec: Vec<BinExt> = ens.into_iter().map(BinExt::from_bit).collect();
        let b_vec: Vec<BinExt> = ts.into_iter().map(|tv| g1 ^ tv).collect();
        debug_assert_eq!(rho_r.len(), b.row_vars);
        let (leaf_rounds, r_star, _, _) = prove_leaf(rho_r, a_vec, b_vec, LABEL_BATCH_SC, tx);
        let eq_r = eq_table(&r_star);
        let mut values = Vec::new();
        let mut claims = Vec::new();
        for f in &b.fields {
            match *f {
                BatchField::Key { .. } => {}
                BatchField::Word { seg, word } => {
                    let v = word_ext(table.segment(seg)[word]);
                    values.push(v);
                    claims.push((seg, SegClaim::Word(word), v));
                }
                BatchField::Run { seg, at } => {
                    let words = table.segment(seg);
                    let v = eq_r
                        .iter()
                        .enumerate()
                        .fold(BinExt::ZERO, |acc, (i, &e)| acc ^ e.mul_gf64(GF2_64(words.get(at + i).copied().unwrap_or(0))));
                    values.push(v);
                    claims.push((seg, SegClaim::Run(at, r_star.clone()), v));
                }
            }
        }
        let sent = tx.send(LABEL_BATCH_VALUES, &values);
        (ChannelBatchProof { prod, leaf_rounds, values: sent }, claims)
    }

    /// The batch ports' claims reduced per segment: a random combination, a sum-check over the
    /// segment's words, then one over a word's bits, ending at one point of the segment.
    fn prove_runs_in(
        table: &Bits<'_>,
        segs: &[SegId],
        claims: &[(SegId, SegClaim, BinExt)],
        tx: &mut Tx<'_>,
    ) -> (Vec<RunSegProof>, Vec<Claim>) {
        let lambdas = tx.draw_challenges(claims.len());
        let mut proofs = Vec::with_capacity(segs.len());
        let mut out = Vec::with_capacity(segs.len());
        for &seg in segs {
            let words = table.segment(seg);
            let m = table.layout.segment(seg).vars - 6;
            let mut wv = vec![BinExt::ZERO; 1 << m];
            for ((s, c, _), &l) in claims.iter().zip(&lambdas) {
                if *s != seg {
                    continue;
                }
                match c {
                    SegClaim::Word(k) => wv[*k] ^= l,
                    SegClaim::Run(at, z) => {
                        for (i, e) in eq_table(z).into_iter().enumerate() {
                            if let Some(x) = wv.get_mut(at + i) {
                                *x ^= l * e;
                            }
                        }
                    }
                }
            }
            let av: Vec<BinExt> = words.iter().map(|&x| word_ext(x)).collect();
            let (word_rounds, rho_w, word_val) = prove_quad_tx(wv, av, LABEL_RUN_SC, tx);
            let word_val = tx.send(LABEL_RUN_FINAL, &[word_val])[0];
            let rows = ChannelPort { seg, num_rows: 1 << m, row_stride_vars: 6, en_bit_offset: 0, word_offsets: Vec::new(), word_bits: Vec::new() };
            let m_col = fold_rows_to_cols(&rows, words, &eq_table(&rho_w));
            let w_col: Vec<BinExt> = (0..64).map(bit_ext).collect();
            let (bit_rounds, rho_b, seg_val) = prove_quad_tx(w_col, m_col, LABEL_RUN_BITS, tx);
            let sent_seg_val = tx.send(LABEL_RUN_SEG, &[seg_val])[0];
            let mut point = rho_b;
            point.extend_from_slice(&rho_w);
            out.push((table.layout.lift(seg, &point), seg_val));
            proofs.push(RunSegProof { word_rounds, word_val, bit_rounds, seg_val: sent_seg_val });
        }
        (proofs, out)
    }

    /// The verifier's side of [`Self::prove_batch_leaf_in`]: the leaf check with the enable and
    /// key fields evaluated publicly, and the batch's linear claims.
    #[allow(clippy::too_many_arguments)]
    fn verify_batch_leaf_in<A: Algebra>(
        b: &ChannelBatch,
        alpha_pows: &[BinExt],
        gamma: BinExt,
        rho_r: &[BinExt],
        leaf_val: A::V,
        proof: &ChannelBatchProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(SegId, SegClaim, A::V)>, ChannelError> {
        let g1 = gamma ^ BinExt::ONE;
        let target = leaf_val + A::V::from(BinExt::ONE);
        let (r_star, f_leaf) =
            hidden::verify_rounds(a, t, LABEL_BATCH_SC, target, &proof.leaf_rounds, b.row_vars, 3).ok_or(ChannelError::ProofShape)?;
        let n_values = b.fields.iter().filter(|f| !matches!(f, BatchField::Key { .. })).count();
        if proof.values.len() != n_values {
            return Err(ChannelError::ProofShape);
        }
        let values = a.recv(t, LABEL_BATCH_VALUES, &proof.values);
        let mut t_val = A::V::from(g1);
        let mut claims = Vec::with_capacity(n_values);
        let mut vi = values.into_iter();
        for (idx, f) in b.fields.iter().enumerate() {
            match *f {
                BatchField::Key { base, stride_log } => t_val = t_val + A::V::from(alpha_pows[idx] * key_weight(&r_star, base, stride_log)),
                BatchField::Word { seg, word } => {
                    let v = vi.next().ok_or(ChannelError::ProofShape)?;
                    t_val = t_val + v.clone() * alpha_pows[idx];
                    claims.push((seg, SegClaim::Word(word), v));
                }
                BatchField::Run { seg, at } => {
                    let v = vi.next().ok_or(ChannelError::ProofShape)?;
                    t_val = t_val + v.clone() * alpha_pows[idx];
                    claims.push((seg, SegClaim::Run(at, r_star.clone()), v));
                }
            }
        }
        let en = eq_prefix(&r_star, b.n as u128);
        if !a.zero(t_val * (eq_eval(rho_r, &r_star) * en) + f_leaf) {
            return Err(ChannelError::LeafFinal);
        }
        Ok(claims)
    }

    fn verify_runs_in<A: Algebra>(
        layout: &Layout,
        segs: &[SegId],
        claims: Vec<(SegId, SegClaim, A::V)>,
        proofs: &[RunSegProof],
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, ChannelError> {
        if proofs.len() != segs.len() {
            return Err(ChannelError::ProofShape);
        }
        let lambdas: Vec<BinExt> = (0..claims.len()).map(|_| t.challenge_ext()).collect();
        let mut out = Vec::with_capacity(segs.len());
        for (&seg, p) in segs.iter().zip(proofs) {
            let m = layout.segment(seg).vars - 6;
            let mut target = A::V::from(BinExt::ZERO);
            for ((s, _, v), &l) in claims.iter().zip(&lambdas) {
                if *s == seg {
                    target = target + v.clone() * l;
                }
            }
            let (rho_w, f) = hidden::verify_quad_rounds(a, t, LABEL_RUN_SC, target, &p.word_rounds, m).ok_or(ChannelError::ProofShape)?;
            let word_val = a.recv(t, LABEL_RUN_FINAL, &[p.word_val]).remove(0);
            let weight = claims
                .iter()
                .zip(&lambdas)
                .filter(|((s, _, _), _)| *s == seg)
                .fold(BinExt::ZERO, |acc, ((_, c, _), &l)| acc ^ (l * c.weight(&rho_w)));
            if !a.zero(word_val.clone() * weight + f) {
                return Err(ChannelError::LinearFinal);
            }
            let (rho_b, f2) = hidden::verify_quad_rounds(a, t, LABEL_RUN_BITS, word_val, &p.bit_rounds, 6).ok_or(ChannelError::ProofShape)?;
            let seg_val = a.recv(t, LABEL_RUN_SEG, &[p.seg_val]).remove(0);
            let wbit = eq_table(&rho_b).iter().enumerate().fold(BinExt::ZERO, |acc, (j, &e)| acc ^ (e * bit_ext(j)));
            if !a.zero(seg_val.clone() * wbit + f2) {
                return Err(ChannelError::LinearFinal);
            }
            let mut point = rho_b;
            point.extend_from_slice(&rho_w);
            out.push((layout.lift(seg, &point), seg_val));
        }
        Ok(out)
    }
}

impl CoProver for ChannelCo {
    type Proof = ChannelProof;
    type Error = ChannelError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(ChannelProof, Vec<Claim>), ChannelError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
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
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for transparent and hiding modes ([`crate::hidden`]): every port product,
/// `OnePad_ν` ragged GKR round/child/leaf evaluation, leaf sum-check round/final, column sum-check
/// round, and segment evaluation is sent through [`Tx`] and verified over [`Algebra`]. Zero extra
/// committed memory columns or blinding rows are added to any segment.
impl Coprocessor for ChannelCo {
    type Proof = ChannelProof;
    type Error = ChannelError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        let active_emit: Vec<&ChannelPort> = self.emit.iter().filter(|p| p.is_active()).collect();
        let active_recv: Vec<&ChannelPort> = self.recv.iter().filter(|p| p.is_active()).collect();
        let n_emit = active_emit.len() + self.emit_batches.len();
        let n_recv = active_recv.len() + self.recv_batches.len();
        let n_ports = n_emit + n_recv;
        if n_ports == 0 {
            return HiddenShape { sends: 0, products: 0 };
        }
        let n_max = active_emit
            .iter()
            .chain(&active_recv)
            .map(|p| p.row_vars())
            .chain(self.batches().iter().map(|b| b.row_vars))
            .max()
            .unwrap_or(0);
        let kappa = n_ports.next_power_of_two().trailing_zeros() as usize;
        let gkr_sends = if n_max == 0 {
            0
        } else {
            let layer_sends: usize = (0..n_max).map(|d| 2 * (d + kappa) + 2).sum();
            layer_sends + n_ports
        };
        let port_sends: usize = active_emit
            .iter()
            .chain(&active_recv)
            .map(|p| 1 + 3 * p.row_vars() + 2 + 2 * p.row_stride_vars + 1)
            .sum::<usize>()
            + self
                .batches()
                .iter()
                .map(|b| 1 + 3 * b.row_vars + b.fields.iter().filter(|f| !matches!(f, BatchField::Key { .. })).count())
                .sum::<usize>()
            + claim_segments(&self.batches())
                .iter()
                .map(|&s| 2 * (layout.segment(s).vars - 6) + 1 + 2 * 6 + 1)
                .sum::<usize>();
        // One product per port's leaf check; a batch port's enable is public, so its check has none.
        let products = n_emit.saturating_sub(1) + n_recv.saturating_sub(1) + n_max + active_emit.len() + active_recv.len();
        HiddenShape { sends: gkr_sends + port_sends, products }
    }

    fn prove_in(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        tx: &mut Tx<'_>,
    ) -> Result<(ChannelProof, Vec<Claim>), ChannelError> {
        let (alpha_pows, gamma) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let mut phase = crate::slab::PhaseTimer::start();
        let active_emit: Vec<&ChannelPort> = self.emit.iter().filter(|p| p.is_active()).collect();
        let active_recv: Vec<&ChannelPort> = self.recv.iter().filter(|p| p.is_active()).collect();

        let mut emit_data = Vec::with_capacity(active_emit.len());
        let mut emit_prods = Vec::with_capacity(active_emit.len());
        let mut all_leaves = Vec::with_capacity(active_emit.len() + active_recv.len());
        let mut all_prods = Vec::with_capacity(active_emit.len() + active_recv.len());
        for &port in &active_emit {
            let (ens, ts, leaves, prod) = eval_port_rows(port, table.segment(port.seg), &alpha_pows, gamma);
            emit_prods.push(prod);
            all_leaves.push(leaves);
            all_prods.push(prod);
            emit_data.push((ens, ts));
        }
        let mut batch_data = Vec::with_capacity(self.emit_batches.len() + self.recv_batches.len());
        for b in &self.emit_batches {
            let (ens, ts, leaves, prod) = b.eval_rows(table, &alpha_pows, gamma);
            emit_prods.push(prod);
            all_leaves.push(leaves);
            all_prods.push(prod);
            batch_data.push((ens, ts));
        }

        let mut recv_data = Vec::with_capacity(active_recv.len());
        let mut recv_prods = Vec::with_capacity(active_recv.len());
        for &port in &active_recv {
            let (ens, ts, leaves, prod) = eval_port_rows(port, table.segment(port.seg), &alpha_pows, gamma);
            recv_prods.push(prod);
            all_leaves.push(leaves);
            all_prods.push(prod);
            recv_data.push((ens, ts));
        }
        for b in &self.recv_batches {
            let (ens, ts, leaves, prod) = b.eval_rows(table, &alpha_pows, gamma);
            recv_prods.push(prod);
            all_leaves.push(leaves);
            all_prods.push(prod);
            batch_data.push((ens, ts));
        }

        let sent_emit_prods = tx.send(LABEL_PRODS, &emit_prods);
        let sent_recv_prods = tx.send(LABEL_PRODS, &recv_prods);
        phase.lap("channel: rows and leaves");

        if all_leaves.is_empty() {
            return Ok((
                ChannelProof { gkr: None, emit: Vec::new(), recv: Vec::new(), emit_batches: Vec::new(), recv_batches: Vec::new(), runs: Vec::new() },
                Vec::new(),
            ));
        }

        let (gkr, leaf_claims) = prove_ragged_grand_product_in(all_leaves, &all_prods, LABEL_GKR, tx)?;
        phase.lap("channel: grand-product GKR");

        let mut emit_proofs = Vec::with_capacity(active_emit.len());
        let mut recv_proofs = Vec::with_capacity(active_recv.len());
        let mut claims = Vec::with_capacity(active_emit.len() + active_recv.len());

        let (emit_leaf_claims, rest) = leaf_claims.split_at(active_emit.len());
        let (emit_batch_claims, rest) = rest.split_at(self.emit_batches.len());
        let (recv_leaf_claims, recv_batch_claims) = rest.split_at(active_recv.len());
        for (((&port, (ens, ts)), &sent_prod), (rho_r, leaf_val)) in active_emit
            .iter()
            .zip(emit_data)
            .zip(&sent_emit_prods)
            .zip(emit_leaf_claims)
        {
            let (pp, claim) =
                Self::prove_port_leaf_in(port, table, &alpha_pows, gamma, ens, ts, sent_prod, rho_r, *leaf_val, tx)?;
            emit_proofs.push(pp);
            claims.push(claim);
        }
        for (((&port, (ens, ts)), &sent_prod), (rho_r, leaf_val)) in active_recv
            .iter()
            .zip(recv_data)
            .zip(&sent_recv_prods)
            .zip(recv_leaf_claims)
        {
            let (pp, claim) =
                Self::prove_port_leaf_in(port, table, &alpha_pows, gamma, ens, ts, sent_prod, rho_r, *leaf_val, tx)?;
            recv_proofs.push(pp);
            claims.push(claim);
        }

        phase.lap("channel: port leaf and column sum-checks");
        let batches = self.batches();
        let batch_prods: Vec<BinExt> = sent_emit_prods[active_emit.len()..]
            .iter()
            .chain(&sent_recv_prods[active_recv.len()..])
            .copied()
            .collect();
        let mut batch_proofs = Vec::with_capacity(batches.len());
        let mut seg_claims = Vec::new();
        for (((b, (ens, ts)), prod), (rho_r, _)) in
            batches.iter().zip(batch_data).zip(batch_prods).zip(emit_batch_claims.iter().chain(recv_batch_claims))
        {
            let (bp, cs) = Self::prove_batch_leaf_in(b, table, gamma, ens, ts, prod, rho_r, tx);
            batch_proofs.push(bp);
            seg_claims.extend(cs);
        }
        phase.lap("channel: batch leaf sum-checks");
        let (runs, run_claims) = if batches.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            Self::prove_runs_in(table, &claim_segments(&batches), &seg_claims, tx)
        };
        claims.extend(run_claims);
        phase.lap("channel: batch runs reduced per segment");

        let recv_batches = batch_proofs.split_off(self.emit_batches.len());
        Ok((ChannelProof { gkr: Some(gkr), emit: emit_proofs, recv: recv_proofs, emit_batches: batch_proofs, recv_batches, runs }, claims))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &ChannelProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, ChannelError> {
        let (alpha_pows, gamma) = self.bind(layout, &mut PublicHeader::new(t))?;
        let active_emit: Vec<&ChannelPort> = self.emit.iter().filter(|p| p.is_active()).collect();
        let active_recv: Vec<&ChannelPort> = self.recv.iter().filter(|p| p.is_active()).collect();
        if proof.emit.len() != active_emit.len() || proof.recv.len() != active_recv.len() {
            return Err(ChannelError::ProofShape);
        }

        let batches = self.batches();
        if proof.emit_batches.len() != self.emit_batches.len() || proof.recv_batches.len() != self.recv_batches.len() {
            return Err(ChannelError::ProofShape);
        }
        let (emit_bp, recv_bp) = (&proof.emit_batches, &proof.recv_batches);
        let raw_emit_prods: Vec<BinExt> =
            proof.emit.iter().map(|p| p.port_prod).chain(emit_bp.iter().map(|b| b.prod)).collect();
        let raw_recv_prods: Vec<BinExt> =
            proof.recv.iter().map(|p| p.port_prod).chain(recv_bp.iter().map(|b| b.prod)).collect();
        let emit_prods = a.recv(t, LABEL_PRODS, &raw_emit_prods);
        let recv_prods = a.recv(t, LABEL_PRODS, &raw_recv_prods);

        let prod_all = |a: &mut A, vals: &[A::V]| -> A::V {
            let mut it = vals.iter();
            let Some(first) = it.next() else {
                return A::V::from(BinExt::ONE);
            };
            let mut acc = first.clone();
            for v in it {
                acc = a.mul(acc, v.clone());
            }
            acc
        };
        let emit_total = prod_all(a, &emit_prods);
        let recv_total = prod_all(a, &recv_prods);
        if !a.zero(emit_total + recv_total) {
            return Err(ChannelError::ProductMismatch);
        }

        if active_emit.is_empty() && active_recv.is_empty() && batches.is_empty() {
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
            .map(|p| p.row_vars())
            .chain(self.emit_batches.iter().map(|b| b.row_vars))
            .chain(active_recv.iter().map(|p| p.row_vars()))
            .chain(self.recv_batches.iter().map(|b| b.row_vars))
            .collect();
        let mut all_prods = Vec::with_capacity(emit_prods.len() + recv_prods.len());
        all_prods.extend(emit_prods);
        all_prods.extend(recv_prods);

        // Soundness of the prover-supplied `gkr.padded_leaf_evals` is discharged below: every
        // returned `(rho_r, leaf_val)` claim is checked against its committed segment via
        // `verify_port_leaf_in` (degree-3 row sumcheck + degree-2 column sumcheck -> slab claim).
        let leaf_claims = verify_ragged_grand_product_in(&all_depths, &all_prods, LABEL_GKR, gkr, a, t)?;
        let (emit_leaf_claims, rest) = leaf_claims.split_at(active_emit.len());
        let (emit_batch_claims, rest) = rest.split_at(self.emit_batches.len());
        let (recv_leaf_claims, recv_batch_claims) = rest.split_at(active_recv.len());

        let mut claims = Vec::with_capacity(active_emit.len() + active_recv.len());
        for ((&port, pp), (rho_r, leaf_val)) in active_emit.iter().zip(&proof.emit).zip(emit_leaf_claims) {
            claims.push(Self::verify_port_leaf_in(port, layout, &alpha_pows, gamma, rho_r, leaf_val.clone(), pp, a, t)?);
        }
        for ((&port, pp), (rho_r, leaf_val)) in active_recv.iter().zip(&proof.recv).zip(recv_leaf_claims) {
            claims.push(Self::verify_port_leaf_in(port, layout, &alpha_pows, gamma, rho_r, leaf_val.clone(), pp, a, t)?);
        }
        let mut seg_claims = Vec::new();
        for ((b, bp), (rho_r, leaf_val)) in
            batches.iter().zip(proof.emit_batches.iter().chain(&proof.recv_batches)).zip(emit_batch_claims.iter().chain(recv_batch_claims))
        {
            seg_claims.extend(Self::verify_batch_leaf_in(b, &alpha_pows, gamma, rho_r, leaf_val.clone(), bp, a, t)?);
        }
        if batches.is_empty() {
            if !proof.runs.is_empty() {
                return Err(ChannelError::ProofShape);
            }
        } else {
            claims.extend(Self::verify_runs_in(layout, &claim_segments(&batches), seg_claims, &proof.runs, a, t)?);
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

    /// [`prove_leaf`] sends what the `eq`-table oracle sends, ends at the same point and finals,
    /// and leaves the transcript where it does: enable bits with disabled pairs, and (as after a
    /// first round) an `a` that is not bits.
    #[test]
    fn the_factored_leaf_sum_check_sends_the_table_messages() {
        for (seed, (vars, bits)) in [(7usize, true), (5, false), (1, true), (0, true)].into_iter().enumerate() {
            let mut rng = XofRng::from_seed([seed as u8 + 61; 32]);
            let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
            let n = 1usize << vars;
            let rho: Vec<BinExt> = (0..vars).map(|_| ext()).collect();
            let a: Vec<BinExt> = (0..n).map(|x| if bits { BinExt::from_bit(x % 5 != 3 && x % 7 != 0) } else { ext() }).collect();
            let b: Vec<BinExt> = (0..n).map(|_| ext()).collect();
            let mut t1 = BinTranscript::new(b"leaf");
            let got = prove_leaf(&rho, a.clone(), b.clone(), LABEL_LEAF_SC, &mut Tx::plain(&mut t1));
            let mut t2 = BinTranscript::new(b"leaf");
            let mut tx = Tx::plain(&mut t2);
            let mut oracle = BilinearOracle { e: eq_table(&rho), a, b };
            let (mut rounds, mut point) = (Vec::new(), Vec::new());
            for _ in 0..vars {
                rounds.push(tx.send(LABEL_LEAF_SC, &encode_round_evals(&oracle.round_evals())));
                let r = tx.draw_challenge();
                point.push(r);
                oracle.bind(r);
            }
            drop(tx);
            assert_eq!(got, (rounds, point, oracle.a[0], oracle.b[0]), "vars {vars} bits {bits}");
            assert_eq!(t1.challenge_ext(), t2.challenge_ext());
        }
    }

    fn run_transparent(co: &ChannelCo, layout: &Layout, table: &[u64]) -> Result<ChannelProof, ChannelError> {
        let mut rng = XofRng::from_seed([0xA1; 32]);
        let mut tp = BinTranscript::new(b"channel-test");
        let mut p =
            SlabProver::commit(layout.clone(), table.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ch", &mut tp).unwrap();
        let proof = match p.run(co, &mut rng, &mut tp) {
            Ok(pr) => pr,
            Err(SlabError::Coprocessor(e)) => return Err(e),
            Err(other) => panic!("unexpected prover SlabError: {other:?}"),
        };
        let opening = p.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"channel-test");
        let mut v =
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ch", &mut tv).unwrap();
        match v.run(co, &proof, &mut tv) {
            Ok(()) => {}
            Err(SlabError::Coprocessor(e)) => return Err(e),
            Err(other) => panic!("unexpected verifier SlabError: {other:?}"),
        }
        v.finish(&opening, &mut tv).unwrap();
        Ok(proof)
    }

    /// A batch port (public keys `base + 8 i`, a run at the unaligned offset 5, a broadcast word)
    /// against a port of the same tuples committed row by row: 13 rows of 16 enabled.
    fn batch_fixture() -> (Layout, Vec<u64>, ChannelCo) {
        let layout = Layout::new(&[("src", 12), ("dst", 12)]).unwrap();
        let (src, dst) = (layout.id("src").unwrap(), layout.id("dst").unwrap());
        let mut table = vec![0u64; layout.words()];
        let mut rng = XofRng::from_seed([0x5B; 32]);
        let s0 = layout.word_range(src).start;
        for w in 0..64 {
            table[s0 + w] = rng.next_u64();
        }
        let base = 0x4_0000_1003u64;
        for i in 0..16usize {
            let words = [base.wrapping_add(8 * i as u64), table[s0 + 5 + i], table[s0 + 63]];
            set_word_row(&mut table, &layout, dst, 2, i, i < 13, &words);
        }
        let batch = ChannelBatch {
            n: 13,
            row_vars: 4,
            fields: vec![
                BatchField::Key { base, stride_log: 3 },
                BatchField::Run { seg: src, at: 5 },
                BatchField::Word { seg: src, word: 63 },
            ],
        };
        let recv = ChannelPort::from_word_layout(dst, 16, 2, 0, 0, &[1, 2, 3]).unwrap();
        let co = ChannelCo::new(vec![], vec![recv]).unwrap().with_batches(vec![batch], vec![]);
        (layout, table, co)
    }

    #[test]
    fn a_batch_port_balances_the_same_tuples_committed_row_by_row() {
        let (layout, table, co) = batch_fixture();
        let proof = run_transparent(&co, &layout, &table).unwrap();
        assert_eq!(proof.emit_batches.len(), 1);
        assert_eq!(proof.runs.len(), 1, "one reduction for the run's segment");
        let bytes = proof.to_bytes();
        assert_eq!(ChannelProof::from_bytes(&bytes), Some(proof));
    }

    #[test]
    fn a_batch_port_against_a_different_word_unbalances() {
        let (layout, mut table, co) = batch_fixture();
        let dst = layout.id("dst").unwrap();
        let at = layout.word_range(dst).start + (7 << 2) + 2;
        table[at] ^= 1 << 9;
        assert_eq!(run_transparent(&co, &layout, &table).err(), Some(ChannelError::ProductMismatch));
    }

    #[test]
    fn a_batch_ports_weights_are_their_extensions() {
        let mut rng = XofRng::from_seed([0x5C; 32]);
        let mut ext = || BinExt(std::array::from_fn(|_| GF2_64(rng.next_u64())));
        let z: Vec<BinExt> = (0..4).map(|_| ext()).collect();
        let w: Vec<BinExt> = (0..6).map(|_| ext()).collect();
        let eq_z = eq_table(&z);
        for (s, base) in [(0u128, 0u64), (5, 0x4_0000_1003), (61, u64::MAX - 40)] {
            let want: BinExt = (0..16).fold(BinExt::ZERO, |acc, i| acc ^ (eq_z[i] * eq_at(&w, s + i as u128)));
            assert_eq!(shift_eq_p(&z, &w, s).0, want, "shiftEqP at {s}");
            let keys: BinExt =
                (0..16u64).fold(BinExt::ZERO, |acc, i| acc ^ eq_z[i as usize].mul_gf64(GF2_64(base.wrapping_add(i << 3))));
            assert_eq!(key_weight(&z, base, 3), keys, "keyDotP at {base:#x}");
        }
        let pre: BinExt = (0..11).fold(BinExt::ZERO, |acc, i| acc ^ eq_z[i]);
        assert_eq!(eq_prefix(&z, 11), pre);
    }

    #[test]
    fn a_batch_port_runs_in_the_hiding_mode() {
        let (layout, table, co) = batch_fixture();
        crate::hidden::harness::run(&layout, &table, &co, crate::hidden::harness::Variant::default()).expect("hiding roundtrip");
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
        let p = SlabProver::commit(layout.clone(), table.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ch", &mut tp).unwrap();
        let mut tv = BinTranscript::new(b"channel-test");
        let mut v =
            SlabVerifier::new(layout.clone(), p.commitment(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ch", &mut tv).unwrap();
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

    #[test]
    fn channel_co_runs_hiding_under_uniform_with_two_witnesses() {
        use crate::hidden::harness::{self, Variant};
        use crate::zk::assert_hiding;

        // Compile-time witness that `HiddenProof<ChannelProof>` satisfies `HidingProof`.
        const _: () = assert_hiding::<crate::hidden::HiddenProof<ChannelProof>>();

        let layout = Layout::new(&[("e0", 10), ("e1", 9), ("off", 6), ("r0", 11)]).unwrap();
        let seg_e0 = layout.id("e0").unwrap();
        let seg_e1 = layout.id("e1").unwrap();
        let seg_off = layout.id("off").unwrap();
        let seg_r0 = layout.id("r0").unwrap();

        let p_e0 = ChannelPort::from_word_layout(seg_e0, 4, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_e1 = ChannelPort::from_word_layout(seg_e1, 2, 2, 0, 0, &[1, 2, 3]).unwrap();
        let p_off = ChannelPort::inactive(seg_off);
        let p_r0 = ChannelPort::from_word_layout(seg_r0, 8, 2, 0, 0, &[1, 2, 3]).unwrap();
        let co = ChannelCo::new(vec![p_e0, p_e1, p_off.clone()], vec![p_r0, p_off]).unwrap();

        let build_table = |seed: u64, perm: [usize; 5]| {
            let mut tbl = vec![0u64; layout.words()];
            let tuples: [[u64; 3]; 5] = core::array::from_fn(|i| {
                let k = (i as u64) + 1;
                [
                    seed ^ k.wrapping_mul(0x9E37_79B9_7F4A_7C15),
                    seed.wrapping_add(k.wrapping_mul(101)),
                    seed.rotate_left((i * 7 + 3) as u32) ^ k.wrapping_mul(0xBF58_476D_1CE4_E5B9),
                ]
            });
            set_word_row(&mut tbl, &layout, seg_e0, 2, 0, true, &tuples[0]);
            set_word_row(&mut tbl, &layout, seg_e0, 2, 1, false, &[seed ^ 0xDEAD, 1, 2]);
            set_word_row(&mut tbl, &layout, seg_e0, 2, 2, true, &tuples[1]);
            set_word_row(&mut tbl, &layout, seg_e0, 2, 3, true, &tuples[2]);
            set_word_row(&mut tbl, &layout, seg_e1, 2, 0, true, &tuples[3]);
            set_word_row(&mut tbl, &layout, seg_e1, 2, 1, true, &tuples[4]);
            set_word_row(&mut tbl, &layout, seg_r0, 2, 0, false, &[7, 8, 9]);
            set_word_row(&mut tbl, &layout, seg_r0, 2, 1, true, &tuples[perm[0]]);
            set_word_row(&mut tbl, &layout, seg_r0, 2, 2, true, &tuples[perm[1]]);
            set_word_row(&mut tbl, &layout, seg_r0, 2, 3, false, &[10, 11, 12]);
            set_word_row(&mut tbl, &layout, seg_r0, 2, 4, true, &tuples[perm[2]]);
            set_word_row(&mut tbl, &layout, seg_r0, 2, 5, true, &tuples[perm[3]]);
            set_word_row(&mut tbl, &layout, seg_r0, 2, 6, true, &tuples[perm[4]]);
            set_word_row(&mut tbl, &layout, seg_r0, 2, 7, false, &[13, 14, 15]);
            tbl
        };

        let table_a = build_table(0x1111_2222_3333_4444, [4, 2, 0, 3, 1]);
        let table_b = build_table(0xAAAA_BBBB_CCCC_DDDD, [1, 4, 3, 0, 2]);

        // 1. Honest hiding roundtrip under `ZKU1`.
        let shape = co.hidden_shape(&layout);
        let proof = harness::run(&layout, &table_a, &co, Variant::default())
            .expect("ChannelCo hiding Uniform roundtrip");
        assert_eq!(proof.added_bytes(), 3 * shape.products * BIN_EXT_BYTES);

        // 2. Tamper rejections across port_prod, GKR child, leaf final, and seg_val.
        let tampers: [(&str, &dyn Fn(&mut crate::hidden::HiddenProof<ChannelProof>)); 4] = [
            ("port_prod", &|p| p.tamper_for_test(|inn, _, _, _| inn.emit[0].port_prod ^= BinExt::ONE)),
            ("gkr_child", &|p| {
                p.tamper_for_test(|inn, _, _, _| inn.gkr.as_mut().unwrap().layers[0].children[0] ^= BinExt::ONE)
            }),
            ("leaf_final", &|p| p.tamper_for_test(|inn, _, _, _| inn.emit[0].leaf_finals[0] ^= BinExt::ONE)),
            ("seg_val", &|p| p.tamper_for_test(|inn, _, _, _| inn.recv[0].seg_val ^= BinExt::ONE)),
        ];
        for (name, tamper) in tampers {
            let err = harness::run_changed(&layout, &table_a, &co, Variant::default(), tamper)
                .expect_err(&format!("tampered {name} must be rejected"));
            assert!(err.starts_with("finish: "), "{name}: {err}");
        }

        // 3. Witness refusals: check 0 is `emit_total + recv_total == 0` (`ProductMismatch`).
        let mut bad_payload = table_a.clone();
        bad_payload[layout.word_range(seg_r0).start + (6 << 2) + 2] ^= 1 << 17;
        harness::false_table_outcomes(&layout, &bad_payload, &co, 0);

        let mut bad_drop = table_a.clone();
        bad_drop[layout.word_range(seg_r0).start + (5 << 2)] = 0;
        harness::false_table_outcomes(&layout, &bad_drop, &co, 0);

        // 4. Two-witness view-equivalence under shifted uniform pads (`one_view_two_witnesses`).
        let sent_in_order = |p: &ChannelProof| {
            let mut v = Vec::new();
            v.extend(p.emit.iter().map(|pp| pp.port_prod));
            v.extend(p.recv.iter().map(|pp| pp.port_prod));
            if let Some(g) = &p.gkr {
                for layer in &g.layers {
                    for pair in &layer.rounds {
                        v.extend_from_slice(pair);
                    }
                    v.extend_from_slice(&layer.children);
                }
                v.extend_from_slice(&g.padded_leaf_evals);
            }
            for pp in p.emit.iter().chain(&p.recv) {
                v.extend(pp.leaf_rounds.iter().flatten().copied());
                v.extend_from_slice(&pp.leaf_finals);
                for pair in &pp.col_rounds {
                    v.extend_from_slice(pair);
                }
                v.push(pp.seg_val);
            }
            v
        };
        harness::one_view_two_witnesses(&layout, &co, &table_a, &table_b, &sent_in_order);
    }

    #[test]
    fn channel_co_vs_twist_co_linear_caps_t16384_bench() {
        use crate::twist::{self, TwistCo};
        use dsig_twist::{Init, TwistWitness};
        use std::time::Instant;

        const LOG_T: usize = 14;
        const N: usize = 1usize << LOG_T;

        let ch_layout = Layout::new(&[("mint", LOG_T + 8), ("consume", LOG_T + 8)]).unwrap();
        let seg_mint = ch_layout.id("mint").unwrap();
        let seg_cons = ch_layout.id("consume").unwrap();
        let p_emit = ChannelPort::from_word_layout(seg_mint, N, 2, 0, 0, &[1, 2]).unwrap();
        let p_recv = ChannelPort::from_word_layout(seg_cons, N, 2, 0, 0, &[1, 2]).unwrap();
        let ch_co = ChannelCo::new(vec![p_emit], vec![p_recv]).unwrap();

        let mut ch_words = vec![0u64; ch_layout.words()];
        let mint_base = ch_layout.word_range(seg_mint).start;
        let cons_base = ch_layout.word_range(seg_cons).start;
        for i in 0..N {
            let cap_id = (i as u64).wrapping_add(1);
            let val = cap_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xCAFE_BABE_1234_5678;
            ch_words[mint_base + (i << 2)] = 1;
            ch_words[mint_base + (i << 2) + 1] = cap_id;
            ch_words[mint_base + (i << 2) + 2] = val;
            let dst = (i.wrapping_mul(104_729).wrapping_add(17)) & (N - 1);
            ch_words[cons_base + (dst << 2)] = 1;
            ch_words[cons_base + (dst << 2) + 1] = cap_id;
            ch_words[cons_base + (dst << 2) + 2] = val;
        }
        let ch_bits = Bits { layout: &ch_layout, words: &ch_words };
        let mut ch_rng = XofRng::from_seed([0xC1; 32]);
        let mut ch_tp = BinTranscript::new(b"bench-channel-vs-twist");
        let t0 = Instant::now();
        let (ch_proof, ch_claims) = ch_co.prove(&ch_bits, &mut ch_rng, &mut ch_tp).unwrap();
        let ch_prove_ms = t0.elapsed().as_secs_f64() * 1e3;
        let t1 = Instant::now();
        let mut ch_tv = BinTranscript::new(b"bench-channel-vs-twist");
        let ch_vclaims = ch_co.verify(&ch_layout, &ch_proof, &mut ch_tv).unwrap();
        let ch_verify_ms = t1.elapsed().as_secs_f64() * 1e3;
        assert_eq!(ch_vclaims, ch_claims);

        let tw_params = twist::params(LOG_T, LOG_T + 1).unwrap();
        let tw_segs: Vec<(String, usize)> = twist::segments(&tw_params)
            .into_iter()
            .map(|(s, v)| (format!("mem/{s}"), v))
            .collect();
        let tw_seg_refs: Vec<(&str, usize)> = tw_segs.iter().map(|(s, v)| (s.as_str(), *v)).collect();
        let tw_layout = Layout::new(&tw_seg_refs).unwrap();
        let tw_extra_bits: usize = tw_segs.iter().map(|&(_, v)| 1usize << v).sum();
        let tw_co = TwistCo::new(&tw_layout, "mem", tw_params, Init::Zero).unwrap();
        let mut tw_words = vec![0u64; tw_layout.words()];
        let mut ra = Vec::with_capacity(2 * N);
        let mut rv = Vec::with_capacity(2 * N);
        let mut wa = Vec::with_capacity(2 * N);
        let mut wv = Vec::with_capacity(2 * N);
        let mut inc = Vec::with_capacity(2 * N);
        for i in 0..N {
            let cap_id = (i as u64).wrapping_add(1);
            let val = cap_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xCAFE_BABE_1234_5678;
            ra.push(i as u32);
            rv.push(0);
            wa.push(i as u32);
            wv.push(val);
            inc.push(val);
        }
        for i in 0..N {
            let idx = (i.wrapping_mul(104_729).wrapping_add(17)) & (N - 1);
            let cap_id = (idx as u64).wrapping_add(1);
            let val = cap_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xCAFE_BABE_1234_5678;
            ra.push(idx as u32);
            rv.push(val);
            wa.push(idx as u32);
            wv.push(0);
            inc.push(val);
        }
        let tw_wit = TwistWitness { ra, rv, wa, wv, inc };
        tw_co.fill(&tw_layout, &tw_wit, &mut tw_words).unwrap();
        let tw_bits = Bits { layout: &tw_layout, words: &tw_words };
        let mut tw_rng = XofRng::from_seed([0xC2; 32]);
        let mut tw_tp = BinTranscript::new(b"bench-channel-vs-twist");
        let t2 = Instant::now();
        let (tw_proof, tw_claims) = tw_co.prove(&tw_bits, &mut tw_rng, &mut tw_tp).unwrap();
        let tw_prove_ms = t2.elapsed().as_secs_f64() * 1e3;
        let t3 = Instant::now();
        let mut tw_tv = BinTranscript::new(b"bench-channel-vs-twist");
        let tw_vclaims = tw_co.verify(&tw_layout, &tw_proof, &mut tw_tv).unwrap();
        let tw_verify_ms = t3.elapsed().as_secs_f64() * 1e3;
        assert_eq!(tw_vclaims, tw_claims);

        let speedup = tw_prove_ms / ch_prove_ms.max(1e-6);
        eprintln!(
            "[bench] Linear caps T=2^{LOG_T} ({N} mint+consume pairs):\n  \
             ChannelCo: extra_mem_bits=0, prove={ch_prove_ms:.2} ms, verify={ch_verify_ms:.2} ms, proof={} B, claims={}\n  \
             TwistCo:   extra_mem_bits={tw_extra_bits} ({:.1} bits/pair), prove={tw_prove_ms:.2} ms, verify={tw_verify_ms:.2} ms, proof={} B, claims={}\n  \
             speedup={speedup:.2}x",
            ch_proof.to_bytes().len(),
            ch_claims.len(),
            tw_extra_bits as f64 / N as f64,
            tw_proof.to_bytes().len(),
            tw_claims.len(),
        );
    }
}

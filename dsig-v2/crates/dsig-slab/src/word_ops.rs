//! Binius64-style 64-bit word bitwise-AND and shift coprocessors ([`WordAndZkCo`], [`WordAndCo`],
//! [`SimdWordAndCo`], and [`RaggedSimdWordAndCo`]) over a flat CSR [`WordSystem`].
//!
//! Each row in a [`WordSystem`] enforces `(A(w) & B(w)) ^ C(w) == 0` simultaneously across all 64
//! bits of committed 64-bit words, where `A`, `B`, `C` are `GF(2)`-linear combinations of shifted
//! words plus a 64-bit constant ([`WordLin`]).
//!
//! # Contiguous CSR storage & `WPRG` codec
//!
//! [`WordSystem`] packs all linear-form terms into three flat arrays (`terms: Vec<PackedWordTerm>`,
//! `row_offs: Vec<u32>` of length `3 * num_rows + 1`, and `consts: Vec<[u64; 3]>`) with zero
//! nested heap vectors, and supports canonical little-endian binary serialization via
//! [`WordSystem::to_bytes`] / [`WordSystem::from_bytes`] (`b"WPRG"` magic, version `1`).
//!
//! # Coprocessor variants
//!
//! * [`WordAndCo`]: transparent coprocessor on a `6 + word_vars`-bit segment (no blinding half).
//! * [`SimdWordAndCo`]: transparent SIMD coprocessor proving `B = 2^lane_vars` independent lanes
//!   of the same [`WordSystem`] in a `6 + word_vars + lane_vars`-bit segment, with rank-1 inner
//!   collapse so verifier work is `O(|terms| + log B)` independent of `B`.
//! * [`RaggedSimdWordAndCo`]: transparent ragged multi-region SIMD coprocessor proving `K >= 1`
//!   active regions of arbitrary heterogeneous `(lane_vars, row_vars, word_vars)` dimensions in
//!   one shared `W = max_m w_m`-round outer sumcheck (`O(sum_m 2^{w_m})` work and memory, zero
//!   padding to `2^W`) followed by each region's rank-1 collapsed `6 + word_vars_m`-round inner
//!   sumcheck.
//! * [`WordAndZkCo`]: zero-knowledge coprocessor on a `6 + word_vars + 1`-bit segment (`b = 1`
//!   holds four uniform random blinding quadrants hiding `finals` and the [`Blinding::Segment`]
//!   claim).

use dsig_binfield::ext::{dot, dot2_shared_lhs, mul_slice, pair_products_c02, scale_slice};
use dsig_binfield::poly::{StreamingEq, eq_at_index, eq_eval, eq_table, fold, mle_eval_bits};
use dsig_binfield::zk_bitpcs::eq_spans_gf320;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript};
use dsig_field::Field;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};
use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};

const LABEL: &[u8] = b"dsig-spine/word-ops";
const LABEL_OUTER: &[u8] = b"dsig-spine/word-ops/outer";
const LABEL_FINALS: &[u8] = b"dsig-spine/word-ops/finals";
const LABEL_INNER: &[u8] = b"dsig-spine/word-ops/inner";
const LABEL_VAL: &[u8] = b"dsig-spine/word-ops/val";

const LABEL_PLAIN: &[u8] = b"dsig-spine/word-and";
const LABEL_PLAIN_OUTER: &[u8] = b"dsig-spine/word-and/outer";
const LABEL_PLAIN_FINALS: &[u8] = b"dsig-spine/word-and/finals";
const LABEL_PLAIN_INNER: &[u8] = b"dsig-spine/word-and/inner";
const LABEL_PLAIN_VAL: &[u8] = b"dsig-spine/word-and/val";

const LABEL_SIMD: &[u8] = b"dsig-spine/simd-word-and";
const LABEL_SIMD_OUTER: &[u8] = b"dsig-spine/simd-word-and/outer";
const LABEL_SIMD_FINALS: &[u8] = b"dsig-spine/simd-word-and/finals";
const LABEL_SIMD_INNER: &[u8] = b"dsig-spine/simd-word-and/inner";
const LABEL_SIMD_VAL: &[u8] = b"dsig-spine/simd-word-and/val";

const LABEL_RAGGED: &[u8] = b"dsig-spine/ragged-simd-word-and";
const LABEL_RAGGED_OUTER: &[u8] = b"dsig-spine/ragged-simd-word-and/outer";
const LABEL_RAGGED_FINALS: &[u8] = b"dsig-spine/ragged-simd-word-and/finals";
const LABEL_RAGGED_INNER: &[u8] = b"dsig-spine/ragged-simd-word-and/inner";
const LABEL_RAGGED_VAL: &[u8] = b"dsig-spine/ragged-simd-word-and/val";

const BIT_VARS: usize = 6;
/// Minimum `word_vars` for [`WordAndZkCo`] so each of the 4 blinding quadrants
/// (`6 + (word_vars - 2) >= 10` bits) has at least 1024 uniform bits to span `GF(2^320)`.
const MIN_WORD_VARS: usize = 6;
const MIN_ROW_VARS: usize = 4;

const WPRG_MAGIC: &[u8; 4] = b"WPRG";
const WPRG_VERSION: u32 = 1;
const WPRG_HEADER_BYTES: usize = 20;
const LEAN_WPRG_HEADER_BYTES: usize = 36;

/// Bit-level shift or rotation applied to a 64-bit word (or parallel 32-bit half-words).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShiftOp {
    /// Identity (`x`).
    Id,
    /// Logical left shift on 64 bits (`x << s`).
    Sll(u8),
    /// Logical right shift on 64 bits (`x >> s`).
    Srl(u8),
    /// Arithmetic right shift on 64 bits (`((x as i64) >> s) as u64`).
    Sar(u8),
    /// Parallel 32-bit half-word rotate right.
    Rotr32(u8),
    /// 64-bit rotate right.
    Rotr64(u8),
    /// Parallel 32-bit half-word logical left shift (no carry between low and high 32-bit lanes).
    Sll32(u8),
    /// Parallel 32-bit half-word logical right shift (no borrow between high and low 32-bit lanes).
    Srl32(u8),
    /// Extract one 32-bit lane (`src_hi`), rotate right by `rotr & 31`, optionally shift left by 1
    /// within the 32-bit lane (`sll1`), and place in destination 32-bit lane (`dst_hi`).
    LaneRot32 { src_hi: bool, dst_hi: bool, rotr: u8, sll1: bool },
}

impl ShiftOp {
    /// Pack this shift operation canonically into 4 bytes (`u32`).
    #[inline]
    pub const fn pack(self) -> u32 {
        match self {
            ShiftOp::Id => 0,
            ShiftOp::Sll(s) => 1 | ((s as u32) << 8),
            ShiftOp::Srl(s) => 2 | ((s as u32) << 8),
            ShiftOp::Sar(s) => 3 | ((s as u32) << 8),
            ShiftOp::Rotr32(s) => 4 | ((s as u32) << 8),
            ShiftOp::Rotr64(s) => 5 | ((s as u32) << 8),
            ShiftOp::Sll32(s) => 6 | ((s as u32) << 8),
            ShiftOp::Srl32(s) => 7 | ((s as u32) << 8),
            ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1 } => {
                let flags = (src_hi as u32) | ((dst_hi as u32) << 1) | ((sll1 as u32) << 2);
                8 | ((rotr as u32) << 8) | (flags << 16)
            }
        }
    }

    /// Decode a canonical 4-byte packed shift operation; returns `None` on invalid tag or nonzero
    /// reserved bits.
    #[inline]
    pub const fn unpack(bits: u32) -> Option<Self> {
        let tag = bits & 0xFF;
        let arg = ((bits >> 8) & 0xFF) as u8;
        let hi = bits >> 16;
        match tag {
            0 if bits == 0 => Some(ShiftOp::Id),
            1 if hi == 0 => Some(ShiftOp::Sll(arg)),
            2 if hi == 0 => Some(ShiftOp::Srl(arg)),
            3 if hi == 0 => Some(ShiftOp::Sar(arg)),
            4 if hi == 0 => Some(ShiftOp::Rotr32(arg)),
            5 if hi == 0 => Some(ShiftOp::Rotr64(arg)),
            6 if hi == 0 => Some(ShiftOp::Sll32(arg)),
            7 if hi == 0 => Some(ShiftOp::Srl32(arg)),
            8 if hi < 8 => Some(ShiftOp::LaneRot32 {
                src_hi: (hi & 1) != 0,
                dst_hi: (hi & 2) != 0,
                rotr: arg,
                sll1: (hi & 4) != 0,
            }),
            _ => None,
        }
    }

    /// Encode this shift operation into the 2-byte `(tag, arg)` format emitted by Lean
    /// `PanZk.Zkvm.WordCompile.ShiftOp.encodeTag`. Returns `None` for `LaneRot32`.
    #[inline]
    pub const fn encode_lean_tag(self) -> Option<(u8, u8)> {
        match self {
            ShiftOp::Id => Some((0, 0)),
            ShiftOp::Sll(s) => Some((1, s)),
            ShiftOp::Srl(s) => Some((2, s)),
            ShiftOp::Sar(s) => Some((3, s)),
            ShiftOp::Rotr32(s) => Some((4, s)),
            ShiftOp::Rotr64(s) => Some((5, s)),
            ShiftOp::Sll32(s) => Some((6, s)),
            ShiftOp::Srl32(s) => Some((7, s)),
            ShiftOp::LaneRot32 { .. } => None,
        }
    }

    /// Decode a 2-byte `(tag, arg)` shift operation matching Lean
    /// `PanZk.Zkvm.WordCompile.ShiftOp.decodeTag` (rejecting nonzero `arg` for `Id` and tags >= 8).
    #[inline]
    pub const fn decode_lean_tag(tag: u8, arg: u8) -> Option<Self> {
        match tag {
            0 => if arg == 0 { Some(ShiftOp::Id) } else { None },
            1 => Some(ShiftOp::Sll(arg)),
            2 => Some(ShiftOp::Srl(arg)),
            3 => Some(ShiftOp::Sar(arg)),
            4 => Some(ShiftOp::Rotr32(arg)),
            5 => Some(ShiftOp::Rotr64(arg)),
            6 => Some(ShiftOp::Sll32(arg)),
            7 => Some(ShiftOp::Srl32(arg)),
            _ => None,
        }
    }

    /// Apply this shift operation to a 64-bit word.
    #[inline]
    pub fn apply(self, x: u64) -> u64 {
        match self {
            ShiftOp::Id => x,
            ShiftOp::Sll(s) => if s >= 64 { 0 } else { x << s },
            ShiftOp::Srl(s) => if s >= 64 { 0 } else { x >> s },
            ShiftOp::Sar(s) => ((x as i64) >> s.min(63)) as u64,
            ShiftOp::Rotr32(s) => {
                let r = (s & 31) as u32;
                let lo = (x as u32).rotate_right(r) as u64;
                let hi = ((x >> 32) as u32).rotate_right(r) as u64;
                lo | (hi << 32)
            }
            ShiftOp::Rotr64(s) => x.rotate_right((s & 63) as u32),
            ShiftOp::Sll32(s) => {
                if s >= 32 {
                    return 0;
                }
                let lo = ((x as u32) << s) as u64;
                let hi = (((x >> 32) as u32) << s) as u64;
                lo | (hi << 32)
            }
            ShiftOp::Srl32(s) => {
                if s >= 32 {
                    return 0;
                }
                let lo = ((x as u32) >> s) as u64;
                let hi = (((x >> 32) as u32) >> s) as u64;
                lo | (hi << 32)
            }
            ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1 } => {
                let mut lane = if src_hi { (x >> 32) as u32 } else { x as u32 };
                lane = lane.rotate_right((rotr & 31) as u32);
                if sll1 {
                    lane <<= 1;
                }
                if dst_hi { (lane as u64) << 32 } else { lane as u64 }
            }
        }
    }

    /// Source bit index `in 0..64` supplying destination bit `dst_bit in 0..64`, or `None` if zero.
    #[inline]
    pub fn src_bit(self, dst_bit: usize) -> Option<usize> {
        debug_assert!(dst_bit < 64);
        match self {
            ShiftOp::Id => Some(dst_bit),
            ShiftOp::Sll(s) => {
                let s = s as usize;
                (dst_bit >= s).then(|| dst_bit.wrapping_sub(s))
            }
            ShiftOp::Srl(s) => {
                let s = s as usize;
                (dst_bit + s < 64).then(|| dst_bit.wrapping_add(s))
            }
            ShiftOp::Sar(s) => {
                let s = (s.min(63)) as usize;
                Some((dst_bit + s).min(63))
            }
            ShiftOp::Rotr32(s) => {
                let half = dst_bit & 32;
                Some(half + (((dst_bit & 31) + (s as usize & 31)) & 31))
            }
            ShiftOp::Rotr64(s) => Some((dst_bit + (s as usize & 63)) & 63),
            ShiftOp::Sll32(s) => {
                let s = s as usize;
                let lane_bit = dst_bit & 31;
                (lane_bit >= s).then(|| (dst_bit & 32) + lane_bit - s)
            }
            ShiftOp::Srl32(s) => {
                let s = s as usize;
                let lane_bit = dst_bit & 31;
                (lane_bit + s < 32).then(|| (dst_bit & 32) + lane_bit + s)
            }
            ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1 } => {
                if (dst_bit >= 32) != dst_hi {
                    return None;
                }
                let mut lane_bit = dst_bit & 31;
                if sll1 {
                    if lane_bit == 0 {
                        return None;
                    }
                    lane_bit -= 1;
                }
                let src_lane_bit = (lane_bit + (rotr as usize & 31)) & 31;
                Some(src_lane_bit + if src_hi { 32 } else { 0 })
            }
        }
    }
}

/// Compact 8-byte CSR term pairing a 32-bit word index with a packed [`ShiftOp`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PackedWordTerm {
    pub word_idx: u32,
    pub op: u32,
}

const _: () = assert!(core::mem::size_of::<PackedWordTerm>() == 8);

impl PackedWordTerm {
    #[inline]
    pub const fn new(word_idx: u32, op: ShiftOp) -> Self {
        Self { word_idx, op: op.pack() }
    }

    #[inline]
    pub const fn from_raw(word_idx: u32, op: u32) -> Option<Self> {
        match ShiftOp::unpack(op) {
            Some(_) => Some(Self { word_idx, op }),
            None => None,
        }
    }

    #[inline]
    pub const fn word_index(self) -> usize {
        self.word_idx as usize
    }

    #[inline]
    pub fn shift_op(self) -> ShiftOp {
        ShiftOp::unpack(self.op).expect("PackedWordTerm holds canonical ShiftOp")
    }

    #[inline]
    pub const fn to_le_bytes(self) -> [u8; 8] {
        let w = self.word_idx.to_le_bytes();
        let o = self.op.to_le_bytes();
        [w[0], w[1], w[2], w[3], o[0], o[1], o[2], o[3]]
    }

    #[inline]
    pub const fn from_le_bytes(bytes: [u8; 8]) -> Option<Self> {
        let word_idx = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        let op = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
        Self::from_raw(word_idx, op)
    }
}

/// XOR linear combination of shifted 64-bit witness words plus a 64-bit constant.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WordLin {
    pub terms: Vec<(usize, ShiftOp)>,
    pub constant: u64,
}

impl WordLin {
    pub fn zero() -> Self {
        Self { terms: Vec::new(), constant: 0 }
    }

    pub fn from_const(constant: u64) -> Self {
        Self { terms: Vec::new(), constant }
    }

    pub fn word(idx: usize) -> Self {
        Self { terms: vec![(idx, ShiftOp::Id)], constant: 0 }
    }

    pub fn shifted(idx: usize, op: ShiftOp) -> Self {
        Self { terms: vec![(idx, op)], constant: 0 }
    }

    /// XOR another `WordLin` into `self` and cancel duplicate `(word, op)` pairs in `GF(2)`.
    pub fn xor_with(&self, other: &Self) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        terms.extend_from_slice(&self.terms);
        terms.extend_from_slice(&other.terms);
        terms.sort_unstable();
        let mut compact = Vec::with_capacity(terms.len());
        let mut i = 0;
        while i < terms.len() {
            if i + 1 < terms.len() && terms[i] == terms[i + 1] {
                i += 2;
            } else {
                compact.push(terms[i]);
                i += 1;
            }
        }
        Self { terms: compact, constant: self.constant ^ other.constant }
    }

    /// Evaluate on a slice of witness 64-bit words.
    pub fn eval(&self, words: &[u64]) -> u64 {
        let mut acc = self.constant;
        for &(w, op) in &self.terms {
            acc ^= op.apply(words[w]);
        }
        acc
    }

    /// Apply a 32-bit parallel right rotation `Rotr32(r)` to a linear form built from 32-bit
    /// lane operations (`Id`, `Rotr32`, `LaneRot32 { sll1: false, .. }`).
    fn apply_rotr32(&self, r: u8) -> Self {
        let r = r & 31;
        let mut out = WordLin { terms: Vec::with_capacity(self.terms.len()), constant: ShiftOp::Rotr32(r).apply(self.constant) };
        for &(w, op) in &self.terms {
            let next = match op {
                ShiftOp::Id => ShiftOp::Rotr32(r),
                ShiftOp::Rotr32(k) => ShiftOp::Rotr32((k + r) & 31),
                ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1: false } => {
                    ShiftOp::LaneRot32 { src_hi, dst_hi, rotr: (rotr + r) & 31, sll1: false }
                }
                other => panic!("unsupported shift composition Rotr32({r}) o {other:?}"),
            };
            out.terms.push((w, next));
        }
        out.xor_with(&WordLin::zero())
    }

    /// Apply `Sll32(1)` to a linear form built from 32-bit lane operations (`Id`, `Rotr32`, `LaneRot32`).
    fn apply_sll32_one(&self) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len() * 2);
        for &(w, op) in &self.terms {
            match op {
                ShiftOp::Id => terms.push((w, ShiftOp::Sll32(1))),
                ShiftOp::Rotr32(k) => {
                    terms.push((w, ShiftOp::LaneRot32 { src_hi: false, dst_hi: false, rotr: k, sll1: true }));
                    terms.push((w, ShiftOp::LaneRot32 { src_hi: true, dst_hi: true, rotr: k, sll1: true }));
                }
                ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1: false } => {
                    terms.push((w, ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1: true }));
                }
                other => panic!("unsupported shift composition Sll32(1) o {other:?}"),
            }
        }
        WordLin { terms, constant: ShiftOp::Sll32(1).apply(self.constant) }.xor_with(&WordLin::zero())
    }

    /// Extract one 32-bit lane (`from_hi`) and place it into destination lane (`to_hi`).
    fn lane_move(&self, from_hi: bool, to_hi: bool) -> Self {
        let lane_const = if from_hi { (self.constant >> 32) as u32 } else { self.constant as u32 };
        let constant = if to_hi { (lane_const as u64) << 32 } else { lane_const as u64 };
        let mut terms = Vec::with_capacity(self.terms.len());
        for &(w, op) in &self.terms {
            match op {
                ShiftOp::Id => terms.push((w, ShiftOp::LaneRot32 { src_hi: from_hi, dst_hi: to_hi, rotr: 0, sll1: false })),
                ShiftOp::Rotr32(k) => terms.push((w, ShiftOp::LaneRot32 { src_hi: from_hi, dst_hi: to_hi, rotr: k, sll1: false })),
                ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1: false } => {
                    if dst_hi == from_hi {
                        terms.push((w, ShiftOp::LaneRot32 { src_hi, dst_hi: to_hi, rotr, sll1: false }));
                    }
                }
                other => panic!("unsupported lane_move on {other:?}"),
            }
        }
        WordLin { terms, constant }.xor_with(&WordLin::zero())
    }
}

/// One 64-bit word row enforcing `(a(w) & b(w)) ^ c(w) == 0` across all 64 bits simultaneously.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitAndEntry {
    pub a: WordLin,
    pub b: WordLin,
    pub c: WordLin,
}

/// Ergonomic alias for [`BitAndEntry`].
pub type WordEntry = BitAndEntry;

impl BitAndEntry {
    /// Check `(a(w) & b(w)) ^ c(w) == 0` on `words`.
    pub fn holds(&self, words: &[u64]) -> bool {
        (self.a.eval(words) & self.b.eval(words)) ^ self.c.eval(words) == 0
    }
}

/// Reference kind inside a [`UniformWordBlock`] template (matches Lean `Dsig.Compiler.SlabCircuit.BlockRef`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WordBlockRef {
    /// Witness word `off + r * stride` in instance `r in 0..count`.
    Affine { off: usize, stride: usize },
    /// Instance constant `(idx_base + r) as u64` in instance `r in 0..count`.
    Index,
}

/// Compact template of a repeated `UniformRowBlock` inside [`WordSystem`].
///
/// Represents `count` instances (`r in 0..count`) of `template_rows()` AND rows (`t in 0..T`),
/// where each template term `(code, op)` names `refs[code]`:
/// * `WordBlockRef::Affine { off, stride }` resolves to witness word `off + r * stride`;
/// * `WordBlockRef::Index` XORs `op.apply((idx_base + r) as u64)` into that row-side's constant.
///
/// Inside [`WordAndZkCo`] / [`WordAndCo`], each non-empty block occupies a disjoint power-of-two
/// aligned sub-cube `[row_base, row_base + 2^(tpl_vars + inst_vars))` where instance `r`, template
/// row `t` sits at `row_base | (r << tpl_vars) | t`. That rank-1 separation lets the verifier
/// evaluate `i_dot`, `const_sum`, and `eval_step_weight` over the compact template in time
/// sublinear in `count`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniformWordBlock {
    pub count: usize,
    pub idx_base: usize,
    pub refs: Vec<WordBlockRef>,
    /// Compact CSR over template rows (`T = consts.len()`): `word_idx` stores the `code` into `refs`.
    pub terms: Vec<PackedWordTerm>,
    pub row_offs: Vec<u32>,
    pub consts: Vec<[u64; 3]>,
}

impl UniformWordBlock {
    /// Create an empty template block with `count` instances, index base `idx_base`, and `refs`.
    pub fn new(count: usize, idx_base: usize, refs: Vec<WordBlockRef>) -> Self {
        Self { count, idx_base, refs, terms: Vec::new(), row_offs: vec![0], consts: Vec::new() }
    }

    /// Append one template `(A & B) ^ C == 0` row whose term indices are codes into `self.refs`.
    pub fn push_lin(&mut self, a: &WordLin, b: &WordLin, c: &WordLin) {
        if self.row_offs.is_empty() {
            self.row_offs.push(0);
        }
        for lin in [a, b, c] {
            for &(code, op) in &lin.terms {
                let c32 = u32::try_from(code).expect("template code fits u32");
                self.terms.push(PackedWordTerm::new(c32, op));
            }
            let off = u32::try_from(self.terms.len()).expect("template term count fits u32");
            self.row_offs.push(off);
        }
        self.consts.push([a.constant, b.constant, c.constant]);
    }

    /// Number of template AND rows `T`.
    #[inline]
    pub fn template_rows(&self) -> usize {
        self.consts.len()
    }

    /// Total logical AND rows `count * template_rows()`.
    #[inline]
    pub fn total_rows(&self) -> usize {
        self.count.saturating_mul(self.consts.len())
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.count == 0 || self.consts.is_empty()
    }

    #[inline]
    pub fn tpl_vars(&self) -> usize {
        self.consts.len().max(1).next_power_of_two().trailing_zeros() as usize
    }

    #[inline]
    pub fn inst_vars(&self) -> usize {
        self.count.max(1).next_power_of_two().trailing_zeros() as usize
    }

    #[inline]
    pub fn row_terms(&self, t: usize, side: usize) -> &[PackedWordTerm] {
        debug_assert!(t < self.consts.len() && side < 3);
        let idx = t.wrapping_mul(3).wrapping_add(side);
        let lo = self.row_offs[idx] as usize;
        let hi = self.row_offs[idx.wrapping_add(1)] as usize;
        &self.terms[lo..hi]
    }

    /// Evaluate `(A, B, C)` for instance `r in 0..count`, template row `t in 0..template_rows()`.
    #[inline]
    pub fn eval_instance_row(&self, r: usize, t: usize, words: &[u64]) -> [u64; 3] {
        debug_assert!(r < self.count && t < self.consts.len());
        let mut acc = self.consts[t];
        let idx_val = (self.idx_base as u64).wrapping_add(r as u64);
        let base = t.wrapping_mul(3);
        for side in 0..3 {
            let lo = self.row_offs[base.wrapping_add(side)] as usize;
            let hi = self.row_offs[base.wrapping_add(side).wrapping_add(1)] as usize;
            let mut v = acc[side];
            for &term in &self.terms[lo..hi] {
                let op = term.shift_op();
                match self.refs[term.word_idx as usize] {
                    WordBlockRef::Affine { off, stride } => {
                        v ^= op.apply(words[off + r * stride]);
                    }
                    WordBlockRef::Index => {
                        v ^= op.apply(idx_val);
                    }
                }
            }
            acc[side] = v;
        }
        acc
    }

    /// Validate CSR invariants, template code bounds, and affine instance word bounds.
    pub fn validate(&self, word_count: usize) -> Result<(), WordOpsError> {
        let expected_offs =
            self.consts.len().checked_mul(3).and_then(|v| v.checked_add(1)).ok_or(WordOpsError::Segment)?;
        if self.row_offs.len() != expected_offs || self.row_offs[0] != 0 {
            return Err(WordOpsError::Segment);
        }
        let mut prev = 0u32;
        for &off in &self.row_offs[1..] {
            if off < prev {
                return Err(WordOpsError::Segment);
            }
            prev = off;
        }
        if prev as usize != self.terms.len() {
            return Err(WordOpsError::Segment);
        }
        if self.count.checked_mul(self.consts.len()).is_none() {
            return Err(WordOpsError::Segment);
        }
        if let Some(last_r) = self.count.checked_sub(1) {
            for &rf in &self.refs {
                if let WordBlockRef::Affine { off, stride } = rf {
                    let last_w = last_r.checked_mul(stride).and_then(|s| s.checked_add(off));
                    if last_w.is_none_or(|w| w >= word_count) {
                        return Err(WordOpsError::Segment);
                    }
                }
            }
        }
        for &term in &self.terms {
            if ShiftOp::unpack(term.op).is_none() || (term.word_idx as usize) >= self.refs.len() {
                return Err(WordOpsError::Segment);
            }
        }
        Ok(())
    }
}

/// Flat contiguous CSR collection of 64-bit word `(A & B) ^ C == 0` rows over `word_count`
/// committed 64-bit words, optionally paired with compact [`UniformWordBlock`] templates.
///
/// For flat row `i in 0..flat_num_rows()` and side `s in 0..3` (`0 = A, 1 = B, 2 = C`):
/// * terms live contiguously at `terms[row_offs[3 * i + s] as usize .. row_offs[3 * i + s + 1] as usize]`,
/// * the 64-bit constant lives at `consts[i][s]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordSystem {
    pub word_count: usize,
    pub terms: Vec<PackedWordTerm>,
    pub row_offs: Vec<u32>,
    pub consts: Vec<[u64; 3]>,
    pub blocks: Vec<UniformWordBlock>,
}

/// Composes already-loaded Lean-emitted flat [`WordSystem`] sub-gadgets into a single flat
/// [`WordSystem`] by remapping each sub-gadget's local word indices (`0..gadget.word_count`) to
/// global trace word indices.
///
/// Cannot construct ad-hoc rows or alter shift operations/constants: every row emitted by
/// [`Self::embed`] is an exact word-index-remapped copy of a row from a validated input gadget.
#[derive(Clone, Debug)]
pub struct WordSystemComposer {
    word_count: usize,
    terms: Vec<PackedWordTerm>,
    row_offs: Vec<u32>,
    consts: Vec<[u64; 3]>,
}

impl Default for WordSystemComposer {
    fn default() -> Self {
        Self::empty()
    }
}

impl WordSystemComposer {
    /// Start an empty composition with `0` allocated trace words and `0` embedded rows.
    pub fn empty() -> Self {
        Self { word_count: 0, terms: Vec::new(), row_offs: vec![0], consts: Vec::new() }
    }

    /// Number of trace words allocated so far.
    #[inline]
    pub fn word_count(&self) -> usize {
        self.word_count
    }

    /// Allocate one fresh 64-bit trace word and return its global index.
    #[inline]
    pub fn alloc_word(&mut self) -> usize {
        let id = self.word_count;
        self.word_count = self.word_count.checked_add(1).expect("word_count overflow");
        id
    }

    /// Allocate `N` fresh contiguous 64-bit trace words and return their global indices.
    #[inline]
    pub fn alloc_words<const N: usize>(&mut self) -> [usize; N] {
        core::array::from_fn(|_| self.alloc_word())
    }

    /// Allocate `n` fresh contiguous 64-bit trace words and return their global indices.
    pub fn alloc_vec(&mut self, n: usize) -> Vec<usize> {
        let base = self.word_count;
        self.word_count = self.word_count.checked_add(n).expect("word_count overflow");
        (base..base + n).collect()
    }

    /// Embed all flat rows of a validated Lean-emitted [`WordSystem`] sub-gadget into the composed
    /// system, remapping local word `k in 0..gadget.word_count` to `word_map[k]`.
    pub fn embed(&mut self, gadget: &WordSystem, word_map: &[usize]) -> Result<(), WordOpsError> {
        if !gadget.blocks.is_empty() || word_map.len() != gadget.word_count {
            return Err(WordOpsError::Segment);
        }
        let mut mapped_u32 = Vec::with_capacity(word_map.len());
        for &w in word_map {
            if w >= self.word_count {
                return Err(WordOpsError::Segment);
            }
            mapped_u32.push(u32::try_from(w).map_err(|_| WordOpsError::Segment)?);
        }
        let n_rows = gadget.consts.len();
        self.terms.reserve(gadget.terms.len());
        self.row_offs.reserve(n_rows.checked_mul(3).ok_or(WordOpsError::Segment)?);
        self.consts.reserve(n_rows);
        for r in 0..n_rows {
            for side in 0..3 {
                for &term in gadget.row_terms(r, side) {
                    let local = term.word_idx as usize;
                    if local >= mapped_u32.len() || ShiftOp::unpack(term.op).is_none() {
                        return Err(WordOpsError::Segment);
                    }
                    self.terms.push(PackedWordTerm { word_idx: mapped_u32[local], op: term.op });
                }
                let next_off = u32::try_from(self.terms.len()).map_err(|_| WordOpsError::Segment)?;
                self.row_offs.push(next_off);
            }
            self.consts.push(gadget.consts[r]);
        }
        Ok(())
    }

    /// Finalize and validate the composed flat [`WordSystem`].
    pub fn finish(self) -> Result<WordSystem, WordOpsError> {
        let sys = WordSystem {
            word_count: self.word_count,
            terms: self.terms,
            row_offs: self.row_offs,
            consts: self.consts,
            blocks: Vec::new(),
        };
        sys.validate()?;
        Ok(sys)
    }
}

/// Packed parallel 32-bit addition witness helper: returns `(sum, carry_out)` for two pairs of
/// 32-bit integers packed into `a` and `b`.
pub fn add32_pair_witness(a: u64, b: u64) -> (u64, u64) {
    let a_lo = a as u32;
    let b_lo = b as u32;
    let a_hi = (a >> 32) as u32;
    let b_hi = (b >> 32) as u32;
    let sum_lo = a_lo.wrapping_add(b_lo);
    let sum_hi = a_hi.wrapping_add(b_hi);
    let sum = (sum_lo as u64) | ((sum_hi as u64) << 32);
    // Carry-in into each bit is `a ^ b ^ sum`; carry-out of bit `k` is majority `(a_k, b_k, c_in_k)`.
    let cin = a ^ b ^ sum;
    let cout = ((a ^ cin) & (b ^ cin)) ^ cin;
    (sum, cout)
}

/// Single-entry packed parallel 32-bit addition `sum = a +_32 b` with carry substituted as
/// `c_in = a ^ b ^ sum` (zero extra carry word, 1 `BitAndEntry` total).
fn add32_single_entry(a: &WordLin, b: &WordLin, sum_word: usize) -> BitAndEntry {
    let s = WordLin::word(sum_word);
    let a_xor_s = a.xor_with(&s);
    let b_xor_s = b.xor_with(&s);
    let cin = a.xor_with(b).xor_with(&s);
    BitAndEntry {
        a: b_xor_s.apply_sll32_one(),
        b: a_xor_s.apply_sll32_one(),
        c: cin.apply_sll32_one().xor_with(&cin),
    }
}

/// Word indices of a full RFC 8439 ChaCha20 block inside [`WordSystem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChaCha20Layout {
    /// Four 64-bit words holding the 256-bit key (little-endian 32-bit lane pairs).
    pub key: [usize; 4],
    /// Two 64-bit words holding `(counter, nonce[0])` and `(nonce[1], nonce[2])`.
    pub ctr_nonce: [usize; 2],
    /// Eight 64-bit words holding the 64-byte ChaCha20 keystream block.
    pub keystream: [usize; 8],
    /// Eight 64-bit words holding the 64-byte plaintext block.
    pub plaintext: [usize; 8],
    /// Eight 64-bit words holding the 64-byte ciphertext block (`keystream ^ plaintext`).
    pub ciphertext: [usize; 8],
    /// Intermediate round sum words (160 words).
    pub intermediates: Vec<usize>,
}

const CHACHA_CONST_0: u64 = 0x6170_7865u64 | (0x3320_646eu64 << 32);
const CHACHA_CONST_1: u64 = 0x7962_2d32u64 | (0x6b20_6574u64 << 32);

impl WordSystem {
    /// Create an empty flat CSR system over `word_count` committed 64-bit words.
    pub fn new(word_count: usize) -> Self {
        Self { word_count, terms: Vec::new(), row_offs: vec![0], consts: Vec::new(), blocks: Vec::new() }
    }

    /// Create an empty flat CSR system with preallocated row/term capacities.
    pub fn with_capacity(word_count: usize, rows: usize, terms: usize) -> Self {
        let mut row_offs = Vec::with_capacity(3 * rows + 1);
        row_offs.push(0);
        Self {
            word_count,
            terms: Vec::with_capacity(terms),
            row_offs,
            consts: Vec::with_capacity(rows),
            blocks: Vec::new(),
        }
    }

    /// Append a compact [`UniformWordBlock`] template without unrolling its instances.
    pub fn push_block(&mut self, block: UniformWordBlock) {
        self.blocks.push(block);
    }

    /// Construct a flat CSR system from any iterator of [`BitAndEntry`] / [`WordEntry`] builders.
    pub fn from_entries(word_count: usize, entries: impl IntoIterator<Item = BitAndEntry>) -> Self {
        let iter = entries.into_iter();
        let (lb, _) = iter.size_hint();
        let mut sys = Self::with_capacity(word_count, lb, lb.saturating_mul(6));
        for e in iter {
            sys.push(e);
        }
        sys
    }

    /// Append one `(A & B) ^ C == 0` row from [`WordLin`] forms into the flat CSR arrays.
    pub fn push_lin(&mut self, a: &WordLin, b: &WordLin, c: &WordLin) {
        if self.row_offs.is_empty() {
            self.row_offs.push(0);
        }
        for lin in [a, b, c] {
            for &(w, op) in &lin.terms {
                let w32 = u32::try_from(w).expect("word index fits u32");
                self.terms.push(PackedWordTerm::new(w32, op));
            }
            let off = u32::try_from(self.terms.len()).expect("term count fits u32");
            self.row_offs.push(off);
        }
        self.consts.push([a.constant, b.constant, c.constant]);
    }

    /// Append one [`BitAndEntry`] / [`WordEntry`] into the flat CSR arrays.
    pub fn push(&mut self, entry: BitAndEntry) {
        self.push_lin(&entry.a, &entry.b, &entry.c);
    }

    /// Number of flat CSR rows (excluding compact [`UniformWordBlock`] instances).
    #[inline]
    pub fn flat_num_rows(&self) -> usize {
        self.consts.len()
    }

    /// Total number of logical `(A & B) ^ C == 0` rows in the system (block instances + flat rows).
    #[inline]
    pub fn num_rows(&self) -> usize {
        if self.blocks.is_empty() {
            self.consts.len()
        } else {
            self.blocks.iter().map(UniformWordBlock::total_rows).sum::<usize>() + self.consts.len()
        }
    }

    /// Total number of packed shifted-word terms across all flat rows and sides.
    #[inline]
    pub fn num_terms(&self) -> usize {
        self.terms.len()
    }

    /// Slice of packed CSR terms for flat `(row, side)` where `side in 0..3` (`0 = A, 1 = B, 2 = C`).
    #[inline]
    pub fn row_terms(&self, row: usize, side: usize) -> &[PackedWordTerm] {
        debug_assert!(row < self.consts.len() && side < 3);
        let idx = row.wrapping_mul(3).wrapping_add(side);
        let lo = self.row_offs[idx] as usize;
        let hi = self.row_offs[idx.wrapping_add(1)] as usize;
        &self.terms[lo..hi]
    }

    /// Extract a single row `row` of this already-loaded flat [`WordSystem`] as a 1-row [`WordSystem`]
    /// over the same `word_count` (for single-row witness resolution without authoring new rows).
    pub fn slice_single_row(&self, row: usize) -> Self {
        assert!(self.blocks.is_empty(), "slice_single_row requires a flat WordSystem");
        assert!(row < self.consts.len(), "row index out of bounds");
        let ta = self.row_terms(row, 0);
        let tb = self.row_terms(row, 1);
        let tc = self.row_terms(row, 2);
        let mut terms = Vec::with_capacity(ta.len() + tb.len() + tc.len());
        terms.extend_from_slice(ta);
        let o1 = u32::try_from(terms.len()).expect("row term count fits u32");
        terms.extend_from_slice(tb);
        let o2 = u32::try_from(terms.len()).expect("row term count fits u32");
        terms.extend_from_slice(tc);
        let o3 = u32::try_from(terms.len()).expect("row term count fits u32");
        Self {
            word_count: self.word_count,
            terms,
            row_offs: vec![0, o1, o2, o3],
            consts: vec![self.consts[row]],
            blocks: Vec::new(),
        }
    }

    /// Replicate this already-loaded single-instance [`WordSystem`] across `2^lane_vars` slots at
    /// power-of-two stride `1 << self.transparent_word_vars()` for [`WordAndZkCo`] while preserving
    /// the exact [`SimdWordAndCo`] bit layout.
    pub fn tile_lanes(&self, lane_vars: usize) -> Self {
        let stride = 1usize << self.transparent_word_vars();
        let num_slots = 1usize << lane_vars;
        self.repeat_with_stride(num_slots, stride)
    }

    /// The same rows with every [`UniformWordBlock`] expanded into flat rows, in Lean
    /// `allAndRows` order (block instances, then the flat rows), for coprocessors that take only
    /// flat systems such as [`SimdWordAndCo`].
    pub fn unrolled(&self) -> Self {
        if self.blocks.is_empty() {
            return self.clone();
        }
        let lin_of = |terms: &[PackedWordTerm], constant: u64, resolve: &dyn Fn(u32) -> Option<usize>, idx_val: u64| {
            let mut lin = WordLin::from_const(constant);
            for term in terms {
                let op = term.shift_op();
                match resolve(term.word_idx) {
                    Some(w) => lin.terms.push((w, op)),
                    None => lin.constant ^= op.apply(idx_val),
                }
            }
            lin
        };
        let mut out = Self::with_capacity(self.word_count, self.num_rows(), self.terms.len());
        for blk in &self.blocks {
            for r in 0..blk.count {
                let idx_val = (blk.idx_base as u64).wrapping_add(r as u64);
                let resolve = |code: u32| match blk.refs[code as usize] {
                    WordBlockRef::Affine { off, stride } => Some(off + r * stride),
                    WordBlockRef::Index => None,
                };
                for t in 0..blk.template_rows() {
                    let [a, b, c] =
                        core::array::from_fn(|s| lin_of(blk.row_terms(t, s), blk.consts[t][s], &resolve, idx_val));
                    out.push_lin(&a, &b, &c);
                }
            }
        }
        let resolve = |w: u32| Some(w as usize);
        for i in 0..self.consts.len() {
            let [a, b, c] = core::array::from_fn(|s| lin_of(self.row_terms(i, s), self.consts[i][s], &resolve, 0));
            out.push_lin(&a, &b, &c);
        }
        out
    }

    /// Replicate this already-loaded single-instance [`WordSystem`] across `instances` tightly
    /// packed copies at stride `self.word_count`.
    pub fn repeat_packed(&self, instances: usize) -> Self {
        self.repeat_with_stride(instances, self.word_count)
    }

    fn repeat_with_stride(&self, instances: usize, stride: usize) -> Self {
        assert!(self.blocks.is_empty(), "repeat_with_stride requires a flat WordSystem");
        assert!(stride >= self.word_count, "stride must be >= word_count");
        let total_words = instances.checked_mul(stride).expect("tiled word count fits usize");
        let m = self.consts.len();
        let mut out = Self::with_capacity(
            total_words,
            instances.checked_mul(m).expect("tiled rows fit usize"),
            instances.checked_mul(self.num_terms()).expect("tiled terms fit usize"),
        );
        for l in 0..instances {
            let off = u32::try_from(l.wrapping_mul(stride)).expect("instance offset fits u32");
            for r in 0..m {
                for side in 0..3 {
                    for &t in self.row_terms(r, side) {
                        out.terms.push(PackedWordTerm {
                            word_idx: t.word_idx.wrapping_add(off),
                            op: t.op,
                        });
                    }
                    let next_off = u32::try_from(out.terms.len()).expect("tiled term count fits u32");
                    out.row_offs.push(next_off);
                }
                out.consts.push(self.consts[r]);
            }
        }
        out
    }

    /// Validate CSR structural invariants, compact block templates, row layout, and term bounds.
    pub fn validate(&self) -> Result<(), WordOpsError> {
        let expected_offs = self.consts.len().checked_mul(3).and_then(|v| v.checked_add(1)).ok_or(WordOpsError::Segment)?;
        if self.row_offs.len() != expected_offs || self.row_offs[0] != 0 {
            return Err(WordOpsError::Segment);
        }
        let mut prev = 0u32;
        for &off in &self.row_offs[1..] {
            if off < prev {
                return Err(WordOpsError::Segment);
            }
            prev = off;
        }
        if prev as usize != self.terms.len() {
            return Err(WordOpsError::Segment);
        }
        for &term in &self.terms {
            if ShiftOp::unpack(term.op).is_none() || (term.word_idx as usize) >= self.word_count {
                return Err(WordOpsError::Segment);
            }
        }
        for blk in &self.blocks {
            blk.validate(self.word_count)?;
        }
        RowLayout::try_from_system(self)?;
        Ok(())
    }

    /// Canonical little-endian binary serialization (`b"WPRG"` magic + version `1`, zero ASCII).
    ///
    /// Layout:
    /// * `[0..4]`: `b"WPRG"`
    /// * `[4..8]`: version `1u32` (LE)
    /// * `[8..12]`: `word_count: u32` (LE)
    /// * `[12..16]`: `num_rows: u32` (LE)
    /// * `[16..20]`: `num_terms: u32` (LE)
    /// * `row_offs`: `(3 * num_rows + 1)` × `u32` (LE)
    /// * `consts`: `num_rows` × `[u64; 3]` (LE)
    /// * `terms`: `num_terms` × [`PackedWordTerm`] (`word_idx: u32` LE, `op: u32` LE)
    pub fn to_bytes(&self) -> Vec<u8> {
        assert!(self.blocks.is_empty(), "WPRG v1 codec requires a flat WordSystem without UniformWordBlock");
        let word_count = u32::try_from(self.word_count).expect("word_count fits u32");
        let num_rows = u32::try_from(self.consts.len()).expect("num_rows fits u32");
        let num_terms = u32::try_from(self.terms.len()).expect("num_terms fits u32");
        assert_eq!(self.row_offs.len(), 3 * self.consts.len() + 1, "valid CSR row_offs");
        let total = WPRG_HEADER_BYTES + self.row_offs.len() * 4 + self.consts.len() * 24 + self.terms.len() * 8;
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(WPRG_MAGIC);
        out.extend_from_slice(&WPRG_VERSION.to_le_bytes());
        out.extend_from_slice(&word_count.to_le_bytes());
        out.extend_from_slice(&num_rows.to_le_bytes());
        out.extend_from_slice(&num_terms.to_le_bytes());
        for &off in &self.row_offs {
            out.extend_from_slice(&off.to_le_bytes());
        }
        for &[ca, cb, cc] in &self.consts {
            out.extend_from_slice(&ca.to_le_bytes());
            out.extend_from_slice(&cb.to_le_bytes());
            out.extend_from_slice(&cc.to_le_bytes());
        }
        for &term in &self.terms {
            out.extend_from_slice(&term.to_le_bytes());
        }
        debug_assert_eq!(out.len(), total);
        out
    }

    /// Decode a canonical `b"WPRG"` v1 binary program, auto-detecting both the 20-byte CSR layout
    /// emitted by [`Self::to_bytes`] and the 36-byte Lean `PanZk.Zkvm.WordCompile` layout emitted
    /// by `encodeWordCircuitWprg` (when `numMulRows == 0`; circuits with explicit `IntMul64Row`s
    /// must be loaded via [`WordCircuitBundle::from_lean_wprg_bytes`] so multiplication constraints
    /// are never dropped).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WordOpsError> {
        if let Ok(sys) = Self::from_csr_wprg_bytes(bytes) {
            return Ok(sys);
        }
        Self::from_lean_wprg_bytes(bytes)
    }

    /// Decode a Lean-emitted 36-byte-header `b"WPRG"` v1 program containing only `WordAndRow`s
    /// (`numMulRows == 0`). Returns [`WordOpsError::Codec`] if `numMulRows > 0`.
    pub fn from_lean_wprg_bytes(bytes: &[u8]) -> Result<Self, WordOpsError> {
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(bytes)?;
        if !bundle.mul_rows.is_empty() {
            return Err(WordOpsError::Codec);
        }
        Ok(bundle.and_system)
    }

    /// Decode the 20-byte-header CSR `b"WPRG"` v1 binary program emitted by [`Self::to_bytes`]
    /// with strict length, offset, and term checks performed before allocating large buffers.
    pub fn from_csr_wprg_bytes(bytes: &[u8]) -> Result<Self, WordOpsError> {
        if bytes.len() < WPRG_HEADER_BYTES || &bytes[0..4] != WPRG_MAGIC {
            return Err(WordOpsError::Codec);
        }
        let read_u32 = |off: usize| u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
        let version = read_u32(4);
        if version != WPRG_VERSION {
            return Err(WordOpsError::Codec);
        }
        let word_count = read_u32(8) as usize;
        let num_rows = read_u32(12) as usize;
        let num_terms = read_u32(16) as usize;

        let offs_len = num_rows.checked_mul(3).and_then(|v| v.checked_add(1)).ok_or(WordOpsError::Codec)?;
        let offs_bytes = offs_len.checked_mul(4).ok_or(WordOpsError::Codec)?;
        let consts_bytes = num_rows.checked_mul(24).ok_or(WordOpsError::Codec)?;
        let terms_bytes = num_terms.checked_mul(8).ok_or(WordOpsError::Codec)?;
        let expected = WPRG_HEADER_BYTES
            .checked_add(offs_bytes)
            .and_then(|v| v.checked_add(consts_bytes))
            .and_then(|v| v.checked_add(terms_bytes))
            .ok_or(WordOpsError::Codec)?;
        if bytes.len() != expected {
            return Err(WordOpsError::Codec);
        }

        let mut cursor = WPRG_HEADER_BYTES;
        let mut row_offs = Vec::with_capacity(offs_len);
        let mut prev = 0u32;
        for idx in 0..offs_len {
            let v = u32::from_le_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
            cursor += 4;
            if (idx == 0 && v != 0) || v < prev || (v as usize) > num_terms {
                return Err(WordOpsError::Codec);
            }
            prev = v;
            row_offs.push(v);
        }
        if prev as usize != num_terms {
            return Err(WordOpsError::Codec);
        }

        let mut consts = Vec::with_capacity(num_rows);
        for _ in 0..num_rows {
            let ca = u64::from_le_bytes(bytes[cursor..cursor + 8].try_into().unwrap());
            let cb = u64::from_le_bytes(bytes[cursor + 8..cursor + 16].try_into().unwrap());
            let cc = u64::from_le_bytes(bytes[cursor + 16..cursor + 24].try_into().unwrap());
            cursor += 24;
            consts.push([ca, cb, cc]);
        }

        let mut terms = Vec::with_capacity(num_terms);
        for _ in 0..num_terms {
            let chunk: [u8; 8] = bytes[cursor..cursor + 8].try_into().unwrap();
            cursor += 8;
            let term = PackedWordTerm::from_le_bytes(chunk).ok_or(WordOpsError::Codec)?;
            if (term.word_idx as usize) >= word_count {
                return Err(WordOpsError::Codec);
            }
            terms.push(term);
        }
        debug_assert_eq!(cursor, bytes.len());
        Ok(Self { word_count, terms, row_offs, consts, blocks: Vec::new() })
    }

    /// Evaluate `(A_i(words), B_i(words), C_i(words))` for flat CSR row `i`.
    #[inline]
    pub fn eval_flat_row(&self, row: usize, words: &[u64]) -> [u64; 3] {
        let mut acc = self.consts[row];
        let base = row.wrapping_mul(3);
        for side in 0..3 {
            let lo = self.row_offs[base.wrapping_add(side)] as usize;
            let hi = self.row_offs[base.wrapping_add(side).wrapping_add(1)] as usize;
            let mut v = acc[side];
            for &term in &self.terms[lo..hi] {
                v ^= term.shift_op().apply(words[term.word_idx as usize]);
            }
            acc[side] = v;
        }
        acc
    }

    /// Evaluate `(A_i(words), B_i(words), C_i(words))` for logical row `i` (blocks in Lean
    /// `allAndRows` order, then flat rows).
    #[inline]
    pub fn eval_row(&self, mut row: usize, words: &[u64]) -> [u64; 3] {
        if self.blocks.is_empty() {
            return self.eval_flat_row(row, words);
        }
        for blk in &self.blocks {
            let total = blk.total_rows();
            if row < total {
                let t_rows = blk.template_rows();
                return blk.eval_instance_row(row / t_rows, row % t_rows, words);
            }
            row -= total;
        }
        self.eval_flat_row(row, words)
    }

    /// Evaluate all logical rows' `(A, B, C)` into caller-owned slices of length `>= self.num_rows()`.
    pub fn eval_into(&self, words: &[u64], out_a: &mut [u64], out_b: &mut [u64], out_c: &mut [u64]) {
        let m = self.num_rows();
        assert!(words.len() >= self.word_count, "witness slice shorter than word_count");
        assert!(out_a.len() >= m && out_b.len() >= m && out_c.len() >= m, "output buffers shorter than num_rows");
        let mut dst = 0usize;
        for blk in &self.blocks {
            let t_rows = blk.template_rows();
            for r in 0..blk.count {
                for t in 0..t_rows {
                    let [va, vb, vc] = blk.eval_instance_row(r, t, words);
                    out_a[dst] = va;
                    out_b[dst] = vb;
                    out_c[dst] = vc;
                    dst += 1;
                }
            }
        }
        for i in 0..self.consts.len() {
            let [va, vb, vc] = self.eval_flat_row(i, words);
            out_a[dst] = va;
            out_b[dst] = vb;
            out_c[dst] = vc;
            dst += 1;
        }
    }

    /// Evaluate up to 64 independent lanes (`num_lanes <= 64`) in a single contiguous CSR pass,
    /// amortizing CSR metadata reads across all `num_lanes` in registers.
    ///
    /// Lane `l in 0..num_lanes` reads witness words from `lane_words[l * lane_stride .. l * lane_stride + word_count]`
    /// and writes `(A_i, B_i, C_i)` to `out_{a,b,c}[l * num_rows + i]`.
    pub fn eval_lanes_64(
        &self,
        lane_words: &[u64],
        lane_stride: usize,
        num_lanes: usize,
        out_a: &mut [u64],
        out_b: &mut [u64],
        out_c: &mut [u64],
    ) {
        assert!(self.blocks.is_empty(), "eval_lanes_64 requires a flat WordSystem");
        let m = self.consts.len();
        assert!(num_lanes <= 64, "eval_lanes_64 accepts at most 64 lanes");
        assert!(lane_stride >= self.word_count, "lane_stride smaller than word_count");
        assert!(lane_words.len() >= num_lanes.wrapping_mul(lane_stride));
        let total = num_lanes.wrapping_mul(m);
        assert!(out_a.len() >= total && out_b.len() >= total && out_c.len() >= total);
        if num_lanes == 0 || m == 0 {
            return;
        }
        for i in 0..m {
            let [ca, cb, cc] = self.consts[i];
            let mut acc_a = [ca; 64];
            let mut acc_b = [cb; 64];
            let mut acc_c = [cc; 64];
            let base = i.wrapping_mul(3);

            let lo_a = self.row_offs[base] as usize;
            let hi_a = self.row_offs[base.wrapping_add(1)] as usize;
            for &term in &self.terms[lo_a..hi_a] {
                let w = term.word_idx as usize;
                let op = term.shift_op();
                for l in 0..num_lanes {
                    acc_a[l] ^= op.apply(lane_words[l.wrapping_mul(lane_stride).wrapping_add(w)]);
                }
            }

            let lo_b = hi_a;
            let hi_b = self.row_offs[base.wrapping_add(2)] as usize;
            for &term in &self.terms[lo_b..hi_b] {
                let w = term.word_idx as usize;
                let op = term.shift_op();
                for l in 0..num_lanes {
                    acc_b[l] ^= op.apply(lane_words[l.wrapping_mul(lane_stride).wrapping_add(w)]);
                }
            }

            let lo_c = hi_b;
            let hi_c = self.row_offs[base.wrapping_add(3)] as usize;
            for &term in &self.terms[lo_c..hi_c] {
                let w = term.word_idx as usize;
                let op = term.shift_op();
                for l in 0..num_lanes {
                    acc_c[l] ^= op.apply(lane_words[l.wrapping_mul(lane_stride).wrapping_add(w)]);
                }
            }

            for l in 0..num_lanes {
                let dst = l.wrapping_mul(m).wrapping_add(i);
                out_a[dst] = acc_a[l];
                out_b[dst] = acc_b[l];
                out_c[dst] = acc_c[l];
            }
        }
    }

    /// Evaluate a straight-line witness system in place: for each row `i` where `C` contains a unique
    /// `ShiftOp::Id` destination word `dst` strictly greater than every word referenced in `A`, `B`,
    /// and the rest of `C`, sets `words[dst] = (A & B) ^ C_rest`. Returns whether every row holds.
    pub fn eval_straight_line_into(&self, words: &mut [u64]) -> bool {
        assert!(self.blocks.is_empty(), "eval_straight_line_into requires a flat WordSystem");
        if words.len() < self.word_count {
            return false;
        }
        for i in 0..self.consts.len() {
            let ta = self.row_terms(i, 0);
            let tb = self.row_terms(i, 1);
            let tc = self.row_terms(i, 2);
            let mut max_ab = None::<u32>;
            for &t in ta.iter().chain(tb) {
                max_ab = Some(max_ab.map_or(t.word_idx, |m| m.max(t.word_idx)));
            }
            let mut dst: Option<u32> = None;
            let mut max_other_c = max_ab;
            for &t in tc {
                if t.op == ShiftOp::Id.pack() {
                    if let Some(prev) = dst {
                        if t.word_idx > prev {
                            max_other_c = Some(max_other_c.map_or(prev, |m| m.max(prev)));
                            dst = Some(t.word_idx);
                        } else {
                            max_other_c = Some(max_other_c.map_or(t.word_idx, |m| m.max(t.word_idx)));
                        }
                    } else {
                        dst = Some(t.word_idx);
                    }
                } else {
                    max_other_c = Some(max_other_c.map_or(t.word_idx, |m| m.max(t.word_idx)));
                }
            }
            if let Some(d) = dst
                && max_other_c.is_none_or(|m| d > m)
            {
                    let mut va = self.consts[i][0];
                    for &t in ta {
                        va ^= t.shift_op().apply(words[t.word_idx as usize]);
                    }
                    let mut vb = self.consts[i][1];
                    for &t in tb {
                        vb ^= t.shift_op().apply(words[t.word_idx as usize]);
                    }
                    let mut vc_rest = self.consts[i][2];
                    for &t in tc {
                        if t.word_idx != d || t.op != ShiftOp::Id.pack() {
                            vc_rest ^= t.shift_op().apply(words[t.word_idx as usize]);
                        }
                    }
                    words[d as usize] = (va & vb) ^ vc_rest;
            }
        }
        self.eval_check(words)
    }

    /// Check that every row `(A & B) ^ C == 0` holds on `words`.
    pub fn eval_check(&self, words: &[u64]) -> bool {
        if words.len() < self.word_count {
            return false;
        }
        for blk in &self.blocks {
            let t_rows = blk.template_rows();
            for r in 0..blk.count {
                for t in 0..t_rows {
                    let [va, vb, vc] = blk.eval_instance_row(r, t, words);
                    if (va & vb) ^ vc != 0 {
                        return false;
                    }
                }
            }
        }
        for i in 0..self.consts.len() {
            let [va, vb, vc] = self.eval_flat_row(i, words);
            if (va & vb) ^ vc != 0 {
                return false;
            }
        }
        true
    }

    /// Packed parallel 32-bit addition on 64-bit word pairs (`a +_32 b = sum`) with explicit
    /// carry-out word `carry`, in two `BitAndEntry` rows:
    /// 1. `((a ^ Sll32(1)(carry)) & (b ^ Sll32(1)(carry))) ^ Sll32(1)(carry) ^ carry == 0`
    /// 2. `a ^ b ^ Sll32(1)(carry) ^ sum == 0`.
    pub fn add32_pair(a: usize, b: usize, sum: usize, carry: usize) -> [BitAndEntry; 2] {
        let wa = WordLin::word(a);
        let wb = WordLin::word(b);
        let ws = WordLin::word(sum);
        let wc = WordLin::word(carry);
        let cin = WordLin::shifted(carry, ShiftOp::Sll32(1));
        let carry_entry = BitAndEntry {
            a: wa.xor_with(&cin),
            b: wb.xor_with(&cin),
            c: cin.xor_with(&wc),
        };
        let sum_entry = BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: wa.xor_with(&wb).xor_with(&cin).xor_with(&ws),
        };
        [carry_entry, sum_entry]
    }

    /// Full 64-byte RFC 8439 ChaCha20 block encryption system in **176** 64-bit word `BitAndEntry`
    /// rows (`160` round additions + `8` feed-forward additions + `8` plaintext XOR rows, `<= 180`),
    /// over `190` committed 64-bit words.
    pub fn chacha20_block_system() -> (WordSystem, ChaCha20Layout) {
        let mut next_word = 0usize;
        let mut alloc = || {
            let id = next_word;
            next_word += 1;
            id
        };

        let key = [alloc(), alloc(), alloc(), alloc()];
        let ctr_nonce = [alloc(), alloc()];
        let plaintext = core::array::from_fn(|_| alloc());
        let mut intermediates = Vec::with_capacity(160);
        let mut entries = Vec::with_capacity(176);

        let init: [WordLin; 8] = [
            WordLin::from_const(CHACHA_CONST_0),
            WordLin::from_const(CHACHA_CONST_1),
            WordLin::word(key[0]),
            WordLin::word(key[1]),
            WordLin::word(key[2]),
            WordLin::word(key[3]),
            WordLin::word(ctr_nonce[0]),
            WordLin::word(ctr_nonce[1]),
        ];

        let mut st = init.clone();
        let qr_pair = |a: &mut WordLin,
                       b: &mut WordLin,
                       c: &mut WordLin,
                       d: &mut WordLin,
                       alloc: &mut dyn FnMut() -> usize,
                       intermediates: &mut Vec<usize>,
                       entries: &mut Vec<BitAndEntry>| {
            let a1 = alloc();
            intermediates.push(a1);
            entries.push(add32_single_entry(a, b, a1));
            *a = WordLin::word(a1);
            *d = d.xor_with(a).apply_rotr32(16);

            let c1 = alloc();
            intermediates.push(c1);
            entries.push(add32_single_entry(c, d, c1));
            *c = WordLin::word(c1);
            *b = b.xor_with(c).apply_rotr32(20);

            let a2 = alloc();
            intermediates.push(a2);
            entries.push(add32_single_entry(a, b, a2));
            *a = WordLin::word(a2);
            *d = d.xor_with(a).apply_rotr32(24);

            let c2 = alloc();
            intermediates.push(c2);
            entries.push(add32_single_entry(c, d, c2));
            *c = WordLin::word(c2);
            *b = b.xor_with(c).apply_rotr32(25);
        };

        let rot_row_left1 = |x0: &WordLin, x1: &WordLin| -> (WordLin, WordLin) {
            (
                x0.lane_move(true, false).xor_with(&x1.lane_move(false, true)),
                x1.lane_move(true, false).xor_with(&x0.lane_move(false, true)),
            )
        };
        let rot_row_right1 = |x0: &WordLin, x1: &WordLin| -> (WordLin, WordLin) {
            (
                x1.lane_move(true, false).xor_with(&x0.lane_move(false, true)),
                x0.lane_move(true, false).xor_with(&x1.lane_move(false, true)),
            )
        };

        for _ in 0..10 {
            let [mut r00, mut r01, mut r10, mut r11, mut r20, mut r21, mut r30, mut r31] = st;
            qr_pair(&mut r00, &mut r10, &mut r20, &mut r30, &mut alloc, &mut intermediates, &mut entries);
            qr_pair(&mut r01, &mut r11, &mut r21, &mut r31, &mut alloc, &mut intermediates, &mut entries);

            let (mut d10, mut d11) = rot_row_left1(&r10, &r11);
            let (mut d20, mut d21) = (r21, r20);
            let (mut d30, mut d31) = rot_row_right1(&r30, &r31);

            qr_pair(&mut r00, &mut d10, &mut d20, &mut d30, &mut alloc, &mut intermediates, &mut entries);
            qr_pair(&mut r01, &mut d11, &mut d21, &mut d31, &mut alloc, &mut intermediates, &mut entries);

            let (u10, u11) = rot_row_right1(&d10, &d11);
            let (u20, u21) = (d21, d20);
            let (u30, u31) = rot_row_left1(&d30, &d31);
            st = [r00, r01, u10, u11, u20, u21, u30, u31];
        }

        let keystream: [usize; 8] = core::array::from_fn(|i| {
            let ks_w = alloc();
            entries.push(add32_single_entry(&st[i], &init[i], ks_w));
            ks_w
        });

        let ciphertext: [usize; 8] = core::array::from_fn(|i| {
            let ct_w = alloc();
            entries.push(BitAndEntry {
                a: WordLin::zero(),
                b: WordLin::zero(),
                c: WordLin::word(keystream[i]).xor_with(&WordLin::word(plaintext[i])).xor_with(&WordLin::word(ct_w)),
            });
            ct_w
        });

        let sys = WordSystem::from_entries(next_word, entries);
        let layout = ChaCha20Layout { key, ctr_nonce, keystream, plaintext, ciphertext, intermediates };
        (sys, layout)
    }

    /// Number of word index variables for [`WordAndZkCo`] (`>= 6`, so each of the 4 blinding
    /// quadrants holds `>= 1024` uniform random bits).
    pub fn word_vars(&self) -> usize {
        self.word_count.max(1 << MIN_WORD_VARS).next_power_of_two().trailing_zeros() as usize
    }

    /// Number of row index variables for [`WordAndZkCo`] (`>= 4`).
    pub fn row_vars(&self) -> usize {
        RowLayout::from_system(self).row_vars_zk()
    }

    /// Total segment bit variables for [`WordAndZkCo`] (`6` bit + `word_vars` + `1` blinding half).
    pub fn segment_vars(&self) -> usize {
        BIT_VARS + self.word_vars() + 1
    }

    /// Number of word index variables for transparent [`WordAndCo`] / [`SimdWordAndCo`] (`>= 0`).
    pub fn transparent_word_vars(&self) -> usize {
        self.word_count.max(1).next_power_of_two().trailing_zeros() as usize
    }

    /// Number of row index variables for transparent [`WordAndCo`] / [`SimdWordAndCo`] (`>= 0`).
    pub fn transparent_row_vars(&self) -> usize {
        RowLayout::from_system(self).row_vars_transparent()
    }

    /// Total segment bit variables for transparent [`WordAndCo`] (`6 + transparent_word_vars`,
    /// no blinding half).
    pub fn transparent_segment_vars(&self) -> usize {
        BIT_VARS + self.transparent_word_vars()
    }

    /// Total segment bit variables for transparent [`SimdWordAndCo`]
    /// (`6 + transparent_word_vars + lane_vars`).
    pub fn simd_segment_vars(&self, lane_vars: usize) -> usize {
        BIT_VARS + self.transparent_word_vars() + lane_vars
    }

    fn digest(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        if self.blocks.is_empty() {
            let buf = self.to_bytes();
            dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
            return out;
        }
        let mut buf = Vec::new();
        buf.extend_from_slice(b"WPRB");
        buf.extend_from_slice(&1u32.to_le_bytes());
        buf.extend_from_slice(&(self.word_count as u64).to_le_bytes());
        buf.extend_from_slice(&(self.consts.len() as u64).to_le_bytes());
        buf.extend_from_slice(&(self.terms.len() as u64).to_le_bytes());
        for &off in &self.row_offs {
            buf.extend_from_slice(&off.to_le_bytes());
        }
        for &[ca, cb, cc] in &self.consts {
            buf.extend_from_slice(&ca.to_le_bytes());
            buf.extend_from_slice(&cb.to_le_bytes());
            buf.extend_from_slice(&cc.to_le_bytes());
        }
        for &term in &self.terms {
            buf.extend_from_slice(&term.to_le_bytes());
        }
        buf.extend_from_slice(&(self.blocks.len() as u64).to_le_bytes());
        for blk in &self.blocks {
            buf.extend_from_slice(&(blk.count as u64).to_le_bytes());
            buf.extend_from_slice(&(blk.idx_base as u64).to_le_bytes());
            buf.extend_from_slice(&(blk.refs.len() as u64).to_le_bytes());
            for &rf in &blk.refs {
                match rf {
                    WordBlockRef::Affine { off, stride } => {
                        buf.push(0);
                        buf.extend_from_slice(&(off as u64).to_le_bytes());
                        buf.extend_from_slice(&(stride as u64).to_le_bytes());
                    }
                    WordBlockRef::Index => buf.push(1),
                }
            }
            buf.extend_from_slice(&(blk.consts.len() as u64).to_le_bytes());
            buf.extend_from_slice(&(blk.terms.len() as u64).to_le_bytes());
            for &off in &blk.row_offs {
                buf.extend_from_slice(&off.to_le_bytes());
            }
            for &[ca, cb, cc] in &blk.consts {
                buf.extend_from_slice(&ca.to_le_bytes());
                buf.extend_from_slice(&cb.to_le_bytes());
                buf.extend_from_slice(&cc.to_le_bytes());
            }
            for &term in &blk.terms {
                buf.extend_from_slice(&term.to_le_bytes());
            }
        }
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    }
}

/// One 64×64 → 128-bit unsigned integer multiplication constraint matching Lean
/// `PanZk.Zkvm.WordCompile.IntMul64Row`:
/// `lhs(w) * rhs(w) == lo(w) + 2^64 * hi(w)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMul64Row {
    pub lhs: WordLin,
    pub rhs: WordLin,
    pub lo: WordLin,
    pub hi: WordLin,
}

impl IntMul64Row {
    /// Evaluate `(lhs, rhs, lo, hi)` on a witness slice of 64-bit words.
    pub fn eval(&self, words: &[u64]) -> (u64, u64, u64, u64) {
        (self.lhs.eval(words), self.rhs.eval(words), self.lo.eval(words), self.hi.eval(words))
    }

    /// Check `lhs(w) * rhs(w) == lo(w) + 2^64 * hi(w)` over the unsigned integers.
    pub fn holds(&self, words: &[u64]) -> bool {
        let (lhs, rhs, lo, hi) = self.eval(words);
        (lhs as u128).wrapping_mul(rhs as u128) == (lo as u128) | ((hi as u128) << 64)
    }

    /// Build the corresponding [`crate::intmul::IntMulInstance`] preserving the exact witness
    /// `(lhs, rhs, lo, hi)` values (so forged `lo`/`hi` are faithfully exposed to `IntMulCo`/`IntMulZkCo`).
    pub fn to_intmul_instance(&self, words: &[u64]) -> crate::intmul::IntMulInstance {
        let (lhs, rhs, lo, hi) = self.eval(words);
        let prod = (lo as u128) | ((hi as u128) << 64);
        crate::intmul::IntMulInstance::from_u64_parts(lhs, rhs, prod)
    }
}

/// Full Lean-emitted `WPRG` v1 word circuit matching `PanZk.Zkvm.WordCompile.WordCircuit`.
///
/// Decodes and encodes the exact 36-byte header, constants-then-offsets CSR layout, 6-byte
/// `(u32 wordIdx, u8 opTag, u8 shiftArg)` terms, and both `WordAndRow`s (`and_system`) and
/// explicit 64×64 → 128 `IntMul64Row`s (`mul_rows`) bit-for-bit identically to
/// `PanZk.Zkvm.WordCompile.encodeWordCircuitWprg` / `decodeWordCircuitWprg`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordCircuitBundle {
    pub input_words: usize,
    pub output_offset: usize,
    pub output_words: usize,
    pub and_system: WordSystem,
    pub mul_rows: Vec<IntMul64Row>,
}

/// Lowered representation of a [`WordCircuitBundle`] ready to run on [`crate::slab::SlabProver`]
/// or [`crate::zk::ZkSlabProver`] by combining [`WordAndCo`]/[`WordAndZkCo`],
/// [`crate::intmul::IntMulCo`]/[`crate::intmul::IntMulZkCo`], and [`crate::wiring::Wiring`]/[`crate::wiring::WiringZk`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoweredWordMulCircuit {
    pub base_word_count: usize,
    pub and_system: WordSystem,
    /// For each `IntMul64Row`, the 4 word indices `[lhs, rhs, lo, hi]` in `and_system`.
    pub mul_word_slots: Vec<[usize; 4]>,
    /// Linear forms used to materialize any appended projection words beyond `base_word_count`.
    projected_lins: Vec<WordLin>,
}

impl LoweredWordMulCircuit {
    /// Extend a `base_word_count`-word witness with any materialized projection words needed by
    /// non-trivial `IntMul64Row` linear operands.
    pub fn extend_witness(&self, base_words: &[u64]) -> Vec<u64> {
        assert_eq!(base_words.len(), self.base_word_count, "base witness length mismatch");
        let mut out = Vec::with_capacity(self.and_system.word_count);
        out.extend_from_slice(base_words);
        for lin in &self.projected_lins {
            out.push(lin.eval(base_words));
        }
        debug_assert_eq!(out.len(), self.and_system.word_count);
        out
    }

    /// Build `batch_count` (power-of-two `>= mul_word_slots.len()`) [`crate::intmul::IntMulInstance`]
    /// entries from `ext_words` (padding unused slots with `0 * 0 = 0`).
    pub fn mul_instances(&self, ext_words: &[u64], batch_count: usize) -> Vec<crate::intmul::IntMulInstance> {
        assert!(batch_count >= self.mul_word_slots.len() && batch_count.is_power_of_two());
        let mut out = Vec::with_capacity(batch_count);
        for &[w_lhs, w_rhs, w_lo, w_hi] in &self.mul_word_slots {
            let prod = (ext_words[w_lo] as u128) | ((ext_words[w_hi] as u128) << 64);
            out.push(crate::intmul::IntMulInstance::from_u64_parts(ext_words[w_lhs], ext_words[w_rhs], prod));
        }
        while out.len() < batch_count {
            out.push(crate::intmul::IntMulInstance::from_u64(0, 0));
        }
        out
    }

    /// Build the [`crate::wiring::Wiring`] gluing every `IntMul64Row`'s 4 materialized 64-bit words
    /// in `word_seg` to the corresponding 64×64 → 128 slot in `mul_seg`, AND pinning all unused
    /// upper bits (`a[64..130]`, `b[64..130]`, `c[128..260]`) to `0` so 130×130 → 260 multiplication
    /// soundly enforces exact 64×64 → 128 multiplication.
    pub fn build_mul_wiring(&self, layout: &Layout, word_seg: SegId, mul_seg: SegId) -> crate::wiring::Wiring {
        const INTMUL_SLOT_VARS: usize = 10;
        const INTMUL_OFF_A: usize = 0;
        const INTMUL_OFF_B: usize = 130;
        const INTMUL_OFF_C: usize = 260;
        const INTMUL_A_BITS: usize = 130;
        const INTMUL_B_BITS: usize = 130;
        const INTMUL_C_BITS: usize = 260;

        let mut w = crate::wiring::Wiring::default();
        for (k, &[w_lhs, w_rhs, w_lo, w_hi]) in self.mul_word_slots.iter().enumerate() {
            let slot_base = k << INTMUL_SLOT_VARS;
            let mul_a = layout.position(mul_seg, slot_base + INTMUL_OFF_A);
            let mul_b = layout.position(mul_seg, slot_base + INTMUL_OFF_B);
            let mul_c_lo = layout.position(mul_seg, slot_base + INTMUL_OFF_C);
            let mul_c_hi = layout.position(mul_seg, slot_base + INTMUL_OFF_C + 64);

            w.equal_run(layout.position(word_seg, w_lhs << BIT_VARS), mul_a, 64);
            w.equal_run(layout.position(word_seg, w_rhs << BIT_VARS), mul_b, 64);
            w.equal_run(layout.position(word_seg, w_lo << BIT_VARS), mul_c_lo, 64);
            w.equal_run(layout.position(word_seg, w_hi << BIT_VARS), mul_c_hi, 64);

            for bit in 64..INTMUL_A_BITS {
                w.fix(mul_a + bit, false);
            }
            for bit in 64..INTMUL_B_BITS {
                w.fix(mul_b + bit, false);
            }
            for bit in 128..INTMUL_C_BITS {
                w.fix(mul_c_lo + bit, false);
            }
        }
        w
    }
}

impl WordCircuitBundle {
    /// Total witness words in the circuit (`numWords`).
    #[inline]
    pub fn num_words(&self) -> usize {
        self.and_system.word_count
    }

    /// Validate structural invariants, I/O bounds, CSR integrity, and Lean shift-op compatibility.
    pub fn validate(&self) -> Result<(), WordOpsError> {
        if !self.and_system.blocks.is_empty() {
            return Err(WordOpsError::Codec);
        }
        self.and_system.validate()?;
        let nw = self.and_system.word_count;
        if self.input_words > nw
            || self.output_offset.checked_add(self.output_words).is_none_or(|end| end > nw)
        {
            return Err(WordOpsError::Codec);
        }
        for &term in &self.and_system.terms {
            if term.shift_op().encode_lean_tag().is_none() {
                return Err(WordOpsError::Codec);
            }
        }
        for row in &self.mul_rows {
            for lin in [&row.lhs, &row.rhs, &row.lo, &row.hi] {
                for &(w, op) in &lin.terms {
                    if w >= nw || op.encode_lean_tag().is_none() {
                        return Err(WordOpsError::Codec);
                    }
                }
            }
        }
        Ok(())
    }

    /// Check that every `WordAndRow` and every `IntMul64Row` holds on `words`.
    pub fn eval_check(&self, words: &[u64]) -> bool {
        self.and_system.eval_check(words) && self.mul_rows.iter().all(|r| r.holds(words))
    }

    /// Decode a Lean-emitted 36-byte-header `b"WPRG"` v1 binary circuit bit-for-bit identically
    /// to `PanZk.Zkvm.WordCompile.decodeWordCircuitWprg`:
    /// * `[0..4]`: `b"WPRG"`
    /// * `[4..8]`: `version = 1u32` (LE)
    /// * `[8..12]`: `numWords: u32` (LE)
    /// * `[12..16]`: `inputWords: u32` (LE)
    /// * `[16..20]`: `outputOffset: u32` (LE)
    /// * `[20..24]`: `outputWords: u32` (LE)
    /// * `[24..28]`: `numAndRows: u32` (LE)
    /// * `[28..32]`: `numMulRows: u32` (LE)
    /// * `[32..36]`: `totalTerms: u32` (LE)
    /// * `consts`: `L = 3 * numAndRows + 4 * numMulRows` little-endian `u64` constants
    /// * `termOffsets`: `L + 1` little-endian `u32` CSR offsets (`off[0] == 0`, monotonic, `off[L] == totalTerms`)
    /// * `terms`: `totalTerms` packed 6-byte entries (`u32 LE wordIdx`, `u8 opTag`, `u8 shiftArg`).
    pub fn from_lean_wprg_bytes(bytes: &[u8]) -> Result<Self, WordOpsError> {
        if bytes.len() < LEAN_WPRG_HEADER_BYTES || &bytes[0..4] != WPRG_MAGIC {
            return Err(WordOpsError::Codec);
        }
        let read_u32 = |off: usize| u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
        let version = read_u32(4);
        if version != WPRG_VERSION {
            return Err(WordOpsError::Codec);
        }
        let num_words = read_u32(8) as usize;
        let input_words = read_u32(12) as usize;
        let output_offset = read_u32(16) as usize;
        let output_words = read_u32(20) as usize;
        let num_and_rows = read_u32(24) as usize;
        let num_mul_rows = read_u32(28) as usize;
        let total_terms = read_u32(32) as usize;

        if input_words > num_words
            || output_offset.checked_add(output_words).is_none_or(|end| end > num_words)
        {
            return Err(WordOpsError::Codec);
        }

        let and_lins = num_and_rows.checked_mul(3).ok_or(WordOpsError::Codec)?;
        let mul_lins = num_mul_rows.checked_mul(4).ok_or(WordOpsError::Codec)?;
        let num_lins = and_lins.checked_add(mul_lins).ok_or(WordOpsError::Codec)?;
        let consts_base = LEAN_WPRG_HEADER_BYTES;
        let consts_bytes = num_lins.checked_mul(8).ok_or(WordOpsError::Codec)?;
        let offsets_base = consts_base.checked_add(consts_bytes).ok_or(WordOpsError::Codec)?;
        let offsets_len = num_lins.checked_add(1).ok_or(WordOpsError::Codec)?;
        let offsets_bytes = offsets_len.checked_mul(4).ok_or(WordOpsError::Codec)?;
        let terms_base = offsets_base.checked_add(offsets_bytes).ok_or(WordOpsError::Codec)?;
        let terms_bytes = total_terms.checked_mul(6).ok_or(WordOpsError::Codec)?;
        let expected_size = terms_base.checked_add(terms_bytes).ok_or(WordOpsError::Codec)?;
        if bytes.len() != expected_size {
            return Err(WordOpsError::Codec);
        }

        // Validate CSR offsets monotonically before allocating term storage.
        let mut prev_off = 0u32;
        for k in 0..offsets_len {
            let off = read_u32(offsets_base + 4 * k);
            if (k == 0 && off != 0) || off < prev_off || (off as usize) > total_terms {
                return Err(WordOpsError::Codec);
            }
            prev_off = off;
        }
        if prev_off as usize != total_terms {
            return Err(WordOpsError::Codec);
        }

        let decode_term = |idx: usize| -> Result<(u32, ShiftOp), WordOpsError> {
            let pos = terms_base + 6 * idx;
            let w_idx = read_u32(pos);
            if (w_idx as usize) >= num_words {
                return Err(WordOpsError::Codec);
            }
            let op = ShiftOp::decode_lean_tag(bytes[pos + 4], bytes[pos + 5]).ok_or(WordOpsError::Codec)?;
            Ok((w_idx, op))
        };

        let and_term_count = read_u32(offsets_base + 4 * and_lins) as usize;
        let mut row_offs = Vec::with_capacity(and_lins + 1);
        for k in 0..=and_lins {
            row_offs.push(read_u32(offsets_base + 4 * k));
        }
        let mut consts = Vec::with_capacity(num_and_rows);
        for r in 0..num_and_rows {
            let base = consts_base + 24 * r;
            let ca = u64::from_le_bytes(bytes[base..base + 8].try_into().unwrap());
            let cb = u64::from_le_bytes(bytes[base + 8..base + 16].try_into().unwrap());
            let cc = u64::from_le_bytes(bytes[base + 16..base + 24].try_into().unwrap());
            consts.push([ca, cb, cc]);
        }
        let mut and_terms = Vec::with_capacity(and_term_count);
        for idx in 0..and_term_count {
            let (w_idx, op) = decode_term(idx)?;
            and_terms.push(PackedWordTerm::new(w_idx, op));
        }
        let and_system = WordSystem {
            word_count: num_words,
            terms: and_terms,
            row_offs,
            consts,
            blocks: Vec::new(),
        };

        let decode_lin = |lin_idx: usize| -> Result<WordLin, WordOpsError> {
            let c_pos = consts_base + 8 * lin_idx;
            let constant = u64::from_le_bytes(bytes[c_pos..c_pos + 8].try_into().unwrap());
            let s0 = read_u32(offsets_base + 4 * lin_idx) as usize;
            let s1 = read_u32(offsets_base + 4 * (lin_idx + 1)) as usize;
            let mut terms = Vec::with_capacity(s1 - s0);
            for idx in s0..s1 {
                let (w_idx, op) = decode_term(idx)?;
                terms.push((w_idx as usize, op));
            }
            Ok(WordLin { terms, constant })
        };

        let mut mul_rows = Vec::with_capacity(num_mul_rows);
        for m in 0..num_mul_rows {
            let base = and_lins + 4 * m;
            mul_rows.push(IntMul64Row {
                lhs: decode_lin(base)?,
                rhs: decode_lin(base + 1)?,
                lo: decode_lin(base + 2)?,
                hi: decode_lin(base + 3)?,
            });
        }

        Ok(Self { input_words, output_offset, output_words, and_system, mul_rows })
    }

    /// Encode this bundle into the exact 36-byte-header Lean `b"WPRG"` v1 binary format
    /// matching `PanZk.Zkvm.WordCompile.encodeWordCircuitWprg` byte-for-byte.
    pub fn to_lean_wprg_bytes(&self) -> Result<Vec<u8>, WordOpsError> {
        self.validate()?;
        let num_words = u32::try_from(self.and_system.word_count).map_err(|_| WordOpsError::Codec)?;
        let input_words = u32::try_from(self.input_words).map_err(|_| WordOpsError::Codec)?;
        let output_offset = u32::try_from(self.output_offset).map_err(|_| WordOpsError::Codec)?;
        let output_words = u32::try_from(self.output_words).map_err(|_| WordOpsError::Codec)?;
        let num_and_rows = u32::try_from(self.and_system.num_rows()).map_err(|_| WordOpsError::Codec)?;
        let num_mul_rows = u32::try_from(self.mul_rows.len()).map_err(|_| WordOpsError::Codec)?;

        let mul_term_count: usize = self
            .mul_rows
            .iter()
            .map(|r| r.lhs.terms.len() + r.rhs.terms.len() + r.lo.terms.len() + r.hi.terms.len())
            .sum();
        let total_terms_usize = self
            .and_system
            .num_terms()
            .checked_add(mul_term_count)
            .ok_or(WordOpsError::Codec)?;
        let total_terms = u32::try_from(total_terms_usize).map_err(|_| WordOpsError::Codec)?;

        let num_lins = 3 * self.and_system.num_rows() + 4 * self.mul_rows.len();
        let total_bytes = LEAN_WPRG_HEADER_BYTES + 8 * num_lins + 4 * (num_lins + 1) + 6 * total_terms_usize;
        let mut out = Vec::with_capacity(total_bytes);

        out.extend_from_slice(WPRG_MAGIC);
        out.extend_from_slice(&WPRG_VERSION.to_le_bytes());
        out.extend_from_slice(&num_words.to_le_bytes());
        out.extend_from_slice(&input_words.to_le_bytes());
        out.extend_from_slice(&output_offset.to_le_bytes());
        out.extend_from_slice(&output_words.to_le_bytes());
        out.extend_from_slice(&num_and_rows.to_le_bytes());
        out.extend_from_slice(&num_mul_rows.to_le_bytes());
        out.extend_from_slice(&total_terms.to_le_bytes());

        // Constants: 3 * numAndRows followed by 4 * numMulRows.
        for &[ca, cb, cc] in &self.and_system.consts {
            out.extend_from_slice(&ca.to_le_bytes());
            out.extend_from_slice(&cb.to_le_bytes());
            out.extend_from_slice(&cc.to_le_bytes());
        }
        for row in &self.mul_rows {
            for c in [row.lhs.constant, row.rhs.constant, row.lo.constant, row.hi.constant] {
                out.extend_from_slice(&c.to_le_bytes());
            }
        }

        // CSR offsets: L + 1 entries (`0 ..= total_terms`).
        for &off in &self.and_system.row_offs {
            out.extend_from_slice(&off.to_le_bytes());
        }
        let mut cur = self.and_system.num_terms() as u32;
        for row in &self.mul_rows {
            for lin in [&row.lhs, &row.rhs, &row.lo, &row.hi] {
                cur = cur.checked_add(lin.terms.len() as u32).ok_or(WordOpsError::Codec)?;
                out.extend_from_slice(&cur.to_le_bytes());
            }
        }

        // Packed 6-byte terms: `(u32 LE wordIdx, u8 opTag, u8 shiftArg)`.
        for &term in &self.and_system.terms {
            let (tag, arg) = term.shift_op().encode_lean_tag().ok_or(WordOpsError::Codec)?;
            out.extend_from_slice(&term.word_idx.to_le_bytes());
            out.push(tag);
            out.push(arg);
        }
        for row in &self.mul_rows {
            for lin in [&row.lhs, &row.rhs, &row.lo, &row.hi] {
                for &(w, op) in &lin.terms {
                    let w32 = u32::try_from(w).map_err(|_| WordOpsError::Codec)?;
                    let (tag, arg) = op.encode_lean_tag().ok_or(WordOpsError::Codec)?;
                    out.extend_from_slice(&w32.to_le_bytes());
                    out.push(tag);
                    out.push(arg);
                }
            }
        }
        debug_assert_eq!(out.len(), total_bytes);
        Ok(out)
    }

    /// Lower all `WordAndRow`s and `IntMul64Row`s for unified slab proving: any non-trivial
    /// `IntMul64Row` linear operand is materialized into an explicit word via one linear-equality
    /// `WordAndRow` (`(0 & 0) ^ (lin ^ dst) == 0`), while direct single-word operands reuse their
    /// existing word index with zero overhead.
    pub fn lower_for_slab(&self) -> Result<LoweredWordMulCircuit, WordOpsError> {
        self.validate()?;
        let base_word_count = self.and_system.word_count;
        let mut and_system = self.and_system.clone();
        let mut projected_lins = Vec::new();
        let mut mul_word_slots = Vec::with_capacity(self.mul_rows.len());

        let mut materialize = |lin: &WordLin| -> usize {
            if lin.constant == 0 && lin.terms.len() == 1 && lin.terms[0].1 == ShiftOp::Id {
                return lin.terms[0].0;
            }
            let dst = and_system.word_count;
            and_system.word_count += 1;
            projected_lins.push(lin.clone());
            let mut eq_rhs = lin.clone();
            eq_rhs.terms.push((dst, ShiftOp::Id));
            and_system.push_lin(&WordLin::zero(), &WordLin::zero(), &eq_rhs);
            dst
        };

        for row in &self.mul_rows {
            let w_lhs = materialize(&row.lhs);
            let w_rhs = materialize(&row.rhs);
            let w_lo = materialize(&row.lo);
            let w_hi = materialize(&row.hi);
            mul_word_slots.push([w_lhs, w_rhs, w_lo, w_hi]);
        }

        Ok(LoweredWordMulCircuit { base_word_count, and_system, mul_word_slots, projected_lins })
    }
}

/// Generate the committed 64-bit witness vector for [`WordSystem::chacha20_block_system`] from
/// `(key, ctr, nonce, pt)`.
pub fn fill_chacha20_witness(key: &[u8; 32], ctr: u32, nonce: &[u8; 12], pt: &[u8; 64]) -> Vec<u64> {
    let read_u32 = |b: &[u8], i: usize| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap());
    let pack2 = |lo: u32, hi: u32| (lo as u64) | ((hi as u64) << 32);

    let key_w: [u64; 4] = core::array::from_fn(|i| pack2(read_u32(key, 2 * i), read_u32(key, 2 * i + 1)));
    let cn_w: [u64; 2] = [pack2(ctr, read_u32(nonce, 0)), pack2(read_u32(nonce, 1), read_u32(nonce, 2))];
    let pt_w: [u64; 8] = core::array::from_fn(|i| u64::from_le_bytes(pt[8 * i..8 * i + 8].try_into().unwrap()));

    let mut words = Vec::with_capacity(190);
    words.extend_from_slice(&key_w);
    words.extend_from_slice(&cn_w);
    words.extend_from_slice(&pt_w);

    let init: [u64; 8] = [
        CHACHA_CONST_0,
        CHACHA_CONST_1,
        key_w[0],
        key_w[1],
        key_w[2],
        key_w[3],
        cn_w[0],
        cn_w[1],
    ];
    let mut st = init;

    let qr_eval = |a: &mut u64, b: &mut u64, c: &mut u64, d: &mut u64, words: &mut Vec<u64>| {
        *a = add32_pair_witness(*a, *b).0;
        words.push(*a);
        *d = ShiftOp::Rotr32(16).apply(*d ^ *a);

        *c = add32_pair_witness(*c, *d).0;
        words.push(*c);
        *b = ShiftOp::Rotr32(20).apply(*b ^ *c);

        *a = add32_pair_witness(*a, *b).0;
        words.push(*a);
        *d = ShiftOp::Rotr32(24).apply(*d ^ *a);

        *c = add32_pair_witness(*c, *d).0;
        words.push(*c);
        *b = ShiftOp::Rotr32(25).apply(*b ^ *c);
    };

    let rot_left1 = |x0: u64, x1: u64| -> (u64, u64) { ((x0 >> 32) | (x1 << 32), (x1 >> 32) | (x0 << 32)) };
    let rot_right1 = |x0: u64, x1: u64| -> (u64, u64) { ((x1 >> 32) | (x0 << 32), (x0 >> 32) | (x1 << 32)) };

    for _ in 0..10 {
        let [mut r00, mut r01, mut r10, mut r11, mut r20, mut r21, mut r30, mut r31] = st;
        qr_eval(&mut r00, &mut r10, &mut r20, &mut r30, &mut words);
        qr_eval(&mut r01, &mut r11, &mut r21, &mut r31, &mut words);

        let (mut d10, mut d11) = rot_left1(r10, r11);
        let (mut d20, mut d21) = (r21, r20);
        let (mut d30, mut d31) = rot_right1(r30, r31);

        qr_eval(&mut r00, &mut d10, &mut d20, &mut d30, &mut words);
        qr_eval(&mut r01, &mut d11, &mut d21, &mut d31, &mut words);

        let (u10, u11) = rot_right1(d10, d11);
        let (u20, u21) = (d21, d20);
        let (u30, u31) = rot_left1(d30, d31);
        st = [r00, r01, u10, u11, u20, u21, u30, u31];
    }

    let mut ks = [0u64; 8];
    for i in 0..8 {
        ks[i] = add32_pair_witness(st[i], init[i]).0;
        words.push(ks[i]);
    }
    for i in 0..8 {
        words.push(ks[i] ^ pt_w[i]);
    }
    words
}

// ------------------------------------------------------------------------------------------------
// Shared algebraic helpers (CSR transpose weights, bit-packed sumcheck, memoized shift_bilinear)
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WordOpsError {
    /// Segment missing or wrong size, or an entry references an out-of-range word index.
    Segment,
    /// Proof or mask shape mismatch.
    ProofShape,
    /// Randomness degeneracy in blinding span checks.
    Blinding,
    /// Outer zerocheck final identity failed.
    OuterFinal,
    /// Inner transpose sumcheck final identity failed.
    InnerFinal,
    /// Malformed or out-of-bounds `WPRG` binary encoding.
    Codec,
}

/// Compute `sum_{dst=0..64, Some(src) = op.src_bit(dst)} eq_r_j[dst] * eq_rho_j[src]`.
fn shift_bilinear(op: ShiftOp, eq_r_j: &[BinExt], eq_rho_j: &[BinExt]) -> BinExt {
    let mut acc = BinExt::ZERO;
    for dst in 0..64 {
        if let Some(src) = op.src_bit(dst) {
            acc ^= eq_r_j[dst] * eq_rho_j[src];
        }
    }
    acc
}

/// Small inline memoization cache for `shift_bilinear` keyed by packed `u32` shift op.
struct ShiftBilinearCache<'a> {
    eq_r_j: &'a [BinExt],
    eq_rho_j: &'a [BinExt],
    entries: Vec<(u32, BinExt)>,
}

impl<'a> ShiftBilinearCache<'a> {
    fn new(eq_r_j: &'a [BinExt], eq_rho_j: &'a [BinExt]) -> Self {
        Self { eq_r_j, eq_rho_j, entries: Vec::with_capacity(16) }
    }

    #[inline]
    fn get(&mut self, packed_op: u32) -> BinExt {
        for &(k, v) in &self.entries {
            if k == packed_op {
                return v;
            }
        }
        let op = ShiftOp::unpack(packed_op).expect("canonical packed op");
        let v = shift_bilinear(op, self.eq_r_j, self.eq_rho_j);
        self.entries.push((packed_op, v));
        v
    }
}

/// Power-of-two aligned placement of one non-empty [`UniformWordBlock`] inside the row hypercube.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BlockPlacement {
    block_idx: usize,
    row_base: usize,
    tpl_vars: usize,
    inst_vars: usize,
}

/// Disjoint power-of-two sub-cube row layout for a [`WordSystem`] (flat rows + compact blocks).
///
/// When `sys.blocks.is_empty()`, flat rows sit at `0..sys.consts.len()` with zero padding,
/// preserving exact compatibility with flat `WPRG` proofs. When compact [`UniformWordBlock`]s are
/// present, all non-empty blocks and flat rows are packed largest-first so every block `b` gets an
/// aligned sub-cube `row_base | (r << tpl_vars) | t`, making `eq(r_i, row)` rank-1 separable in
/// `(r, t)`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RowLayout {
    flat_base: usize,
    flat_vars: usize,
    blocks: Vec<BlockPlacement>,
    total_span: usize,
}

impl RowLayout {
    fn try_from_system(sys: &WordSystem) -> Result<Self, WordOpsError> {
        let f = sys.consts.len();
        if sys.blocks.is_empty() {
            let flat_vars = if f == 0 { 0 } else { f.next_power_of_two().trailing_zeros() as usize };
            let max_rv = (usize::BITS as usize).saturating_sub(BIT_VARS + 2);
            if flat_vars > max_rv {
                return Err(WordOpsError::Segment);
            }
            return Ok(Self { flat_base: 0, flat_vars, blocks: Vec::new(), total_span: f });
        }
        #[derive(Clone, Copy)]
        enum Item {
            Flat { vars: usize },
            Block { block_idx: usize, tpl_vars: usize, inst_vars: usize, vars: usize },
        }
        impl Item {
            fn vars(self) -> usize {
                match self {
                    Self::Flat { vars } | Self::Block { vars, .. } => vars,
                }
            }
        }
        let max_rv = (usize::BITS as usize).saturating_sub(BIT_VARS + 2);
        let mut items = Vec::with_capacity(sys.blocks.len() + usize::from(f > 0));
        if f > 0 {
            let fv = f.checked_next_power_of_two().ok_or(WordOpsError::Segment)?.trailing_zeros() as usize;
            if fv > max_rv {
                return Err(WordOpsError::Segment);
            }
            items.push(Item::Flat { vars: fv });
        }
        for (idx, blk) in sys.blocks.iter().enumerate() {
            if blk.is_empty() {
                continue;
            }
            let tv = blk.consts.len().checked_next_power_of_two().ok_or(WordOpsError::Segment)?.trailing_zeros() as usize;
            let iv = blk.count.checked_next_power_of_two().ok_or(WordOpsError::Segment)?.trailing_zeros() as usize;
            let vars = tv.checked_add(iv).ok_or(WordOpsError::Segment)?;
            if vars > max_rv {
                return Err(WordOpsError::Segment);
            }
            items.push(Item::Block { block_idx: idx, tpl_vars: tv, inst_vars: iv, vars });
        }
        // Largest-first placement guarantees every sub-cube of size `2^vars` is aligned to `2^vars`.
        items.sort_by(|a, b| b.vars().cmp(&a.vars()));
        let mut cursor = 0usize;
        let mut flat_base = 0usize;
        let mut flat_vars = 0usize;
        let mut blocks = Vec::with_capacity(sys.blocks.len());
        for item in items {
            let vars = item.vars();
            let size = 1usize.checked_shl(vars as u32).ok_or(WordOpsError::Segment)?;
            debug_assert_eq!(cursor & (size - 1), 0);
            match item {
                Item::Flat { vars } => {
                    flat_base = cursor;
                    flat_vars = vars;
                }
                Item::Block { block_idx, tpl_vars, inst_vars, .. } => {
                    blocks.push(BlockPlacement { block_idx, row_base: cursor, tpl_vars, inst_vars });
                }
            }
            cursor = cursor.checked_add(size).ok_or(WordOpsError::Segment)?;
        }
        let span_p2 = cursor.max(1 << MIN_ROW_VARS).checked_next_power_of_two().ok_or(WordOpsError::Segment)?;
        if (span_p2.trailing_zeros() as usize) > max_rv {
            return Err(WordOpsError::Segment);
        }
        Ok(Self { flat_base, flat_vars, blocks, total_span: cursor })
    }

    fn from_system(sys: &WordSystem) -> Self {
        Self::try_from_system(sys).expect("validated WordSystem has valid RowLayout")
    }

    fn row_vars_zk(&self) -> usize {
        self.total_span.max(1 << MIN_ROW_VARS).next_power_of_two().trailing_zeros() as usize
    }

    fn row_vars_transparent(&self) -> usize {
        self.total_span.max(1).next_power_of_two().trailing_zeros() as usize
    }
}

/// Exact characteristic-2 prefix sum `sum_{x = 0..limit} eq(a, x)` in `O(a.len())` field muls.
pub(crate) fn eq_prefix_sum(a: &[BinExt], limit: usize) -> BinExt {
    let n = a.len();
    if limit == 0 {
        return BinExt::ZERO;
    }
    if n < usize::BITS as usize && limit == (1usize << n) {
        return BinExt::ONE;
    }
    let mut prefix = BinExt::ONE;
    let mut acc = BinExt::ZERO;
    for k in (0..n).rev() {
        if ((limit >> k) & 1) == 1 {
            acc ^= prefix * (BinExt::ONE ^ a[k]);
            prefix *= a[k];
        } else {
            prefix *= BinExt::ONE ^ a[k];
        }
    }
    acc
}

/// Exact characteristic-2 prefix inner product `sum_{x = 0..limit} eq(a, x) * eq(b, x)` in
/// `O(a.len())` field muls (zero heap allocation).
pub(crate) fn eq_inner_prefix(a: &[BinExt], b: &[BinExt], limit: usize) -> BinExt {
    let n = a.len();
    debug_assert_eq!(n, b.len());
    if limit == 0 {
        return BinExt::ZERO;
    }
    let mut pref = [BinExt::ONE; 65];
    for k in 0..n {
        pref[k + 1] = pref[k] * (BinExt::ONE ^ a[k] ^ b[k]);
    }
    if n < usize::BITS as usize && limit == (1usize << n) {
        return pref[n];
    }
    let mut hi_eq = BinExt::ONE;
    let mut acc = BinExt::ZERO;
    for k in (0..n).rev() {
        let w0 = (BinExt::ONE ^ a[k]) * (BinExt::ONE ^ b[k]);
        let w1 = a[k] * b[k];
        if ((limit >> k) & 1) == 1 {
            acc ^= hi_eq * w0 * pref[k];
            hi_eq *= w1;
        } else {
            hi_eq *= w0;
        }
    }
    acc
}

/// Exact active-row inner product `sum_{active row i} eq(tau_i, i) * eq(r_i, i)` in
/// `O(log(flat_rows) + sum_b (log(count_b) + log(T_b)))` (zero `2^rv` table allocation).
fn eval_i_dot(sys: &WordSystem, tau_i: &[BinExt], r_i: &[BinExt]) -> BinExt {
    let layout = RowLayout::from_system(sys);
    let mut acc = BinExt::ZERO;
    let f = sys.consts.len();
    if f > 0 {
        let fv = layout.flat_vars;
        let hi = eq_at_index(&tau_i[fv..], layout.flat_base >> fv) * eq_at_index(&r_i[fv..], layout.flat_base >> fv);
        acc ^= hi * eq_inner_prefix(&tau_i[..fv], &r_i[..fv], f);
    }
    for bp in &layout.blocks {
        let blk = &sys.blocks[bp.block_idx];
        let tv = bp.tpl_vars;
        let cv = tv + bp.inst_vars;
        let hi = eq_at_index(&tau_i[cv..], bp.row_base >> cv) * eq_at_index(&r_i[cv..], bp.row_base >> cv);
        let t_dot = eq_inner_prefix(&tau_i[..tv], &r_i[..tv], blk.template_rows());
        let r_dot = eq_inner_prefix(&tau_i[tv..cv], &r_i[tv..cv], blk.count);
        acc ^= hi * t_dot * r_dot;
    }
    acc
}

/// Exact 2-state carry automaton evaluating
/// `sum_{r = 0..count} eq(r_r, r) * sum_{k = 0..64} bit_w[k] * bit((idx_base + r) as u64, k)`
/// in `O(1)` states × `<= 64` bit steps (completely independent of `count`!).
fn eval_index_bit_sum(r_r: &[BinExt], count: usize, idx_base: usize, bit_w: &[BinExt; 64]) -> BinExt {
    if count == 0 {
        return BinExt::ZERO;
    }
    let iv = r_r.len();
    let idx_u64 = idx_base as u64;
    if iv < usize::BITS as usize && count == (1usize << iv) {
        let mut weight = [BinExt::ONE, BinExt::ZERO];
        let mut acc = [BinExt::ZERO; 2];
        for (k, &bw) in bit_w.iter().enumerate() {
            let bk = ((idx_u64 >> k) & 1) as usize;
            let mut next_w = [BinExt::ZERO; 2];
            let mut next_a = [BinExt::ZERO; 2];
            if k < iv {
                let rw = [BinExt::ONE ^ r_r[k], r_r[k]];
                for carry in 0..2usize {
                    let (w, a) = (weight[carry], acc[carry]);
                    if w == BinExt::ZERO && a == BinExt::ZERO {
                        continue;
                    }
                    let a_with_b = a ^ (w * bw);
                    for (u, &ru) in rw.iter().enumerate() {
                        let s = bk + carry + u;
                        let nc = s >> 1;
                        next_w[nc] ^= ru * w;
                        next_a[nc] ^= ru * if (s & 1) == 1 { a_with_b } else { a };
                    }
                }
            } else {
                for carry in 0..2usize {
                    let (w, a) = (weight[carry], acc[carry]);
                    if w == BinExt::ZERO && a == BinExt::ZERO {
                        continue;
                    }
                    let s = bk + carry;
                    let nc = s >> 1;
                    next_w[nc] ^= w;
                    next_a[nc] ^= if (s & 1) == 1 { a ^ (w * bw) } else { a };
                }
            }
            weight = next_w;
            acc = next_a;
        }
        return acc[0] ^ acc[1];
    }

    // General `count < 2^iv`: track `(carry in {0, 1}, cmp in {0: lt, 1: ge})`.
    let mut weight = [[BinExt::ZERO; 2]; 2];
    let mut acc = [[BinExt::ZERO; 2]; 2];
    weight[0][1] = BinExt::ONE;
    for (k, &bw) in bit_w.iter().enumerate() {
        let bk = ((idx_u64 >> k) & 1) as usize;
        let mut next_w = [[BinExt::ZERO; 2]; 2];
        let mut next_a = [[BinExt::ZERO; 2]; 2];
        if k < iv {
            let rw = [BinExt::ONE ^ r_r[k], r_r[k]];
            let ck = (count >> k) & 1;
            for carry in 0..2usize {
                for cmp in 0..2usize {
                    let (w, a) = (weight[carry][cmp], acc[carry][cmp]);
                    if w == BinExt::ZERO && a == BinExt::ZERO {
                        continue;
                    }
                    let a_with_b = a ^ (w * bw);
                    for (u, &ru) in rw.iter().enumerate() {
                        let s = bk + carry + u;
                        let nc = s >> 1;
                        let ncmp = if u < ck {
                            0
                        } else if u > ck {
                            1
                        } else {
                            cmp
                        };
                        next_w[nc][ncmp] ^= ru * w;
                        next_a[nc][ncmp] ^= ru * if (s & 1) == 1 { a_with_b } else { a };
                    }
                }
            }
        } else {
            // Once `k >= iv`, only `cmp == 0` (`r < count`) contributes to the final answer.
            for carry in 0..2usize {
                let (w, a) = (weight[carry][0], acc[carry][0]);
                if w == BinExt::ZERO && a == BinExt::ZERO {
                    continue;
                }
                let s = bk + carry;
                let nc = s >> 1;
                next_w[nc][0] ^= w;
                next_a[nc][0] ^= if (s & 1) == 1 { a ^ (w * bw) } else { a };
            }
        }
        weight = next_w;
        acc = next_a;
    }
    acc[0][0] ^ acc[1][0]
}

/// Exact carry-automaton evaluation of
/// `sum_{d = 0..init_dp.len()} init_dp[d] * sum_{r = 0..count} eq(r_r, r) * eq(rho_hi, base_hi + d + r * s_odd)`
/// in `O(max(init_dp.len(), s_odd) * log(count))` field operations (`s_odd >= 1`, `count >= 1`).
fn eval_affine_cluster_sum(
    r_r: &[BinExt],
    count: usize,
    rho_hi: &[BinExt],
    base_hi: usize,
    s_odd: usize,
    init_dp: &[BinExt],
) -> BinExt {
    let iv = r_r.len();
    debug_assert!(count >= 1 && s_odd >= 1 && iv <= rho_hi.len() && !init_dp.is_empty());
    let hi_base = base_hi >> iv;
    let rho_tail = &rho_hi[iv..];

    if count == (1usize << iv) {
        let mut dp = init_dp.to_vec();
        for k in 0..iv {
            let bk = (base_hi >> k) & 1;
            let (r0, r1) = (BinExt::ONE ^ r_r[k], r_r[k]);
            let (w0, w1) = (BinExt::ONE ^ rho_hi[k], rho_hi[k]);
            let wt = [[r0 * w0, r0 * w1], [r1 * w0, r1 * w1]];
            let next_len = ((1 + (dp.len() - 1) + s_odd) >> 1) + 1;
            let mut next_dp = vec![BinExt::ZERO; next_len];
            for (c, &v) in dp.iter().enumerate() {
                if v == BinExt::ZERO {
                    continue;
                }
                let s0 = bk + c;
                next_dp[s0 >> 1] ^= v * wt[0][s0 & 1];
                let s1 = s0 + s_odd;
                next_dp[s1 >> 1] ^= v * wt[1][s1 & 1];
            }
            dp = next_dp;
        }
        let mut acc = BinExt::ZERO;
        for (c, &v) in dp.iter().enumerate() {
            if v != BinExt::ZERO {
                acc ^= v * eq_at_index(rho_tail, hi_base + c);
            }
        }
        return acc;
    }

    let mut dp_lt = vec![BinExt::ZERO; init_dp.len()];
    let mut dp_ge = init_dp.to_vec();
    for k in 0..iv {
        let bk = (base_hi >> k) & 1;
        let ck = (count >> k) & 1;
        let (r0, r1) = (BinExt::ONE ^ r_r[k], r_r[k]);
        let (w0, w1) = (BinExt::ONE ^ rho_hi[k], rho_hi[k]);
        let wt = [[r0 * w0, r0 * w1], [r1 * w0, r1 * w1]];
        let next_len = ((1 + (dp_lt.len() - 1) + s_odd) >> 1) + 1;
        let mut next_lt = vec![BinExt::ZERO; next_len];
        let mut next_ge = vec![BinExt::ZERO; next_len];
        for c in 0..dp_lt.len() {
            let v_lt = dp_lt[c];
            let v_ge = dp_ge[c];
            if v_lt == BinExt::ZERO && v_ge == BinExt::ZERO {
                continue;
            }
            let s0 = bk + c;
            let s1 = s0 + s_odd;
            if ck == 1 {
                let v_both = v_lt ^ v_ge;
                if v_both != BinExt::ZERO {
                    next_lt[s0 >> 1] ^= v_both * wt[0][s0 & 1];
                }
                if v_lt != BinExt::ZERO {
                    next_lt[s1 >> 1] ^= v_lt * wt[1][s1 & 1];
                }
                if v_ge != BinExt::ZERO {
                    next_ge[s1 >> 1] ^= v_ge * wt[1][s1 & 1];
                }
            } else {
                if v_lt != BinExt::ZERO {
                    next_lt[s0 >> 1] ^= v_lt * wt[0][s0 & 1];
                }
                if v_ge != BinExt::ZERO {
                    next_ge[s0 >> 1] ^= v_ge * wt[0][s0 & 1];
                }
                let v_both = v_lt ^ v_ge;
                if v_both != BinExt::ZERO {
                    next_ge[s1 >> 1] ^= v_both * wt[1][s1 & 1];
                }
            }
        }
        dp_lt = next_lt;
        dp_ge = next_ge;
    }
    let mut acc = BinExt::ZERO;
    for (c, &v) in dp_lt.iter().enumerate() {
        if v != BinExt::ZERO {
            acc ^= v * eq_at_index(rho_tail, hi_base + c);
        }
    }
    acc
}

/// Compute `sum_{j=0..64 : (c >> j) & 1 == 1} eq_r_j[j]`.
#[inline]
fn const_bit_sum(c: u64, eq_r_j: &[BinExt]) -> BinExt {
    let mut x = c;
    let mut acc = BinExt::ZERO;
    while x != 0 {
        let j = x.trailing_zeros() as usize;
        acc ^= eq_r_j[j];
        x &= x - 1;
    }
    acc
}

/// Compute the public constant offset `const_sum` of `vA + gamma * vB + gamma^2 * vC` scaled by
/// `scale_data` (`ONE` for transparent, `1 ^ r_rb` for ZK) in `O(|flat| + sum_b (|template_b| + log(count_b)))`.
fn compute_const_sum(
    sys: &WordSystem,
    eq_r_j: &[BinExt],
    r_i: &[BinExt],
    scale_data: BinExt,
    gamma: BinExt,
) -> BinExt {
    let layout = RowLayout::from_system(sys);
    let g2 = gamma * gamma;
    let mut acc = BinExt::ZERO;

    let f = sys.consts.len();
    if f > 0 {
        let fv = layout.flat_vars;
        let flat_scale = scale_data * eq_at_index(&r_i[fv..], layout.flat_base >> fv);
        let eq_flat = eq_table(&r_i[..fv]);
        for (i, &[ca, cb, cc]) in sys.consts.iter().enumerate() {
            let ei = flat_scale * eq_flat[i];
            if ca != 0 {
                acc ^= ei * const_bit_sum(ca, eq_r_j);
            }
            if cb != 0 {
                acc ^= (ei * gamma) * const_bit_sum(cb, eq_r_j);
            }
            if cc != 0 {
                acc ^= (ei * g2) * const_bit_sum(cc, eq_r_j);
            }
        }
    }

    for bp in &layout.blocks {
        let blk = &sys.blocks[bp.block_idx];
        let tv = bp.tpl_vars;
        let cv = tv + bp.inst_vars;
        let block_scale = scale_data * eq_at_index(&r_i[cv..], bp.row_base >> cv);
        let eq_r_t = eq_table(&r_i[..tv]);
        let r_r = &r_i[tv..cv];

        let mut static_tpl_sum = BinExt::ZERO;
        let mut idx_bit_weight = [BinExt::ZERO; 64];
        let mut any_idx = false;
        for t in 0..blk.template_rows() {
            let et = eq_r_t[t];
            let [ca, cb, cc] = blk.consts[t];
            if ca != 0 {
                static_tpl_sum ^= et * const_bit_sum(ca, eq_r_j);
            }
            if cb != 0 {
                static_tpl_sum ^= (et * gamma) * const_bit_sum(cb, eq_r_j);
            }
            if cc != 0 {
                static_tpl_sum ^= (et * g2) * const_bit_sum(cc, eq_r_j);
            }
            let coeffs = [et, et * gamma, et * g2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                for &term in blk.row_terms(t, side) {
                    if matches!(blk.refs[term.word_idx as usize], WordBlockRef::Index) {
                        any_idx = true;
                        let op = term.shift_op();
                        for dst in 0..64 {
                            if let Some(src) = op.src_bit(dst) {
                                idx_bit_weight[src] ^= coeff * eq_r_j[dst];
                            }
                        }
                    }
                }
            }
        }
        let mut block_const = static_tpl_sum * eq_prefix_sum(r_r, blk.count);
        if any_idx {
            block_const ^= eval_index_bit_sum(r_r, blk.count, blk.idx_base, &idx_bit_weight);
        }
        acc ^= block_scale * block_const;
    }

    acc
}

/// Accumulate single-lane bit-shift transpose weights `W_step(j, w)` (length `64 * 2^word_vars`)
/// scaled by `scale_data` into `dst`.
fn accumulate_step_weights(
    sys: &WordSystem,
    eq_r_j: &[BinExt],
    r_i: &[BinExt],
    scale_data: BinExt,
    gamma: BinExt,
    dst: &mut [BinExt],
) {
    let layout = RowLayout::from_system(sys);
    let g2 = gamma * gamma;

    let f = sys.consts.len();
    if f > 0 {
        let fv = layout.flat_vars;
        let flat_scale = scale_data * eq_at_index(&r_i[fv..], layout.flat_base >> fv);
        let eq_flat = eq_table(&r_i[..fv]);
        for i in 0..f {
            let ei = flat_scale * eq_flat[i];
            let coeffs = [ei, ei * gamma, ei * g2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                for &term in sys.row_terms(i, side) {
                    let base = term.word_index() << BIT_VARS;
                    let op = term.shift_op();
                    for dst_bit in 0..64 {
                        if let Some(src_bit) = op.src_bit(dst_bit) {
                            dst[base | src_bit] ^= coeff * eq_r_j[dst_bit];
                        }
                    }
                }
            }
        }
    }

    for bp in &layout.blocks {
        let blk = &sys.blocks[bp.block_idx];
        let tv = bp.tpl_vars;
        let cv = tv + bp.inst_vars;
        let block_scale = scale_data * eq_at_index(&r_i[cv..], bp.row_base >> cv);
        let eq_r_t = eq_table(&r_i[..tv]);
        let eq_r_r = eq_table(&r_i[tv..cv]);

        // Fold template terms onto each affine reference once (`O(|template| * 64)`), then scatter
        // across `count` instances (`O(n_refs * count * 64)` instead of `O(|template| * count * 64)`).
        let mut ref_bit_w = vec![[BinExt::ZERO; 64]; blk.refs.len()];
        let mut ref_used = vec![false; blk.refs.len()];
        for t in 0..blk.template_rows() {
            let et = eq_r_t[t];
            let coeffs = [et, et * gamma, et * g2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                for &term in blk.row_terms(t, side) {
                    let code = term.word_idx as usize;
                    if matches!(blk.refs[code], WordBlockRef::Affine { .. }) {
                        ref_used[code] = true;
                        let op = term.shift_op();
                        let slot = &mut ref_bit_w[code];
                        for dst_bit in 0..64 {
                            if let Some(src_bit) = op.src_bit(dst_bit) {
                                slot[src_bit] ^= coeff * eq_r_j[dst_bit];
                            }
                        }
                    }
                }
            }
        }
        for (code, &rf) in blk.refs.iter().enumerate() {
            if !ref_used[code] {
                continue;
            }
            if let WordBlockRef::Affine { off, stride } = rf {
                let slot = &ref_bit_w[code];
                for (r, &er) in eq_r_r.iter().enumerate().take(blk.count) {
                    let s = block_scale * er;
                    let base = (off + r * stride) << BIT_VARS;
                    for (src_bit, &bw) in slot.iter().enumerate() {
                        if bw != BinExt::ZERO {
                            dst[base | src_bit] ^= s * bw;
                        }
                    }
                }
            }
        }
    }
}

/// Evaluate `W_step~(rho_j, rho_w)` analytically in closed form:
/// * Flat rows: `O(|flat_terms| + 64 * |distinct_ops|)` with `<= 80 KiB` [`StreamingEq`];
/// * Compact [`UniformWordBlock`]s: `O(|template| + sum_clusters ((span_hi + s_odd) * log(count)))`
///   via rank-1 `(r, t)` factorization, `trailing_zeros` power-of-2 reduction, and exact carry-state
///   automaton (zero `O(2^rv)` or `O(2^wv)` table allocation).
fn eval_step_weight(
    sys: &WordSystem,
    eq_r_j: &[BinExt],
    r_i: &[BinExt],
    eq_rho_j: &[BinExt],
    rho_w: &[BinExt],
    scale_data: BinExt,
    gamma: BinExt,
) -> BinExt {
    let layout = RowLayout::from_system(sys);
    let g2 = gamma * gamma;
    let mut cache = ShiftBilinearCache::new(eq_r_j, eq_rho_j);
    let mut acc = BinExt::ZERO;

    let f = sys.consts.len();
    if f > 0 {
        let fv = layout.flat_vars;
        let flat_scale = scale_data * eq_at_index(&r_i[fv..], layout.flat_base >> fv);
        let eq_flat = eq_table(&r_i[..fv]);
        let rho_w_stream = StreamingEq::new(rho_w);
        for i in 0..f {
            let ei = flat_scale * eq_flat[i];
            let coeffs = [ei, ei * gamma, ei * g2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                for &term in sys.row_terms(i, side) {
                    acc ^= coeff * rho_w_stream.eval_at(term.word_index()) * cache.get(term.op);
                }
            }
        }
    }

    for bp in &layout.blocks {
        let blk = &sys.blocks[bp.block_idx];
        let tv = bp.tpl_vars;
        let iv = bp.inst_vars;
        let cv = tv + iv;
        let block_scale = scale_data * eq_at_index(&r_i[cv..], bp.row_base >> cv);
        let eq_r_t = eq_table(&r_i[..tv]);
        let r_r = &r_i[tv..cv];

        // 1. Fold all template terms onto each affine reference in `O(|template|)`.
        let mut ref_coeff = vec![BinExt::ZERO; blk.refs.len()];
        for t in 0..blk.template_rows() {
            let et = eq_r_t[t];
            let coeffs = [et, et * gamma, et * g2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                for &term in blk.row_terms(t, side) {
                    let code = term.word_idx as usize;
                    if matches!(blk.refs[code], WordBlockRef::Affine { .. }) {
                        ref_coeff[code] ^= coeff * cache.get(term.op);
                    }
                }
            }
        }

        // Collect nonzero affine `(stride, off, coeff)` triples and merge duplicates.
        let mut affine: Vec<(usize, usize, BinExt)> = Vec::new();
        for (code, &rf) in blk.refs.iter().enumerate() {
            let c = ref_coeff[code];
            if c == BinExt::ZERO {
                continue;
            }
            if let WordBlockRef::Affine { off, stride } = rf {
                affine.push((stride, off, c));
            }
        }
        if affine.is_empty() {
            continue;
        }
        if blk.count == 1 {
            let mut sum = BinExt::ZERO;
            for &(_, off, c) in &affine {
                sum ^= c * eq_at_index(rho_w, off);
            }
            acc ^= block_scale * sum;
            continue;
        }
        affine.sort_unstable_by_key(|&(stride, off, _)| (stride, off));
        let mut merged: Vec<(usize, usize, BinExt)> = Vec::with_capacity(affine.len());
        for (stride, off, c) in affine {
            if let Some(last) = merged.last_mut()
                && last.0 == stride
                && last.1 == off
            {
                last.2 ^= c;
            } else {
                merged.push((stride, off, c));
            }
        }

        let mut block_sum = BinExt::ZERO;
        let mut pos = 0usize;
        while pos < merged.len() {
            let stride = merged[pos].0;
            let mut end = pos + 1;
            while end < merged.len() && merged[end].0 == stride {
                end += 1;
            }
            let group = &merged[pos..end];
            pos = end;

            if stride == 0 {
                let mut g_sum = BinExt::ZERO;
                for &(_, off, c) in group {
                    if c != BinExt::ZERO {
                        g_sum ^= c * eq_at_index(rho_w, off);
                    }
                }
                block_sum ^= g_sum * eq_prefix_sum(r_r, blk.count);
                continue;
            }

            // Factor out `stride = s_odd << tz` so power-of-2 strides collapse to `s_odd = 1`
            // and even strides halve carry states by `2^tz`.
            let tz = stride.trailing_zeros() as usize;
            let s_odd = stride >> tz;
            let rho_lo = &rho_w[..tz];
            let rho_hi = &rho_w[tz..];
            let lo_mask = (1usize << tz) - 1;
            let max_gap = s_odd.max(64);

            // Split sorted offsets into bounded-span clusters so widely separated offsets never
            // inflate carry-state tables.
            let mut c_start = 0usize;
            while c_start < group.len() {
                let base_hi = group[c_start].1 >> tz;
                let mut c_end = c_start + 1;
                while c_end < group.len() && (group[c_end].1 >> tz) - base_hi <= max_gap {
                    c_end += 1;
                }
                let cluster = &group[c_start..c_end];
                c_start = c_end;

                let span_hi = (cluster[cluster.len() - 1].1 >> tz) - base_hi;
                let d_len = span_hi + 1;
                let mut init_dp = vec![BinExt::ZERO; d_len];
                let mut active = false;
                for &(_, off, c) in cluster {
                    if c == BinExt::ZERO {
                        continue;
                    }
                    let lo_wt = if tz == 0 { BinExt::ONE } else { eq_at_index(rho_lo, off & lo_mask) };
                    let w = c * lo_wt;
                    if w != BinExt::ZERO {
                        init_dp[(off >> tz) - base_hi] ^= w;
                        active = true;
                    }
                }
                if !active {
                    continue;
                }
                block_sum ^= eval_affine_cluster_sum(r_r, blk.count, rho_hi, base_hi, s_odd, &init_dp);
            }
        }
        acc ^= block_scale * block_sum;
    }

    acc
}

/// Fast bit-packed outer degree-3 zerocheck prover for
/// `sum_{x in {0,1}^vars} E(x) * (A(x) * B(x) + C(x)) = 0` where `A, B, C` are bit-packed in
/// `u64` words (1 word per 64 entries, matching `(j: 6, i: row_vars, l: lane_vars)`).
///
/// Round 0 reads packed bits directly via a 64-entry lookup table for `x = 2, 3`, halving peak
/// `BinExt` allocation (`2^(vars - 1)` instead of `2^vars`).
fn prove_bitpacked_outer_zerocheck(
    vars: usize,
    e_tbl: Vec<BinExt>,
    a_words: &[u64],
    b_words: &[u64],
    c_words: &[u64],
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<Vec<BinExt>>, Vec<BinExt>, [BinExt; 3]) {
    assert!(vars >= BIT_VARS);
    let size = 1usize << vars;
    let half = size / 2;
    assert_eq!(e_tbl.len(), size);
    assert_eq!(a_words.len(), size >> 6);
    assert_eq!(b_words.len(), size >> 6);
    assert_eq!(c_words.len(), size >> 6);

    let x2 = BinExt::domain_node(2);
    let x3 = BinExt::domain_node(3);

    let lin_bit = |b0: usize, b1: usize, x: BinExt| -> BinExt {
        match (b0, b1) {
            (0, 0) => BinExt::ZERO,
            (1, 1) => BinExt::ONE,
            (0, 1) => x,
            _ => BinExt::ONE ^ x,
        }
    };
    let mut lut2 = [BinExt::ZERO; 64];
    let mut lut3 = [BinExt::ZERO; 64];
    for mask in 0..64usize {
        let (a0, a1) = (mask & 1, (mask >> 1) & 1);
        let (b0, b1) = ((mask >> 2) & 1, (mask >> 3) & 1);
        let (c0, c1) = ((mask >> 4) & 1, (mask >> 5) & 1);
        lut2[mask] = (lin_bit(a0, a1, x2) * lin_bit(b0, b1, x2)) ^ lin_bit(c0, c1, x2);
        lut3[mask] = (lin_bit(a0, a1, x3) * lin_bit(b0, b1, x3)) ^ lin_bit(c0, c1, x3);
    }

    let mut rounds = Vec::with_capacity(vars);
    let mut challenges = Vec::with_capacity(vars);

    let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
    for w_idx in 0..(size >> 6) {
        let (aw, bw, cw) = (a_words[w_idx], b_words[w_idx], c_words[w_idx]);
        let base_pair = w_idx << 5;
        for p in 0..32usize {
            let sh = p << 1;
            let a_pair = ((aw >> sh) & 3) as usize;
            let b_pair = ((bw >> sh) & 3) as usize;
            let c_pair = ((cw >> sh) & 3) as usize;
            let idx = a_pair | (b_pair << 2) | (c_pair << 4);
            let k = base_pair | p;
            let (e0, e1) = (e_tbl[2 * k], e_tbl[2 * k + 1]);
            if ((a_pair & b_pair ^ c_pair) & 1) != 0 {
                s0 ^= e0;
            }
            if ((a_pair & b_pair ^ c_pair) & 2) != 0 {
                s1 ^= e1;
            }
            if idx != 0 {
                let de = e0 ^ e1;
                s2 ^= (e0 ^ (x2 * de)) * lut2[idx];
                s3 ^= (e0 ^ (x3 * de)) * lut3[idx];
            }
        }
    }
    let msg0 = encode_round_evals(&[s0, s1, s2, s3]);
    t.absorb_ext(label, &msg0);
    let r0 = t.challenge_ext();
    rounds.push(msg0);
    challenges.push(r0);

    let fold_pair_bit = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
    let mut e = fold(&e_tbl, r0);
    let mut a = Vec::with_capacity(half);
    let mut b = Vec::with_capacity(half);
    let mut c = Vec::with_capacity(half);
    for w_idx in 0..(size >> 6) {
        let (aw, bw, cw) = (a_words[w_idx], b_words[w_idx], c_words[w_idx]);
        for p in 0..32usize {
            let sh = p << 1;
            a.push(fold_pair_bit[((aw >> sh) & 3) as usize]);
            b.push(fold_pair_bit[((bw >> sh) & 3) as usize]);
            c.push(fold_pair_bit[((cw >> sh) & 3) as usize]);
        }
    }

    for _ in 1..vars {
        let cur_half = e.len() / 2;
        let (mut r_s0, mut r_s1, mut r_s2, mut r_s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for k in 0..cur_half {
            let (e0, e1) = (e[2 * k], e[2 * k + 1]);
            let (a0, a1) = (a[2 * k], a[2 * k + 1]);
            let (b0, b1) = (b[2 * k], b[2 * k + 1]);
            let (c0, c1) = (c[2 * k], c[2 * k + 1]);
            r_s0 ^= e0 * ((a0 * b0) ^ c0);
            r_s1 ^= e1 * ((a1 * b1) ^ c1);
            let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
            r_s2 ^= (e0 ^ (x2 * de)) * (((a0 ^ (x2 * da)) * (b0 ^ (x2 * db))) ^ (c0 ^ (x2 * dc)));
            r_s3 ^= (e0 ^ (x3 * de)) * (((a0 ^ (x3 * da)) * (b0 ^ (x3 * db))) ^ (c0 ^ (x3 * dc)));
        }
        let msg = encode_round_evals(&[r_s0, r_s1, r_s2, r_s3]);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        challenges.push(r);
        e = fold(&e, r);
        a = fold(&a, r);
        b = fold(&b, r);
        c = fold(&c, r);
    }

    (rounds, challenges, [a[0], b[0], c[0]])
}

/// Characteristic-2 quadratic sumcheck step: `g(r)` from `g(0) = c0`, leading `c2`, `g(0) + g(1) = claim`.
#[inline]
fn quad_next_claim(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

/// Degree-2 sumcheck of `sum_x w(x) * m(x)` sending `[c0, c2]` per round.
fn prove_quad_inner(
    mut w: Vec<BinExt>,
    mut m: Vec<BinExt>,
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    assert_eq!(w.len(), m.len());
    assert!(w.len().is_power_of_two());
    let vars = w.len().trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let msg = pair_products_c02(&w, &m);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

/// Bit-packed round-0 variant of [`prove_quad_inner`] when `m` is a packed bit slice `seg_words`.
fn prove_quad_inner_bits(
    mut w: Vec<BinExt>,
    seg_words: &[u64],
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let size = w.len();
    assert!(size >= 64 && size.is_power_of_two() && seg_words.len() == (size >> 6));
    let vars = size.trailing_zeros() as usize;
    let half = size / 2;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);

    let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
    for (w_idx, &word) in seg_words.iter().enumerate() {
        let base_pair = w_idx << 5;
        for p in 0..32usize {
            let bits = (word >> (p << 1)) & 3;
            if bits == 0 {
                continue;
            }
            let k = base_pair | p;
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            if (bits & 1) != 0 {
                c0 ^= w0;
            }
            if bits == 1 || bits == 2 {
                c2 ^= w0 ^ w1;
            }
        }
    }
    let msg0 = [c0, c2];
    t.absorb_ext(label, &msg0);
    let r0 = t.challenge_ext();
    rounds.push(msg0);
    point.push(r0);

    let fold_bit = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
    let mut m = Vec::with_capacity(half);
    for &word in seg_words {
        for p in 0..32usize {
            m.push(fold_bit[((word >> (p << 1)) & 3) as usize]);
        }
    }
    w = fold(&w, r0);

    for _ in 1..vars {
        let msg = pair_products_c02(&w, &m);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

fn verify_quad_inner(
    mut claim: BinExt,
    rounds: &[[BinExt; 2]],
    expected_vars: usize,
    label: &[u8],
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, BinExt)> {
    if rounds.len() != expected_vars {
        return None;
    }
    let mut point = Vec::with_capacity(expected_vars);
    for &msg in rounds {
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        claim = quad_next_claim(claim, msg, r);
        point.push(r);
    }
    Some((point, claim))
}

fn write_quad_rounds(w: &mut Writer, rounds: &[[BinExt; 2]]) {
    w.u32(rounds.len());
    for pair in rounds {
        w.exts(pair);
    }
}

fn read_quad_rounds(r: &mut Reader<'_>) -> Option<Vec<[BinExt; 2]>> {
    let count = r.u32()?;
    let elems = r.exts(count.checked_mul(2)?)?;
    Some(elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect())
}

// ------------------------------------------------------------------------------------------------
// Transparent single-lane coprocessor (`WordAndCo`)
// ------------------------------------------------------------------------------------------------

/// Transparent proof produced by [`WordAndCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordAndProof {
    /// `6 + row_vars` degree-3 zerocheck rounds (`3` elements per round).
    pub outer: Vec<Vec<BinExt>>,
    /// `[A~(r), B~(r), C~(r)]` at `r = (r_j, r_i)`.
    pub finals: [BinExt; 3],
    /// `6 + word_vars` degree-2 transpose sumcheck rounds (`[c0, c2]` per round).
    pub inner: Vec<[BinExt; 2]>,
    /// Final committed segment evaluation `m_seg~(rho)`.
    pub seg_val: BinExt,
}

impl WordAndProof {
    pub fn byte_len(&self) -> usize {
        let outer_elems: usize = self.outer.iter().map(Vec::len).sum();
        BIN_EXT_BYTES * (outer_elems + 3 + 2 * self.inner.len() + 1)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.rounds(&self.outer);
        w.exts(&self.finals);
        write_quad_rounds(&mut w, &self.inner);
        w.ext(self.seg_val);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let outer = r.rounds()?;
        let finals: [BinExt; 3] = r.exts(3)?.try_into().ok()?;
        let inner = read_quad_rounds(&mut r)?;
        let seg_val = r.ext()?;
        r.finish()?;
        Some(Self { outer, finals, inner, seg_val })
    }
}

/// Transparent 64-bit word `BitAnd`/`Shift` coprocessor on one `6 + word_vars`-bit segment
/// (zero blinding half, 2x smaller segment than [`WordAndZkCo`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordAndCo<'a> {
    pub system: &'a WordSystem,
    pub seg: SegId,
    digest: [u8; 32],
}

impl<'a> WordAndCo<'a> {
    pub fn segment_vars(system: &WordSystem) -> usize {
        system.transparent_segment_vars()
    }

    pub fn new(layout: &Layout, name: &str, system: &'a WordSystem) -> Result<Self, WordOpsError> {
        system.validate()?;
        let seg = layout.id(name).ok_or(WordOpsError::Segment)?;
        if layout.segment(seg).vars != system.transparent_segment_vars() {
            return Err(WordOpsError::Segment);
        }
        Ok(Self { system, seg, digest: system.digest() })
    }

    /// Fill `self.seg` inside `table_words` with `witness` words (zero-padded to `2^word_vars`).
    pub fn fill(&self, layout: &Layout, witness: &[u64], table_words: &mut [u64]) {
        assert_eq!(witness.len(), self.system.word_count);
        let seg_words = &mut table_words[layout.word_range(self.seg)];
        seg_words[..witness.len()].copy_from_slice(witness);
        seg_words[witness.len()..].fill(0);
    }

    /// Global bit position in the spine table of bit `bit_idx in 0..64` of witness word `word_idx`.
    pub fn bit_position(&self, layout: &Layout, word_idx: usize, bit_idx: usize) -> usize {
        assert!(word_idx < self.system.word_count && bit_idx < 64);
        layout.position(self.seg, (word_idx << BIT_VARS) | bit_idx)
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), WordOpsError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.system.transparent_segment_vars()) {
            return Err(WordOpsError::Segment);
        }
        t.absorb(LABEL_PLAIN, &self.digest);
        t.absorb(LABEL_PLAIN, &(self.seg.0 as u64).to_le_bytes());
        let tau_j = t.challenge_exts(BIT_VARS);
        let tau_i = t.challenge_exts(self.system.transparent_row_vars());
        Ok((tau_j, tau_i))
    }
}

impl CoProver for WordAndCo<'_> {
    type Proof = WordAndProof;
    type Error = WordOpsError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(WordAndProof, Vec<Claim>), WordOpsError> {
        let (tau_j, tau_i) = self.bind(table.layout, t)?;
        let seg_words = table.segment(self.seg);
        let row_layout = RowLayout::from_system(self.system);
        let rv = row_layout.row_vars_transparent();
        let rows_pad = 1usize << rv;

        let mut a_words = vec![0u64; rows_pad];
        let mut b_words = vec![0u64; rows_pad];
        let mut c_words = vec![0u64; rows_pad];
        let eq_tau_j = eq_table(&tau_j);
        let eq_tau_i = eq_table(&tau_i);
        let mut e_tbl = vec![BinExt::ZERO; rows_pad << BIT_VARS];

        for bp in &row_layout.blocks {
            let blk = &self.system.blocks[bp.block_idx];
            let t_rows = blk.template_rows();
            for r in 0..blk.count {
                for t_idx in 0..t_rows {
                    let row = bp.row_base | (r << bp.tpl_vars) | t_idx;
                    let [va, vb, vc] = blk.eval_instance_row(r, t_idx, seg_words);
                    a_words[row] = va;
                    b_words[row] = vb;
                    c_words[row] = vc;
                    let eti = eq_tau_i[row];
                    let base = row << BIT_VARS;
                    for j in 0..64 {
                        e_tbl[base | j] = eti * eq_tau_j[j];
                    }
                }
            }
        }
        for i in 0..self.system.consts.len() {
            let row = row_layout.flat_base | i;
            let [va, vb, vc] = self.system.eval_flat_row(i, seg_words);
            a_words[row] = va;
            b_words[row] = vb;
            c_words[row] = vc;
            let eti = eq_tau_i[row];
            let base = row << BIT_VARS;
            for j in 0..64 {
                e_tbl[base | j] = eti * eq_tau_j[j];
            }
        }

        let (outer, r_outer, finals) = prove_bitpacked_outer_zerocheck(
            BIT_VARS + rv,
            e_tbl,
            &a_words,
            &b_words,
            &c_words,
            LABEL_PLAIN_OUTER,
            t,
        );
        t.absorb_ext(LABEL_PLAIN_FINALS, &finals);
        let gamma = t.challenge_ext();

        let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
        let r_i = &r_outer[BIT_VARS..];
        let mut w_tbl = vec![BinExt::ZERO; 1usize << self.system.transparent_segment_vars()];
        accumulate_step_weights(self.system, &eq_r_j, r_i, BinExt::ONE, gamma, &mut w_tbl);

        let (inner, rho, seg_val) = prove_quad_inner_bits(w_tbl, seg_words, LABEL_PLAIN_INNER, t);
        debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho));
        t.absorb_ext(LABEL_PLAIN_VAL, &[seg_val]);

        let claim = (table.layout.lift(self.seg, &rho), seg_val);
        Ok((WordAndProof { outer, finals, inner, seg_val }, vec![claim]))
    }
}

impl CoVerifier for WordAndCo<'_> {
    type Proof = WordAndProof;
    type Error = WordOpsError;

    fn verify(&self, layout: &Layout, proof: &WordAndProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WordOpsError> {
        let (tau_j, tau_i) = self.bind(layout, t)?;
        let rv = self.system.transparent_row_vars();
        let (r_outer, f_outer) =
            verify_rounds(t.inner_mut(), LABEL_PLAIN_OUTER, BinExt::ZERO, &proof.outer, BIT_VARS + rv, 3)
                .ok_or(WordOpsError::ProofShape)?;
        t.absorb_ext(LABEL_PLAIN_FINALS, &proof.finals);
        let gamma = t.challenge_ext();

        let r_j = &r_outer[..BIT_VARS];
        let r_i = &r_outer[BIT_VARS..];
        let i_dot = eval_i_dot(self.system, &tau_i, r_i);
        let e_eval = eq_eval(&tau_j, r_j) * i_dot;
        let [va, vb, vc] = proof.finals;
        if f_outer != e_eval * ((va * vb) ^ vc) {
            return Err(WordOpsError::OuterFinal);
        }

        let eq_r_j = eq_table(r_j);
        let const_sum = compute_const_sum(self.system, &eq_r_j, r_i, BinExt::ONE, gamma);
        let g2 = gamma * gamma;
        let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;

        let inner_vars = self.system.transparent_segment_vars();
        let (rho, f_inner) =
            verify_quad_inner(target, &proof.inner, inner_vars, LABEL_PLAIN_INNER, t)
                .ok_or(WordOpsError::ProofShape)?;
        t.absorb_ext(LABEL_PLAIN_VAL, &[proof.seg_val]);

        let eq_rho_j = eq_table(&rho[..BIT_VARS]);
        let rho_w = &rho[BIT_VARS..];
        let w_rho = eval_step_weight(self.system, &eq_r_j, r_i, &eq_rho_j, rho_w, BinExt::ONE, gamma);
        if f_inner != w_rho * proof.seg_val {
            return Err(WordOpsError::InnerFinal);
        }

        Ok(vec![(layout.lift(self.seg, &rho), proof.seg_val)])
    }
}

// ------------------------------------------------------------------------------------------------
// Transparent SIMD multi-lane coprocessor with rank-1 inner collapse (`SimdWordAndCo`)
// ------------------------------------------------------------------------------------------------

/// Transparent SIMD proof produced by [`SimdWordAndCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdWordAndProof {
    /// `6 + row_vars + lane_vars` degree-3 zerocheck rounds (`3` elements per round).
    pub outer: Vec<Vec<BinExt>>,
    /// `[A~(r_j, r_i, rho_lane), B~(r_j, r_i, rho_lane), C~(r_j, r_i, rho_lane)]`.
    pub finals: [BinExt; 3],
    /// `6 + word_vars` degree-2 rank-1 collapsed inner sumcheck rounds (independent of `lane_vars`!).
    pub inner: Vec<[BinExt; 2]>,
    /// Final committed segment evaluation `m_seg~(rho_j || rho_w || rho_lane)`.
    pub seg_val: BinExt,
}

impl SimdWordAndProof {
    pub fn byte_len(&self) -> usize {
        let outer_elems: usize = self.outer.iter().map(Vec::len).sum();
        BIN_EXT_BYTES * (outer_elems + 3 + 2 * self.inner.len() + 1)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.rounds(&self.outer);
        w.exts(&self.finals);
        write_quad_rounds(&mut w, &self.inner);
        w.ext(self.seg_val);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let outer = r.rounds()?;
        let finals: [BinExt; 3] = r.exts(3)?.try_into().ok()?;
        let inner = read_quad_rounds(&mut r)?;
        let seg_val = r.ext()?;
        r.finish()?;
        Some(Self { outer, finals, inner, seg_val })
    }
}

/// Transparent SIMD coprocessor proving `B = 2^lane_vars` (`lane_vars >= 0`) independent lanes of
/// the same [`WordSystem`] packed into one `6 + word_vars + lane_vars`-bit segment:
///
/// * bits `0..6`: bit index `j in 0..64` within a 64-bit word;
/// * bits `6..6 + word_vars`: word index `w in 0..2^word_vars`;
/// * bits `6 + word_vars..6 + word_vars + lane_vars`: lane index `l in 0..2^lane_vars`.
///
/// Because every lane executes the identical [`WordSystem`] and
/// `sum_l eq(rho_lane, l) == 1`, the inner transpose weight factors as
/// `W_step(j, w) * eq(rho_lane, l)`: the prover folds the segment across `rho_lane` (zero field
/// multiplications), runs ONLY `6 + word_vars` inner rounds, and the verifier evaluates
/// `W_step~(rho_j, rho_w)` ONCE in `O(|terms| + log B)` independent of `B = 2^lane_vars`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdWordAndCo<'a> {
    pub system: &'a WordSystem,
    pub seg: SegId,
    pub lane_vars: usize,
    digest: [u8; 32],
}

type SimdChallenges = (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>);

impl<'a> SimdWordAndCo<'a> {
    pub fn segment_vars(system: &WordSystem, lane_vars: usize) -> usize {
        system.simd_segment_vars(lane_vars)
    }

    pub fn new(layout: &Layout, name: &str, system: &'a WordSystem, lane_vars: usize) -> Result<Self, WordOpsError> {
        if !system.blocks.is_empty() {
            return Err(WordOpsError::Segment);
        }
        system.validate()?;
        let seg = layout.id(name).ok_or(WordOpsError::Segment)?;
        if layout.segment(seg).vars != system.simd_segment_vars(lane_vars) {
            return Err(WordOpsError::Segment);
        }
        Ok(Self { system, seg, lane_vars, digest: system.digest() })
    }

    pub fn num_lanes(&self) -> usize {
        1usize << self.lane_vars
    }

    /// Fill `self.seg` inside `table_words` with `2^lane_vars` lane witness slices (each of length
    /// `system.word_count`, zero-padded to `2^word_vars` words per lane).
    pub fn fill<W: AsRef<[u64]>>(&self, layout: &Layout, lanes: &[W], table_words: &mut [u64]) {
        let num_lanes = self.num_lanes();
        assert_eq!(lanes.len(), num_lanes);
        let lane_stride = 1usize << self.system.transparent_word_vars();
        let seg_words = &mut table_words[layout.word_range(self.seg)];
        assert_eq!(seg_words.len(), num_lanes * lane_stride);
        seg_words.fill(0);
        for (l, witness) in lanes.iter().enumerate() {
            let w = witness.as_ref();
            assert_eq!(w.len(), self.system.word_count);
            let off = l << self.system.transparent_word_vars();
            seg_words[off..off + w.len()].copy_from_slice(w);
        }
    }

    /// Global bit position in the spine table of bit `bit_idx in 0..64` of word `word_idx` in `lane`.
    pub fn bit_position(&self, layout: &Layout, lane: usize, word_idx: usize, bit_idx: usize) -> usize {
        assert!(lane < self.num_lanes() && word_idx < self.system.word_count && bit_idx < 64);
        let wv = self.system.transparent_word_vars();
        layout.position(self.seg, (lane << (BIT_VARS + wv)) | (word_idx << BIT_VARS) | bit_idx)
    }

    /// Segment-relative bit stride `6 + word_vars` between consecutive lanes (for [`crate::channel::ChannelPort`]).
    pub fn lane_stride_vars(&self) -> usize {
        BIT_VARS + self.system.transparent_word_vars()
    }

    fn bind(
        &self,
        layout: &Layout,
        t: &mut BinTranscript,
    ) -> Result<SimdChallenges, WordOpsError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.system.simd_segment_vars(self.lane_vars)) {
            return Err(WordOpsError::Segment);
        }
        t.absorb(LABEL_SIMD, &self.digest);
        t.absorb(LABEL_SIMD, &(self.lane_vars as u64).to_le_bytes());
        t.absorb(LABEL_SIMD, &(self.seg.0 as u64).to_le_bytes());
        let tau_j = t.challenge_exts(BIT_VARS);
        let tau_i = t.challenge_exts(self.system.transparent_row_vars());
        let tau_l = t.challenge_exts(self.lane_vars);
        Ok((tau_j, tau_i, tau_l))
    }
}

impl CoProver for SimdWordAndCo<'_> {
    type Proof = SimdWordAndProof;
    type Error = WordOpsError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(SimdWordAndProof, Vec<Claim>), WordOpsError> {
        let (tau_j, tau_i, tau_l) = self.bind(table.layout, t)?;
        let seg_words = table.segment(self.seg);
        let wv = self.system.transparent_word_vars();
        let rv = self.system.transparent_row_vars();
        let lv = self.lane_vars;
        let lane_stride = 1usize << wv;
        let num_lanes = 1usize << lv;
        let m = self.system.num_rows();

        // Evaluate `(A, B, C)` across all `B = 2^lane_vars` lanes in cache-friendly 64-lane batches.
        let total_row_words = num_lanes << rv;
        let mut a_words = vec![0u64; total_row_words];
        let mut b_words = vec![0u64; total_row_words];
        let mut c_words = vec![0u64; total_row_words];
        let mut batch_a = vec![0u64; 64 * m];
        let mut batch_b = vec![0u64; 64 * m];
        let mut batch_c = vec![0u64; 64 * m];
        let mut l0 = 0usize;
        while l0 < num_lanes {
            let take = (num_lanes - l0).min(64);
            let slice_start = l0 * lane_stride;
            let slice_end = (l0 + take) * lane_stride;
            self.system.eval_lanes_64(
                &seg_words[slice_start..slice_end],
                lane_stride,
                take,
                &mut batch_a[..take * m],
                &mut batch_b[..take * m],
                &mut batch_c[..take * m],
            );
            for k in 0..take {
                let dst_off = (l0 + k) << rv;
                let src_off = k * m;
                a_words[dst_off..dst_off + m].copy_from_slice(&batch_a[src_off..src_off + m]);
                b_words[dst_off..dst_off + m].copy_from_slice(&batch_b[src_off..src_off + m]);
                c_words[dst_off..dst_off + m].copy_from_slice(&batch_c[src_off..src_off + m]);
            }
            l0 += take;
        }

        let eq_tau_j = eq_table(&tau_j);
        let eq_tau_i = eq_table(&tau_i);
        let eq_tau_l = eq_table(&tau_l);
        let mut e_tbl = vec![BinExt::ZERO; total_row_words << BIT_VARS];
        for l in 0..num_lanes {
            let etl = eq_tau_l[l];
            let lane_base = (l << rv) << BIT_VARS;
            for i in 0..m {
                let et_li = etl * eq_tau_i[i];
                let row_base = lane_base | (i << BIT_VARS);
                for j in 0..64 {
                    e_tbl[row_base | j] = et_li * eq_tau_j[j];
                }
            }
        }

        let (outer, r_outer, finals) = prove_bitpacked_outer_zerocheck(
            BIT_VARS + rv + lv,
            e_tbl,
            &a_words,
            &b_words,
            &c_words,
            LABEL_SIMD_OUTER,
            t,
        );
        t.absorb_ext(LABEL_SIMD_FINALS, &finals);
        let gamma = t.challenge_ext();

        let r_j = &r_outer[..BIT_VARS];
        let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
        let rho_lane = &r_outer[BIT_VARS + rv..];

        // Rank-1 inner collapse: fold segment bits across `rho_lane` with ZERO field muls!
        let step_bits = 1usize << (BIT_VARS + wv);
        let eq_rho_lane = eq_table(rho_lane);
        let mut m_folded = vec![BinExt::ZERO; step_bits];
        for l in 0..num_lanes {
            let erl = eq_rho_lane[l];
            if erl == BinExt::ZERO {
                continue;
            }
            let lane_words = &seg_words[(l << wv)..((l + 1) << wv)];
            for (w_idx, &word) in lane_words.iter().enumerate() {
                let mut x = word;
                let base = w_idx << BIT_VARS;
                while x != 0 {
                    let j = x.trailing_zeros() as usize;
                    m_folded[base | j] ^= erl;
                    x &= x - 1;
                }
            }
        }

        let eq_r_j = eq_table(r_j);
        let mut w_step = vec![BinExt::ZERO; step_bits];
        accumulate_step_weights(self.system, &eq_r_j, r_i, BinExt::ONE, gamma, &mut w_step);

        let (inner, rho_step, seg_val) = prove_quad_inner(w_step, m_folded, LABEL_SIMD_INNER, t);
        let mut rho_full = Vec::with_capacity(BIT_VARS + wv + lv);
        rho_full.extend_from_slice(&rho_step);
        rho_full.extend_from_slice(rho_lane);
        debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho_full));
        t.absorb_ext(LABEL_SIMD_VAL, &[seg_val]);

        let claim = (table.layout.lift(self.seg, &rho_full), seg_val);
        Ok((SimdWordAndProof { outer, finals, inner, seg_val }, vec![claim]))
    }
}

impl CoVerifier for SimdWordAndCo<'_> {
    type Proof = SimdWordAndProof;
    type Error = WordOpsError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &SimdWordAndProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, WordOpsError> {
        let (tau_j, tau_i, tau_l) = self.bind(layout, t)?;
        let rv = self.system.transparent_row_vars();
        let wv = self.system.transparent_word_vars();
        let lv = self.lane_vars;

        let (r_outer, f_outer) =
            verify_rounds(t.inner_mut(), LABEL_SIMD_OUTER, BinExt::ZERO, &proof.outer, BIT_VARS + rv + lv, 3)
                .ok_or(WordOpsError::ProofShape)?;
        t.absorb_ext(LABEL_SIMD_FINALS, &proof.finals);
        let gamma = t.challenge_ext();

        let r_j = &r_outer[..BIT_VARS];
        let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
        let rho_lane = &r_outer[BIT_VARS + rv..];

        let i_dot = eval_i_dot(self.system, &tau_i, r_i);
        let e_eval = eq_eval(&tau_j, r_j) * i_dot * eq_eval(&tau_l, rho_lane);
        let [va, vb, vc] = proof.finals;
        if f_outer != e_eval * ((va * vb) ^ vc) {
            return Err(WordOpsError::OuterFinal);
        }

        // Rank-1 inner collapse: `sum_l eq(rho_lane, l) == 1`, so `const_sum` and `W_step` are
        // evaluated ONCE in `O(|terms| + log B)` completely independent of `B = 2^lane_vars`!
        let eq_r_j = eq_table(r_j);
        let const_sum = compute_const_sum(self.system, &eq_r_j, r_i, BinExt::ONE, gamma);
        let g2 = gamma * gamma;
        let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;

        let (rho_step, f_inner) =
            verify_quad_inner(target, &proof.inner, BIT_VARS + wv, LABEL_SIMD_INNER, t)
                .ok_or(WordOpsError::ProofShape)?;
        t.absorb_ext(LABEL_SIMD_VAL, &[proof.seg_val]);

        let eq_rho_j = eq_table(&rho_step[..BIT_VARS]);
        let rho_w = &rho_step[BIT_VARS..];
        let w_rho = eval_step_weight(self.system, &eq_r_j, r_i, &eq_rho_j, rho_w, BinExt::ONE, gamma);
        if f_inner != w_rho * proof.seg_val {
            return Err(WordOpsError::InnerFinal);
        }

        let mut rho_full = Vec::with_capacity(BIT_VARS + wv + lv);
        rho_full.extend_from_slice(&rho_step);
        rho_full.extend_from_slice(rho_lane);
        Ok(vec![(layout.lift(self.seg, &rho_full), proof.seg_val)])
    }
}

// ------------------------------------------------------------------------------------------------
// Ragged characteristic-2 multi-region SIMD coprocessor (`RaggedSimdWordAndCo`)
// ------------------------------------------------------------------------------------------------

/// Region descriptor for [`RaggedSimdWordAndCo`], pairing a committed spine segment [`SegId`],
/// `lane_vars` (`B_m = 2^lane_vars` lanes), and its flat CSR [`WordSystem`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RaggedRegionSpec<'a> {
    pub seg: SegId,
    pub lane_vars: usize,
    pub system: &'a WordSystem,
}

impl<'a> RaggedRegionSpec<'a> {
    #[inline]
    pub const fn new(seg: SegId, lane_vars: usize, system: &'a WordSystem) -> Self {
        Self { seg, lane_vars, system }
    }

    /// Segment bit dimension `6 + transparent_word_vars + lane_vars`.
    #[inline]
    pub fn segment_vars(&self) -> usize {
        self.system.simd_segment_vars(self.lane_vars)
    }

    /// Physical outer hypercube dimension `w_m = 6 + transparent_row_vars + lane_vars`.
    #[inline]
    pub fn outer_vars(&self) -> usize {
        BIT_VARS + self.system.transparent_row_vars() + self.lane_vars
    }

    /// Number of lanes `B_m = 2^lane_vars`.
    #[inline]
    pub fn num_lanes(&self) -> usize {
        1usize << self.lane_vars
    }
}

/// Transparent multi-region ragged proof produced by [`RaggedSimdWordAndCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaggedSimdWordAndProof {
    /// `W = max_m (6 + row_vars_m + lane_vars_m)` shared degree-3 zerocheck rounds (`3` elements per round).
    pub outer: Vec<Vec<BinExt>>,
    /// Per-region `[A_m~(r_m), B_m~(r_m), C_m~(r_m)]` at `r_m = r_outer[..w_m]`.
    pub finals: Vec<[BinExt; 3]>,
    /// Per-region `6 + word_vars_m` degree-2 rank-1 collapsed inner sumcheck rounds.
    pub inners: Vec<Vec<[BinExt; 2]>>,
    /// Per-region final committed segment evaluation `m_{seg,m}~(rho_{step,m} || rho_{lane,m})`.
    pub seg_vals: Vec<BinExt>,
}

impl RaggedSimdWordAndProof {
    /// Number of active regions proved in this ragged batch.
    #[inline]
    pub fn num_regions(&self) -> usize {
        self.finals.len()
    }

    /// Field-element payload byte length (excluding `u32` framing headers).
    pub fn byte_len(&self) -> usize {
        let outer_elems: usize = self.outer.iter().map(Vec::len).sum();
        let inner_rounds: usize = self.inners.iter().map(Vec::len).sum();
        let k = self.finals.len();
        BIN_EXT_BYTES * (outer_elems + 4 * k + 2 * inner_rounds)
    }

    /// Canonical little-endian binary serialization.
    pub fn to_bytes(&self) -> Vec<u8> {
        let k = self.finals.len();
        assert!(k >= 1 && self.inners.len() == k && self.seg_vals.len() == k);
        let mut w = Writer::default();
        w.rounds(&self.outer);
        w.u32(k);
        for fin in &self.finals {
            w.exts(fin);
        }
        for inner in &self.inners {
            write_quad_rounds(&mut w, inner);
        }
        w.exts(&self.seg_vals);
        w.0
    }

    /// Canonical little-endian binary decoder; rejects empty region lists, truncated/trailing bytes,
    /// and oversized headers prior to buffer allocation.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let outer = r.rounds()?;
        let k = r.u32()?;
        if k == 0 {
            return None;
        }
        let min_rem = k.checked_mul(4 * BIN_EXT_BYTES + 4)?;
        if r.0.len() < min_rem {
            return None;
        }
        let flat_finals = r.exts(k.checked_mul(3)?)?;
        let finals: Vec<[BinExt; 3]> = flat_finals.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let mut inners = Vec::with_capacity(k);
        for _ in 0..k {
            inners.push(read_quad_rounds(&mut r)?);
        }
        let seg_vals = r.exts(k)?;
        r.finish()?;
        Some(Self { outer, finals, inners, seg_vals })
    }
}

struct RaggedPackedRegion {
    w_m: usize,
    a_words: Vec<u64>,
    b_words: Vec<u64>,
    c_words: Vec<u64>,
}

/// Build `scale * eq_table(point)` directly in `O(2^point.len())` time and memory without
/// allocating an unscaled temporary table.
fn scaled_eq_table(point: &[BinExt], scale: BinExt) -> Vec<BinExt> {
    let mut out = vec![BinExt::ZERO; 1usize << point.len()];
    out[0] = scale;
    let mut len = 1usize;
    for &r in point {
        for i in 0..len {
            let v = out[i];
            let hi = v * r;
            out[i] = v ^ hi;
            out[i + len] = hi;
        }
        len <<= 1;
    }
    out
}

/// Ragged characteristic-2 outer degree-3 zerocheck prover over `GF(2^320)`:
/// proves `sum_{x in {0,1}^W} eq(tau, x) * sum_{m < K} alpha^m * chi_m(x_{w_m..W}) * (A_m(x_{..w_m}) B_m(x_{..w_m}) + C_m(x_{..w_m})) = 0`
/// in `O(sum_m 2^{w_m})` time and memory with zero array padding to `2^W`.
fn prove_ragged_outer_zerocheck(
    w_max: usize,
    tau: &[BinExt],
    alpha_pow: &[BinExt],
    region_words: Vec<RaggedPackedRegion>,
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<Vec<BinExt>>, Vec<BinExt>, Vec<[BinExt; 3]>) {
    let k_reg = region_words.len();
    assert!(k_reg >= 1 && w_max >= BIT_VARS && tau.len() == w_max && alpha_pow.len() == k_reg);

    let x2 = BinExt::domain_node(2);
    let x3 = BinExt::domain_node(3);

    let lin_bit = |b0: usize, b1: usize, x: BinExt| -> BinExt {
        match (b0, b1) {
            (0, 0) => BinExt::ZERO,
            (1, 1) => BinExt::ONE,
            (0, 1) => x,
            _ => BinExt::ONE ^ x,
        }
    };
    let mut lut2 = [BinExt::ZERO; 64];
    let mut lut3 = [BinExt::ZERO; 64];
    for mask in 0..64usize {
        let (a0, a1) = (mask & 1, (mask >> 1) & 1);
        let (b0, b1) = ((mask >> 2) & 1, (mask >> 3) & 1);
        let (c0, c1) = ((mask >> 4) & 1, (mask >> 5) & 1);
        lut2[mask] = (lin_bit(a0, a1, x2) * lin_bit(b0, b1, x2)) ^ lin_bit(c0, c1, x2);
        lut3[mask] = (lin_bit(a0, a1, x3) * lin_bit(b0, b1, x3)) ^ lin_bit(c0, c1, x3);
    }

    // Precompute `suf_tau0[u] = prod_{q = u .. W - 1} (1 + tau[q])` in `O(W)` muls.
    let mut suf_tau0 = vec![BinExt::ONE; w_max + 1];
    for q in (0..w_max).rev() {
        suf_tau0[q] = suf_tau0[q + 1] * (BinExt::ONE ^ tau[q]);
    }

    let mut rounds = Vec::with_capacity(w_max);
    let mut challenges = Vec::with_capacity(w_max);

    // Round 0: bit-packed scan across all active regions (`w_m >= 6`).
    // Each region allocates only `eq_table(&tau[..w_m]) * suf_tau0[w_m]` (`2^{w_m}` entries,
    // dropped immediately after scanning region `m`), so peak memory is strictly `O(sum_m 2^{w_m})`
    // and never allocates a full `2^W` table.
    let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
    for (m, reg) in region_words.iter().enumerate() {
        assert!(reg.w_m >= BIT_VARS && reg.w_m <= w_max);
        let words_m = 1usize << (reg.w_m - BIT_VARS);
        assert_eq!(reg.a_words.len(), words_m);
        assert_eq!(reg.b_words.len(), words_m);
        assert_eq!(reg.c_words.len(), words_m);
        let e_m = scaled_eq_table(&tau[..reg.w_m], suf_tau0[reg.w_m]);
        let [m_s0, m_s1, m_s2, m_s3] = dsig_field::par::fold_range(
            words_m,
            256,
            || [BinExt::ZERO; 4],
            |mut acc, w_idx| {
                let (aw, bw, cw) = (reg.a_words[w_idx], reg.b_words[w_idx], reg.c_words[w_idx]);
                if (aw | bw | cw) == 0 {
                    return acc;
                }
                let base_pair = w_idx << 5;
                for p in 0..32usize {
                    let sh = p << 1;
                    let a_pair = ((aw >> sh) & 3) as usize;
                    let b_pair = ((bw >> sh) & 3) as usize;
                    let c_pair = ((cw >> sh) & 3) as usize;
                    let idx = a_pair | (b_pair << 2) | (c_pair << 4);
                    if idx == 0 {
                        continue;
                    }
                    let k = base_pair | p;
                    let (e0, e1) = (e_m[2 * k], e_m[2 * k + 1]);
                    if ((a_pair & b_pair ^ c_pair) & 1) != 0 {
                        acc[0] ^= e0;
                    }
                    if ((a_pair & b_pair ^ c_pair) & 2) != 0 {
                        acc[1] ^= e1;
                    }
                    let de = e0 ^ e1;
                    let e2 = e0 ^ de.mul_node(2);
                    let e3 = e2 ^ de;
                    acc[2] ^= e2 * lut2[idx];
                    acc[3] ^= e3 * lut3[idx];
                }
                acc
            },
            |x, y| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2], x[3] ^ y[3]],
        );
        let am = alpha_pow[m];
        s0 ^= am * m_s0;
        s1 ^= am * m_s1;
        s2 ^= am * m_s2;
        s3 ^= am * m_s3;
    }
    let msg0 = encode_round_evals(&[s0, s1, s2, s3]);
    t.absorb_ext(label, &msg0);
    let r0 = t.challenge_ext();
    rounds.push(msg0);
    challenges.push(r0);

    // Unpack each region `m` to length `2^{w_m - 1}` (`w_m >= 6`), alongside its own folded
    // `e_m = eq_table(&tau[1..w_m]) * (1 + tau[0] + r0) * suf_tau0[w_m]` (`2^{w_m - 1}` entries).
    let fold_pair_bit = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
    let mut eq_prefix_prod = BinExt::ONE ^ tau[0] ^ r0;

    let mut active: Vec<(usize, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>)> = Vec::with_capacity(k_reg);
    for reg in region_words {
        let half_m = 1usize << (reg.w_m - 1);
        let e_m = scaled_eq_table(&tau[1..reg.w_m], eq_prefix_prod * suf_tau0[reg.w_m]);
        let mut a = vec![BinExt::ZERO; half_m];
        let mut b = vec![BinExt::ZERO; half_m];
        let mut c = vec![BinExt::ZERO; half_m];
        for (w_idx, ((&aw, &bw), &cw)) in reg.a_words.iter().zip(&reg.b_words).zip(&reg.c_words).enumerate() {
            if (aw | bw | cw) == 0 {
                continue;
            }
            let base = w_idx << 5;
            for p in 0..32usize {
                let sh = p << 1;
                a[base | p] = fold_pair_bit[((aw >> sh) & 3) as usize];
                b[base | p] = fold_pair_bit[((bw >> sh) & 3) as usize];
                c[base | p] = fold_pair_bit[((cw >> sh) & 3) as usize];
            }
        }
        active.push((reg.w_m, e_m, a, b, c));
    }

    let mut finals = vec![[BinExt::ZERO; 3]; k_reg];
    let mut finished_pref = BinExt::ZERO;

    for round_idx in 1..w_max {
        // O(1) total contribution across ALL regions that have already folded to scalars (`w_m <= round_idx`).
        let (mut r_s0, mut r_s1, mut r_s2, mut r_s3) = if finished_pref == BinExt::ZERO {
            (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO)
        } else {
            let scale = finished_pref * suf_tau0[round_idx + 1];
            let one_plus_tau = BinExt::ONE ^ tau[round_idx];
            (
                scale * one_plus_tau,
                BinExt::ZERO,
                scale * (one_plus_tau ^ x2) * (BinExt::ONE ^ x2),
                scale * (one_plus_tau ^ x3) * (BinExt::ONE ^ x3),
            )
        };

        for (m, (_, e_m, a, b, c)) in active.iter().enumerate() {
            if a.is_empty() {
                continue;
            }
            let cur_half = a.len() / 2;
            // Over GF(2^320), `x2 = GF2_64(2)` and `x3 = GF2_64(3) = x2 ^ 1`, so `x2^2 ^ x2 = x3^2 ^ x3 = GF2_64(6)`,
            // cutting each pair from 16 full extension-field multiplications down to 7!
            let [m_s0, m_s1, m_s2, m_s3] = dsig_field::par::fold_range(
                cur_half,
                1024,
                || [BinExt::ZERO; 4],
                |mut acc, k| {
                    let (e0, e1) = (e_m[2 * k], e_m[2 * k + 1]);
                    let (a0, a1) = (a[2 * k], a[2 * k + 1]);
                    let (b0, b1) = (b[2 * k], b[2 * k + 1]);
                    let (c0, c1) = (c[2 * k], c[2 * k + 1]);
                    let q0 = (a0 * b0) ^ c0;
                    let q1 = (a1 * b1) ^ c1;
                    acc[0] ^= e0 * q0;
                    acc[1] ^= e1 * q1;
                    let de = e0 ^ e1;
                    let e2 = e0 ^ de.mul_node(2);
                    let e3 = e2 ^ de;
                    let dq = q0 ^ q1;
                    let p_delta = (a0 ^ a1) * (b0 ^ b1);
                    let q2 = q0 ^ dq.mul_node(2) ^ p_delta.mul_node(6);
                    let q3 = q2 ^ dq;
                    acc[2] ^= e2 * q2;
                    acc[3] ^= e3 * q3;
                    acc
                },
                |x, y| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2], x[3] ^ y[3]],
            );
            let am = alpha_pow[m];
            r_s0 ^= am * m_s0;
            r_s1 ^= am * m_s1;
            r_s2 ^= am * m_s2;
            r_s3 ^= am * m_s3;
        }

        let msg = encode_round_evals(&[r_s0, r_s1, r_s2, r_s3]);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        challenges.push(r);

        // Advance `finished_pref` on existing finished regions by `eq(tau_t, r) * (1 + r)` before
        // adding regions whose array folding completes at `round_idx + 1 == w_m`.
        let eq_step = BinExt::ONE ^ tau[round_idx] ^ r;
        if finished_pref != BinExt::ZERO {
            finished_pref *= eq_step * (BinExt::ONE ^ r);
        }
        eq_prefix_prod *= eq_step;

        for (m, (w_m, e_m, a, b, c)) in active.iter_mut().enumerate() {
            if a.is_empty() {
                continue;
            }
            *a = fold(a, r);
            *b = fold(b, r);
            *c = fold(c, r);
            if round_idx + 1 == *w_m {
                let fin = [a[0], b[0], c[0]];
                finals[m] = fin;
                *e_m = Vec::new();
                *a = Vec::new();
                *b = Vec::new();
                *c = Vec::new();
                let q_m = (fin[0] * fin[1]) ^ fin[2];
                finished_pref ^= alpha_pow[m] * q_m * eq_prefix_prod;
            } else {
                *e_m = fold(e_m, r);
            }
        }
    }

    (rounds, challenges, finals)
}

/// Ragged characteristic-2 multi-region SIMD 64-bit word `BitAnd`/`Shift` coprocessor.
///
/// Batches `K >= 1` active regions of arbitrary heterogeneous `(lane_vars, row_vars, word_vars)`
/// dimensions into **one** shared `W = max_m w_m`-round degree-3 outer sumcheck over `GF(2^320)`
/// (`w_m = 6 + row_vars_m + lane_vars_m`) weighted by batching power `alpha^m` and the degree-1
/// characteristic-2 zero-suffix selector `chi_m(x_{w_m..W}) = prod_{j=w_m}^{W-1} (1 + x_j)`.
///
/// * **Zero padding memory & work (`O(sum_m 2^{w_m})`):** smaller regions fold only over their
///   native `w_m` coordinates and then collapse into a single shared scalar accumulator for rounds
///   `w_m .. W - 1`.
/// * **Compact outer proof (`3 * W` elements):** replaces `sum_m w_m` outer rounds across `K`
///   separate [`SimdWordAndCo`] instances with `max_m w_m` rounds.
/// * **Rank-1 collapsed inner sumchecks:** each region `m` runs only `6 + word_vars_m` quadratic
///   inner rounds independent of `B_m = 2^{lane_vars_m}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaggedSimdWordAndCo<'a> {
    pub regions: Vec<RaggedRegionSpec<'a>>,
    max_outer_vars: usize,
    digest: [u8; 32],
}

impl<'a> RaggedSimdWordAndCo<'a> {
    pub fn new(layout: &Layout, regions: &[RaggedRegionSpec<'a>]) -> Result<Self, WordOpsError> {
        if regions.is_empty() {
            return Err(WordOpsError::Segment);
        }
        let mut max_outer_vars = 0usize;
        let mut desc_bytes = Vec::with_capacity(8 + regions.len() * 48);
        desc_bytes.extend_from_slice(&(regions.len() as u64).to_le_bytes());
        for r in regions {
            if !r.system.blocks.is_empty() {
                return Err(WordOpsError::Segment);
            }
            r.system.validate()?;
            let sv = r.segment_vars();
            let ov = r.outer_vars();
            if sv >= usize::BITS as usize - 1 || ov >= usize::BITS as usize - 1 {
                return Err(WordOpsError::Segment);
            }
            if layout.segments().get(r.seg.0).is_none_or(|s| s.vars != sv) {
                return Err(WordOpsError::Segment);
            }
            max_outer_vars = max_outer_vars.max(ov);
            desc_bytes.extend_from_slice(&r.system.digest());
            desc_bytes.extend_from_slice(&(r.lane_vars as u64).to_le_bytes());
            desc_bytes.extend_from_slice(&(r.seg.0 as u64).to_le_bytes());
        }
        let mut digest = [0u8; 32];
        dsig_field::keccak::turboshake256(&desc_bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        Ok(Self { regions: regions.to_vec(), max_outer_vars, digest })
    }

    /// Construct from named layout segments `(seg_name, lane_vars, system)`.
    pub fn from_named(layout: &Layout, specs: &[(&str, usize, &'a WordSystem)]) -> Result<Self, WordOpsError> {
        let mut resolved = Vec::with_capacity(specs.len());
        for &(name, lane_vars, system) in specs {
            let seg = layout.id(name).ok_or(WordOpsError::Segment)?;
            resolved.push(RaggedRegionSpec::new(seg, lane_vars, system));
        }
        Self::new(layout, &resolved)
    }

    #[inline]
    pub fn num_regions(&self) -> usize {
        self.regions.len()
    }

    #[inline]
    pub fn max_outer_vars(&self) -> usize {
        self.max_outer_vars
    }

    /// Fill region `region_idx`'s segment inside `table_words` with `2^lane_vars` witness slices.
    pub fn fill_region<W: AsRef<[u64]>>(
        &self,
        layout: &Layout,
        region_idx: usize,
        lanes: &[W],
        table_words: &mut [u64],
    ) {
        let r = &self.regions[region_idx];
        let num_lanes = r.num_lanes();
        assert_eq!(lanes.len(), num_lanes);
        let wv = r.system.transparent_word_vars();
        let lane_stride = 1usize << wv;
        let seg_words = &mut table_words[layout.word_range(r.seg)];
        assert_eq!(seg_words.len(), num_lanes * lane_stride);
        seg_words.fill(0);
        for (l, witness) in lanes.iter().enumerate() {
            let w = witness.as_ref();
            assert_eq!(w.len(), r.system.word_count);
            let off = l << wv;
            seg_words[off..off + w.len()].copy_from_slice(w);
        }
    }

    /// Global bit position in the spine table of bit `bit_idx in 0..64` of word `word_idx` in `lane`
    /// of region `region_idx`.
    pub fn bit_position(
        &self,
        layout: &Layout,
        region_idx: usize,
        lane: usize,
        word_idx: usize,
        bit_idx: usize,
    ) -> usize {
        let r = &self.regions[region_idx];
        assert!(lane < r.num_lanes() && word_idx < r.system.word_count && bit_idx < 64);
        let wv = r.system.transparent_word_vars();
        layout.position(r.seg, (lane << (BIT_VARS + wv)) | (word_idx << BIT_VARS) | bit_idx)
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), WordOpsError> {
        if self.regions.is_empty() {
            return Err(WordOpsError::Segment);
        }
        for r in &self.regions {
            if layout.segments().get(r.seg.0).is_none_or(|s| s.vars != r.segment_vars()) {
                return Err(WordOpsError::Segment);
            }
        }
        t.absorb(LABEL_RAGGED, &self.digest);
        t.absorb(LABEL_RAGGED, &(self.regions.len() as u64).to_le_bytes());
        let tau = t.challenge_exts(self.max_outer_vars);
        let alpha = t.challenge_ext();
        let mut alpha_pow = Vec::with_capacity(self.regions.len());
        let mut cur = BinExt::ONE;
        for idx in 0..self.regions.len() {
            alpha_pow.push(cur);
            if idx + 1 < self.regions.len() {
                cur *= alpha;
            }
        }
        Ok((tau, alpha_pow))
    }
}

impl CoProver for RaggedSimdWordAndCo<'_> {
    type Proof = RaggedSimdWordAndProof;
    type Error = WordOpsError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(RaggedSimdWordAndProof, Vec<Claim>), WordOpsError> {
        let (tau, alpha_pow) = self.bind(table.layout, t)?;
        let k_reg = self.regions.len();

        let mut packed_regions = Vec::with_capacity(k_reg);
        for r in &self.regions {
            let seg_words = table.segment(r.seg);
            let wv = r.system.transparent_word_vars();
            let rv = r.system.transparent_row_vars();
            let lv = r.lane_vars;
            let lane_stride = 1usize << wv;
            let num_lanes = 1usize << lv;
            let m_rows = r.system.num_rows();
            let total_row_words = num_lanes << rv;

            let mut a_words = vec![0u64; total_row_words];
            let mut b_words = vec![0u64; total_row_words];
            let mut c_words = vec![0u64; total_row_words];
            if m_rows > 0 {
                let batch_cap = num_lanes.min(64);
                let mut batch_a = vec![0u64; batch_cap * m_rows];
                let mut batch_b = vec![0u64; batch_cap * m_rows];
                let mut batch_c = vec![0u64; batch_cap * m_rows];
                let mut l0 = 0usize;
                while l0 < num_lanes {
                    let take = (num_lanes - l0).min(64);
                    let slice_start = l0 * lane_stride;
                    let slice_end = (l0 + take) * lane_stride;
                    r.system.eval_lanes_64(
                        &seg_words[slice_start..slice_end],
                        lane_stride,
                        take,
                        &mut batch_a[..take * m_rows],
                        &mut batch_b[..take * m_rows],
                        &mut batch_c[..take * m_rows],
                    );
                    for k in 0..take {
                        let dst_off = (l0 + k) << rv;
                        let src_off = k * m_rows;
                        a_words[dst_off..dst_off + m_rows].copy_from_slice(&batch_a[src_off..src_off + m_rows]);
                        b_words[dst_off..dst_off + m_rows].copy_from_slice(&batch_b[src_off..src_off + m_rows]);
                        c_words[dst_off..dst_off + m_rows].copy_from_slice(&batch_c[src_off..src_off + m_rows]);
                    }
                    l0 += take;
                }
            }
            packed_regions.push(RaggedPackedRegion {
                w_m: BIT_VARS + rv + lv,
                a_words,
                b_words,
                c_words,
            });
        }

        let (outer, r_outer, finals) = prove_ragged_outer_zerocheck(
            self.max_outer_vars,
            &tau,
            &alpha_pow,
            packed_regions,
            LABEL_RAGGED_OUTER,
            t,
        );
        for fin in &finals {
            t.absorb_ext(LABEL_RAGGED_FINALS, fin);
        }
        let gamma = t.challenge_ext();

        let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
        let mut inners = Vec::with_capacity(k_reg);
        let mut seg_vals = Vec::with_capacity(k_reg);
        let mut claims = Vec::with_capacity(k_reg);

        for r in &self.regions {
            let seg_words = table.segment(r.seg);
            let wv = r.system.transparent_word_vars();
            let rv = r.system.transparent_row_vars();
            let lv = r.lane_vars;
            let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
            let rho_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + lv];

            let step_bits = 1usize << (BIT_VARS + wv);
            let mut w_step = vec![BinExt::ZERO; step_bits];
            accumulate_step_weights(r.system, &eq_r_j, r_i, BinExt::ONE, gamma, &mut w_step);

            let (inner, rho_step, seg_val) = if lv == 0 {
                prove_quad_inner_bits(w_step, seg_words, LABEL_RAGGED_INNER, t)
            } else {
                let num_lanes = 1usize << lv;
                let eq_rho_lane = eq_table(rho_lane);
                let mut m_folded = vec![BinExt::ZERO; step_bits];
                for (l, &erl) in eq_rho_lane.iter().enumerate().take(num_lanes) {
                    if erl == BinExt::ZERO {
                        continue;
                    }
                    let lane_words = &seg_words[(l << wv)..((l + 1) << wv)];
                    for (w_idx, &word) in lane_words.iter().enumerate() {
                        let mut x = word;
                        let base = w_idx << BIT_VARS;
                        while x != 0 {
                            let j = x.trailing_zeros() as usize;
                            m_folded[base | j] ^= erl;
                            x &= x - 1;
                        }
                    }
                }
                prove_quad_inner(w_step, m_folded, LABEL_RAGGED_INNER, t)
            };

            let mut rho_full = Vec::with_capacity(BIT_VARS + wv + lv);
            rho_full.extend_from_slice(&rho_step);
            rho_full.extend_from_slice(rho_lane);
            debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho_full));
            t.absorb_ext(LABEL_RAGGED_VAL, &[seg_val]);

            inners.push(inner);
            seg_vals.push(seg_val);
            claims.push((table.layout.lift(r.seg, &rho_full), seg_val));
        }

        Ok((RaggedSimdWordAndProof { outer, finals, inners, seg_vals }, claims))
    }
}

impl CoVerifier for RaggedSimdWordAndCo<'_> {
    type Proof = RaggedSimdWordAndProof;
    type Error = WordOpsError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &RaggedSimdWordAndProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, WordOpsError> {
        let (tau, alpha_pow) = self.bind(layout, t)?;
        let k_reg = self.regions.len();
        if proof.finals.len() != k_reg || proof.inners.len() != k_reg || proof.seg_vals.len() != k_reg {
            return Err(WordOpsError::ProofShape);
        }

        let w_max = self.max_outer_vars;
        let (r_outer, f_outer) =
            verify_rounds(t.inner_mut(), LABEL_RAGGED_OUTER, BinExt::ZERO, &proof.outer, w_max, 3)
                .ok_or(WordOpsError::ProofShape)?;
        for fin in &proof.finals {
            t.absorb_ext(LABEL_RAGGED_FINALS, fin);
        }
        let gamma = t.challenge_ext();

        // Suffix zero-selector products `suf_chi[w] = prod_{j = w .. W - 1} (1 + r_outer[j])`.
        let mut suf_chi = vec![BinExt::ONE; w_max + 1];
        for j in (0..w_max).rev() {
            suf_chi[j] = suf_chi[j + 1] * (BinExt::ONE ^ r_outer[j]);
        }
        // Note: `eq(tau[..w_m], r_outer[..w_m]) * prod_{j = w_m .. W - 1} eq(tau[j], r_outer[j]) == eq(tau, r_outer)`.
        let eq_tau_rho = eq_eval(&tau, &r_outer);
        let mut weighted_gate_sum = BinExt::ZERO;
        for (m, r) in self.regions.iter().enumerate() {
            let [va, vb, vc] = proof.finals[m];
            let w_m = r.outer_vars();
            weighted_gate_sum ^= alpha_pow[m] * suf_chi[w_m] * ((va * vb) ^ vc);
        }
        if f_outer != eq_tau_rho * weighted_gate_sum {
            return Err(WordOpsError::OuterFinal);
        }

        let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
        let g2 = gamma * gamma;
        let mut claims = Vec::with_capacity(k_reg);

        for (m, r) in self.regions.iter().enumerate() {
            let wv = r.system.transparent_word_vars();
            let rv = r.system.transparent_row_vars();
            let lv = r.lane_vars;
            let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
            let rho_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + lv];

            let [va, vb, vc] = proof.finals[m];
            let const_sum = compute_const_sum(r.system, &eq_r_j, r_i, BinExt::ONE, gamma);
            let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;

            let (rho_step, f_inner) =
                verify_quad_inner(target, &proof.inners[m], BIT_VARS + wv, LABEL_RAGGED_INNER, t)
                    .ok_or(WordOpsError::ProofShape)?;
            let seg_val = proof.seg_vals[m];
            t.absorb_ext(LABEL_RAGGED_VAL, &[seg_val]);

            let eq_rho_j = eq_table(&rho_step[..BIT_VARS]);
            let rho_w = &rho_step[BIT_VARS..];
            let w_rho = eval_step_weight(r.system, &eq_r_j, r_i, &eq_rho_j, rho_w, BinExt::ONE, gamma);
            if f_inner != w_rho * seg_val {
                return Err(WordOpsError::InnerFinal);
            }

            let mut rho_full = Vec::with_capacity(BIT_VARS + wv + lv);
            rho_full.extend_from_slice(&rho_step);
            rho_full.extend_from_slice(rho_lane);
            claims.push((layout.lift(r.seg, &rho_full), seg_val));
        }

        Ok(claims)
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge coprocessor (`WordAndZkCo`)
// ------------------------------------------------------------------------------------------------

/// Zero-knowledge proof produced by [`WordAndZkCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordAndZkProof {
    pub outer: ZkSumcheckProof,
    /// Blinded final evaluations `[A~(r), B~(r), C~(r)]` of the outer zerocheck.
    pub finals: [BinExt; 3],
    pub inner: ZkSumcheckProof,
    /// Final segment evaluation `m_seg~(rho)`.
    pub seg_val: BinExt,
}

impl WordAndZkProof {
    pub fn byte_len(&self) -> usize {
        self.outer.byte_len() + self.inner.byte_len() + 4 * BIN_EXT_BYTES
    }
}

/// Zero-knowledge 64-bit word `BitAnd`/`Shift` coprocessor on one spine segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordAndZkCo<'a> {
    pub system: &'a WordSystem,
    pub seg: SegId,
    digest: [u8; 32],
}

impl<'a> WordAndZkCo<'a> {
    pub fn new(layout: &Layout, name: &str, system: &'a WordSystem) -> Result<Self, WordOpsError> {
        system.validate()?;
        let seg = layout.id(name).ok_or(WordOpsError::Segment)?;
        if layout.segment(seg).vars != system.segment_vars() {
            return Err(WordOpsError::Segment);
        }
        Ok(Self { system, seg, digest: system.digest() })
    }

    /// Fill the segment inside the spine's data half `table_words`: `witness` words in `b = 0`
    /// (zero-padded to `2^word_vars`), and uniform random blinding words in `b = 1`.
    pub fn fill(&self, layout: &Layout, witness: &[u64], table_words: &mut [u64], rng: &mut XofRng) {
        assert_eq!(witness.len(), self.system.word_count);
        let range = layout.word_range(self.seg);
        let half = 1usize << self.system.word_vars();
        assert_eq!(range.len(), 2 * half);
        let seg_words = &mut table_words[range];
        seg_words[..witness.len()].copy_from_slice(witness);
        seg_words[witness.len()..half].fill(0);
        for slot in &mut seg_words[half..] {
            *slot = rng.next_u64();
        }
    }

    /// Global bit position in the spine table of bit `bit_idx in 0..64` of witness word `word_idx`.
    pub fn bit_position(&self, layout: &Layout, word_idx: usize, bit_idx: usize) -> usize {
        assert!(word_idx < self.system.word_count && bit_idx < 64);
        layout.position(self.seg, (word_idx << BIT_VARS) | bit_idx)
    }

    fn outer_vars(&self) -> usize {
        BIT_VARS + self.system.row_vars() + 1
    }

    fn inner_vars(&self) -> usize {
        self.system.segment_vars()
    }

    fn sub_word_vars(&self) -> usize {
        self.system.word_vars() - 2
    }

    fn blind_row_vars(&self) -> usize {
        self.system.row_vars().min(self.sub_word_vars())
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), WordOpsError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.system.segment_vars()) {
            return Err(WordOpsError::Segment);
        }
        t.absorb(LABEL, &self.digest);
        t.absorb(LABEL, &(self.seg.0 as u64).to_le_bytes());
        let tau_j = t.challenge_exts(BIT_VARS);
        let tau_i = t.challenge_exts(self.system.row_vars());
        Ok((tau_j, tau_i))
    }

    fn build_claim(&self, layout: &Layout, rho: &[BinExt], val: BinExt) -> ZkClaim {
        let mut point = layout.lift(self.seg, rho);
        point.push(BinExt::ZERO);
        ZkClaim {
            point,
            value: val,
            blind: Blinding::Segment {
                coord: BIT_VARS + self.system.word_vars(),
                span: 0..(BIT_VARS + self.system.word_vars()),
            },
        }
    }
}

/// Degree-3 sumcheck oracle for `sum_x e(x) * (a(x) * b(x) + c(x))`, keeping `(a, b, c)`
/// bit-packed for the six bit-in-word rounds (skipping inactive and blinding rows, whose `e` is
/// zero) and materializing one field element per row and side after them.
enum WordOuterOracle {
    /// The first six rounds (the bit-in-word variables), `rho` the challenges bound so far.
    BitPacked {
        eq_tau_j: Vec<BinExt>,
        e_row: Vec<BinExt>,
        a_words: Vec<u64>,
        b_words: Vec<u64>,
        c_words: Vec<u64>,
        rho: Vec<BinExt>,
    },
    Folded {
        e: Vec<BinExt>,
        a: Vec<BinExt>,
        b: Vec<BinExt>,
        c: Vec<BinExt>,
    },
}

impl WordOuterOracle {
    fn finals(&self) -> [BinExt; 3] {
        match self {
            Self::Folded { a, b, c, .. } => [a[0], b[0], c[0]],
            Self::BitPacked { .. } => unreachable!("outer zerocheck runs at least one round"),
        }
    }
}

impl RoundOracle for WordOuterOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 3);
        match self {
            Self::BitPacked { eq_tau_j, e_row, a_words, b_words, c_words, rho } if !rho.is_empty() => {
                outer_streamed_round(eq_tau_j, e_row, a_words, b_words, c_words, rho)
            }
            Self::BitPacked { eq_tau_j, e_row, a_words, b_words, c_words, .. } => {
                let lin_u8 = |b0: usize, b1: usize, x: u8| -> u8 {
                    match (b0, b1) {
                        (0, 0) => 0,
                        (1, 1) => 1,
                        (0, 1) => x,
                        _ => 1 ^ x,
                    }
                };
                let mul_deg1 = |u: u8, v: u8| -> u8 {
                    let t0 = if (u & 1) != 0 { v } else { 0 };
                    let t1 = if (u & 2) != 0 { v << 1 } else { 0 };
                    t0 ^ t1
                };
                let mut lut2 = [0u8; 64];
                let mut lut3 = [0u8; 64];
                for mask in 0..64usize {
                    let (a0, a1) = (mask & 1, (mask >> 1) & 1);
                    let (b0, b1) = ((mask >> 2) & 1, (mask >> 3) & 1);
                    let (c0, c1) = ((mask >> 4) & 1, (mask >> 5) & 1);
                    lut2[mask] = mul_deg1(lin_u8(a0, a1, 2), lin_u8(b0, b1, 2)) ^ lin_u8(c0, c1, 2);
                    lut3[mask] = mul_deg1(lin_u8(a0, a1, 3), lin_u8(b0, b1, 3)) ^ lin_u8(c0, c1, 3);
                }
                let mut tbl2 = [[BinExt::ZERO; 8]; 32];
                let mut tbl3 = [[BinExt::ZERO; 8]; 32];
                for p in 0..32usize {
                    let e0 = eq_tau_j[2 * p];
                    let e1 = eq_tau_j[2 * p + 1];
                    let de = e0 ^ e1;
                    let e2 = e0 ^ de.mul_node(2);
                    let e3 = e2 ^ de;
                    for q in 1..8usize {
                        tbl2[p][q] = e2.mul_node(q as u64);
                        tbl3[p][q] = e3.mul_node(q as u64);
                    }
                }
                const ROW_BATCH: usize = 64;
                let n_blocks = e_row.len().div_ceil(ROW_BATCH);
                let s = par::fold_range(
                    n_blocks,
                    8,
                    || [BinExt::ZERO; 4],
                    |mut s, blk| {
                        let lo = blk * ROW_BATCH;
                        let hi = (lo + ROW_BATCH).min(e_row.len());
                        let mut er_buf = [BinExt::ZERO; ROW_BATCH];
                        let mut r0_buf = [BinExt::ZERO; ROW_BATCH];
                        let mut r1_buf = [BinExt::ZERO; ROW_BATCH];
                        let mut r2_buf = [BinExt::ZERO; ROW_BATCH];
                        let mut r3_buf = [BinExt::ZERO; ROW_BATCH];
                        let mut count = 0usize;
                        let mut any_m0 = false;
                        for row in lo..hi {
                            let er = e_row[row];
                            if er == BinExt::ZERO {
                                continue;
                            }
                            let (aw, bw, cw) = (a_words[row], b_words[row], c_words[row]);
                            if (aw | bw | cw) == 0 {
                                continue;
                            }
                            let m0 = (aw & bw) ^ cw;
                            let (mut r0, mut r1, mut r2, mut r3) =
                                (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                            if m0 != 0 {
                                any_m0 = true;
                                let mut mm = m0;
                                while mm != 0 {
                                    let bit = mm.trailing_zeros() as usize;
                                    mm &= mm - 1;
                                    if (bit & 1) == 0 {
                                        r0 ^= eq_tau_j[bit];
                                    } else {
                                        r1 ^= eq_tau_j[bit];
                                    }
                                }
                            }
                            let mut any = aw | bw | cw;
                            while any != 0 {
                                let p = (any.trailing_zeros() as usize) >> 1;
                                let sh = p << 1;
                                any &= !(3u64 << sh);
                                let idx = (((aw >> sh) & 3) | (((bw >> sh) & 3) << 2) | (((cw >> sh) & 3) << 4)) as usize;
                                r2 ^= tbl2[p][lut2[idx] as usize];
                                r3 ^= tbl3[p][lut3[idx] as usize];
                            }
                            er_buf[count] = er;
                            r0_buf[count] = r0;
                            r1_buf[count] = r1;
                            r2_buf[count] = r2;
                            r3_buf[count] = r3;
                            count += 1;
                        }
                        if count != 0 {
                            if any_m0 {
                                let [p0, p1] = dot2_shared_lhs(&er_buf[..count], &r0_buf[..count], &r1_buf[..count]);
                                s[0] ^= p0;
                                s[1] ^= p1;
                            }
                            let [p2, p3] = dot2_shared_lhs(&er_buf[..count], &r2_buf[..count], &r3_buf[..count]);
                            s[2] ^= p2;
                            s[3] ^= p3;
                        }
                        s
                    },
                    |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]],
                );
                s.to_vec()
            }
            Self::Folded { e, a, b, c } => {
                const PAIR_BATCH: usize = 64;
                let half = e.len() / 2;
                let n_blocks = half.div_ceil(PAIR_BATCH);
                let s = par::fold_range(
                    n_blocks,
                    8,
                    || [BinExt::ZERO; 4],
                    |mut s, blk| {
                        let lo = blk * PAIR_BATCH;
                        let hi = (lo + PAIR_BATCH).min(half);
                        let mut e0_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut e1_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut e2_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut e3_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut a0_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut a1_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut da_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut b0_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut b1_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut db_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut c0_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut c1_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut count = 0usize;
                        for k in lo..hi {
                            let (e0, e1) = (e[2 * k], e[2 * k + 1]);
                            if e0 == BinExt::ZERO && e1 == BinExt::ZERO {
                                continue;
                            }
                            let (a0, a1) = (a[2 * k], a[2 * k + 1]);
                            let (b0, b1) = (b[2 * k], b[2 * k + 1]);
                            let de = e0 ^ e1;
                            let e2 = e0 ^ de.mul_node(2);
                            e0_b[count] = e0;
                            e1_b[count] = e1;
                            e2_b[count] = e2;
                            e3_b[count] = e2 ^ de;
                            a0_b[count] = a0;
                            a1_b[count] = a1;
                            da_b[count] = a0 ^ a1;
                            b0_b[count] = b0;
                            b1_b[count] = b1;
                            db_b[count] = b0 ^ b1;
                            c0_b[count] = c[2 * k];
                            c1_b[count] = c[2 * k + 1];
                            count += 1;
                        }
                        if count == 0 {
                            return s;
                        }
                        let mut q0_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut q1_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut pd_b = [BinExt::ZERO; PAIR_BATCH];
                        mul_slice(&a0_b[..count], &b0_b[..count], &mut q0_b[..count]);
                        mul_slice(&a1_b[..count], &b1_b[..count], &mut q1_b[..count]);
                        mul_slice(&da_b[..count], &db_b[..count], &mut pd_b[..count]);
                        let mut q2_b = [BinExt::ZERO; PAIR_BATCH];
                        let mut q3_b = [BinExt::ZERO; PAIR_BATCH];
                        for i in 0..count {
                            let q0 = q0_b[i] ^ c0_b[i];
                            let q1 = q1_b[i] ^ c1_b[i];
                            let dq = q0 ^ q1;
                            let q2 = q0 ^ dq.mul_node(2) ^ pd_b[i].mul_node(6);
                            q0_b[i] = q0;
                            q1_b[i] = q1;
                            q2_b[i] = q2;
                            q3_b[i] = q2 ^ dq;
                        }
                        s[0] ^= dot(&e0_b[..count], &q0_b[..count]);
                        s[1] ^= dot(&e1_b[..count], &q1_b[..count]);
                        s[2] ^= dot(&e2_b[..count], &q2_b[..count]);
                        s[3] ^= dot(&e3_b[..count], &q3_b[..count]);
                        s
                    },
                    |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]],
                );
                s.to_vec()
            }
        }
    }

    fn bind(&mut self, r: BinExt) {
        match self {
            Self::BitPacked { eq_tau_j, e_row, a_words, b_words, c_words, rho } => {
                rho.push(r);
                if rho.len() < BIT_VARS {
                    return;
                }
                let eq6 = eq_table(rho);
                let e6 = dot(&eq6, eq_tau_j);
                let lut = crate::bit_stream::ByteLut::new(eq6.as_slice().try_into().expect("six bound variables"));
                let rows = a_words.len();
                let mut e = vec![BinExt::ZERO; rows];
                let e_live = e_row.len().min(rows);
                par::for_each_chunk_mut(&mut e[..e_live], 1 << 12, |off, chunk| {
                    scale_slice(e6, &e_row[off..off + chunk.len()], chunk);
                });
                let side = |words: &[u64]| -> Vec<BinExt> {
                    let mut out = vec![BinExt::ZERO; words.len()];
                    par::for_each_chunk_mut(&mut out, 1 << 12, |off, part| {
                        let ws = &words[off..off + part.len()];
                        let mut i = 0usize;
                        while i + 8 <= part.len() {
                            let w8: [u64; 8] = ws[i..i + 8].try_into().unwrap();
                            if (w8[0] | w8[1] | w8[2] | w8[3] | w8[4] | w8[5] | w8[6] | w8[7]) != 0 {
                                part[i..i + 8].copy_from_slice(&lut.eval8(&w8));
                            }
                            i += 8;
                        }
                        while i < part.len() {
                            if ws[i] != 0 {
                                part[i] = lut.eval(ws[i]);
                            }
                            i += 1;
                        }
                    });
                    out
                };
                let (a, b, c) = (side(a_words), side(b_words), side(c_words));
                *self = Self::Folded { e, a, b, c };
            }
            Self::Folded { e, a, b, c } => {
                *e = fold(e, r);
                *a = fold(a, r);
                *b = fold(b, r);
                *c = fold(c, r);
            }
        }
    }
}

/// `sum_u eq(r, u) bit(base + u)` over a `2^k`-bit chunk of a word (`r` the `k` bound
/// challenges, `1 <= k <= 5`), read through byte (or sub-byte) lookup tables.
struct ChunkEval {
    k: usize,
    tabs: Vec<Vec<BinExt>>,
}

impl ChunkEval {
    fn new(eq_pref: &[BinExt], k: usize) -> Self {
        let width = 1usize << k;
        let table = |w: &[BinExt]| -> Vec<BinExt> {
            let mut t = vec![BinExt::ZERO; 1 << w.len()];
            for v in 1..t.len() {
                t[v] = t[v & (v - 1)] ^ w[v.trailing_zeros() as usize];
            }
            t
        };
        let tabs = if width <= 8 { vec![table(eq_pref)] } else { eq_pref.chunks_exact(8).map(table).collect() };
        Self { k, tabs }
    }

    #[inline(always)]
    fn eval(&self, word: u64, base: usize) -> BinExt {
        if self.k <= 3 {
            self.tabs[0][((word >> base) & ((1u64 << (1 << self.k)) - 1)) as usize]
        } else {
            let mut acc = BinExt::ZERO;
            for (q, t) in self.tabs.iter().enumerate() {
                acc ^= t[((word >> (base + 8 * q)) & 0xff) as usize];
            }
            acc
        }
    }
}

/// Round `k in 1..6` of [`WordOuterOracle`] from the packed rows: with a bit of a row's words
/// written `u + c 2^k + y 2^(k+1)`, the folded `a`, `b`, `c` at `(c, y)` are chunk sums
/// [`ChunkEval`] and the folded `e` is `e_row * E(c, y)`, all linear in `c`; the message at node
/// `n` is `sum_rows e_row sum_y E(n, y) (a(n, y) b(n, y) + c(n, y))`.
fn outer_streamed_round(
    eq_tau_j: &[BinExt],
    e_row: &[BinExt],
    a_words: &[u64],
    b_words: &[u64],
    c_words: &[u64],
    rho: &[BinExt],
) -> Vec<BinExt> {
    let k = rho.len();
    let half = 1usize << k;
    let ys = 64 >> (k + 1);
    let eq_pref = eq_table(rho);
    let lin = |f0: BinExt, f1: BinExt, n: u64| f0 ^ (f0 ^ f1).mul_node(n);
    let ev: Vec<[BinExt; 4]> = (0..ys)
        .map(|y| {
            let base = y << (k + 1);
            let mut e = [BinExt::ZERO; 2];
            for (c, acc) in e.iter_mut().enumerate() {
                for u in 0..half {
                    *acc ^= eq_pref[u] * eq_tau_j[base + c * half + u];
                }
            }
            core::array::from_fn(|n| lin(e[0], e[1], n as u64))
        })
        .collect();
    let chunk = ChunkEval::new(&eq_pref, k);
    const ROW_BATCH: usize = 64;
    let n_blocks = e_row.len().div_ceil(ROW_BATCH);
    let s = par::fold_range(
        n_blocks,
        8,
        || [BinExt::ZERO; 4],
        |mut s, blk| {
            let lo = blk * ROW_BATCH;
            let hi = (lo + ROW_BATCH).min(e_row.len());
            let mut er_b = [BinExt::ZERO; ROW_BATCH];
            let mut a0_b = [BinExt::ZERO; ROW_BATCH];
            let mut a1_b = [BinExt::ZERO; ROW_BATCH];
            let mut a2_b = [BinExt::ZERO; ROW_BATCH];
            let mut a3_b = [BinExt::ZERO; ROW_BATCH];
            let mut count = 0usize;

            let mut xa0 = [BinExt::ZERO; 16];
            let mut xa1 = [BinExt::ZERO; 16];
            let mut xda = [BinExt::ZERO; 16];
            let mut xb0 = [BinExt::ZERO; 16];
            let mut xb1 = [BinExt::ZERO; 16];
            let mut xdb = [BinExt::ZERO; 16];
            let mut xc0 = [BinExt::ZERO; 16];
            let mut xc1 = [BinExt::ZERO; 16];
            let mut xe0 = [BinExt::ZERO; 16];
            let mut xe1 = [BinExt::ZERO; 16];
            let mut xe2 = [BinExt::ZERO; 16];
            let mut xe3 = [BinExt::ZERO; 16];
            let mut xq0 = [BinExt::ZERO; 16];
            let mut xq1 = [BinExt::ZERO; 16];
            let mut xpd = [BinExt::ZERO; 16];
            let mut xq2 = [BinExt::ZERO; 16];
            let mut xq3 = [BinExt::ZERO; 16];

            for row in lo..hi {
                let er = e_row[row];
                let (aw, bw, cw) = (a_words[row], b_words[row], c_words[row]);
                if er == BinExt::ZERO || (aw | bw | cw) == 0 {
                    continue;
                }
                let mut m = 0usize;
                for (y, evy) in ev.iter().enumerate() {
                    let base = y << (k + 1);
                    let (a0, a1) = (chunk.eval(aw, base), chunk.eval(aw, base + half));
                    let (b0, b1) = (chunk.eval(bw, base), chunk.eval(bw, base + half));
                    let (c0, c1) = (chunk.eval(cw, base), chunk.eval(cw, base + half));
                    if a0 == BinExt::ZERO && a1 == BinExt::ZERO && c0 == BinExt::ZERO && c1 == BinExt::ZERO {
                        continue;
                    }
                    xa0[m] = a0;
                    xa1[m] = a1;
                    xda[m] = a0 ^ a1;
                    xb0[m] = b0;
                    xb1[m] = b1;
                    xdb[m] = b0 ^ b1;
                    xc0[m] = c0;
                    xc1[m] = c1;
                    xe0[m] = evy[0];
                    xe1[m] = evy[1];
                    xe2[m] = evy[2];
                    xe3[m] = evy[3];
                    m += 1;
                }
                if m == 0 {
                    continue;
                }
                mul_slice(&xa0[..m], &xb0[..m], &mut xq0[..m]);
                mul_slice(&xa1[..m], &xb1[..m], &mut xq1[..m]);
                mul_slice(&xda[..m], &xdb[..m], &mut xpd[..m]);
                for i in 0..m {
                    let q0 = xq0[i] ^ xc0[i];
                    let q1 = xq1[i] ^ xc1[i];
                    let dq = q0 ^ q1;
                    let q2 = q0 ^ dq.mul_node(2) ^ xpd[i].mul_node(6);
                    xq0[i] = q0;
                    xq1[i] = q1;
                    xq2[i] = q2;
                    xq3[i] = q2 ^ dq;
                }
                er_b[count] = er;
                a0_b[count] = dot(&xe0[..m], &xq0[..m]);
                a1_b[count] = dot(&xe1[..m], &xq1[..m]);
                a2_b[count] = dot(&xe2[..m], &xq2[..m]);
                a3_b[count] = dot(&xe3[..m], &xq3[..m]);
                count += 1;
            }
            if count != 0 {
                let [p0, p1] = dot2_shared_lhs(&er_b[..count], &a0_b[..count], &a1_b[..count]);
                let [p2, p3] = dot2_shared_lhs(&er_b[..count], &a2_b[..count], &a3_b[..count]);
                s[0] ^= p0;
                s[1] ^= p1;
                s[2] ^= p2;
                s[3] ^= p3;
            }
            s
        },
        |a, b| core::array::from_fn(|n| a[n] ^ b[n]),
    );
    s.to_vec()
}

/// Rows, instances or blinding rows per piece of [`WordInnerWeights`].
const INNER_PIECE: usize = 1 << 12;

/// One piece of [`WordInnerWeights`]' entries.
enum InnerPiece {
    Flat(core::ops::Range<usize>),
    Block { blk: usize, slot: usize, rows: core::ops::Range<usize> },
    Blind(core::ops::Range<usize>),
}

/// A compact block's used affine references, with the block's row coefficients.
struct InnerBlock {
    /// `(off, stride, profile)` per used affine reference.
    refs: Vec<(usize, usize, usize)>,
    block_scale: BinExt,
    /// `eq(r_r)` over the `count` instances.
    eq_r_r: Vec<BinExt>,
}

/// The inner sumcheck's weight table `W(j, w, b)` of [`WordAndZkCo`] as word entries
/// ([`crate::bit_stream`]): on the data half the transpose of the step rows, exactly what
/// [`accumulate_step_weights`] writes (a flat row's term places a shifted `eq(r_j)` on its word, a
/// block reference places its template-folded profile on each instance's word); on the blinding
/// half `eq(r_j)` on the words of quadrants `00`, `01`, `10`.
struct WordInnerWeights<'s> {
    sys: &'s WordSystem,
    profiles: Vec<[BinExt; 64]>,
    pieces: Vec<InnerPiece>,
    /// Flat rows: `eq(r_i)` restricted to the flat sub-cube (scaled), `gamma`, `gamma^2`, and the
    /// profile of each packed shift op.
    flat_eq: Vec<BinExt>,
    gammas: [BinExt; 3],
    op_profile: std::collections::HashMap<u32, usize>,
    blocks: Vec<InnerBlock>,
    /// Blinding half: first word, quadrant stride, and `scale_blind * eq(r_i_lo)`.
    blind_word: usize,
    quad_stride: usize,
    blind_coeffs: Vec<BinExt>,
}

/// Profile index of `eq(r_j)` in [`WordInnerWeights`].
const EQ_RJ_PROFILE: usize = 0;

impl<'s> WordInnerWeights<'s> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        sys: &'s WordSystem,
        eq_r_j: &[BinExt],
        r_i: &[BinExt],
        scale_data: BinExt,
        gamma: BinExt,
        half_words: usize,
        quad_stride: usize,
        blind_coeffs: Vec<BinExt>,
    ) -> Self {
        let layout = RowLayout::from_system(sys);
        let g2 = gamma * gamma;
        let mut profiles = vec![core::array::from_fn(|j| eq_r_j[j])];
        let mut pieces = Vec::new();

        let f = sys.consts.len();
        let mut flat_eq = Vec::new();
        let mut op_profile = std::collections::HashMap::new();
        if f > 0 {
            let fv = layout.flat_vars;
            let flat_scale = scale_data * eq_at_index(&r_i[fv..], layout.flat_base >> fv);
            flat_eq = eq_table(&r_i[..fv]);
            flat_eq.truncate(f);
            for e in &mut flat_eq {
                *e = flat_scale * *e;
            }
            for term in &sys.terms {
                op_profile.entry(term.op).or_insert_with(|| {
                    let op = term.shift_op();
                    let mut p = [BinExt::ZERO; 64];
                    for (dst_bit, &e) in eq_r_j.iter().enumerate() {
                        if let Some(src_bit) = op.src_bit(dst_bit) {
                            p[src_bit] ^= e;
                        }
                    }
                    profiles.push(p);
                    profiles.len() - 1
                });
            }
            pieces.extend((0..f.div_ceil(INNER_PIECE)).map(|i| InnerPiece::Flat(crate::bit_stream::piece_range(i, INNER_PIECE, f))));
        }

        let mut blocks = Vec::with_capacity(layout.blocks.len());
        for bp in &layout.blocks {
            let blk = &sys.blocks[bp.block_idx];
            let tv = bp.tpl_vars;
            let cv = tv + bp.inst_vars;
            let block_scale = scale_data * eq_at_index(&r_i[cv..], bp.row_base >> cv);
            let eq_r_t = eq_table(&r_i[..tv]);
            let mut eq_r_r = eq_table(&r_i[tv..cv]);
            let count = blk.count.min(eq_r_r.len());
            eq_r_r.truncate(count);
            let mut ref_bit_w = vec![[BinExt::ZERO; 64]; blk.refs.len()];
            let mut ref_used = vec![false; blk.refs.len()];
            for t in 0..blk.template_rows() {
                let et = eq_r_t[t];
                let coeffs = [et, et * gamma, et * g2];
                for (side, &coeff) in coeffs.iter().enumerate() {
                    for &term in blk.row_terms(t, side) {
                        let code = term.word_idx as usize;
                        if matches!(blk.refs[code], WordBlockRef::Affine { .. }) {
                            ref_used[code] = true;
                            let op = term.shift_op();
                            let slot = &mut ref_bit_w[code];
                            for dst_bit in 0..64 {
                                if let Some(src_bit) = op.src_bit(dst_bit) {
                                    slot[src_bit] ^= coeff * eq_r_j[dst_bit];
                                }
                            }
                        }
                    }
                }
            }
            let mut refs = Vec::new();
            for (code, &rf) in blk.refs.iter().enumerate() {
                if let (true, WordBlockRef::Affine { off, stride }) = (ref_used[code], rf) {
                    profiles.push(ref_bit_w[code]);
                    refs.push((off, stride, profiles.len() - 1));
                }
            }
            let b = blocks.len();
            for slot in 0..refs.len() {
                pieces.extend(
                    (0..count.div_ceil(INNER_PIECE))
                        .map(|i| InnerPiece::Block { blk: b, slot, rows: crate::bit_stream::piece_range(i, INNER_PIECE, count) }),
                );
            }
            blocks.push(InnerBlock { refs, block_scale, eq_r_r });
        }

        let nb = blind_coeffs.len();
        pieces.extend((0..nb.div_ceil(INNER_PIECE)).map(|i| InnerPiece::Blind(crate::bit_stream::piece_range(i, INNER_PIECE, nb))));
        Self {
            sys,
            profiles,
            pieces,
            flat_eq,
            gammas: [BinExt::ONE, gamma, g2],
            op_profile,
            blocks,
            blind_word: half_words,
            quad_stride,
            blind_coeffs,
        }
    }
}

impl crate::bit_stream::WordWeights for WordInnerWeights<'_> {
    fn profiles(&self) -> &[[BinExt; 64]] {
        &self.profiles
    }

    fn pieces(&self) -> usize {
        self.pieces.len()
    }

    fn visit(&self, piece: usize, mut f: impl FnMut(usize, usize, BinExt)) {
        match &self.pieces[piece] {
            InnerPiece::Flat(rows) => {
                for i in rows.clone() {
                    let ei = self.flat_eq[i];
                    for (side, &g) in self.gammas.iter().enumerate() {
                        let coeff = if side == 0 { ei } else { ei * g };
                        for &term in self.sys.row_terms(i, side) {
                            f(term.word_index(), self.op_profile[&term.op], coeff);
                        }
                    }
                }
            }
            InnerPiece::Block { blk, slot, rows } => {
                let b = &self.blocks[*blk];
                let (off, stride, pid) = b.refs[*slot];
                for r in rows.clone() {
                    f(off + r * stride, pid, b.block_scale * b.eq_r_r[r]);
                }
            }
            InnerPiece::Blind(rows) => {
                for i in rows.clone() {
                    let si = self.blind_coeffs[i];
                    for (q, &g) in self.gammas.iter().enumerate() {
                        let coeff = if q == 0 { si } else { g * si };
                        f(self.blind_word | (q * self.quad_stride + i), EQ_RJ_PROFILE, coeff);
                    }
                }
            }
        }
    }
}

/// Check blinding non-degeneracy of the outer and inner sumcheck points.
fn check_blinding_points(co: &WordAndZkCo<'_>, r_outer: &[BinExt], rho: &[BinExt]) -> Result<(), WordOpsError> {
    let rv = co.system.row_vars();
    let mv = co.blind_row_vars();
    let wv = co.system.word_vars();
    let sub = co.sub_word_vars();
    let r_j = &r_outer[..BIT_VARS];
    let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
    let r_rb = r_outer[BIT_VARS + rv];
    if r_rb == BinExt::ZERO || r_rb == BinExt::ONE {
        return Err(WordOpsError::Blinding);
    }
    if r_i[mv..rv].contains(&BinExt::ONE) {
        return Err(WordOpsError::Blinding);
    }
    let mut outer_span = Vec::with_capacity(BIT_VARS + mv);
    outer_span.extend_from_slice(r_j);
    outer_span.extend_from_slice(&r_i[..mv]);
    if !eq_spans_gf320(&outer_span) {
        return Err(WordOpsError::Blinding);
    }
    let rho_w = &rho[BIT_VARS..BIT_VARS + wv];
    let rho_b = rho[BIT_VARS + wv];
    if rho_b == BinExt::ZERO || rho_w[sub] == BinExt::ZERO || rho_w[sub + 1] == BinExt::ZERO {
        return Err(WordOpsError::Blinding);
    }
    if !eq_spans_gf320(&rho[..BIT_VARS + sub]) {
        return Err(WordOpsError::Blinding);
    }
    Ok(())
}

impl ZkCoProver for WordAndZkCo<'_> {
    type Proof = WordAndZkProof;
    type Error = WordOpsError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![3; self.outer_vars()], vec![2; self.inner_vars()]]
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<WordAndZkProof>, WordOpsError> {
        let [outer_mask, inner_mask] = masks else { return Err(WordOpsError::ProofShape) };
        let (tau_j, tau_i) = self.bind(table.layout, t)?;
        let seg_words = &table.data_words[table.layout.word_range(self.seg)];
        let half_words = 1usize << self.system.word_vars();
        let data_words = &seg_words[..half_words];
        let blind_words = &seg_words[half_words..2 * half_words];

        let row_layout = RowLayout::from_system(self.system);
        let rv = row_layout.row_vars_zk();
        let rows_half = 1usize << rv;
        let mv = self.blind_row_vars();
        let sub = self.sub_word_vars();
        let quad_stride = 1usize << sub;

        let eq_tau_j = eq_table(&tau_j);
        let eq_tau_i = eq_table(&tau_i);

        let mut e_row = vec![BinExt::ZERO; rows_half];
        let mut a_words = vec![0u64; 2 * rows_half];
        let mut b_words = vec![0u64; 2 * rows_half];
        let mut c_words = vec![0u64; 2 * rows_half];

        // Fill `rb = 0` with active rows from compact blocks and flat CSR rows.
        for bp in &row_layout.blocks {
            let blk = &self.system.blocks[bp.block_idx];
            let t_rows = blk.template_rows();
            for r in 0..blk.count {
                for t_idx in 0..t_rows {
                    let row = bp.row_base | (r << bp.tpl_vars) | t_idx;
                    let [va, vb, vc] = blk.eval_instance_row(r, t_idx, data_words);
                    e_row[row] = eq_tau_i[row];
                    a_words[row] = va;
                    b_words[row] = vb;
                    c_words[row] = vc;
                }
            }
        }
        for i in 0..self.system.consts.len() {
            let row = row_layout.flat_base | i;
            let [va, vb, vc] = self.system.eval_flat_row(i, data_words);
            e_row[row] = eq_tau_i[row];
            a_words[row] = va;
            b_words[row] = vb;
            c_words[row] = vc;
        }

        // Fill `rb = 1` with 3 disjoint blinding quadrants (`00`, `01`, `10`) of `b = 1` (`e = 0`).
        for i in 0..(1usize << mv) {
            a_words[rows_half + i] = blind_words[i];
            b_words[rows_half + i] = blind_words[quad_stride + i];
            c_words[rows_half + i] = blind_words[2 * quad_stride + i];
        }

        // Step 1: Outer degree-3 masked zerocheck (bit-packed round 0).
        let mut outer_oracle =
            WordOuterOracle::BitPacked { eq_tau_j, e_row, a_words, b_words, c_words, rho: Vec::with_capacity(BIT_VARS) };
        let outer_deg = vec![3; self.outer_vars()];
        let (outer_proof, r_outer) =
            zk_sumcheck::prove(BinExt::ZERO, &mut outer_oracle, &outer_deg, outer_mask, LABEL_OUTER, t);
        let finals = outer_oracle.finals();
        t.absorb_ext(LABEL_FINALS, &finals);
        let gamma = t.challenge_ext();

        // Step 2: Build exact bit-shift transpose weight table `W(j, w, b)` for the inner sumcheck.
        let r_j = &r_outer[..BIT_VARS];
        let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
        let r_rb = r_outer[BIT_VARS + rv];
        let eq_r_j = eq_table(r_j);
        let scale_data = BinExt::ONE ^ r_rb;
        let const_sum = compute_const_sum(self.system, &eq_r_j, r_i, scale_data, gamma);
        let g2 = gamma * gamma;
        let target = finals[0] ^ (gamma * finals[1]) ^ (g2 * finals[2]) ^ const_sum;

        // Blinding half (`b = 1`): quadrants `00` (A), `01` (B), `10` (C); quadrant `11` stays 0.
        let eq_r_i_lo = eq_table(&r_i[..mv]);
        let pad_tail = r_i[mv..rv].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let scale_blind = r_rb * pad_tail;
        let blind_coeffs: Vec<BinExt> = eq_r_i_lo.iter().map(|&e| scale_blind * e).collect();
        let weights =
            WordInnerWeights::new(self.system, &eq_r_j, r_i, scale_data, gamma, half_words, quad_stride, blind_coeffs);

        let mut inner_oracle =
            crate::bit_stream::WordStreamOracle::new(crate::bit_stream::PackedBits::new(seg_words), weights);
        let inner_deg = vec![2; self.inner_vars()];
        let (inner_proof, rho) =
            zk_sumcheck::prove(target, &mut inner_oracle, &inner_deg, inner_mask, LABEL_INNER, t);
        let seg_val = inner_oracle.final_m();
        debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho));
        t.absorb_ext(LABEL_VAL, &[seg_val]);

        check_blinding_points(self, &r_outer, &rho)?;

        let q_outer = MaskQueries { point: r_outer, evals: outer_proof.mask_evals.clone() };
        let q_inner = MaskQueries { point: rho.clone(), evals: inner_proof.mask_evals.clone() };
        let claim = self.build_claim(table.layout, &rho, seg_val);
        Ok((
            WordAndZkProof { outer: outer_proof, finals, inner: inner_proof, seg_val },
            vec![claim],
            vec![q_outer, q_inner],
        ))
    }
}

impl ZkCoVerifier for WordAndZkCo<'_> {
    type Proof = WordAndZkProof;
    type Error = WordOpsError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![3; self.outer_vars()], vec![2; self.inner_vars()]]
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &WordAndZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), WordOpsError> {
        let (tau_j, tau_i) = self.bind(layout, t)?;
        let rv = self.system.row_vars();
        let outer_deg = vec![3; self.outer_vars()];
        let (r_outer, f_outer, q_outer) =
            zk_sumcheck::verify(BinExt::ZERO, &proof.outer, &outer_deg, LABEL_OUTER, t)
                .ok_or(WordOpsError::ProofShape)?;
        t.absorb_ext(LABEL_FINALS, &proof.finals);
        let gamma = t.challenge_ext();

        // Check outer final equation: `f_outer == E~(r_outer) * (v_a * v_b + v_c)` in `O(log rows)`.
        let r_j = &r_outer[..BIT_VARS];
        let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
        let r_rb = r_outer[BIT_VARS + rv];
        let eq_r_j = eq_table(r_j);
        let i_dot = eval_i_dot(self.system, &tau_i, r_i);
        let scale_data = BinExt::ONE ^ r_rb;
        let e_eval = scale_data * eq_eval(&tau_j, r_j) * i_dot;
        let [va, vb, vc] = proof.finals;
        if f_outer != e_eval * ((va * vb) ^ vc) {
            return Err(WordOpsError::OuterFinal);
        }

        // Verify inner transpose sumcheck.
        let const_sum = compute_const_sum(self.system, &eq_r_j, r_i, scale_data, gamma);
        let g2 = gamma * gamma;
        let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;
        let inner_deg = vec![2; self.inner_vars()];
        let (rho, f_inner, q_inner) =
            zk_sumcheck::verify(target, &proof.inner, &inner_deg, LABEL_INNER, t)
                .ok_or(WordOpsError::ProofShape)?;
        t.absorb_ext(LABEL_VAL, &[proof.seg_val]);
        check_blinding_points(self, &r_outer, &rho)?;

        // Evaluate `W~(rho)` analytically in closed form without allocating `2^rv` or `2^wv` tables.
        let wv = self.system.word_vars();
        let sub = self.sub_word_vars();
        let mv = self.blind_row_vars();
        let rho_j = &rho[..BIT_VARS];
        let rho_w = &rho[BIT_VARS..BIT_VARS + wv];
        let rho_b = rho[BIT_VARS + wv];
        let eq_rho_j = eq_table(rho_j);

        let w_data = eval_step_weight(self.system, &eq_r_j, r_i, &eq_rho_j, rho_w, scale_data, gamma);

        // Blinding half weight `W_blind~(rho)` factors cleanly by tensor coordinates.
        let j_inner = eq_eval(r_j, rho_j);
        let i_inner = eq_eval(&r_i[..mv], &rho_w[..mv]);
        let pad_i = r_i[mv..rv].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let pad_w = rho_w[mv..sub].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let eq_quad = eq_table(&rho_w[sub..wv]);
        let quad_factor = eq_quad[0] ^ (gamma * eq_quad[1]) ^ (g2 * eq_quad[2]);
        let w_blind = r_rb * pad_i * pad_w * j_inner * i_inner * quad_factor;

        let w_rho = ((BinExt::ONE ^ rho_b) * w_data) ^ (rho_b * w_blind);
        if f_inner != w_rho * proof.seg_val {
            return Err(WordOpsError::InnerFinal);
        }

        let claim = self.build_claim(layout, &rho, proof.seg_val);
        Ok((vec![claim], vec![q_outer, q_inner]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use crate::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};
    use dsig_binfield::BinTarget;

    #[test]
    fn add32_pair_handles_carries_without_cross_lane_leak() {
        let sys = WordSystem::from_entries(4, WordSystem::add32_pair(0, 1, 2, 3));
        for (a, b) in [
            (0u64, 0u64),
            (0xFFFF_FFFFu64, 1u64),
            (0xFFFF_FFFF_FFFF_FFFFu64, 0x0000_0001_0000_0001u64),
            (0x8000_0000_7FFF_FFFFu64, 0x8000_0000_0000_0001u64),
            (0x1234_5678_9ABC_DEF0u64, 0xFEDC_BA98_7654_3210u64),
        ] {
            let (sum, carry) = add32_pair_witness(a, b);
            let expect_lo = (a as u32).wrapping_add(b as u32);
            let expect_hi = ((a >> 32) as u32).wrapping_add((b >> 32) as u32);
            assert_eq!(sum, (expect_lo as u64) | ((expect_hi as u64) << 32));
            assert!(sys.eval_check(&[a, b, sum, carry]));
            assert!(!sys.eval_check(&[a, b, sum ^ (1 << 32), carry]));
            assert!(!sys.eval_check(&[a, b, sum ^ 1, carry]));
            assert!(!sys.eval_check(&[a, b, sum, carry ^ (1 << 7)]));
        }
    }

    #[test]
    fn csr_wprg_codec_roundtrip_validation_and_eval_helpers() {
        let (sys, _) = WordSystem::chacha20_block_system();
        assert_eq!(sys.num_rows(), 176);
        assert_eq!(sys.row_offs.len(), 3 * 176 + 1);
        assert_eq!(sys.consts.len(), 176);
        assert_eq!(core::mem::size_of::<PackedWordTerm>(), 8);

        let bytes = sys.to_bytes();
        assert_eq!(&bytes[0..4], b"WPRG");
        assert_eq!(u32::from_le_bytes(bytes[4..8].try_into().unwrap()), 1);
        let decoded = WordSystem::from_bytes(&bytes).expect("valid WPRG decodes");
        assert_eq!(decoded, sys);

        // Truncated, trailing byte, bad magic, bad version, OOM header, bad op tag, OOB word index.
        assert_eq!(WordSystem::from_bytes(&bytes[..bytes.len() - 1]), Err(WordOpsError::Codec));
        assert_eq!(WordSystem::from_bytes(&[bytes.as_slice(), &[0]].concat()), Err(WordOpsError::Codec));
        let mut bad_magic = bytes.clone();
        bad_magic[0] ^= 1;
        assert_eq!(WordSystem::from_bytes(&bad_magic), Err(WordOpsError::Codec));
        let mut bad_ver = bytes.clone();
        bad_ver[4] = 2;
        assert_eq!(WordSystem::from_bytes(&bad_ver), Err(WordOpsError::Codec));
        let mut oom = bytes[..20].to_vec();
        oom[16..20].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(WordSystem::from_bytes(&oom), Err(WordOpsError::Codec));
        let mut bad_term = bytes.clone();
        let last_op = bad_term.len() - 4;
        bad_term[last_op] = 99;
        assert_eq!(WordSystem::from_bytes(&bad_term), Err(WordOpsError::Codec));
        let mut oob_word = bytes.clone();
        let last_word = oob_word.len() - 8;
        oob_word[last_word..last_word + 4].copy_from_slice(&(sys.word_count as u32).to_le_bytes());
        assert_eq!(WordSystem::from_bytes(&oob_word), Err(WordOpsError::Codec));

        // Straight-line witness evaluation helper test.
        let mut sl = WordSystem::new(4);
        sl.push(BitAndEntry {
            a: WordLin::word(0),
            b: WordLin::shifted(1, ShiftOp::Rotr64(7)),
            c: WordLin::word(2).xor_with(&WordLin::from_const(0xA5A5_5A5A_1234_5678)),
        });
        sl.push(BitAndEntry {
            a: WordLin::word(2),
            b: WordLin::shifted(0, ShiftOp::Srl(3)),
            c: WordLin::word(3).xor_with(&WordLin::shifted(1, ShiftOp::Sll(5))),
        });
        let mut w = [0xDEAD_BEEF_CAFE_BABEu64, 0x0123_4567_89AB_CDEF, 0, 0];
        assert!(sl.eval_straight_line_into(&mut w));
        assert_eq!(w[2], (w[0] & w[1].rotate_right(7)) ^ 0xA5A5_5A5A_1234_5678);
        assert_eq!(w[3], (w[2] & (w[0] >> 3)) ^ (w[1] << 5));

        // Verify `eval_into` and `eval_lanes_64` agree across 64 distinct lanes.
        let mut rng = XofRng::from_seed([0x33; 32]);
        let stride = 1usize << sys.transparent_word_vars();
        let mut lane_buf = vec![0u64; 64 * stride];
        let mut single_a = vec![0u64; sys.num_rows()];
        let mut single_b = vec![0u64; sys.num_rows()];
        let mut single_c = vec![0u64; sys.num_rows()];
        for l in 0..64 {
            let key: [u8; 32] = core::array::from_fn(|i| (l as u8).wrapping_add(i as u8));
            let nonce: [u8; 12] = core::array::from_fn(|i| (l as u8).wrapping_mul(3).wrapping_add(i as u8));
            let pt: [u8; 64] = core::array::from_fn(|_| rng.next_u64() as u8);
            let wit = fill_chacha20_witness(&key, l as u32, &nonce, &pt);
            lane_buf[l * stride..l * stride + wit.len()].copy_from_slice(&wit);
        }
        let mut out_a = vec![0u64; 64 * sys.num_rows()];
        let mut out_b = vec![0u64; 64 * sys.num_rows()];
        let mut out_c = vec![0u64; 64 * sys.num_rows()];
        sys.eval_lanes_64(&lane_buf, stride, 64, &mut out_a, &mut out_b, &mut out_c);
        for l in 0..64 {
            sys.eval_into(
                &lane_buf[l * stride..l * stride + sys.word_count],
                &mut single_a,
                &mut single_b,
                &mut single_c,
            );
            let off = l * sys.num_rows();
            assert_eq!(&out_a[off..off + sys.num_rows()], single_a.as_slice());
            assert_eq!(&out_b[off..off + sys.num_rows()], single_b.as_slice());
            assert_eq!(&out_c[off..off + sys.num_rows()], single_c.as_slice());
            for i in 0..sys.num_rows() {
                assert_eq!((single_a[i] & single_b[i]) ^ single_c[i], 0);
            }
        }
    }

    #[test]
    fn transparent_word_and_co_roundtrip_codec_and_tamper_rejection() {
        let (sys, ch_layout) = WordSystem::chacha20_block_system();
        assert_eq!(WordAndCo::segment_vars(&sys) + 1, sys.segment_vars(), "2x smaller than ZK segment");

        let key: [u8; 32] = core::array::from_fn(|i| i as u8);
        let nonce: [u8; 12] = [0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00];
        let pt: [u8; 64] = core::array::from_fn(|i| (i as u8).wrapping_mul(5) ^ 0x5A);
        let witness = fill_chacha20_witness(&key, 1, &nonce, &pt);

        let layout = Layout::new(&[("w", WordAndCo::segment_vars(&sys))]).unwrap();
        let co = WordAndCo::new(&layout, "w", &sys).unwrap();
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &witness, &mut words);

        let mut rng = XofRng::from_seed([0x11; 32]);
        let mut tp = BinTranscript::new(b"test-word-and-plain");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"st", &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let raw = proof.to_bytes();
        let dec = WordAndProof::from_bytes(&raw).expect("decodes");
        assert_eq!(dec, proof);
        assert!(WordAndProof::from_bytes(&raw[..raw.len() - 1]).is_none());
        assert!(WordAndProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

        let mut tv = BinTranscript::new(b"test-word-and-plain");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"st", &mut tv).unwrap();
        sv.run(&co, &dec, &mut tv).unwrap();
        sv.finish(&opening.pcs, &mut tv).unwrap();

        // 1-bit witness tamper rejected!
        let mut bad_words = words;
        let bit_pos = co.bit_position(&layout, ch_layout.keystream[4], 23);
        bad_words[bit_pos / 64] ^= 1 << (bit_pos % 64);
        let mut tp2 = BinTranscript::new(b"test-word-and-plain-bad");
        let mut sp2 = SlabProver::commit(layout.clone(), bad_words, BinTarget::Classical128, b"st", &mut tp2).unwrap();
        let bad_proof = sp2.run(&co, &mut rng, &mut tp2).unwrap();
        let bad_opening = sp2.open(&mut tp2).unwrap();
        let mut tv2 = BinTranscript::new(b"test-word-and-plain-bad");
        let mut sv2 = SlabVerifier::new(layout, &bad_opening.commitment, BinTarget::Classical128, b"st", &mut tv2).unwrap();
        assert_eq!(sv2.run(&co, &bad_proof, &mut tv2), Err(SlabError::Coprocessor(WordOpsError::OuterFinal)));
    }

    #[test]
    fn simd_word_and_co_lanes_1_16_256_rank1_collapse_and_tamper_rejection() {
        // Compact 5-word add32_pair + shift system to test B = 1, 16, 256 lanes thoroughly.
        let mut sys = WordSystem::from_entries(5, WordSystem::add32_pair(0, 1, 2, 3));
        sys.push(BitAndEntry {
            a: WordLin::word(2),
            b: WordLin::shifted(0, ShiftOp::Rotr64(13)),
            c: WordLin::word(4).xor_with(&WordLin::from_const(0x1357_9BDF_2468_ACE0)),
        });

        let mut rng = XofRng::from_seed([0x55; 32]);
        let mut inner_rounds_by_b = Vec::new();
        for lane_vars in [0usize, 4, 8] {
            let b_lanes = 1usize << lane_vars;
            let lanes: Vec<Vec<u64>> = (0..b_lanes)
                .map(|_| {
                    let a = rng.next_u64();
                    let b = rng.next_u64();
                    let (sum, carry) = add32_pair_witness(a, b);
                    let w4 = (sum & a.rotate_right(13)) ^ 0x1357_9BDF_2468_ACE0;
                    let w = vec![a, b, sum, carry, w4];
                    assert!(sys.eval_check(&w));
                    w
                })
                .collect();

            let layout = Layout::new(&[("simd", SimdWordAndCo::segment_vars(&sys, lane_vars))]).unwrap();
            let co = SimdWordAndCo::new(&layout, "simd", &sys, lane_vars).unwrap();
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, &lanes, &mut words);

            let mut tp = BinTranscript::new(b"test-simd-word-and");
            let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"simd", &mut tp).unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();

            // Rank-1 collapse check: inner round count MUST be `6 + word_vars`, independent of `B`!
            assert_eq!(proof.inner.len(), BIT_VARS + sys.transparent_word_vars());
            assert_eq!(proof.outer.len(), BIT_VARS + sys.transparent_row_vars() + lane_vars);
            inner_rounds_by_b.push(proof.inner.len());

            // Codec roundtrip & strict rejection.
            let raw = proof.to_bytes();
            let dec = SimdWordAndProof::from_bytes(&raw).expect("decodes");
            assert_eq!(dec, proof);
            assert!(SimdWordAndProof::from_bytes(&raw[..raw.len() - 1]).is_none());
            assert!(SimdWordAndProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

            let mut tv = BinTranscript::new(b"test-simd-word-and");
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"simd", &mut tv).unwrap();
            sv.run(&co, &dec, &mut tv).unwrap();
            sv.finish(&opening.pcs, &mut tv).unwrap();

            // 1-bit tamper in the last lane must be caught!
            let mut bad_words = words;
            let p = co.bit_position(&layout, b_lanes - 1, 4, 37);
            bad_words[p / 64] ^= 1 << (p % 64);
            let mut tp2 = BinTranscript::new(b"test-simd-word-and-bad");
            let mut sp2 = SlabProver::commit(layout.clone(), bad_words, BinTarget::Classical128, b"simd", &mut tp2).unwrap();
            let bad_proof = sp2.run(&co, &mut rng, &mut tp2).unwrap();
            let bad_opening = sp2.open(&mut tp2).unwrap();
            let mut tv2 = BinTranscript::new(b"test-simd-word-and-bad");
            let mut sv2 = SlabVerifier::new(layout, &bad_opening.commitment, BinTarget::Classical128, b"simd", &mut tv2).unwrap();
            assert_eq!(sv2.run(&co, &bad_proof, &mut tv2), Err(SlabError::Coprocessor(WordOpsError::OuterFinal)));
        }
        assert_eq!(inner_rounds_by_b[0], inner_rounds_by_b[1]);
        assert_eq!(inner_rounds_by_b[1], inner_rounds_by_b[2]);
    }

    #[test]
    fn chacha20_rfc8439_witness_and_zk_spine_roundtrip() {
        let (sys, ch_layout) = WordSystem::chacha20_block_system();
        assert!(sys.num_rows() <= 180, "expected <= 180 rows, got {}", sys.num_rows());

        // RFC 8439 Section 2.3.2 test vector.
        let key: [u8; 32] = core::array::from_fn(|i| i as u8);
        let ctr = 1u32;
        let nonce: [u8; 12] = [0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00];
        let pt: [u8; 64] = core::array::from_fn(|i| (i as u8).wrapping_mul(3) ^ 0xA5);

        let witness = fill_chacha20_witness(&key, ctr, &nonce, &pt);
        assert!(sys.eval_check(&witness));

        let expected_ks: [u8; 64] = [
            0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15, 0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4,
            0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03, 0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e,
            0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09, 0x14, 0xc2, 0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2,
            0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9, 0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e,
        ];
        let mut got_ks = [0u8; 64];
        let mut got_ct = [0u8; 64];
        for i in 0..8 {
            got_ks[8 * i..8 * i + 8].copy_from_slice(&witness[ch_layout.keystream[i]].to_le_bytes());
            got_ct[8 * i..8 * i + 8].copy_from_slice(&witness[ch_layout.ciphertext[i]].to_le_bytes());
        }
        assert_eq!(got_ks, expected_ks);
        for i in 0..64 {
            assert_eq!(got_ct[i], expected_ks[i] ^ pt[i]);
        }

        // End-to-end ZK spine proof & verification.
        let layout = Layout::new(&[("chacha", sys.segment_vars())]).unwrap();
        let co = WordAndZkCo::new(&layout, "chacha", &sys).unwrap();
        let mut rng = XofRng::from_seed([0x2A; 32]);
        let mut data = vec![0u64; layout.words()];
        co.fill(&layout, &witness, &mut data, &mut rng);

        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        let mut tp = BinTranscript::new(b"test-chacha-zk");
        let mut sp = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"chacha20", &mut rng, &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"test-chacha-zk");
        let mut sv = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"chacha20", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // Flipping a bit in any intermediate sum, keystream, or ciphertext word must be rejected!
        for bad_word in [ch_layout.intermediates[17], ch_layout.keystream[3], ch_layout.ciphertext[7]] {
            let mut bad_w = witness.clone();
            bad_w[bad_word] ^= 1 << 19;
            assert!(!sys.eval_check(&bad_w));
            let mut bad_data = vec![0u64; layout.words()];
            co.fill(&layout, &bad_w, &mut bad_data, &mut rng);
            let mut tp2 = BinTranscript::new(b"test-chacha-zk-bad");
            let mut sp2 = ZkSlabProver::commit(layout.clone(), &bad_data, &shapes, b"chacha20", &mut rng, &mut tp2).unwrap();
            let bad_proof = sp2.run(&co, &mut rng, &mut tp2).unwrap();
            let bad_opening = sp2.open(&mut tp2).unwrap();
            let mut tv2 = BinTranscript::new(b"test-chacha-zk-bad");
            let mut sv2 = ZkSlabVerifier::new(layout.clone(), &shapes, &bad_opening, b"chacha20", &mut tv2).unwrap();
            let res = sv2.run(&co, &bad_proof, &mut tv2);
            assert!(res.is_err(), "corrupted word {bad_word} must be rejected");
        }
    }

    #[test]
    fn ragged_simd_word_and_co_skewed_lanes_1_16_1024_codec_and_tamper_rejection() {
        // Region 0 (`lane_vars = 0` => 1 lane, `word_count = 3` => `wv_0 = 2`, `num_rows = 1` => `rv_0 = 0`, `w_0 = 6`):
        let mut sys0 = WordSystem::new(3);
        sys0.push(BitAndEntry {
            a: WordLin::word(0),
            b: WordLin::shifted(1, ShiftOp::Rotr64(19)),
            c: WordLin::word(2).xor_with(&WordLin::from_const(0xCAFE_BABE_DEAD_BEEF)),
        });

        // Region 1 (`lane_vars = 4` => 16 lanes, ChaCha20 `word_count = 190` => `wv_1 = 8`, `num_rows = 176` => `rv_1 = 8`, `w_1 = 18`):
        let (sys1, ch_layout) = WordSystem::chacha20_block_system();

        // Region 2 (`lane_vars = 10` => 1,024 lanes, `word_count = 7` => `wv_2 = 3`, `num_rows = 5` => `rv_2 = 3`, `w_2 = 19`):
        let mut sys2 = WordSystem::from_entries(7, WordSystem::add32_pair(0, 1, 2, 3));
        sys2.push(BitAndEntry {
            a: WordLin::word(2),
            b: WordLin::shifted(0, ShiftOp::Rotr64(13)),
            c: WordLin::word(4).xor_with(&WordLin::from_const(0x1357_9BDF_2468_ACE0)),
        });
        sys2.push(BitAndEntry {
            a: WordLin::shifted(4, ShiftOp::Srl(5)),
            b: WordLin::shifted(1, ShiftOp::Sll(7)),
            c: WordLin::word(5),
        });
        sys2.push(BitAndEntry {
            a: WordLin::word(5),
            b: WordLin::word(3),
            c: WordLin::word(6).xor_with(&WordLin::shifted(2, ShiftOp::Rotr32(11))),
        });

        let (lv0, lv1, lv2) = (0usize, 4usize, 10usize);
        let layout = Layout::new(&[
            ("r0", SimdWordAndCo::segment_vars(&sys0, lv0)),
            ("r1", SimdWordAndCo::segment_vars(&sys1, lv1)),
            ("r2", SimdWordAndCo::segment_vars(&sys2, lv2)),
        ])
        .unwrap();

        // Reject empty region slice.
        assert_eq!(RaggedSimdWordAndCo::new(&layout, &[]), Err(WordOpsError::Segment));

        let ragged = RaggedSimdWordAndCo::from_named(
            &layout,
            &[("r0", lv0, &sys0), ("r1", lv1, &sys1), ("r2", lv2, &sys2)],
        )
        .unwrap();
        assert_eq!(ragged.num_regions(), 3);
        assert_eq!(ragged.regions[0].outer_vars(), 6);
        assert_eq!(ragged.regions[1].outer_vars(), 18);
        assert_eq!(ragged.regions[2].outer_vars(), 19);
        assert_eq!(ragged.max_outer_vars(), 19);

        let mut rng = XofRng::from_seed([0x77; 32]);
        let w0_a = rng.next_u64();
        let w0_b = rng.next_u64();
        let w0_c = (w0_a & w0_b.rotate_right(19)) ^ 0xCAFE_BABE_DEAD_BEEF;
        let lanes0 = vec![vec![w0_a, w0_b, w0_c]];
        assert!(sys0.eval_check(&lanes0[0]));

        let lanes1: Vec<Vec<u64>> = (0..(1usize << lv1))
            .map(|l| {
                let key: [u8; 32] = core::array::from_fn(|i| (l as u8).wrapping_mul(7).wrapping_add(i as u8));
                let nonce: [u8; 12] = core::array::from_fn(|i| (l as u8).wrapping_add((i * 5) as u8));
                let pt: [u8; 64] = core::array::from_fn(|_| rng.next_u64() as u8);
                let wit = fill_chacha20_witness(&key, l as u32 + 1, &nonce, &pt);
                assert!(sys1.eval_check(&wit));
                wit
            })
            .collect();

        let lanes2: Vec<Vec<u64>> = (0..(1usize << lv2))
            .map(|_| {
                let a = rng.next_u64();
                let b = rng.next_u64();
                let (sum, carry) = add32_pair_witness(a, b);
                let w4 = (sum & a.rotate_right(13)) ^ 0x1357_9BDF_2468_ACE0;
                let w5 = (w4 >> 5) & (b << 7);
                let w6 = (w5 & carry) ^ ShiftOp::Rotr32(11).apply(sum);
                let w = vec![a, b, sum, carry, w4, w5, w6];
                assert!(sys2.eval_check(&w));
                w
            })
            .collect();

        let mut words = vec![0u64; layout.words()];
        ragged.fill_region(&layout, 0, &lanes0, &mut words);
        ragged.fill_region(&layout, 1, &lanes1, &mut words);
        ragged.fill_region(&layout, 2, &lanes2, &mut words);

        let mut tp = BinTranscript::new(b"test-ragged-simd-word-and");
        let mut sp =
            SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"ragged", &mut tp).unwrap();
        let proof = sp.run(&ragged, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        // Shared outer sumcheck uses `max_m w_m = 19` rounds instead of `6 + 18 + 19 = 43` rounds!
        assert_eq!(proof.outer.len(), 19);
        assert_eq!(proof.num_regions(), 3);
        assert_eq!(
            proof.inners.iter().map(Vec::len).collect::<Vec<_>>(),
            vec![
                BIT_VARS + sys0.transparent_word_vars(),
                BIT_VARS + sys1.transparent_word_vars(),
                BIT_VARS + sys2.transparent_word_vars(),
            ]
        );

        // Canonical binary codec roundtrip & strict malformed rejection.
        let raw = proof.to_bytes();
        let dec = RaggedSimdWordAndProof::from_bytes(&raw).expect("valid ragged proof decodes");
        assert_eq!(dec, proof);
        assert!(RaggedSimdWordAndProof::from_bytes(&raw[..raw.len() - 1]).is_none());
        assert!(RaggedSimdWordAndProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());
        let k_off = 8 + 19 * 3 * BIN_EXT_BYTES;
        let mut zero_k = raw.clone();
        zero_k[k_off..k_off + 4].copy_from_slice(&0u32.to_le_bytes());
        assert!(RaggedSimdWordAndProof::from_bytes(&zero_k).is_none());
        let mut huge_k = raw[..k_off + 4].to_vec();
        huge_k[k_off..k_off + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(RaggedSimdWordAndProof::from_bytes(&huge_k).is_none());

        let mut tv = BinTranscript::new(b"test-ragged-simd-word-and");
        let mut sv =
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"ragged", &mut tv)
                .unwrap();
        sv.run(&ragged, &dec, &mut tv).unwrap();
        sv.finish(&opening.pcs, &mut tv).unwrap();

        // Forged proof fields (`finals` and `seg_vals`) in any region must be rejected directly by verifier.
        for m in 0..3 {
            let mut bad_fin = dec.clone();
            bad_fin.finals[m][2] ^= BinExt::ONE;
            let mut tv_f = BinTranscript::new(b"test-ragged-simd-word-and");
            let mut sv_f =
                SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"ragged", &mut tv_f)
                    .unwrap();
            assert_eq!(
                sv_f.run(&ragged, &bad_fin, &mut tv_f),
                Err(SlabError::Coprocessor(WordOpsError::OuterFinal))
            );

            let mut bad_val = dec.clone();
            bad_val.seg_vals[m] ^= BinExt::ONE;
            let mut tv_v = BinTranscript::new(b"test-ragged-simd-word-and");
            let mut sv_v =
                SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"ragged", &mut tv_v)
                    .unwrap();
            assert_eq!(
                sv_v.run(&ragged, &bad_val, &mut tv_v),
                Err(SlabError::Coprocessor(WordOpsError::InnerFinal))
            );
        }

        // 1-bit committed witness tamper in EACH of the 3 skewed regions (`1`, `16`, `1,024` lanes) must be rejected!
        for (reg_idx, bad_lane, bad_word, bad_bit) in [
            (0usize, 0usize, 2usize, 17usize),
            (1usize, 11usize, ch_layout.ciphertext[5], 29usize),
            (2usize, (1usize << lv2) - 1, 6usize, 43usize),
        ] {
            let mut bad_words = words.clone();
            let pos = ragged.bit_position(&layout, reg_idx, bad_lane, bad_word, bad_bit);
            bad_words[pos / 64] ^= 1u64 << (pos % 64);

            let mut tp_bad = BinTranscript::new(b"test-ragged-simd-word-and-bad");
            let mut sp_bad =
                SlabProver::commit(layout.clone(), bad_words, BinTarget::Classical128, b"ragged", &mut tp_bad)
                    .unwrap();
            let bad_proof = sp_bad.run(&ragged, &mut rng, &mut tp_bad).unwrap();
            let bad_open = sp_bad.open(&mut tp_bad).unwrap();

            let mut tv_bad = BinTranscript::new(b"test-ragged-simd-word-and-bad");
            let mut sv_bad = SlabVerifier::new(
                layout.clone(),
                &bad_open.commitment,
                BinTarget::Classical128,
                b"ragged",
                &mut tv_bad,
            )
            .unwrap();
            assert_eq!(
                sv_bad.run(&ragged, &bad_proof, &mut tv_bad),
                Err(SlabError::Coprocessor(WordOpsError::OuterFinal)),
                "1-bit tamper in region {reg_idx} (lane {bad_lane}) must fail ragged outer zerocheck"
            );
        }
    }

    #[test]
    fn ragged_outer_zerocheck_large_w_max_uses_per_region_eq_memory() {
        // `w_max = 26` with tiny regions `w_0 = 6, w_1 = 8`: a full `2^26` `eq_table` would require
        // 2.68 GB RAM, whereas per-region scaled `eq_table(&tau[..w_m])` uses < 20 KB and < 5 ms.
        let w_max = 26usize;
        let mut rng = XofRng::from_seed([0x66; 32]);
        let mut tp = BinTranscript::new(b"test-ragged-oom-guard");
        let tau = tp.challenge_exts(w_max);
        let alpha = tp.challenge_ext();
        let alpha_pow = vec![BinExt::ONE, alpha];

        let a0 = vec![rng.next_u64()];
        let b0 = vec![rng.next_u64()];
        let c0 = vec![a0[0] & b0[0]];

        let a1: Vec<u64> = (0..4).map(|_| rng.next_u64()).collect();
        let b1: Vec<u64> = (0..4).map(|_| rng.next_u64()).collect();
        let c1: Vec<u64> = a1.iter().zip(&b1).map(|(&x, &y)| x & y).collect();

        let regions = vec![
            RaggedPackedRegion { w_m: 6, a_words: a0.clone(), b_words: b0.clone(), c_words: c0.clone() },
            RaggedPackedRegion { w_m: 8, a_words: a1.clone(), b_words: b1.clone(), c_words: c1.clone() },
        ];
        let t0 = std::time::Instant::now();
        let (rounds, r_out, finals) =
            prove_ragged_outer_zerocheck(w_max, &tau, &alpha_pow, regions, LABEL_RAGGED_OUTER, &mut tp);
        let dt = t0.elapsed();
        assert!(dt.as_millis() < 200, "skewed w_max=26 ragged outer zerocheck took {dt:?}");

        let mut tv = BinTranscript::new(b"test-ragged-oom-guard");
        let tau_v = tv.challenge_exts(w_max);
        let alpha_v = tv.challenge_ext();
        assert_eq!(tau_v, tau);
        let (r_v, f_outer) =
            verify_rounds(tv.inner_mut(), LABEL_RAGGED_OUTER, BinExt::ZERO, &rounds, w_max, 3).unwrap();
        assert_eq!(r_v, r_out);
        assert_eq!(finals[0], [mle_eval_bits(&a0, &r_v[..6]), mle_eval_bits(&b0, &r_v[..6]), mle_eval_bits(&c0, &r_v[..6])]);
        assert_eq!(finals[1], [mle_eval_bits(&a1, &r_v[..8]), mle_eval_bits(&b1, &r_v[..8]), mle_eval_bits(&c1, &r_v[..8])]);

        let chi0 = r_v[6..].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let chi1 = r_v[8..].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let q0 = (finals[0][0] * finals[0][1]) ^ finals[0][2];
        let q1 = (finals[1][0] * finals[1][1]) ^ finals[1][2];
        let expected = eq_eval(&tau_v, &r_v) * ((chi0 * q0) ^ (alpha_v * chi1 * q1));
        assert_eq!(f_outer, expected);
    }

    /// Helper: 1-row 64-bit wrapping addition `Add64Eq` matching `PanZk.Zkvm.WordCompile.Add64Eq`.
    fn add64_row(x: usize, y: usize, s: usize) -> BitAndEntry {
        let wx = WordLin::word(x);
        let wy = WordLin::word(y);
        let ws = WordLin::word(s);
        let y_xor_s_sh1 = WordLin {
            terms: vec![(y, ShiftOp::Sll(1)), (s, ShiftOp::Sll(1))],
            constant: 0,
        };
        let x_xor_s_sh1 = WordLin {
            terms: vec![(x, ShiftOp::Sll(1)), (s, ShiftOp::Sll(1))],
            constant: 0,
        };
        let cin_sh1_xor_cin = WordLin {
            terms: vec![
                (x, ShiftOp::Sll(1)),
                (y, ShiftOp::Sll(1)),
                (s, ShiftOp::Sll(1)),
                (x, ShiftOp::Id),
                (y, ShiftOp::Id),
                (s, ShiftOp::Id),
            ],
            constant: 0,
        };
        let _ = (wx, wy, ws);
        BitAndEntry { a: y_xor_s_sh1, b: x_xor_s_sh1, c: cin_sh1_xor_cin }
    }

    #[test]
    fn lean_wprg_word_and_mul_codec_roundtrip_and_negative_checks() {
        // Exercise every Lean ShiftOp tag (0..=7), constants, non-trivial WordAndRows, and
        // explicit IntMul64Rows with shifted+constant linear operands.
        let mut sys = WordSystem::new(10);
        sys.push(add64_row(0, 1, 2));
        sys.push(BitAndEntry {
            a: WordLin {
                terms: vec![
                    (0, ShiftOp::Id),
                    (1, ShiftOp::Sll(3)),
                    (2, ShiftOp::Srl(5)),
                    (0, ShiftOp::Sar(7)),
                ],
                constant: 0x0123_4567_89AB_CDEF,
            },
            b: WordLin {
                terms: vec![
                    (1, ShiftOp::Rotr32(11)),
                    (2, ShiftOp::Rotr64(17)),
                    (0, ShiftOp::Sll32(4)),
                    (1, ShiftOp::Srl32(6)),
                ],
                constant: 0xFEDC_BA98_7654_3210,
            },
            c: WordLin::word(3),
        });
        let mul_rows = vec![
            IntMul64Row {
                lhs: WordLin::word(0),
                rhs: WordLin::word(1),
                lo: WordLin::word(4),
                hi: WordLin::word(5),
            },
            IntMul64Row {
                lhs: WordLin { terms: vec![(2, ShiftOp::Rotr64(9)), (3, ShiftOp::Id)], constant: 0x55AA_55AA_0000_0001 },
                rhs: WordLin { terms: vec![(1, ShiftOp::Srl(2))], constant: 7 },
                lo: WordLin::word(6),
                hi: WordLin::word(7),
            },
        ];
        let bundle = WordCircuitBundle {
            input_words: 2,
            output_offset: 4,
            output_words: 4,
            and_system: sys,
            mul_rows,
        };

        let raw = bundle.to_lean_wprg_bytes().expect("encodes to 36-byte Lean WPRG v1");
        // Verify exact 36-byte header fields matching WordCompile.encodeWordCircuitWprg.
        assert_eq!(&raw[0..4], b"WPRG");
        let rd32 = |off: usize| u32::from_le_bytes(raw[off..off + 4].try_into().unwrap());
        assert_eq!(rd32(4), 1); // version
        assert_eq!(rd32(8), 10); // numWords
        assert_eq!(rd32(12), 2); // inputWords
        assert_eq!(rd32(16), 4); // outputOffset
        assert_eq!(rd32(20), 4); // outputWords
        assert_eq!(rd32(24), 2); // numAndRows
        assert_eq!(rd32(28), 2); // numMulRows
        let total_terms = rd32(32) as usize;
        let num_lins = 3 * 2 + 4 * 2;
        assert_eq!(raw.len(), 36 + 8 * num_lins + 4 * (num_lins + 1) + 6 * total_terms);

        let decoded = WordCircuitBundle::from_lean_wprg_bytes(&raw).expect("decodes Lean WPRG v1");
        assert_eq!(decoded, bundle);
        assert_eq!(decoded.to_lean_wprg_bytes().unwrap(), raw);

        // WordSystem::from_bytes MUST refuse Lean WPRG bundles with mul_rows > 0 (never drop constraints!).
        assert_eq!(WordSystem::from_bytes(&raw), Err(WordOpsError::Codec));
        assert_eq!(WordSystem::from_lean_wprg_bytes(&raw), Err(WordOpsError::Codec));

        // Lean WPRG with mul_rows == 0 auto-decodes directly via WordSystem::from_bytes!
        let and_only = WordCircuitBundle { mul_rows: Vec::new(), ..bundle.clone() };
        let and_only_bytes = and_only.to_lean_wprg_bytes().unwrap();
        assert_eq!(WordSystem::from_bytes(&and_only_bytes).unwrap(), and_only.and_system);
        assert_eq!(WordSystem::from_lean_wprg_bytes(&and_only_bytes).unwrap(), and_only.and_system);

        // Malformed Lean WPRG rejection checks: truncated, trailing byte, bad magic, bad version,
        // non-zero arg for ShiftOp::Id, tag >= 8, non-monotonic offset, OOB word index, OOM header.
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&raw[..raw.len() - 1]), Err(WordOpsError::Codec));
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&[raw.as_slice(), &[0]].concat()), Err(WordOpsError::Codec));
        let mut bad_magic = raw.clone();
        bad_magic[0] ^= 1;
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&bad_magic), Err(WordOpsError::Codec));
        let mut bad_ver = raw.clone();
        bad_ver[4] = 2;
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&bad_ver), Err(WordOpsError::Codec));

        let terms_base = 36 + 8 * num_lins + 4 * (num_lins + 1);
        // Last term is `(7, Id)`: setting shiftArg != 0 for tag 0 must fail.
        let mut bad_id_arg = raw.clone();
        bad_id_arg[terms_base + 6 * (total_terms - 1) + 5] = 1;
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&bad_id_arg), Err(WordOpsError::Codec));
        // Tag 8 is invalid in Lean 6-byte format.
        let mut bad_tag = raw.clone();
        bad_tag[terms_base + 6 * (total_terms - 1) + 4] = 8;
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&bad_tag), Err(WordOpsError::Codec));
        // OOB word index.
        let mut bad_widx = raw.clone();
        bad_widx[terms_base..terms_base + 4].copy_from_slice(&10u32.to_le_bytes());
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&bad_widx), Err(WordOpsError::Codec));
        // Non-monotonic CSR offset.
        let offsets_base = 36 + 8 * num_lins;
        let mut bad_off = raw.clone();
        bad_off[offsets_base + 4..offsets_base + 8].copy_from_slice(&999u32.to_le_bytes());
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&bad_off), Err(WordOpsError::Codec));
        // OOM total_terms in 36-byte header.
        let mut oom = raw[..36].to_vec();
        oom[32..36].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&oom), Err(WordOpsError::Codec));
    }

    #[test]
    fn lean_wprg_word_and_mul_end_to_end_slab_and_zk_slab_prove_verify() {
        use crate::intmul::{IntMulCo, IntMulMode, IntMulZkCo};
        use crate::wiring::WiringZk;

        // Build a non-trivial word + 64x64->128 mul circuit in exact 36-byte Lean WPRG format:
        // Words: 0=x, 1=y, 2=sum(x+y), 3=mix((sum & rotr64(x,13)) ^ C), 4=p0_lo, 5=p0_hi,
        //        6=p1_lo, 7=p1_hi (from shifted+XOR mul operands), 8=final_out(p0_hi + p1_lo).
        const MIX_CONST: u64 = 0xCAFE_BABE_1357_9BDF;
        const MUL_CONST: u64 = 0x0000_0001_0000_0003;

        let mut sys = WordSystem::new(9);
        sys.push(add64_row(0, 1, 2));
        sys.push(BitAndEntry {
            a: WordLin::word(2),
            b: WordLin::shifted(0, ShiftOp::Rotr64(13)),
            c: WordLin::word(3).xor_with(&WordLin::from_const(MIX_CONST)),
        });
        sys.push(add64_row(5, 6, 8));

        let mul_rows = vec![
            IntMul64Row {
                lhs: WordLin::word(0),
                rhs: WordLin::word(1),
                lo: WordLin::word(4),
                hi: WordLin::word(5),
            },
            IntMul64Row {
                lhs: WordLin { terms: vec![(2, ShiftOp::Id), (3, ShiftOp::Srl(1))], constant: MUL_CONST },
                rhs: WordLin { terms: vec![(1, ShiftOp::Rotr32(7))], constant: 0 },
                lo: WordLin::word(6),
                hi: WordLin::word(7),
            },
        ];

        let encoded = WordCircuitBundle {
            input_words: 2,
            output_offset: 8,
            output_words: 1,
            and_system: sys,
            mul_rows,
        }
        .to_lean_wprg_bytes()
        .unwrap();

        // Decode from raw 36-byte Lean WPRG bytes and lower for unified slab proving.
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(&encoded).unwrap();
        let lowered = bundle.lower_for_slab().unwrap();

        // Full 64-bit inputs that trigger 128-bit multiplication overflow into non-zero hi words.
        let x: u64 = 0xFEDC_BA98_7654_3211;
        let y: u64 = 0x9182_7364_5566_7789;
        let sum = x.wrapping_add(y);
        let mix = (sum & x.rotate_right(13)) ^ MIX_CONST;
        let p0 = (x as u128) * (y as u128);
        let (p0_lo, p0_hi) = (p0 as u64, (p0 >> 64) as u64);
        assert_ne!(p0_hi, 0);
        let m1_lhs = (sum ^ (mix >> 1)) ^ MUL_CONST;
        let m1_rhs = ShiftOp::Rotr32(7).apply(y);
        let p1 = (m1_lhs as u128) * (m1_rhs as u128);
        let (p1_lo, p1_hi) = (p1 as u64, (p1 >> 64) as u64);
        assert_ne!(p1_hi, 0);
        let final_out = p0_hi.wrapping_add(p1_lo);

        let base_witness = vec![x, y, sum, mix, p0_lo, p0_hi, p1_lo, p1_hi, final_out];
        assert!(bundle.eval_check(&base_witness));
        let ext_witness = lowered.extend_witness(&base_witness);
        assert!(lowered.and_system.eval_check(&ext_witness));

        // 1. Transparent SlabProver / SlabVerifier end-to-end (WordAndCo + IntMulCo + Wiring).
        let mul_mode_plain = IntMulMode::General { log_n: 1 };
        let layout_plain = Layout::new(&[
            ("word", WordAndCo::segment_vars(&lowered.and_system)),
            ("mul", IntMulCo::segment_vars(mul_mode_plain)),
        ])
        .unwrap();
        let word_co = WordAndCo::new(&layout_plain, "word", &lowered.and_system).unwrap();
        let mul_co = IntMulCo::new(&layout_plain, "mul", mul_mode_plain).unwrap();
        let mut wiring_plain = lowered.build_mul_wiring(&layout_plain, word_co.seg, mul_co.seg);
        wiring_plain.fix_word(word_co.bit_position(&layout_plain, 8, 0), final_out, 64);

        let mul_insts_plain = lowered.mul_instances(&ext_witness, mul_mode_plain.count());
        let mut words_plain = vec![0u64; layout_plain.words()];
        word_co.fill(&layout_plain, &ext_witness, &mut words_plain);
        mul_co.fill(&layout_plain, &mul_insts_plain, &mut words_plain);
        assert!(wiring_plain.holds(&Bits { layout: &layout_plain, words: &words_plain }));

        let mut rng = XofRng::from_seed([0x41; 32]);
        let mut tp = BinTranscript::new(b"test-lean-wprg-plain");
        let mut sp = SlabProver::commit(layout_plain.clone(), words_plain.clone(), BinTarget::Classical128, b"wprg", &mut tp).unwrap();
        let wp = sp.run(&word_co, &mut rng, &mut tp).unwrap();
        let mp = sp.run(&mul_co, &mut rng, &mut tp).unwrap();
        let wire_p = sp.run(&wiring_plain, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"test-lean-wprg-plain");
        let mut sv = SlabVerifier::new(layout_plain.clone(), &opening.commitment, BinTarget::Classical128, b"wprg", &mut tv).unwrap();
        sv.run(&word_co, &wp, &mut tv).unwrap();
        sv.run(&mul_co, &mp, &mut tv).unwrap();
        sv.run(&wiring_plain, &wire_p, &mut tv).unwrap();
        sv.finish(&opening.pcs, &mut tv).unwrap();

        // Negative transparent test 1: forging `p0_hi` (while updating `final_out` so WordAnd rows hold!)
        // MUST be caught by IntMulCo (already fails MulGkr at prove time when product != 1).
        let mut forged_base = base_witness.clone();
        forged_base[5] ^= 1;
        forged_base[8] = forged_base[5].wrapping_add(p1_lo);
        assert!(bundle.and_system.eval_check(&forged_base));
        assert!(!bundle.eval_check(&forged_base));
        let forged_ext = lowered.extend_witness(&forged_base);
        let forged_insts = lowered.mul_instances(&forged_ext, mul_mode_plain.count());
        let mut bad_words = vec![0u64; layout_plain.words()];
        word_co.fill(&layout_plain, &forged_ext, &mut bad_words);
        mul_co.fill(&layout_plain, &forged_insts, &mut bad_words);
        let mut tp_bad = BinTranscript::new(b"test-lean-wprg-plain-bad");
        let mut sp_bad = SlabProver::commit(layout_plain.clone(), bad_words, BinTarget::Classical128, b"wprg", &mut tp_bad).unwrap();
        let _wp_bad = sp_bad.run(&word_co, &mut rng, &mut tp_bad).unwrap();
        assert!(
            sp_bad.run(&mul_co, &mut rng, &mut tp_bad).is_err(),
            "forged IntMul64Row hi word must fail IntMulCo MulGkr"
        );

        // Negative transparent test 2: keeping honest mul_seg while forging word_seg `p0_hi`
        // passes both WordAndCo and IntMulCo individually, and MUST be caught by Wiring on verifier!
        let mut split_words = vec![0u64; layout_plain.words()];
        word_co.fill(&layout_plain, &forged_ext, &mut split_words);
        mul_co.fill(&layout_plain, &mul_insts_plain, &mut split_words);
        let mut tp_w = BinTranscript::new(b"test-lean-wprg-plain-wire-bad");
        let mut sp_w = SlabProver::commit(layout_plain.clone(), split_words, BinTarget::Classical128, b"wprg", &mut tp_w).unwrap();
        let wp_w = sp_w.run(&word_co, &mut rng, &mut tp_w).unwrap();
        let mp_w = sp_w.run(&mul_co, &mut rng, &mut tp_w).unwrap();
        let wire_w = sp_w.run(&wiring_plain, &mut rng, &mut tp_w).unwrap();
        let open_w = sp_w.open(&mut tp_w).unwrap();
        let mut tv_w = BinTranscript::new(b"test-lean-wprg-plain-wire-bad");
        let mut sv_w = SlabVerifier::new(layout_plain, &open_w.commitment, BinTarget::Classical128, b"wprg", &mut tv_w).unwrap();
        sv_w.run(&word_co, &wp_w, &mut tv_w).unwrap();
        sv_w.run(&mul_co, &mp_w, &mut tv_w).unwrap();
        assert!(sv_w.run(&wiring_plain, &wire_w, &mut tv_w).is_err(), "word<->mul mismatch must fail Wiring verifier");

        // 2. Zero-knowledge ZkSlabProver / ZkSlabVerifier end-to-end (WordAndZkCo + IntMulZkCo + WiringZk).
        let mul_mode_zk = IntMulMode::General { log_n: 2 };
        let layout_zk = Layout::new(&[
            ("word", lowered.and_system.segment_vars()),
            ("mul", mul_mode_zk.segment_vars()),
        ])
        .unwrap();
        let word_zk = WordAndZkCo::new(&layout_zk, "word", &lowered.and_system).unwrap();
        let mul_zk = IntMulZkCo::new(&layout_zk, "mul", mul_mode_zk).unwrap();
        let mut wiring_zk_inner = lowered.build_mul_wiring(&layout_zk, word_zk.seg, mul_zk.seg);
        wiring_zk_inner.fix_word(layout_zk.position(word_zk.seg, 8 << BIT_VARS), final_out, 64);
        let wiring_zk = WiringZk(&wiring_zk_inner);

        let mul_insts_zk = lowered.mul_instances(&ext_witness, mul_mode_zk.count());
        let mut data_zk = vec![0u64; layout_zk.words()];
        word_zk.fill(&layout_zk, &ext_witness, &mut data_zk, &mut rng);
        mul_zk.fill(&layout_zk, &mul_insts_zk, &mut data_zk, &mut rng);

        let shapes = vec![
            ZkCoProver::mask_degrees(&word_zk, &layout_zk),
            ZkCoProver::mask_degrees(&mul_zk, &layout_zk),
            ZkCoProver::mask_degrees(&wiring_zk, &layout_zk),
        ];
        let mut tp_zk = BinTranscript::new(b"test-lean-wprg-zk");
        let mut sp_zk = ZkSlabProver::commit(layout_zk.clone(), &data_zk, &shapes, b"wprg-zk", &mut rng, &mut tp_zk).unwrap();
        let wp_zk = sp_zk.run(&word_zk, &mut rng, &mut tp_zk).unwrap();
        let mp_zk = sp_zk.run(&mul_zk, &mut rng, &mut tp_zk).unwrap();
        let wire_zk_p = sp_zk.run(&wiring_zk, &mut rng, &mut tp_zk).unwrap();
        let open_zk = sp_zk.open(&mut tp_zk).unwrap();

        let mut tv_zk = BinTranscript::new(b"test-lean-wprg-zk");
        let mut sv_zk = ZkSlabVerifier::new(layout_zk.clone(), &shapes, &open_zk, b"wprg-zk", &mut tv_zk).unwrap();
        sv_zk.run(&word_zk, &wp_zk, &mut tv_zk).unwrap();
        sv_zk.run(&mul_zk, &mp_zk, &mut tv_zk).unwrap();
        sv_zk.run(&wiring_zk, &wire_zk_p, &mut tv_zk).unwrap();
        sv_zk.finish(&open_zk, &mut tv_zk).unwrap();

        // Negative ZK test: injecting a nonzero bit at a[64] in mul segment MUST be rejected
        // (either by IntMulZkCo or by WiringZk upper-bit zero pinning on verifier!).
        let mut bad_high_bit = data_zk;
        let bit64 = mul_zk.bit_position(&layout_zk, 0, 0, 64);
        bad_high_bit[bit64 / 64] ^= 1u64 << (bit64 % 64);
        let mut tp_zk_bad = BinTranscript::new(b"test-lean-wprg-zk-bad");
        let mut sp_zk_bad = ZkSlabProver::commit(layout_zk.clone(), &bad_high_bit, &shapes, b"wprg-zk", &mut rng, &mut tp_zk_bad).unwrap();
        let wp_zk_b = sp_zk_bad.run(&word_zk, &mut rng, &mut tp_zk_bad).unwrap();
        if let Ok(mp_zk_b) = sp_zk_bad.run(&mul_zk, &mut rng, &mut tp_zk_bad) {
            let wire_zk_b = sp_zk_bad.run(&wiring_zk, &mut rng, &mut tp_zk_bad).unwrap();
            let open_zk_b = sp_zk_bad.open(&mut tp_zk_bad).unwrap();
            let mut tv_zk_bad = BinTranscript::new(b"test-lean-wprg-zk-bad");
            let mut sv_zk_bad = ZkSlabVerifier::new(layout_zk.clone(), &shapes, &open_zk_b, b"wprg-zk", &mut tv_zk_bad).unwrap();
            sv_zk_bad.run(&word_zk, &wp_zk_b, &mut tv_zk_bad).unwrap();
            let r_mul = sv_zk_bad.run(&mul_zk, &mp_zk_b, &mut tv_zk_bad);
            let r_wire = sv_zk_bad.run(&wiring_zk, &wire_zk_b, &mut tv_zk_bad);
            assert!(r_mul.is_err() || r_wire.is_err(), "injected high bit a[64]=1 must be rejected");
        }
        // Also test ZK verifier rejection when word_seg has forged p0_hi while mul_seg is honest!
        let mut split_zk_data = vec![0u64; layout_zk.words()];
        word_zk.fill(&layout_zk, &forged_ext, &mut split_zk_data, &mut rng);
        mul_zk.fill(&layout_zk, &mul_insts_zk, &mut split_zk_data, &mut rng);
        let mut tp_zk_w = BinTranscript::new(b"test-lean-wprg-zk-wire-bad");
        let mut sp_zk_w = ZkSlabProver::commit(layout_zk.clone(), &split_zk_data, &shapes, b"wprg-zk", &mut rng, &mut tp_zk_w).unwrap();
        let wp_zk_w = sp_zk_w.run(&word_zk, &mut rng, &mut tp_zk_w).unwrap();
        let mp_zk_w = sp_zk_w.run(&mul_zk, &mut rng, &mut tp_zk_w).unwrap();
        let wire_zk_w = sp_zk_w.run(&wiring_zk, &mut rng, &mut tp_zk_w).unwrap();
        let open_zk_w = sp_zk_w.open(&mut tp_zk_w).unwrap();
        let mut tv_zk_w = BinTranscript::new(b"test-lean-wprg-zk-wire-bad");
        let mut sv_zk_w = ZkSlabVerifier::new(layout_zk, &shapes, &open_zk_w, b"wprg-zk", &mut tv_zk_w).unwrap();
        sv_zk_w.run(&word_zk, &wp_zk_w, &mut tv_zk_w).unwrap();
        sv_zk_w.run(&mul_zk, &mp_zk_w, &mut tv_zk_w).unwrap();
        assert!(sv_zk_w.run(&wiring_zk, &wire_zk_w, &mut tv_zk_w).is_err(), "ZK word<->mul mismatch must fail WiringZk verifier");
    }

    #[test]
    fn uniform_block_carry_automata_match_naive_odd_counts_and_strides() {
        let mut rng = XofRng::from_seed([0xA7; 32]);
        let mut rand_ext = || BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
        let counts = [1usize, 3, 5, 7, 13, 17, 31, 33, 63, 65, 127];
        let shapes = [
            (0usize, 0usize), (0, 5), (1, 0), (1, 3), (2, 1), (2, 6),
            (3, 2), (4, 3), (5, 7), (6, 5), (7, 11), (8, 9), (16, 13),
        ];
        let bit_w: [BinExt; 64] = core::array::from_fn(|_| rand_ext());

        for count in counts {
            let iv = count.next_power_of_two().trailing_zeros() as usize;
            let r_r: Vec<BinExt> = (0..iv).map(|_| rand_ext()).collect();
            let eq_r = eq_table(&r_r);

            for idx_base in [0usize, 1, 3, 31, u32::MAX as usize] {
                let naive = (0..count).fold(BinExt::ZERO, |acc, r| {
                    let x = (idx_base as u64) + r as u64;
                    let bits = (0..64).fold(BinExt::ZERO, |s, k| {
                        if ((x >> k) & 1) == 1 { s ^ bit_w[k] } else { s }
                    });
                    acc ^ (eq_r[r] * bits)
                });
                assert_eq!(
                    eval_index_bit_sum(&r_r, count, idx_base, &bit_w),
                    naive,
                    "index automaton count={count} idx_base={idx_base}"
                );
            }

            for (stride, off) in shapes {
                let rho_w: Vec<BinExt> = (0..18).map(|_| rand_ext()).collect();
                let coeff = rand_ext();
                if stride == 0 {
                    // This is the dedicated stride==0 branch in eval_step_weight.
                    let point = coeff * eq_at_index(&rho_w, off);
                    let naive = (0..count).fold(BinExt::ZERO, |acc, r| acc ^ (eq_r[r] * point));
                    assert_eq!(
                        point * eq_prefix_sum(&r_r, count),
                        naive,
                        "zero-stride prefix count={count} off={off}"
                    );
                    continue;
                }

                let tz = stride.trailing_zeros() as usize;
                let s_odd = stride >> tz;
                let base_hi = off >> tz;
                let lo_mask = (1usize << tz) - 1;
                let lo_wt = if tz == 0 {
                    BinExt::ONE
                } else {
                    eq_at_index(&rho_w[..tz], off & lo_mask)
                };
                let weights: [BinExt; 4] = core::array::from_fn(|_| rand_ext());
                let init_dp: Vec<BinExt> = weights.iter().map(|&w| w * lo_wt).collect();
                let rho_hi = &rho_w[tz..];
                let naive = (0..count).fold(BinExt::ZERO, |acc, r| {
                    weights.iter().enumerate().fold(acc, |acc, (d, &w)| {
                        let scattered = w * lo_wt * eq_r[r]
                            * eq_at_index(rho_hi, base_hi + d + r * s_odd);
                        acc ^ scattered
                    })
                });
                assert_eq!(
                    eval_affine_cluster_sum(&r_r, count, rho_hi, base_hi, s_odd, &init_dp),
                    naive,
                    "affine automaton count={count} stride={stride} off={off}"
                );
            }
        }
    }

    #[test]
    fn sublinear_uniform_block_evaluators_match_brute_force_and_prove_zk() {
        let mut rng = XofRng::from_seed([0xCE; 32]);
        let rand_ext = |rng: &mut XofRng| {
            BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())))
        };
        let rand_vec = |rng: &mut XofRng, n: usize| -> Vec<BinExt> {
            (0..n).map(|_| rand_ext(rng)).collect()
        };

        // 1. Prefix-sum and prefix-inner-product identities across power-of-2 and non-power-of-2 limits.
        let a = rand_vec(&mut rng, 7);
        let b = rand_vec(&mut rng, 7);
        let ea = eq_table(&a);
        let eb = eq_table(&b);
        for limit in [0usize, 1, 2, 3, 5, 16, 37, 64, 127, 128] {
            let brute_sum = ea[..limit].iter().copied().fold(BinExt::ZERO, |x, y| x ^ y);
            let brute_dot = (0..limit).fold(BinExt::ZERO, |x, i| x ^ (ea[i] * eb[i]));
            assert_eq!(eq_prefix_sum(&a, limit), brute_sum, "eq_prefix_sum limit={limit}");
            assert_eq!(eq_inner_prefix(&a, &b, limit), brute_dot, "eq_inner_prefix limit={limit}");
        }

        // 2. Index-constant 2-state carry automaton vs brute force across carries & counts.
        let bit_w: [BinExt; 64] = core::array::from_fn(|_| rand_ext(&mut rng));
        for (count, idx_base) in [(1usize, 0usize), (2, 7), (3, 3), (16, 0xFFF0), (252, 3), (129, 0xFFFF_FFFF)] {
            let iv = count.next_power_of_two().trailing_zeros() as usize;
            let r_r = rand_vec(&mut rng, iv);
            let eq_r = eq_table(&r_r);
            let mut brute = BinExt::ZERO;
            for r in 0..count {
                let x = (idx_base as u64).wrapping_add(r as u64);
                let mut bit_sum = BinExt::ZERO;
                for k in 0..64 {
                    if ((x >> k) & 1) == 1 {
                        bit_sum ^= bit_w[k];
                    }
                }
                brute ^= eq_r[r] * bit_sum;
            }
            assert_eq!(
                eval_index_bit_sum(&r_r, count, idx_base, &bit_w),
                brute,
                "eval_index_bit_sum count={count} idx_base={idx_base}"
            );
        }

        // 3. Full UniformWordBlock (odd, even, power-of-2, zero strides + Index ref + flat rows):
        //    compare closed-form `eval_i_dot`, `compute_const_sum`, and `eval_step_weight`
        //    against explicit brute-force summation over the exact placed row hypercube.
        let count_a = 252usize;
        let count_b = 128usize;
        let count_c = 1usize;
        let word_count = 80_000usize;
        let mut sys = WordSystem::new(word_count);

        // Block A: non-power-of-2 count=252, strides 0, 17, 254 (widely separated + clustered), + Index.
        let refs_a = vec![
            WordBlockRef::Affine { off: 0, stride: 0 },
            WordBlockRef::Affine { off: 100, stride: 17 },
            WordBlockRef::Affine { off: 105, stride: 17 },
            WordBlockRef::Affine { off: 116, stride: 17 },
            WordBlockRef::Affine { off: 5000, stride: 17 }, // second cluster with same stride 17
            WordBlockRef::Affine { off: 10_000, stride: 254 },
            WordBlockRef::Affine { off: 10_253, stride: 254 },
            WordBlockRef::Index,
        ];
        let mut blk_a = UniformWordBlock::new(count_a, 3, refs_a);
        blk_a.push_lin(
            &WordLin { terms: vec![(0, ShiftOp::Id), (1, ShiftOp::Srl(3)), (7, ShiftOp::Sll(2))], constant: 0x1234 },
            &WordLin { terms: vec![(2, ShiftOp::Rotr64(11)), (5, ShiftOp::Sll32(1))], constant: 0x5678 },
            &WordLin { terms: vec![(3, ShiftOp::Id), (4, ShiftOp::Rotr32(7)), (6, ShiftOp::Sar(5))], constant: 0x9ABC },
        );
        blk_a.push_lin(
            &WordLin { terms: vec![(5, ShiftOp::Id)], constant: 0 },
            &WordLin { terms: vec![(7, ShiftOp::Rotr64(60))], constant: 0xFFFF },
            &WordLin { terms: vec![(6, ShiftOp::Id), (1, ShiftOp::Srl32(4))], constant: 1 },
        );
        sys.push_block(blk_a);

        // Block B: power-of-2 count=128, power-of-2 stride 8 + even stride 20.
        let refs_b = vec![
            WordBlockRef::Affine { off: 16, stride: 8 },
            WordBlockRef::Affine { off: 23, stride: 8 },
            WordBlockRef::Affine { off: 2000, stride: 20 },
            WordBlockRef::Index,
        ];
        let mut blk_b = UniformWordBlock::new(count_b, 10, refs_b);
        blk_b.push_lin(
            &WordLin { terms: vec![(0, ShiftOp::Id), (3, ShiftOp::Id)], constant: 0xAA },
            &WordLin { terms: vec![(1, ShiftOp::Sll(1))], constant: 0x55 },
            &WordLin { terms: vec![(2, ShiftOp::Id)], constant: 0 },
        );
        sys.push_block(blk_b);

        // Block C: singleton count=1.
        let mut blk_c = UniformWordBlock::new(
            count_c,
            255,
            vec![WordBlockRef::Affine { off: 10, stride: 17 }, WordBlockRef::Index],
        );
        blk_c.push_lin(
            &WordLin { terms: vec![(0, ShiftOp::Id)], constant: 7 },
            &WordLin { terms: vec![(1, ShiftOp::Srl(1))], constant: 0 },
            &WordLin { terms: vec![(0, ShiftOp::Rotr64(3))], constant: 9 },
        );
        sys.push_block(blk_c);

        // Plus 3 flat rows.
        sys.push_lin(&WordLin::word(0), &WordLin::word(1), &WordLin::word(2));
        sys.push_lin(&WordLin::from_const(0xDEAD), &WordLin::word(3), &WordLin::shifted(4, ShiftOp::Sll(2)));
        sys.push_lin(&WordLin::word(5), &WordLin::word(6), &WordLin::from_const(0xBEEF));
        sys.validate().unwrap();

        let rv = sys.row_vars();
        let wv = sys.word_vars();
        let tau_i = rand_vec(&mut rng, rv);
        let r_i = rand_vec(&mut rng, rv);
        let r_j = rand_vec(&mut rng, BIT_VARS);
        let rho_j = rand_vec(&mut rng, BIT_VARS);
        let rho_w = rand_vec(&mut rng, wv);
        let scale_data = rand_ext(&mut rng);
        let gamma = rand_ext(&mut rng);
        let g2 = gamma * gamma;

        let eq_tau_i = eq_table(&tau_i);
        let eq_r_i = eq_table(&r_i);
        let eq_r_j = eq_table(&r_j);
        let eq_rho_j = eq_table(&rho_j);
        let eq_rho_w = eq_table(&rho_w);

        let row_layout = RowLayout::from_system(&sys);
        let mut brute_i_dot = BinExt::ZERO;
        let mut brute_const = BinExt::ZERO;
        let mut brute_weight = BinExt::ZERO;
        let mut cache = ShiftBilinearCache::new(&eq_r_j, &eq_rho_j);

        for bp in &row_layout.blocks {
            let blk = &sys.blocks[bp.block_idx];
            for r in 0..blk.count {
                let idx_val = (blk.idx_base as u64).wrapping_add(r as u64);
                for t in 0..blk.template_rows() {
                    let row = bp.row_base | (r << bp.tpl_vars) | t;
                    brute_i_dot ^= eq_tau_i[row] * eq_r_i[row];
                    let ei = scale_data * eq_r_i[row];
                    let coeffs = [ei, ei * gamma, ei * g2];
                    for (side, &coeff) in coeffs.iter().enumerate() {
                        let mut c_side = blk.consts[t][side];
                        for &term in blk.row_terms(t, side) {
                            let op = term.shift_op();
                            match blk.refs[term.word_idx as usize] {
                                WordBlockRef::Affine { off, stride } => {
                                    brute_weight ^= coeff * eq_rho_w[off + r * stride] * cache.get(term.op);
                                }
                                WordBlockRef::Index => {
                                    c_side ^= op.apply(idx_val);
                                }
                            }
                        }
                        if c_side != 0 {
                            brute_const ^= coeff * const_bit_sum(c_side, &eq_r_j);
                        }
                    }
                }
            }
        }
        for i in 0..sys.consts.len() {
            let row = row_layout.flat_base | i;
            brute_i_dot ^= eq_tau_i[row] * eq_r_i[row];
            let ei = scale_data * eq_r_i[row];
            let coeffs = [ei, ei * gamma, ei * g2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                let c_side = sys.consts[i][side];
                if c_side != 0 {
                    brute_const ^= coeff * const_bit_sum(c_side, &eq_r_j);
                }
                for &term in sys.row_terms(i, side) {
                    brute_weight ^= coeff * eq_rho_w[term.word_index()] * cache.get(term.op);
                }
            }
        }

        assert_eq!(eval_i_dot(&sys, &tau_i, &r_i), brute_i_dot);
        assert_eq!(compute_const_sum(&sys, &eq_r_j, &r_i, scale_data, gamma), brute_const);
        assert_eq!(eval_step_weight(&sys, &eq_r_j, &r_i, &eq_rho_j, &rho_w, scale_data, gamma), brute_weight);

        // 4. End-to-end ZK prove/verify + tamper rejection on a compact UniformWordBlock WordSystem.
        let n_inst = 37usize;
        let stride = 3usize;
        let n_words = n_inst * stride + 2;
        let mut zk_sys = WordSystem::new(n_words);
        let mut blk = UniformWordBlock::new(
            n_inst,
            5,
            vec![
                WordBlockRef::Affine { off: 0, stride },
                WordBlockRef::Affine { off: 1, stride },
                WordBlockRef::Affine { off: 2, stride },
                WordBlockRef::Index,
            ],
        );
        blk.push_lin(
            &WordLin { terms: vec![(0, ShiftOp::Id)], constant: 0 },
            &WordLin { terms: vec![(1, ShiftOp::Rotr64(7)), (3, ShiftOp::Sll(1))], constant: 0x55 },
            &WordLin { terms: vec![(2, ShiftOp::Id)], constant: 0 },
        );
        zk_sys.push_block(blk);
        zk_sys.push_lin(&WordLin::word(0), &WordLin::word(2), &WordLin::word(n_words - 1));
        zk_sys.validate().unwrap();

        let mut witness = vec![0u64; n_words];
        for r in 0..n_inst {
            let x = rng.next_u64();
            let y = rng.next_u64();
            witness[r * stride] = x;
            witness[r * stride + 1] = y;
            witness[r * stride + 2] = x & (y.rotate_right(7) ^ (((5 + r) as u64) << 1) ^ 0x55);
        }
        witness[n_words - 1] = witness[0] & witness[2];
        assert!(zk_sys.eval_check(&witness));

        let layout = Layout::new(&[("w", zk_sys.segment_vars())]).unwrap();
        let co = WordAndZkCo::new(&layout, "w", &zk_sys).unwrap();
        let mut data = vec![0u64; layout.words()];
        co.fill(&layout, &witness, &mut data, &mut rng);
        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        let mut tp = BinTranscript::new(b"test-uniform-block-zk");
        let mut sp = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"ubzk", &mut rng, &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"test-uniform-block-zk");
        let mut sv = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"ubzk", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // Tamper one bit in the last block instance -> rejected!
        let mut bad_w = witness;
        bad_w[(n_inst - 1) * stride + 2] ^= 1 << 13;
        assert!(!zk_sys.eval_check(&bad_w));
        let mut bad_data = vec![0u64; layout.words()];
        co.fill(&layout, &bad_w, &mut bad_data, &mut rng);
        let mut tp_b = BinTranscript::new(b"test-uniform-block-zk-bad");
        let mut sp_b = ZkSlabProver::commit(layout.clone(), &bad_data, &shapes, b"ubzk", &mut rng, &mut tp_b).unwrap();
        let bad_p = sp_b.run(&co, &mut rng, &mut tp_b).unwrap();
        let bad_o = sp_b.open(&mut tp_b).unwrap();
        let mut tv_b = BinTranscript::new(b"test-uniform-block-zk-bad");
        let mut sv_b = ZkSlabVerifier::new(layout, &shapes, &bad_o, b"ubzk", &mut tv_b).unwrap();
        assert_eq!(sv_b.run(&co, &bad_p, &mut tv_b), Err(ZkSlabError::Coprocessor(WordOpsError::OuterFinal)));
    }
}

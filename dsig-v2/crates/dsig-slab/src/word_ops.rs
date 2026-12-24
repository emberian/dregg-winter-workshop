//! Binius64-style 64-bit word bitwise-AND and shift coprocessors ([`WordAndCo`],
//! [`SimdWordAndCo`], and [`RaggedSimdWordAndCo`]) over a CSR [`WordSystem`] with optional compact blocks.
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
//! * [`WordAndCo`]: coprocessor on a `6 + word_vars`-bit segment (no blinding half).
//! * [`SimdWordAndCo`]: transparent SIMD coprocessor proving `B = 2^lane_vars` independent lanes
//!   of the same [`WordSystem`] in a `6 + word_vars + lane_vars`-bit segment, with rank-1 inner
//!   collapse so verifier work is `O(|terms| + log B)` independent of `B`.
//! * [`RaggedSimdWordAndCo`]: transparent ragged multi-region SIMD coprocessor proving `K >= 1`
//!   active regions of arbitrary heterogeneous `(lane_vars, row_vars, word_vars)` dimensions in
//!   one shared `W = max_m w_m`-round outer sumcheck (`O(sum_m 2^{w_m})` work and memory, zero
//!   padding to `2^W`) followed by one inner sumcheck of `6 + max_m word_vars_m` rounds for all
//!   regions, each region's rank-1 collapsed sum over its own `6 + word_vars_m` variables.
//!
//! [`WordAndCo`], [`SimdWordAndCo`] and [`RaggedSimdWordAndCo`] have one implementation for the
//! transparent and the hiding mode ([`crate::hidden::Coprocessor`]): under
//! [`crate::zk::ZkSlabProver::run_hidden`] their segments have zero blinding halves and every
//! field element they send is padded.

use dsig_binfield::ext::{dot, fold_slice, mul_add_slice, pair_products_c02, scale_slice, weighted_zerocheck_t0_tinf};
use dsig_binfield::poly::{
    BitSums, StreamingEq, WordBitMap, bit_column_sums, eq_at_index, eq_eval, eq_table, fold, transpose64,
};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, ChallengeField};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::encode_round_evals;

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::intmul::MulField;
use crate::layout::{Layout, SegId};
use crate::skip::rows::{QUADS, quad_sums, second_round, two_rounds};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::word_rows_lean::WordRowsEval;

const LABEL_PLAIN: &[u8] = b"dsig-spine/word-and";
pub(crate) const LABEL_PLAIN_OUTER: &[u8] = b"dsig-spine/word-and/outer";
pub(crate) const LABEL_PLAIN_FINALS: &[u8] = b"dsig-spine/word-and/finals";
pub(crate) const LABEL_PLAIN_INNER: &[u8] = b"dsig-spine/word-and/inner";
pub(crate) const LABEL_PLAIN_VAL: &[u8] = b"dsig-spine/word-and/val";

const LABEL_SIMD: &[u8] = b"dsig-spine/simd-word-and";
pub(crate) const LABEL_SIMD_OUTER: &[u8] = b"dsig-spine/simd-word-and/outer";
pub(crate) const LABEL_SIMD_FINALS: &[u8] = b"dsig-spine/simd-word-and/finals";
pub(crate) const LABEL_SIMD_INNER: &[u8] = b"dsig-spine/simd-word-and/inner";
pub(crate) const LABEL_SIMD_VAL: &[u8] = b"dsig-spine/simd-word-and/val";

const LABEL_RAGGED: &[u8] = b"dsig-spine/ragged-simd-word-and";
const LABEL_RAGGED_OUTER: &[u8] = b"dsig-spine/ragged-simd-word-and/outer";
const LABEL_RAGGED_FINALS: &[u8] = b"dsig-spine/ragged-simd-word-and/finals";
const LABEL_RAGGED_INNER: &[u8] = b"dsig-spine/ragged-simd-word-and/inner";
const LABEL_RAGGED_VAL: &[u8] = b"dsig-spine/ragged-simd-word-and/val";

const BIT_VARS: usize = 6;
const MIN_ROW_VARS: usize = 4;

const WPRG_MAGIC: &[u8; 4] = b"WPRG";
const WPRG_VERSION: u32 = 1;
const WPRG_HEADER_BYTES: usize = 20;
const LEAN_WPRG_HEADER_BYTES: usize = 36;

/// A periodic cyclic run of ones (Lean `Dsig.Compiler.SlabCircuit.MaskCode`): in every block of
/// `2^k` bits (`k <= 6`), the `lenm1 + 1` bits from bit `start` of the block on, wrapping within
/// the block. `start` and `lenm1` are below 64.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MaskCode {
    pub k: u8,
    pub start: u8,
    pub lenm1: u8,
}

impl MaskCode {
    /// Bit `i < 64` of the mask (Lean `MaskCode.bit`).
    #[inline]
    pub const fn bit(self, i: usize) -> bool {
        let p = 1usize << self.k;
        (i + 64 - self.start as usize) % p <= self.lenm1 as usize
    }

    /// The mask as a word (Lean `MaskCode.bits`).
    #[inline]
    pub const fn bits(self) -> u64 {
        let mut m = 0u64;
        let mut i = 0;
        while i < 64 {
            if self.bit(i) {
                m |= 1u64 << i;
            }
            i += 1;
        }
        m
    }
}

/// Bit-level shift or rotation applied to a 64-bit word (or parallel 32-bit half-words), or a word
/// rotated, shifted arithmetically and masked (`Rsm`).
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
    /// `((x rotr rot) >>a ash) & mask.bits()` with `rot, ash < 64`: Lean `SlabShiftOp.rsm`. Zero
    /// and sign extension, an AND with a constant run, a field extract and the 16-bit lane shift
    /// (`ShiftOp::sll16`) are each one `Rsm`.
    Rsm { rot: u8, ash: u8, mask: MaskCode },
}

impl ShiftOp {
    /// Four parallel 16-bit logical left shifts by `s < 16` (Lean `SlabShiftOp.sll16`).
    pub const fn sll16(s: u8) -> Self {
        assert!(s < 16);
        ShiftOp::Rsm { rot: (64 - s) & 63, ash: 0, mask: MaskCode { k: 4, start: s, lenm1: 15 - s } }
    }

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
            ShiftOp::Rsm { rot, ash, mask } => {
                0x80 | (mask.k as u32)
                    | ((rot as u32) << 8)
                    | ((ash as u32) << 14)
                    | ((mask.start as u32) << 20)
                    | ((mask.lenm1 as u32) << 26)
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
            0x80..=0x86 => Some(ShiftOp::Rsm {
                rot: ((bits >> 8) & 63) as u8,
                ash: ((bits >> 14) & 63) as u8,
                mask: MaskCode {
                    k: (tag - 0x80) as u8,
                    start: ((bits >> 20) & 63) as u8,
                    lenm1: ((bits >> 26) & 63) as u8,
                },
            }),
            _ => None,
        }
    }

    /// Encode this shift operation into the 2-byte `(tag, arg)` format emitted by Lean
    /// `PanZk.Zkvm.WordCompile.ShiftOp.encodeTag`: a lane rotation's flags ride in the tag
    /// (`8 + src_hi + 2 dst_hi + 4 sll1`) and its rotation is the argument, and the low `n + 1` bits
    /// of a word shifted right by `s` are `(0x40 + n, s)` (Lean `ShiftOp.field`).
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
            ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1 } => {
                Some((8 | (src_hi as u8) | ((dst_hi as u8) << 1) | ((sll1 as u8) << 2), rotr))
            }
            ShiftOp::Rsm { rot: 0, ash, mask: MaskCode { k: 6, start: 0, lenm1 } } => Some((0x40 + lenm1, ash)),
            ShiftOp::Rsm { .. } => None,
        }
    }

    /// Decode a 2-byte `(tag, arg)` shift operation matching Lean
    /// `PanZk.Zkvm.WordCompile.ShiftOp.decodeTag` (rejecting nonzero `arg` for `Id`, a field that starts past
    /// bit 63, and every other tag).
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
            8..=15 => Some(ShiftOp::LaneRot32 {
                src_hi: tag & 1 != 0,
                dst_hi: tag & 2 != 0,
                rotr: arg,
                sll1: tag & 4 != 0,
            }),
            0x40..=0x7F if arg < 64 => {
                Some(ShiftOp::Rsm { rot: 0, ash: arg, mask: MaskCode { k: 6, start: 0, lenm1: tag - 0x40 } })
            }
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
            ShiftOp::Rsm { rot, ash, mask } => {
                (((x.rotate_right((rot & 63) as u32) as i64) >> (ash & 63)) as u64) & mask.bits()
            }
        }
    }

    /// The operation as `word_lane_rows.comp` runs it, `(form, mask)`; `None` when it is zero.
    #[cfg(feature = "vulkan")]
    fn device_form(self) -> Option<(u32, u64)> {
        // ((x rotr rot) >>a ash) & mask
        let rsm = |rot: u32, ash: u32, mask: u64| Some((((rot & 63) << 8) | ((ash & 63) << 16), mask));
        let halves = |m: u32| u64::from(m) | (u64::from(m) << 32);
        match self {
            ShiftOp::Id => rsm(0, 0, u64::MAX),
            ShiftOp::Sll(s) if s < 64 => rsm(64 - u32::from(s), 0, u64::MAX << s),
            ShiftOp::Srl(s) if s < 64 => rsm(u32::from(s), 0, u64::MAX >> s),
            ShiftOp::Sar(s) => rsm(0, u32::from(s.min(63)), u64::MAX),
            ShiftOp::Rotr64(s) => rsm(u32::from(s), 0, u64::MAX),
            ShiftOp::Sll32(s) if s < 32 => rsm(64 - u32::from(s), 0, halves(u32::MAX << s)),
            ShiftOp::Srl32(s) if s < 32 => rsm(u32::from(s), 0, halves(u32::MAX >> s)),
            ShiftOp::Sll(_) | ShiftOp::Srl(_) | ShiftOp::Sll32(_) | ShiftOp::Srl32(_) => None,
            ShiftOp::Rotr32(s) => Some((1 | (u32::from(s & 31) << 8), u64::MAX)),
            ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1 } => {
                let flags = u32::from(src_hi) | (u32::from(dst_hi) << 1) | (u32::from(sll1) << 2);
                Some((2 | (u32::from(rotr & 31) << 8) | (flags << 24), u64::MAX))
            }
            ShiftOp::Rsm { rot, ash, mask } => rsm(u32::from(rot), u32::from(ash), mask.bits()),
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
            ShiftOp::Rsm { rot, ash, mask } => {
                mask.bit(dst_bit).then(|| ((dst_bit + ash as usize).min(63) + rot as usize) & 63)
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
/// evaluate `const_sum` and `eval_step_weight` over the compact template in time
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

    /// Replicate this already-loaded single-instance flat [`WordSystem`] across `2^lane_vars` slots
    /// at power-of-two stride `1 << self.transparent_word_vars()` for [`WordAndZkCo`] while
    /// preserving the exact [`SimdWordAndCo`] bit layout (slot `r`'s word `w` is word
    /// `(r << word_vars) + w`).
    ///
    /// The copies are one [`UniformWordBlock`] (template: this system's rows; ref `w`:
    /// `Affine { off: w, stride }`), not `2^lane_vars` copies of every row. [`unrolled`](Self::unrolled)
    /// is the same rows written out. [`WordAndZkCo`]'s inner weights then hold one entry per slot
    /// and referenced word rather than one per slot and term, and its verifier evaluates the
    /// template once.
    pub fn tile_lanes(&self, lane_vars: usize) -> Self {
        assert!(self.blocks.is_empty(), "tile_lanes requires a flat WordSystem");
        let stride = 1usize << self.transparent_word_vars();
        let count = 1usize << lane_vars;
        let refs = (0..self.word_count).map(|w| WordBlockRef::Affine { off: w, stride }).collect();
        let block = UniformWordBlock {
            count,
            idx_base: 0,
            refs,
            terms: self.terms.clone(),
            row_offs: self.row_offs.clone(),
            consts: self.consts.clone(),
        };
        let mut out = Self::with_capacity(count * stride, 0, 0);
        out.push_block(block);
        out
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

    /// The rows as the device evaluates them in every lane ([`crate::gpu::maybe_lane_rows`]):
    /// flat rows only.
    #[cfg(feature = "vulkan")]
    pub(crate) fn device_rows(&self) -> Option<dsig_vulkan::zerocheck::LaneRows> {
        if !self.blocks.is_empty() || self.consts.is_empty() {
            return None;
        }
        let mut offsets = Vec::with_capacity(3 * self.consts.len() + 1);
        let mut terms = Vec::with_capacity(self.terms.len());
        offsets.push(0);
        for i in 0..self.consts.len() {
            for side in 0..3 {
                for t in self.row_terms(i, side) {
                    if let Some((form, mask)) = t.shift_op().device_form() {
                        terms.push([t.word_idx, form, mask as u32, (mask >> 32) as u32]);
                    }
                }
                offsets.push(terms.len() as u32);
            }
        }
        Some(dsig_vulkan::zerocheck::LaneRows { word_count: self.word_count, offsets, terms, consts: self.consts.clone() })
    }

    /// `(A, B, C)` of every lane, lane `l` at rows `l << row_vars ..` of each
    /// output (`2^row_vars >= num_rows()`; padding rows zero): lane `l` reads
    /// `seg_words[l * lane_stride ..]`. Batches of 64 lanes ([`Self::eval_lanes_64`]) run in
    /// parallel, each writing its own lanes' rows.
    pub fn eval_lane_rows(&self, seg_words: &[u64], lane_stride: usize, num_lanes: usize, row_vars: usize) -> [Vec<u64>; 3] {
        let m = self.num_rows();
        assert!(m <= 1 << row_vars, "rows past the padded row count");
        let total = num_lanes << row_vars;
        dsig_field::traffic::stream((num_lanes * lane_stride).min(seg_words.len()) * 8, 3 * total * 8);
        let (mut a, mut b, mut c) = (vec![0u64; total], vec![0u64; total], vec![0u64; total]);
        if m == 0 || num_lanes == 0 {
            return [a, b, c];
        }
        if !self.blocks.is_empty() {
            let layout = RowLayout::from_system(self);
            let stride = 1usize << row_vars;
            assert!(stride >= layout.total_span);
            let mut jobs: Vec<_> = a.chunks_mut(stride).zip(b.chunks_mut(stride)).zip(c.chunks_mut(stride)).collect();
            par::for_each_chunk_mut(&mut jobs, 1, |first, part| {
                for (i, ((oa, ob), oc)) in part.iter_mut().enumerate() {
                    let start = (first + i) * lane_stride;
                    let words = &seg_words[start..start + lane_stride];
                    layout.visit_active(self, |row, src| {
                        let [x, y, z] = match src {
                            Some((blk, r, t)) => blk.eval_instance_row(r, t, words),
                            None => self.eval_flat_row(row - layout.flat_base, words),
                        };
                        oa[row] = x;
                        ob[row] = y;
                        oc[row] = z;
                    });
                }
            });
            return [a, b, c];
        }
        let span = 64 << row_vars;
        let mut jobs: Vec<(&mut [u64], &mut [u64], &mut [u64])> =
            a.chunks_mut(span).zip(b.chunks_mut(span)).zip(c.chunks_mut(span)).map(|((x, y), z)| (x, y, z)).collect();
        par::for_each_chunk_mut(&mut jobs, 1, |first, part| {
            let mut packed = core::array::from_fn(|_| vec![0u64; 64 * m]);
            for (j, (oa, ob, oc)) in part.iter_mut().enumerate() {
                let l0 = 64 * (first + j);
                let take = (num_lanes - l0).min(64);
                self.eval_flat_lanes_into(&seg_words[l0 * lane_stride..(l0 + take) * lane_stride], lane_stride, row_vars, oa, ob, oc, &mut packed);
            }
        });
        drop(jobs);
        [a, b, c]
    }

    /// The rows of a flat system in the lanes of `lane_words`, `2^row_vars` words apart in each side;
    /// the words between a lane's last row and the next lane are left as they are. `packed` is
    /// scratch for `64` lanes' rows a side.
    #[allow(clippy::too_many_arguments)]
    fn eval_flat_lanes_into(
        &self,
        lane_words: &[u64],
        lane_stride: usize,
        row_vars: usize,
        a: &mut [u64],
        b: &mut [u64],
        c: &mut [u64],
        [ba, bb, bc]: &mut [Vec<u64>; 3],
    ) {
        let m = self.consts.len();
        assert!(self.blocks.is_empty() && m <= 1 << row_vars, "a flat system of at most the padded rows");
        if m == 0 {
            return;
        }
        for (j, words) in lane_words.chunks(64 * lane_stride).enumerate() {
            let take = words.len() / lane_stride;
            self.eval_lanes_64(words, lane_stride, take, &mut ba[..take * m], &mut bb[..take * m], &mut bc[..take * m]);
            for k in 0..take {
                let (dst, src) = ((64 * j + k) << row_vars, k * m);
                a[dst..dst + m].copy_from_slice(&ba[src..src + m]);
                b[dst..dst + m].copy_from_slice(&bb[src..src + m]);
                c[dst..dst + m].copy_from_slice(&bc[src..src + m]);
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

    /// The rows a product does not constrain apart: `(prod, lin)`, `lin` the flat rows whose `A`
    /// or `B` side is zero (no terms, constant zero), which say `C = 0`, each kept as its `C` side
    /// (`A` and `B` emptied); `prod` the others and the blocks. Both over this system's words,
    /// rows in their order here. The word coprocessors check `prod` by their zerocheck and `lin`
    /// by a linear claim at a point of its own (`WordRowsC.receive`).
    pub fn split_linear(&self) -> (WordSystem, WordSystem) {
        let mut prod = WordSystem::with_capacity(self.word_count, self.consts.len(), self.terms.len());
        let mut lin = WordSystem::new(self.word_count);
        prod.blocks = self.blocks.clone();
        for i in 0..self.consts.len() {
            let zero = |s: usize| self.row_terms(i, s).is_empty() && self.consts[i][s] == 0;
            let side = |s: usize| WordLin {
                terms: self.row_terms(i, s).iter().map(|t| (t.word_index(), t.shift_op())).collect(),
                constant: self.consts[i][s],
            };
            if zero(0) || zero(1) {
                lin.push_lin(&WordLin::zero(), &WordLin::zero(), &side(2));
            } else {
                prod.push_lin(&side(0), &side(1), &side(2));
            }
        }
        (prod, lin)
    }

    /// The statement `WordRowsC.receive` reads for this system with `lane_vars` lane variables:
    /// the words of [`Self::split_linear`]'s two parts, what [`SimdWordAndCo`]'s verifier passes
    /// to the compiled receiver. `leaf-rows wordrows` records the receiver on these words.
    pub fn receiver_words(&self, lane_vars: usize) -> Vec<u64> {
        let (prod, lin) = self.split_linear();
        crate::word_rows_lean::words_lin(&prod, &lin, lane_vars)
    }

    /// Pad to `w` words and `w / 2` rows (zero rows appended), `w` the least power of two at least
    /// `min_words`, the words and twice the rows: the square shape a recursive step registers.
    pub fn pad_square(&mut self, min_words: usize) {
        let width = min_words.max(self.word_count).max(2 * self.num_rows()).next_power_of_two();
        self.word_count = width;
        while self.num_rows() < width / 2 {
            self.push_lin(&WordLin::zero(), &WordLin::zero(), &WordLin::zero());
        }
    }

    /// Number of word index variables for [`WordAndCo`] (`>= 0`).
    pub fn word_vars(&self) -> usize {
        self.transparent_word_vars()
    }

    /// Number of row index variables for [`WordAndCo`] (`>= 0`).
    pub fn row_vars(&self) -> usize {
        self.transparent_row_vars()
    }

    /// Total segment bit variables for [`WordAndCo`] (`6 + word_vars`, zero blinding half).
    pub fn segment_vars(&self) -> usize {
        self.transparent_segment_vars()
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

    fn canonical_digest_bytes(&self) -> Vec<u8> {
        if self.blocks.is_empty() {
            return self.to_bytes();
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
        buf
    }

    /// The 32-byte digest [`SimdWordAndCo::new`] and [`WordAndCo::new`] absorb.
    pub fn digest(&self) -> [u8; 32] {
        let buf = self.canonical_digest_bytes();
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    }

    /// Canonical 48-byte (`Qrom128` `BinDigest`) digest of this [`WordSystem`], supporting both
    /// flat (`WPRG`) and block-structured (`WPRB`, with [`UniformWordBlock`]s) systems.
    pub fn digest48(&self) -> dsig_binfield::BinDigest {
        let buf = self.canonical_digest_bytes();
        let mut out = [0u8; dsig_binfield::BIN_DIGEST_BYTES];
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
/// or [`crate::zk::ZkSlabProver`] by combining [`WordAndCo`] with one [`crate::intmul::IntMulCo`]
/// that reads the multiplication rows' words in place.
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

    /// The rows of the circuit's [`crate::intmul::IntMulCo`] of shape
    /// [`crate::intmul::MulShape::WORD`] over the word segment: `[lhs, rhs, lo, hi]` per row.
    pub fn mul_rows(&self) -> Vec<u32> {
        self.mul_word_slots.iter().flatten().map(|&w| w as u32).collect()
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
    /// Outer zerocheck final identity failed (`RaggedSimdWordAndCo`; the compiled receiver of
    /// `WordAndCo` and `SimdWordAndCo` refuses with [`WordOpsError::Refused`]).
    OuterFinal,
    /// Inner transpose sumcheck final identity failed (`RaggedSimdWordAndCo`).
    InnerFinal,
    /// Malformed or out-of-bounds `WPRG` binary encoding.
    Codec,
    /// The compiled public weights ([`crate::word_rows_lean::WordRowsEval`]) do not accept the
    /// system, or an evaluation failed.
    Weights,
    /// The receiver (`WordRowsC.receive`, [`crate::native::word_rows`]) refused
    /// the proof: a check that did not hold, a system it does not evaluate, or a proof of the
    /// wrong length.
    Refused,
}

/// Compute `sum_{dst=0..64, Some(src) = op.src_bit(dst)} eq_r_j[dst] * eq_rho_j[src]` (the
/// written-out reference of the tests).
#[cfg(test)]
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
#[cfg(test)]
struct ShiftBilinearCache<'a> {
    eq_r_j: &'a [BinExt],
    eq_rho_j: &'a [BinExt],
    entries: Vec<(u32, BinExt)>,
}

#[cfg(test)]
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
    // A template and its instance axis both have independent padding.
    // Use the same placement for the lane values and the weights.
    fn visit_active(&self, sys: &WordSystem, mut emit: impl FnMut(usize, Option<(&UniformWordBlock, usize, usize)>)) {
        for bp in &self.blocks {
            let blk = &sys.blocks[bp.block_idx];
            for r in 0..blk.count {
                for t in 0..blk.template_rows() {
                    emit(bp.row_base | (r << bp.tpl_vars) | t, Some((blk, r, t)));
                }
            }
        }
        for i in 0..sys.consts.len() {
            emit(self.flat_base + i, None);
        }
    }

    /// [`Self::visit_active`] on the rows `lo .. hi` only: `emit(row, Some((block, r, t)))` for
    /// instance `r`'s template row `t` of a block, `emit(row, None)` for a flat row.
    fn visit_active_in<'s>(&self, sys: &'s WordSystem, lo: usize, hi: usize, mut emit: impl FnMut(usize, Option<(&'s UniformWordBlock, usize, usize)>)) {
        for bp in &self.blocks {
            let span = 1usize << (bp.tpl_vars + bp.inst_vars);
            let (a, b) = (lo.max(bp.row_base), hi.min(bp.row_base + span));
            if a >= b {
                continue;
            }
            let blk = &sys.blocks[bp.block_idx];
            let t_rows = blk.template_rows();
            for row in a..b {
                let rel = row - bp.row_base;
                let (r, t) = (rel >> bp.tpl_vars, rel & ((1 << bp.tpl_vars) - 1));
                if r < blk.count && t < t_rows {
                    emit(row, Some((blk, r, t)));
                }
            }
        }
        let f0 = self.flat_base;
        for row in lo.max(f0)..hi.min(f0 + sys.consts.len()) {
            emit(row, None);
        }
    }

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

    fn row_vars_transparent(&self) -> usize {
        self.total_span.max(1).next_power_of_two().trailing_zeros() as usize
    }
}

/// Compute `sum_{j=0..64 : (c >> j) & 1 == 1} eq_r_j[j]` (the written-out reference of the
/// tests).
#[cfg(test)]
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

/// The word rows' public values by their definitions (the tests' reference): the constant offset
/// and the step weight at the side weights `sides`, each a sum over every row [`RowLayout`]
/// places, block instances expanded.
#[cfg(test)]
pub(crate) fn brute_word_weights(
    sys: &WordSystem,
    r_i: &[BinExt],
    r_j: &[BinExt],
    rho_j: &[BinExt],
    rho_w: &[BinExt],
    sides: [BinExt; 3],
) -> (BinExt, BinExt) {
    let eq_r_i = eq_table(r_i);
    let eq_r_j = eq_table(r_j);
    let eq_rho_j = eq_table(rho_j);
    let eq_rho_w = eq_table(rho_w);
    let row_layout = RowLayout::from_system(sys);
    let mut konst = BinExt::ZERO;
    let mut weight = BinExt::ZERO;
    let mut cache = ShiftBilinearCache::new(&eq_r_j, &eq_rho_j);
    for bp in &row_layout.blocks {
        let blk = &sys.blocks[bp.block_idx];
        for r in 0..blk.count {
            let idx_val = (blk.idx_base as u64).wrapping_add(r as u64);
            for t in 0..blk.template_rows() {
                let row = bp.row_base | (r << bp.tpl_vars) | t;
                for (side, &s) in sides.iter().enumerate() {
                    let coeff = s * eq_r_i[row];
                    let mut c_side = blk.consts[t][side];
                    for &term in blk.row_terms(t, side) {
                        match blk.refs[term.word_idx as usize] {
                            WordBlockRef::Affine { off, stride } => {
                                weight ^= coeff * eq_rho_w[off + r * stride] * cache.get(term.op);
                            }
                            WordBlockRef::Index => c_side ^= term.shift_op().apply(idx_val),
                        }
                    }
                    konst ^= coeff * const_bit_sum(c_side, &eq_r_j);
                }
            }
        }
    }
    for i in 0..sys.consts.len() {
        let row = row_layout.flat_base | i;
        for (side, &s) in sides.iter().enumerate() {
            let coeff = s * eq_r_i[row];
            konst ^= coeff * const_bit_sum(sys.consts[i][side], &eq_r_j);
            for &term in sys.row_terms(i, side) {
                weight ^= coeff * eq_rho_w[term.word_index()] * cache.get(term.op);
            }
        }
    }
    (konst, weight)
}

/// Accumulate single-lane bit-shift transpose weights `W_step(j, w)` (length `64 * 2^word_vars`)
/// for arbitrary side weights `sides = [s0, s1, s2]` into `dst`.
pub(crate) fn accumulate_step_weights_sides(
    sys: &WordSystem,
    eq_r_j: &[BinExt],
    r_i: &[BinExt],
    sides: [BinExt; 3],
    dst: &mut [BinExt],
) {
    let layout = RowLayout::from_system(sys);
    let [s0, s1, s2] = sides;

    let f = sys.consts.len();
    if f > 0 {
        let fv = layout.flat_vars;
        let flat_scale = eq_at_index(&r_i[fv..], layout.flat_base >> fv);
        let eq_flat = eq_table(&r_i[..fv]);
        for i in 0..f {
            let ei = flat_scale * eq_flat[i];
            let coeffs = [ei * s0, ei * s1, ei * s2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                if coeff == BinExt::ZERO {
                    continue;
                }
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
        let block_scale = eq_at_index(&r_i[cv..], bp.row_base >> cv);
        let eq_r_t = eq_table(&r_i[..tv]);
        let eq_r_r = eq_table(&r_i[tv..cv]);

        let mut ref_bit_w = vec![[BinExt::ZERO; 64]; blk.refs.len()];
        let mut ref_used = vec![false; blk.refs.len()];
        for t in 0..blk.template_rows() {
            let et = eq_r_t[t];
            let coeffs = [et * s0, et * s1, et * s2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                if coeff == BinExt::ZERO {
                    continue;
                }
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

/// A 40-byte coefficient per padded word per operation is prohibitive on sparse systems.
/// Dense only when the terms can touch at least one eighth of a row. Keep dense arithmetic on
/// the common high-occupancy rows, including the vectorized final contraction.
enum WordCoefficients<E: ChallengeField> {
    Sparse(SparseRow<E>),
    Dense(dsig_field::arena::Buf<E>),
}

/// A sparse shift's words in increasing order, each once, and their coefficients (a coefficient
/// may be zero where contributions cancel).
#[derive(Default)]
struct SparseRow<E: ChallengeField> {
    words: Vec<usize>,
    values: Vec<E>,
}

impl<E: ChallengeField> SparseRow<E> {
    fn len(&self) -> usize {
        self.words.len()
    }

    /// The entries whose words lie in `lo .. hi`.
    fn range(&self, lo: usize, hi: usize) -> impl Iterator<Item = (usize, E)> + '_ {
        let (a, b) = (self.words.partition_point(|&w| w < lo), self.words.partition_point(|&w| w < hi));
        self.words[a..b].iter().copied().zip(self.values[a..b].iter().copied())
    }
}

impl<E: ChallengeField> WordCoefficients<E> {

    fn for_nonzero(&self, mut visit: impl FnMut(usize, E)) {
        match self {
            Self::Dense(row) => {
                for (i, &v) in row.iter().enumerate() {
                    if v != E::ZERO { visit(i, v); }
                }
            }
            Self::Sparse(row) => {
                for (i, v) in row.range(0, usize::MAX) {
                    if v != E::ZERO { visit(i, v); }
                }
            }
        }
    }

    fn bit_map(&self, lo: usize, take: usize) -> Option<WordBitMap<E>> {
        let mut wts = [E::ZERO; 64];
        match self {
            Self::Dense(row) => wts[..take].copy_from_slice(&row[lo..lo + take]),
            Self::Sparse(row) => {
                for (w, v) in row.range(lo, lo + take) {
                    wts[w - lo] = v;
                }
            }
        }
        wts.iter().any(|&v| v != E::ZERO).then(|| WordBitMap::new(&wts))
    }

    /// `dest += factor Q` on the words `off .. off + dest.len()`.
    fn add_scaled_at(&self, factor: E, off: usize, dest: &mut [E]) {
        match self {
            Self::Dense(row) => mul_add_slice(factor, &row[off..off + dest.len()], dest),
            Self::Sparse(row) => {
                for (w, c) in row.range(off, off + dest.len()) {
                    if c != E::ZERO {
                        dest[w - off] ^= factor * c;
                    }
                }
            }
        }
    }
}

/// The linear rows of a word system ([`WordSystem::split_linear`]) and their point `tau` (six bit
/// coordinates, then their row variables): in the inner sum-check their sides weigh `gamma^3,
/// gamma^4, gamma^5` at `tau`, after the product rows' `1, gamma, gamma^2` at `(r_j, r_i)`.
#[derive(Clone, Copy)]
struct Lin<'s, E> {
    sys: &'s WordSystem,
    tau: &'s [E],
}

/// Coalesced rank-1 shift factorization of `W_step(j, w)` (`j in 0..64`, `w in 0..2^wv`):
/// `W_step(j, w) = sum_{oi} p_ops[oi][j] * q_ops[oi][w]`.
struct FactoredWordWeights<E: ChallengeField> {
    /// Per distinct `ShiftOp`: 64-entry bit-profile `P_op[src_bit] = sum_{op.src_bit(dst) == src} eq_r_j[dst]`.
    p_ops: Vec<[E; 64]>,
    /// Per distinct `ShiftOp`: length-`2^wv` word coefficient vector `Q_op[w]`.
    q_ops: Vec<WordCoefficients<E>>,
    /// Per word `w`: sparse list of `(op_idx, coeff)` with `coeff != 0`.
    word_terms: Vec<Vec<(usize, E)>>,
}

/// The flat rows' word coefficients, per distinct shift in increasing packed order:
/// `Q_op[w] = flat_scale sum_i eq_flat[i] sum_side sides[side] [a term (op, w) on side `side` of
/// row `i`]`.
///
/// Each task takes a run of rows and sorts their terms into ranges of words by `(shift, word)`; then
/// each range sorts what the tasks left it and adds up its equal keys, by additions alone per side,
/// the side scalars multiplying each word's three sums once. A shift with at least `num_words / 8`
/// words is held dense.
fn flat_word_coefficients<E: ChallengeField>(
    sys: &WordSystem,
    eq_flat: &[E],
    flat_scale: E,
    sides: [E; 3],
    num_words: usize,
) -> Vec<(u32, WordCoefficients<E>)> {
    const ROWS: usize = 1 << 12;
    let f = sys.consts.len();
    let scaled = sides.map(|s| flat_scale * s);
    let ranges = (4 * par::threads()).min(num_words);
    let range_of = |w: usize| w * ranges / num_words;
    // `(shift, word)` and the term's row and side.
    type Term = (u64, u32);
    let sorted: Vec<Vec<Vec<Term>>> = par::map_range(f.div_ceil(ROWS), 1, |c| {
        let mut out: Vec<Vec<Term>> = vec![Vec::new(); ranges];
        for i in c * ROWS..((c + 1) * ROWS).min(f) {
            for side in (0..3).filter(|&s| scaled[s] != E::ZERO) {
                for t in sys.row_terms(i, side) {
                    let w = t.word_index();
                    out[range_of(w)].push((u64::from(t.op) << 32 | w as u64, (3 * i + side) as u32));
                }
            }
        }
        out
    });
    // Per range, its shifts in increasing order with their words, each once and in order.
    let rows: Vec<Vec<(u32, SparseRow<E>)>> = par::map_range(ranges, 1, |g| {
        let mut terms: Vec<Term> = sorted.iter().flat_map(|c| &c[g]).copied().collect();
        terms.sort_unstable_by_key(|t| t.0);
        let mut out: Vec<(u32, SparseRow<E>)> = Vec::new();
        for run in terms.chunk_by(|a, b| a.0 == b.0) {
            let mut acc = [E::ZERO; 3];
            for &(_, at) in run {
                acc[at as usize % 3] ^= eq_flat[at as usize / 3];
            }
            let (op, w) = ((run[0].0 >> 32) as u32, run[0].0 as u32 as usize);
            if out.last().is_none_or(|(last, _)| *last != op) {
                out.push((op, SparseRow::default()));
            }
            let row = &mut out.last_mut().expect("the shift's row").1;
            row.words.push(w);
            row.values.push(scaled[0] * acc[0] ^ scaled[1] * acc[1] ^ scaled[2] * acc[2]);
        }
        out
    });
    // The ranges increase, so a shift's rows joined in order of range are in order of word.
    let mut joined: std::collections::BTreeMap<u32, SparseRow<E>> = std::collections::BTreeMap::new();
    for (op, row) in rows.into_iter().flatten() {
        let into = joined.entry(op).or_default();
        into.words.extend(row.words);
        into.values.extend(row.values);
    }
    joined
        .into_iter()
        .map(|(op, row)| {
            let q = if row.len() >= num_words.div_ceil(8) {
                WordCoefficients::Dense(dsig_field::arena::fill(num_words, E::ZERO, 1 << 14, |off, chunk| {
                    row.range(off, off + chunk.len()).for_each(|(w, v)| chunk[w - off] = v);
                }))
            } else {
                WordCoefficients::Sparse(row)
            };
            (op, q)
        })
        .collect()
}

fn factor_word_step_weights<E: ChallengeField>(
    sys: &WordSystem,
    eq_r_j: &[E],
    r_i: &[E],
    scale_data: E,
    gamma: E,
    transpose: bool,
    lin: Option<Lin<'_, E>>,
) -> FactoredWordWeights<E> {
    let layout = RowLayout::from_system(sys);
    let g1 = scale_data * gamma;
    let [s0, s1, s2] = [scale_data, g1, g1 * gamma];
    let num_words = 1usize << sys.transparent_word_vars();
    let mut phase = crate::slab::PhaseTimer::start();

    let mut shifts = ShiftIndex::new(eq_r_j);
    let mut q_ops: Vec<WordCoefficients<E>> = Vec::new();
    let f = sys.consts.len();
    if f > 0 {
        let fv = layout.flat_vars;
        let flat_scale = eq_at_index(&r_i[fv..], layout.flat_base >> fv);
        let eq_flat = eq_table(&r_i[..fv]);
        for (op, q) in flat_word_coefficients(sys, &eq_flat, flat_scale, [s0, s1, s2], num_words) {
            let oi = shifts.index(op);
            q_ops.resize_with(shifts.len(), || WordCoefficients::Sparse(Default::default()));
            q_ops[oi] = q;
        }
    }
    phase.lap("step weights: flat rows");
    let (inst_weights, mut jobs) = block_ref_jobs(sys, &layout, r_i, [s0, s1, s2], &mut shifts);
    q_ops.resize_with(shifts.len(), || WordCoefficients::Sparse(Default::default()));
    let mut p_ops = shifts.p_ops;
    phase.lap("step weights: block references");
    // The linear rows at their own point `(tau_j, tau_i)`: their `C` sides weigh `gamma^5` (their
    // `A` and `B` sides are empty), their shifts' bit profiles are at `tau_j`, so they are factors
    // of their own after the product rows'.
    if let Some(Lin { sys: lsys, tau }) = lin
        && !lsys.consts.is_empty()
    {
        let eq_tau_j = eq_table(&tau[..BIT_VARS]);
        let tau_i = &tau[BIT_VARS..];
        let mut lshifts = ShiftIndex::new(&eq_tau_j);
        let lay = RowLayout::from_system(lsys);
        let fv = lay.flat_vars;
        let flat_scale = eq_at_index(&tau_i[fv..], lay.flat_base >> fv);
        let eq_flat = eq_table(&tau_i[..fv]);
        let mut lq: Vec<WordCoefficients<E>> = Vec::new();
        for (op, q) in flat_word_coefficients(lsys, &eq_flat, flat_scale, [E::ZERO, E::ZERO, s2 * gamma * gamma * gamma], num_words) {
            let oi = lshifts.index(op);
            lq.resize_with(lshifts.len(), || WordCoefficients::Sparse(Default::default()));
            lq[oi] = q;
        }
        p_ops.extend(lshifts.p_ops);
        q_ops.extend(lq);
        jobs.resize_with(q_ops.len(), Vec::new);
    }
    finish_factored_word_weights(num_words, p_ops, q_ops, &inst_weights, &jobs, transpose, &mut phase)
}

/// The distinct shifts of a system's step weights, each numbered in order of first use with its
/// 64-entry bit profile `P_op[src_bit] = sum_{op.src_bit(dst) == src} eq_r_j[dst]`.
struct ShiftIndex<'a, E: ChallengeField> {
    eq_r_j: &'a [E],
    index: std::collections::HashMap<u32, usize>,
    p_ops: Vec<[E; 64]>,
}

impl<'a, E: ChallengeField> ShiftIndex<'a, E> {
    fn new(eq_r_j: &'a [E]) -> Self {
        Self { eq_r_j, index: std::collections::HashMap::new(), p_ops: Vec::new() }
    }

    fn len(&self) -> usize {
        self.p_ops.len()
    }

    /// The number of the packed shift `packed_op`.
    fn index(&mut self, packed_op: u32) -> usize {
        if let Some(&idx) = self.index.get(&packed_op) {
            return idx;
        }
        let op = ShiftOp::unpack(packed_op).expect("PackedWordTerm holds canonical ShiftOp");
        let idx = self.p_ops.len();
        self.index.insert(packed_op, idx);
        let mut p = [E::ZERO; 64];
        for dst_bit in 0..64usize {
            if let Some(src_bit) = op.src_bit(dst_bit) {
                p[src_bit] ^= self.eq_r_j[dst_bit];
            }
        }
        self.p_ops.push(p);
        idx
    }
}

/// A block's affine reference under one shift: `c s_r` at word `off + r stride` for every
/// instance `r < count`, `s` the instance weights `weights` (shared by the blocks of one instance
/// cube) and `c` the reference's coefficient times its block's scale.
struct RefJob<E: ChallengeField> {
    weights: usize,
    off: usize,
    stride: usize,
    count: usize,
    c: E,
}

/// The blocks' affine references: the instance weights `eq(r_i[tv..tv + iv], .)` of every
/// instance cube `(tv, iv)` the blocks use, as long as its longest block, and per shift its jobs
/// ([`RefJob`]), each coefficient times its block's scale `eq(r_i[tv + iv..], row_base)`; the
/// shifts are numbered in `shifts`.
fn block_ref_jobs<E: ChallengeField>(sys: &WordSystem, layout: &RowLayout, r_i: &[E], [s0, s1, s2]: [E; 3], shifts: &mut ShiftIndex<'_, E>) -> (Vec<Vec<E>>, Vec<Vec<RefJob<E>>>) {
    let mut cubes: std::collections::BTreeMap<(usize, usize), (usize, usize)> = std::collections::BTreeMap::new();
    for bp in &layout.blocks {
        let n = cubes.len();
        let e = cubes.entry((bp.tpl_vars, bp.inst_vars)).or_insert((n, 0));
        e.1 = e.1.max(sys.blocks[bp.block_idx].count);
    }
    let mut inst_weights: Vec<Vec<E>> = vec![Vec::new(); cubes.len()];
    for (&(tv, iv), &(at, len)) in &cubes {
        let mut eq_r_r = eq_table(&r_i[tv..tv + iv]);
        eq_r_r.truncate(len);
        inst_weights[at] = eq_r_r;
    }
    let mut jobs: Vec<Vec<RefJob<E>>> = Vec::new();
    for bp in &layout.blocks {
        let blk = &sys.blocks[bp.block_idx];
        let tv = bp.tpl_vars;
        let cv = tv + bp.inst_vars;
        let block_scale = eq_at_index(&r_i[cv..], bp.row_base >> cv);
        let eq_r_t = eq_table(&r_i[..tv]);
        let weights = cubes[&(tv, bp.inst_vars)].0;

        let mut ref_terms: Vec<Vec<(usize, E)>> = vec![Vec::new(); blk.refs.len()];
        for t in 0..blk.template_rows() {
            let et = eq_r_t[t];
            let coeffs = [et * s0, et * s1, et * s2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                if coeff == E::ZERO {
                    continue;
                }
                for &term in blk.row_terms(t, side) {
                    let code = term.word_idx as usize;
                    if matches!(blk.refs[code], WordBlockRef::Affine { .. }) {
                        let oi = shifts.index(term.op);
                        let list = &mut ref_terms[code];
                        if let Some((_, c)) = list.iter_mut().find(|(k, _)| *k == oi) {
                            *c ^= coeff;
                        } else {
                            list.push((oi, coeff));
                        }
                    }
                }
            }
        }
        for (code, &rf) in blk.refs.iter().enumerate() {
            if let WordBlockRef::Affine { off, stride } = rf {
                for &(oi, c) in &ref_terms[code] {
                    let c = c * block_scale;
                    if c != E::ZERO {
                        jobs.resize_with(jobs.len().max(oi + 1), Vec::new);
                        jobs[oi].push(RefJob { weights, off, stride, count: blk.count, c });
                    }
                }
            }
        }
    }
    jobs.resize_with(shifts.len(), Vec::new);
    (inst_weights, jobs)
}

/// The step weights' word coefficients: each shift's flat coefficients `q_ops` with its jobs
/// added, held sparse or dense.
fn finish_factored_word_weights<E: ChallengeField>(
    num_words: usize,
    p_ops: Vec<[E; 64]>,
    mut q_ops: Vec<WordCoefficients<E>>,
    inst_weights: &[Vec<E>],
    jobs: &[Vec<RefJob<E>>],
    transpose: bool,
    phase: &mut crate::slab::PhaseTimer,
) -> FactoredWordWeights<E> {
    // A shift whose terms touch at least an eighth of the words is held dense, filled across the
    // pool by ranges of words; the others stay sparse, one task each. The words a shift touches
    // are counted exactly on a bitmap of the words before anything is written; a sparse shift's
    // entries are then placed by rank in that bitmap, so its row comes out in order of word
    // with no search or sort.
    let dense_at = num_words.div_ceil(8);
    /// Words of a task of a dense shift: some tens of microseconds each.
    const DENSE_JOB: usize = 1 << 11;
    let apply_jobs = |js: &[RefJob<E>], w0: usize, chunk: &mut [E]| {
        let w1 = w0 + chunk.len();
        let mut scaled = Vec::new();
        for j in js {
            let s = &inst_weights[j.weights][..j.count];
            if j.stride == 0 {
                if (w0..w1).contains(&j.off) {
                    chunk[j.off - w0] ^= j.c * s.iter().fold(E::ZERO, |a, &x| a ^ x);
                }
                continue;
            }
            // Instances `r` with `w0 <= off + r stride < w1`.
            let r0 = w0.saturating_sub(j.off).div_ceil(j.stride);
            let r1 = w1.saturating_sub(j.off).div_ceil(j.stride).min(j.count);
            if r0 >= r1 {
                continue;
            }
            scaled.clear();
            scaled.resize(r1 - r0, E::ZERO);
            scale_slice(j.c, &s[r0..r1], &mut scaled);
            for (out, &v) in chunk[j.off + r0 * j.stride - w0..].iter_mut().step_by(j.stride).zip(&scaled) {
                *out ^= v;
            }
        }
    };
    let sparse_rows: Vec<Option<SparseRow<E>>> = par::map_range(q_ops.len(), 1, |oi| {
        let (q, js) = (&q_ops[oi], &jobs[oi]);
        let at_least = js.iter().map(|j| if j.stride == 0 { 1 } else { j.count }).max().unwrap_or(0);
        let WordCoefficients::Sparse(flat) = q else { return None };
        if js.is_empty() || at_least >= dense_at {
            return None;
        }
        let mut seen = vec![0u64; num_words.div_ceil(64)];
        let mut mark = |w: usize| seen[w / 64] |= 1 << (w % 64);
        flat.words.iter().for_each(|&w| mark(w));
        for j in js {
            for (r, &sr) in inst_weights[j.weights][..j.count].iter().enumerate() {
                if sr != E::ZERO {
                    mark(j.off + r * j.stride);
                }
            }
        }
        let mut before = Vec::with_capacity(seen.len());
        let mut n = 0usize;
        for &x in &seen {
            before.push(n);
            n += x.count_ones() as usize;
        }
        if n >= dense_at {
            return None;
        }
        let rank = |w: usize| before[w / 64] + (seen[w / 64] & ((1u64 << (w % 64)) - 1)).count_ones() as usize;
        let mut row = SparseRow { words: Vec::with_capacity(n), values: vec![E::ZERO; n] };
        for (i, &x) in seen.iter().enumerate() {
            let mut bits = x;
            while bits != 0 {
                row.words.push(64 * i + bits.trailing_zeros() as usize);
                bits &= bits - 1;
            }
        }
        for (&w, &v) in flat.words.iter().zip(&flat.values) {
            row.values[rank(w)] ^= v;
        }
        for j in js {
            for (r, &sr) in inst_weights[j.weights][..j.count].iter().enumerate() {
                if sr != E::ZERO {
                    row.values[rank(j.off + r * j.stride)] ^= sr * j.c;
                }
            }
        }
        Some(row)
    });
    phase.lap("step weights: words each shift touches, sparse shifts");
    for ((q, js), sparse) in q_ops.iter_mut().zip(jobs).zip(sparse_rows) {
        if js.is_empty() {
            continue;
        }
        if let Some(row) = sparse {
            *q = WordCoefficients::Sparse(row);
            continue;
        }
        match q {
            WordCoefficients::Dense(row) => par::for_each_chunk_mut(row, DENSE_JOB, |w0, chunk| apply_jobs(js, w0, chunk)),
            WordCoefficients::Sparse(flat) => {
                let flat = core::mem::take(flat);
                *q = WordCoefficients::Dense(dsig_field::arena::fill(num_words, E::ZERO, DENSE_JOB, |w0, chunk| {
                    for (w, v) in flat.range(w0, w0 + chunk.len()) {
                        chunk[w - w0] = v;
                    }
                    apply_jobs(js, w0, chunk);
                }));
            }
        }
    }
    phase.lap("step weights: dense shifts");

    // Only the word-outer SIMD path needs the transpose.
    let mut word_terms = Vec::new();
    if transpose {
        word_terms.resize_with(num_words, Vec::new);
        for (oi, qv) in q_ops.iter().enumerate() {
            qv.for_nonzero(|w, c| word_terms[w].push((oi, c)));
        }
    }
    FactoredWordWeights { p_ops, q_ops, word_terms }
}

/// Forward evaluation of a `WordSystem`'s three linear constraint matrices `(A, B, C)` on the
/// column point `(rho_j, rho_w)`: returns `[out_A, out_B, out_C]` each of length `64 << rv`
/// indexed by `(row << 6) | b_row`, such that `<out[s], eq(r_j) x eq(r_i)>` is side `s`'s step
/// weight at `(r_j, r_i, rho_j, rho_w)` (`crate::word_rows_lean::WordRowsEval::step_weight` with the
/// unit side weights).
pub(crate) fn forward_step_rows_at_col(sys: &WordSystem, eq_rho_j: &[BinExt], rho_w: &[BinExt]) -> [Vec<BinExt>; 3] {
    let layout = RowLayout::from_system(sys);
    let rv = layout.row_vars_transparent();
    let len = 1usize << (BIT_VARS + rv);
    let mut out = [vec![BinExt::ZERO; len], vec![BinExt::ZERO; len], vec![BinExt::ZERO; len]];
    let rho_w_stream = StreamingEq::new(rho_w);

    for i in 0..sys.consts.len() {
        let row_base = (layout.flat_base | i) << BIT_VARS;
        for (side, dst) in out.iter_mut().enumerate() {
            for &term in sys.row_terms(i, side) {
                let w_eq = rho_w_stream.eval_at(term.word_index());
                if w_eq == BinExt::ZERO {
                    continue;
                }
                let op = term.shift_op();
                for dst_bit in 0..64 {
                    if let Some(src_bit) = op.src_bit(dst_bit) {
                        dst[row_base | dst_bit] ^= w_eq * eq_rho_j[src_bit];
                    }
                }
            }
        }
    }

    for bp in &layout.blocks {
        let blk = &sys.blocks[bp.block_idx];
        for r in 0..blk.count {
            for t in 0..blk.template_rows() {
                let row_base = (bp.row_base | (r << bp.tpl_vars) | t) << BIT_VARS;
                for (side, dst) in out.iter_mut().enumerate() {
                    for &term in blk.row_terms(t, side) {
                        if let WordBlockRef::Affine { off, stride } = blk.refs[term.word_idx as usize] {
                            let w_eq = rho_w_stream.eval_at(off + r * stride);
                            if w_eq == BinExt::ZERO {
                                continue;
                            }
                            let op = term.shift_op();
                            for dst_bit in 0..64 {
                                if let Some(src_bit) = op.src_bit(dst_bit) {
                                    dst[row_base | dst_bit] ^= w_eq * eq_rho_j[src_bit];
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

/// Flat bit tables `[C_A, C_B, C_C]` (each of length `64 << rv`, indexed by `(row << 6) | b_row`)
/// of a `WordSystem`'s public constant terms (including `WordBlockRef::Index` terms).
pub(crate) fn const_rows_table(sys: &WordSystem) -> [Vec<BinExt>; 3] {
    let layout = RowLayout::from_system(sys);
    let rv = layout.row_vars_transparent();
    let len = 1usize << (BIT_VARS + rv);
    let mut out = [vec![BinExt::ZERO; len], vec![BinExt::ZERO; len], vec![BinExt::ZERO; len]];

    for (i, &[ca, cb, cc]) in sys.consts.iter().enumerate() {
        let row_base = (layout.flat_base | i) << BIT_VARS;
        for (side, word) in [ca, cb, cc].into_iter().enumerate() {
            let mut v = word;
            while v != 0 {
                let b = v.trailing_zeros() as usize;
                out[side][row_base | b] = BinExt::ONE;
                v &= v - 1;
            }
        }
    }

    for bp in &layout.blocks {
        let blk = &sys.blocks[bp.block_idx];
        for r in 0..blk.count {
            let idx_val = (blk.idx_base as u64).wrapping_add(r as u64);
            for t in 0..blk.template_rows() {
                let row_base = (bp.row_base | (r << bp.tpl_vars) | t) << BIT_VARS;
                let mut words = blk.consts[t];
                for (side, slot) in words.iter_mut().enumerate() {
                    for &term in blk.row_terms(t, side) {
                        if matches!(blk.refs[term.word_idx as usize], WordBlockRef::Index) {
                            *slot ^= term.shift_op().apply(idx_val);
                        }
                    }
                }
                for (side, word) in words.into_iter().enumerate() {
                    let mut v = word;
                    while v != 0 {
                        let b = v.trailing_zeros() as usize;
                        out[side][row_base | b] = BinExt::ONE;
                        v &= v - 1;
                    }
                }
            }
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------
// The outer zerocheck `sum_x E(x) (A(x) B(x) + C(x)) = 0` shared by every word coprocessor
// ------------------------------------------------------------------------------------------------
//
// `x = (j, row)`: `j` the six bit-in-word variables (bound first), `row` a word row of the packed
// `A`, `B`, `C` words. Every word coprocessor's weight splits as `E(j, row) = eq(tau_j, j) e(row)`.
//
// **The six bit rounds stay in `GF(2)`** (the small-value sumcheck of Bagad, Dao, Domb and
// Thaler, "Speeding Up Sum-Check Proving", ePrint 2025/1117, in characteristic 2). A product of two
// multilinear polynomials has degree at most 2 in each variable, so in the basis
// `L_0(r) = 1 + r`, `L_1(r) = r`, `L_inf(r) = r (1 + r)` of each variable it is
// `A(r) B(r) = sum_{v in {0, 1, inf}^6} L_v(r) A(v) B(v)` with `A(v)` the bit `A` at a 0/1
// coordinate and the XOR of its two halves (the coefficient of `r`) at an `inf` coordinate. `C`
// is multilinear: its `inf` coefficients are zero. So every `P(v) = A(v) B(v) + C(v)` is a bit,
// and the prover only adds weights:
//
//     acc[v] = sum_row e(row) P_row(v)          (729 field sums, one pass over the rows)
//
// bit-sliced 64 rows at a time (a 64 x 64 bit transpose, the `{0, 1, inf}` butterfly, and an
// 8-bit subset-sum table of the 64 rows' weights). Round `t < 6`, after `r_<t`, is then
//
//     s_t(X) = eq(tau_<t, r_<t) eq(tau_t, X) sum_{u in {0, 1, inf}} L_u(X)
//              sum_{v in {0, 1, inf}^t} L_v(r_<t) sum_{h in {0, 1}^(5 - t)} eq(tau_>t, h) acc[(v, u, h)]
//
// from the 729 sums alone. Only then are `A`, `B`, `C` read as field elements, once, at
// `(r_0..r_5, row)` ([`unpack_rows`]), and the remaining rounds fold dense tables
// ([`folded_round_evals`]). The messages are those of the plain algorithm, bit for bit.

/// `|{0, 1, inf}^6|`.
const TERN: usize = 729;

/// The `{0, 1, inf}^6` extension of 64 bit planes (plane `j` the bit-`j` column of 64 rows):
/// entry `v = sum_k v_k 3^k` (`v_k = 2` for `inf`) of the result is the column of `A(v)`. With
/// `leading`, an `inf` coordinate takes the XOR of its two halves; without, zero (a multilinear
/// summand's coefficient of `r^2`).
fn tern_extend(planes: &[u64; 64], leading: bool, out: &mut [u64; TERN]) {
    let mut cur = [0u64; TERN];
    cur[..64].copy_from_slice(planes);
    let mut p3 = 1usize;
    for k in 0..BIT_VARS {
        // Before: index `t + 3^k h`, `t < 3^k` ternary, `h < 2^(6 - k)` binary over coordinates `>= k`.
        let hs = 1usize << (BIT_VARS - k - 1);
        let mut next = [0u64; TERN];
        for h in 0..hs {
            for t in 0..p3 {
                let x0 = cur[t + p3 * (2 * h)];
                let x1 = cur[t + p3 * (2 * h + 1)];
                let base = t + 3 * p3 * h;
                next[base] = x0;
                next[base + p3] = x1;
                next[base + 2 * p3] = if leading { x0 ^ x1 } else { 0 };
            }
        }
        cur = next;
        p3 *= 3;
    }
    *out = cur;
}

/// A packed zerocheck region's words on the device, from its bit sums to its session.
#[cfg(feature = "vulkan")]
type RegionWords = crate::gpu::ServiceZerocheckWords;
#[cfg(not(feature = "vulkan"))]
type RegionWords = core::convert::Infallible;

/// Low variables of the row weight's factors in the device's bit sums (`|lo| = 2^12`).
#[cfg(feature = "vulkan")]
const BIT_SUM_LO_VARS: usize = 12;

/// The row weight `e(row)` of an outer zerocheck region (`eq(tau_j, j)` aside).
enum RowWeight<E: ChallengeField> {
    /// `eq(tau_rows, row)` over the region's row variables: never a table. The bit sums make it
    /// 64 rows at a time from its factored form ([`StreamingEq`]), the dense rounds factor it
    /// out of their sums ([`DenseRegion`]).
    Eq(Vec<E>),
}

/// The packed rows of a zerocheck region, one word a row a side: side by side in memory, or made from
/// the segment's words whenever a pass reads them.
enum RegionRows<'a> {
    /// `A`, `B` and `C`; a region without a `C` side keeps it empty.
    Packed([Vec<u64>; 3]),
    /// The rows of the flat `sys` in each lane of `seg`, padded with zero rows to `2^row_vars` a lane
    /// ([`WordSystem::eval_lane_rows`]).
    Lanes { sys: &'a WordSystem, seg: &'a [u64], lane_stride: usize, row_vars: usize },
}

/// Rows evaluated at once by a pass over [`RegionRows::Lanes`]: `1 MiB` a side.
const LANE_ROWS_UNIT: usize = 1 << 17;

impl RegionRows<'_> {
    /// Words a side.
    fn len(&self) -> usize {
        match self {
            Self::Packed([a, _, _]) => a.len(),
            Self::Lanes { seg, lane_stride, row_vars, .. } => (seg.len() / lane_stride) << row_vars,
        }
    }

    fn has_c(&self) -> bool {
        match self {
            Self::Packed([_, _, c]) => !c.is_empty(),
            Self::Lanes { .. } => true,
        }
    }

    /// The rows in memory.
    fn pack(self) -> Self {
        match self {
            Self::Lanes { sys, seg, lane_stride, row_vars } => Self::Packed(sys.eval_lane_rows(seg, lane_stride, seg.len() / lane_stride, row_vars)),
            packed => packed,
        }
    }

    /// The three sides, of rows in memory.
    fn sides(&self) -> [&[u64]; 3] {
        match self {
            Self::Packed(sides) => sides.each_ref().map(Vec::as_slice),
            Self::Lanes { .. } => unreachable!("rows in memory"),
        }
    }

    /// Fold `f(state, i, sides)` over the blocks `i` of `block` words (a power of two; the last may
    /// be short), in parallel. Without a `C` side its slice is empty.
    fn fold_blocks<S: Send>(&self, block: usize, init: impl Fn() -> S + Sync, f: impl Fn(S, usize, [&[u64]; 3]) -> S + Sync, merge: impl Fn(S, S) -> S) -> S {
        let len = self.len();
        match self {
            Self::Packed(sides) => par::fold_range(
                len.div_ceil(block),
                1,
                init,
                |s, i| {
                    let part = i * block..(i * block + block).min(len);
                    f(s, i, sides.each_ref().map(|side| if side.is_empty() { &[][..] } else { &side[part.clone()] }))
                },
                merge,
            ),
            Self::Lanes { sys, seg, lane_stride, row_vars } => {
                let lanes = (LANE_ROWS_UNIT >> row_vars).max(1).min(seg.len() / lane_stride);
                let unit = lanes << row_vars;
                assert!(unit.is_multiple_of(block) || unit == len, "a unit of whole blocks");
                let room = || core::array::from_fn::<Vec<u64>, 3, _>(|_| vec![0u64; unit]);
                let packed = || core::array::from_fn::<Vec<u64>, 3, _>(|_| vec![0u64; 64 * sys.consts.len()]);
                par::fold_range(
                    len / unit,
                    1,
                    || (init(), room(), packed()),
                    |(mut s, mut rows, mut packed), u| {
                        let [a, b, c] = &mut rows;
                        sys.eval_flat_lanes_into(&seg[u * lanes * lane_stride..(u + 1) * lanes * lane_stride], *lane_stride, *row_vars, a, b, c, &mut packed);
                        for i in 0..unit.div_ceil(block) {
                            let part = i * block..(i * block + block).min(unit);
                            s = f(s, u * unit / block + i, [&a[part.clone()], &b[part.clone()], &c[part]]);
                        }
                        (s, rows, packed)
                    },
                    |(x, rows, packed), (y, ..)| (merge(x, y), rows, packed),
                )
                .0
            }
        }
    }
}

/// The 729 sums `acc[v] = sum_row e(row) (A(v) B(v) + C(v))` over the rows of `weight` (a row
/// past the packed words, or with weight zero, adds nothing). `e` is a low table times one scale
/// per block of its length: the [`WordBitMap`] of each 64 low weights is built once, a block's sums
/// are taken under the low weights ([`BitSums`]) and scaled once.
fn bit_round_sums<E: ChallengeField>(weight: &RowWeight<E>, words: &RegionRows<'_>) -> Vec<E> {
    let rows = words.len();
    let RowWeight::Eq(tau_rows) = weight;
    let eq = StreamingEq::new(tau_rows);
    dsig_field::traffic::stream(rows * 3 * 8, 0);
    struct Work<E> {
        acc: Vec<E>,
        part: BitSums<E>,
        pa: Box<[u64; TERN]>,
        pb: Box<[u64; TERN]>,
        pc: Box<[u64; TERN]>,
        masks: Vec<u64>,
    }
    let block = eq.lo_len();
    let maps: Vec<WordBitMap<E>> = eq
        .lo_table()
        .chunks(64)
        .map(|e| {
            let mut weights = [E::ZERO; 64];
            weights[..e.len()].copy_from_slice(e);
            WordBitMap::new(&weights)
        })
        .collect();
    words.fold_blocks(
        block,
        || Work {
            acc: vec![E::ZERO; TERN],
            part: BitSums::new(TERN.next_multiple_of(8)),
            pa: Box::new([0; TERN]),
            pb: Box::new([0; TERN]),
            pc: Box::new([0; TERN]),
            masks: vec![0; TERN.next_multiple_of(8)],
        },
        |mut w, blk, [a_words, b_words, c_words]| {
            let scale = eq.block_scale(blk);
            if scale == E::ZERO {
                return w;
            }
            let mut any = false;
            for (g, map) in maps.iter().enumerate() {
                let lo = g * 64;
                let hi = (lo + 64).min(a_words.len());
                if lo >= hi {
                    break;
                }
                let (aw, bw, cw) = (&a_words[lo..hi], &b_words[lo..hi], &c_words[lo..hi]);
                if aw.iter().chain(bw).chain(cw).all(|&x| x == 0) {
                    continue;
                }
                any = true;
                let planes = |src: &[u64]| -> [u64; 64] {
                    let mut m = [0u64; 64];
                    m[..src.len()].copy_from_slice(src);
                    transpose64(&mut m);
                    m
                };
                tern_extend(&planes(aw), true, &mut w.pa);
                tern_extend(&planes(bw), true, &mut w.pb);
                tern_extend(&planes(cw), false, &mut w.pc);
                for (m, ((&a, &b), &c)) in w.masks.iter_mut().zip(w.pa.iter().zip(w.pb.iter()).zip(w.pc.iter())) {
                    *m = (a & b) ^ c;
                }
                w.part.add(map, &w.masks);
            }
            if any {
                mul_add_slice(scale, &w.part.take()[..TERN], &mut w.acc);
            }
            w
        },
        |mut x, y| {
            for (a, b) in x.acc.iter_mut().zip(&y.acc) {
                *a ^= *b;
            }
            x
        },
    )
    .acc
}

/// Exact unscaled dense claim `sum_row e_row(row) * (A_row(rho) B_row(rho) + C_row(rho))` after
/// binding the 6 bit variables to `rho` (`729` mults, exact for honest and dishonest witnesses).
fn eval_bit_claim<E: ChallengeField>(acc: &[E], rho: &[E]) -> E {
    debug_assert_eq!(acc.len(), TERN);
    debug_assert_eq!(rho.len(), BIT_VARS);
    let mut lr = vec![E::ONE];
    for &r in rho {
        let l = [E::ONE ^ r, r, r * (E::ONE ^ r)];
        let n = lr.len();
        let mut next = vec![E::ZERO; 3 * n];
        for (d, &ld) in l.iter().enumerate() {
            for (x, &v) in lr.iter().enumerate() {
                next[x + n * d] = v * ld;
            }
        }
        lr = next;
    }
    dot(&lr, acc)
}

/// The six bit rounds of the outer zerocheck from the 729 sums of [`bit_round_sums`] (see the
/// section comment): `s_t` at the nodes `0..=3` after the challenges `rho = r_<t`.
fn bit_round_evals<E: ChallengeField>(acc: &[E], tau_j: &[E], rho: &[E]) -> [E; 4] {
    let t = rho.len();
    debug_assert!(acc.len() == TERN && tau_j.len() == BIT_VARS && t < BIT_VARS);
    // `L_v(r_<t)` over `{0, 1, inf}^t`.
    let mut lr = vec![E::ONE];
    for &r in rho {
        let l = [E::ONE ^ r, r, r * (E::ONE ^ r)];
        let n = lr.len();
        let mut next = vec![E::ZERO; 3 * n];
        for (d, &ld) in l.iter().enumerate() {
            for (x, &v) in lr.iter().enumerate() {
                next[x + n * d] = v * ld;
            }
        }
        lr = next;
    }
    let p3 = lr.len();
    let eq_hi = eq_table(&tau_j[t + 1..]);
    // Ternary index offset of each binary suffix `h` (coordinates `t + 1 ..`).
    let tern_hi: Vec<usize> = (0..eq_hi.len())
        .map(|h| (0..BIT_VARS - t - 1).filter(|&i| (h >> i) & 1 == 1).map(|i| 3usize.pow((t + 1 + i) as u32)).sum())
        .collect();
    let mut w = [E::ZERO; 3];
    for (u, wu) in w.iter_mut().enumerate() {
        for (vl, &l) in lr.iter().enumerate() {
            let base = vl + p3 * u;
            let mut inner = E::ZERO;
            for (&e, &off) in eq_hi.iter().zip(&tern_hi) {
                inner ^= e * acc[base + off];
            }
            *wu ^= l * inner;
        }
    }
    let pre = tau_j[..t].iter().zip(rho).fold(E::ONE, |acc, (&a, &r)| acc * (E::ONE ^ a ^ r));
    core::array::from_fn(|n| {
        let x = E::domain_node(n as u64);
        let g = ((E::ONE ^ x) * w[0]) ^ (x * w[1]) ^ (x * (E::ONE ^ x) * w[2]);
        pre * (E::ONE ^ tau_j[t] ^ x) * g
    })
}

/// Rows of the longest field table a region makes: a longer one's rounds go on from the packed words, two to a
/// pass over them. A field table is `5` times the words of its rows. The unit tests' regions take both ways.
const WORD_ROUND_ROWS: usize = if cfg!(test) { 1 << 5 } else { 1 << 21 };
/// Row variables bound by which the field tables are made whatever their length: a position is then
/// `2^WORD_ROUND_VARS` rows of a side.
const WORD_ROUND_VARS: usize = 6;
/// Bytes of a region's column up to which a dense region keeps the tables of the round before last for its
/// next fold. Longer ones are given back: kept, every region's first tables (`480 MiB` for `2^22` rows) and
/// half as much again would lie in memory to the last round, where the rounds need half as much each time.
const SPARE_COLUMN_BYTES: usize = 1 << 21;
/// Words of a position weighed by a byte table each (`80 KiB`); the challenges past those are folded into its
/// values a block at a time.
const WORD_ROUND_WEIGHTS: usize = 16;

/// Pairs of a dense round's message per block: the block's tables (`A, B, C` and a weight table,
/// `160 KiB` each) stay in cache from their fold to the next message.
const DENSE_PAIRS: usize = 1 << 11;

/// `log2` of the low factor of a dense round's `eq` weight, so that a block of pairs sees one
/// high factor: `eq(tau, x) = lo(x mod 2^k) hi(x / 2^k)`.
const DENSE_EQ_LO: usize = 12;

/// A dense region's tables: the packed rows, a position of the table so far read from its rows through byte tables
/// ([`PositionReader`]), until [`DenseRegion::words_pass`] stores field elements. A position is `weights.len() <<
/// pending.len()` consecutive words of a side: word `u` of each `weights.len()` is weighed by `weights[u]`
/// (`eq(rho, .)` after the six bit rounds, times `eq` of the row variables bound since), and the values fold at
/// `pending`. A region without a `C` side keeps it empty in both forms: its summand is `A B`.
enum DenseTables<'a, E: ChallengeField> {
    Words { weights: Vec<[E; 64]>, pending: Vec<E>, words: RegionRows<'a> },
    Field([Vec<E>; 3]),
    /// The tables on the GPU of a `dsig_slab::gpu` scope (with a weight table, the table too), until
    /// they are [`crate::gpu::ZEROCHECK_CPU_TAIL_ROWS`] long.
    #[cfg(feature = "vulkan")]
    Gpu {
        session: crate::gpu::ServiceZerocheck<E>,
        rows: usize,
        start: crate::slab::Span,
        /// The queued sums of the current round, collected by [`DenseRegion::settle`].
        pending: Option<GpuSums<E>>,
        /// The factor the device's sums carry (one).
        scale: E,
    },
}

/// A GPU region's queued sums: `[T0, Tinf]` of an eq weight, or the message of a weight table.
#[cfg(feature = "vulkan")]
enum GpuSums<E: ChallengeField> {
    Eq(crate::gpu::Pending<Result<Option<[E; 2]>, dsig_vulkan::Error>>),
}

#[cfg(feature = "vulkan")]
impl<E: ChallengeField> GpuSums<E> {
    /// The sums as [`DenseSums`] (`[T0, 0, Tinf, 0]` of an eq weight), `None` after the last fold.
    fn wait(self) -> Result<Option<DenseSums<E>>, dsig_vulkan::Error> {
        match self {
            Self::Eq(p) => Ok(p.wait()?.map(|[t0, tinf]| [t0, E::ZERO, tinf, E::ZERO])),
        }
    }
}

/// A dense region's weight `e(x)` on its remaining row variables: `k eq(tau_rows[round..], x)`
/// with `k = eq(tau_j, rho) prod eq(tau_rows[i], r_i)` over the bound rounds.
enum DenseWeight<E: ChallengeField> {
    Eq { tau_rows: Vec<E>, k: E },
}

/// One block's part of a dense round message: `[T0, T1, Tinf]` of `sum_x eq(.., x) q(x)` (slot 3
/// unused).
type DenseSums<E = BinExt> = [E; 4];

/// The weight of one block of pairs: `lo[k] hi` at pair `k`.
enum BlockWeight<'a, E: ChallengeField> {
    Eq { lo: &'a [E], hi: E },
}

/// Per-task scratch of [`dense_block_sums`].
struct DenseScratch<E: ChallengeField> {
    w: Vec<E>,
    /// Compacted interleaved pairs `[x0, x1, ...]` for [`weighted_zerocheck_t0_tinf`].
    ap: Vec<E>,
    bp: Vec<E>,
    cp: Vec<E>,
}

impl<E: ChallengeField> DenseScratch<E> {
    /// Scratch for blocks of at most `pairs` pairs.
    fn new(pairs: usize) -> Self {
        let z = || vec![E::ZERO; pairs];
        let z2 = || vec![E::ZERO; 2 * pairs];
        Self {
            w: z(),
            ap: z2(),
            bp: z2(),
            cp: z2(),
        }
    }
}

/// The part of a dense round's message from the pairs `(2k, 2k + 1)` of the blocks `a, b, c` of
/// the tables, with `q(X) = A(X) B(X) + C(X) = (1 + X) q0 + X q1 + X (1 + X) dA dB`. A pair with
/// `A = C = 0` on both halves, or zero weight, adds nothing.
///
/// For `BlockWeight::Eq`, computes ONLY `[T0, 0, Tinf, 0]` via 4-wide SIMD
/// [`weighted_zerocheck_t0_tinf`] (`60 clmul`s/pair vs `90`); [`DenseRegion`] recovers `T1` in
/// `O(1)` from its unscaled running claim `u_claim`.
fn dense_block_sums<E: ChallengeField>(a: &[E], b: &[E], c: &[E], weight: BlockWeight<'_, E>, s: &mut DenseScratch<E>) -> DenseSums<E> {
    match weight {
        BlockWeight::Eq { lo, hi } => {
            if hi == E::ZERO {
                return [E::ZERO; 4];
            }
            let mut count = 0usize;
            for k in 0..a.len() / 2 {
                let (a0, a1, c0, c1) = (a[2 * k], a[2 * k + 1], c[2 * k], c[2 * k + 1]);
                if (a0 == E::ZERO && a1 == E::ZERO && c0 == E::ZERO && c1 == E::ZERO)
                    || lo[k] == E::ZERO
                {
                    continue;
                }
                let p = 2 * count;
                s.w[count] = lo[k];
                s.ap[p] = a0;
                s.ap[p + 1] = a1;
                s.bp[p] = b[2 * k];
                s.bp[p + 1] = b[2 * k + 1];
                s.cp[p] = c0;
                s.cp[p + 1] = c1;
                count += 1;
            }
            if count == 0 {
                return [E::ZERO; 4];
            }
            let [t0, tinf] = weighted_zerocheck_t0_tinf(
                &s.w[..count],
                &s.ap[..2 * count],
                &s.bp[..2 * count],
                &s.cp[..2 * count],
            );
            [hi * t0, E::ZERO, hi * tinf, E::ZERO]
        }
    }
}

fn add_sums<E: ChallengeField>(a: DenseSums<E>, b: DenseSums<E>) -> DenseSums<E> {
    core::array::from_fn(|i| a[i] ^ b[i])
}

/// The values of the positions of [`DenseTables::Words`], from their words.
struct PositionReader<'r, E: ChallengeField> {
    luts: Vec<crate::bit_stream::ByteLut<E>>,
    pending: &'r [E],
}

impl<'r, E: ChallengeField> PositionReader<'r, E> {
    fn new(weights: &[[E; 64]], pending: &'r [E]) -> Self {
        Self { luts: weights.iter().map(crate::bit_stream::ByteLut::new).collect(), pending }
    }

    /// Words of a position.
    fn words(&self) -> usize {
        self.luts.len() << self.pending.len()
    }

    /// The positions of `words` into `out`; `room` holds the values between two folds.
    fn read(&self, words: &[u64], out: &mut [E], room: &mut [Vec<E>; 2]) {
        assert_eq!(words.len(), out.len() * self.words(), "whole positions");
        let Some((&last, before)) = self.pending.split_last() else { return self.weigh(words, out) };
        let [x, y] = room;
        x.resize(out.len() << self.pending.len(), E::ZERO);
        self.weigh(words, x);
        for &r in before {
            y.resize(x.len() / 2, E::ZERO);
            fold_slice(x, r, y);
            core::mem::swap(x, y);
        }
        fold_slice(x, last, out);
    }

    /// `sum_u weights[u] . words[u]` of each `luts.len()` words, eight sums at a time.
    fn weigh(&self, words: &[u64], out: &mut [E]) {
        let per = self.luts.len();
        let mut chunks = out.chunks_exact_mut(8);
        let mut x = 0usize;
        for chunk in &mut chunks {
            chunk.fill(E::ZERO);
            for (u, lut) in self.luts.iter().enumerate() {
                let w8: [u64; 8] = core::array::from_fn(|k| words[per * (x + k) + u]);
                if w8.iter().any(|&w| w != 0) {
                    for (o, v) in chunk.iter_mut().zip(lut.eval8(&w8)) {
                        *o ^= v;
                    }
                }
            }
            x += 8;
        }
        for o in chunks.into_remainder() {
            let row = &words[per * x..per * (x + 1)];
            *o = self.luts.iter().zip(row).fold(E::ZERO, |acc, (lut, &w)| if w == 0 { acc } else { acc ^ lut.eval(w) });
            x += 1;
        }
    }
}

/// The dense rounds of an outer zerocheck on one region, after its six bit rounds: `sum_x e(x)
/// (A(x) B(x) + C(x))` over the row variables, with each round's message read off the tables in
/// the pass that made them. The first rounds read the packed words ([`Self::words_pass`]): a pass answers two
/// rounds and stores nothing, or it stores the field tables with every challenge so far bound (a quarter of the
/// rows after the first two rounds, never the region's own length) and answers one. Every
/// later fold also computes the next round's message ([`dense_block_sums`]). An `eq` weight is
/// never a table: a round's sums carry `eq(tau_rows[round + 1..], .)` as a low table of
/// `2^DENSE_EQ_LO` entries and a high factor per block, computing only `[T0, Tinf]` via
/// [`weighted_zerocheck_t0_tinf`] and recovering `T1` in `O(1)` from `u_claim`.
///
/// The messages are the folded tables', coefficient by coefficient: Lean `Dsig.Piop.SplitEqSvo.rounds_eq` and
/// `rounds_after` (a table bound from its entries when they are read, and stored after any round).
struct DenseRegion<'a, E: ChallengeField> {
    tables: DenseTables<'a, E>,
    weight: DenseWeight<E>,
    /// Dense rounds bound so far.
    round: usize,
    /// Unscaled running claim `sum_row eq(tau_rows[round..], row) q(row)` (for `DenseWeight::Eq`).
    u_claim: E,
    /// Current round's `[T0, T1, Tinf]` (for `DenseWeight::Eq` `u_claim` update on `bind`).
    cur_t: [E; 3],
    /// The current round's message `sum_x e(X, x) q(X, x)` at the nodes `0..=3`.
    msg: [E; 4],
    /// The next round's sums before the current challenge, when the last pass over the words answered both
    /// ([`crate::skip::rows::second_round`]).
    second: Option<[E; 6]>,
    /// The tables of the round before last, written again by the next fold ([`Self::bind`]) if they are
    /// short ([`SPARE_COLUMN_BYTES`]).
    spare: [Vec<E>; 3],
}

impl<'a, E: ChallengeField> DenseRegion<'a, E> {
    /// A field region starts dense at round zero. Compute its first
    /// T1 directly, since no individual region claim is supplied and
    /// the exact prover must also handle unsatisfied rows.
    fn from_fields(tau: &[E], tables: [Vec<E>; 3]) -> Self {
        let rows = 1usize << tau.len();
        assert!(tables.iter().all(|v| v.len() == rows));
        let mut dense = Self {
            tables: DenseTables::Field(tables),
            weight: DenseWeight::Eq { tau_rows: tau.to_vec(), k: E::ONE },
            round: 0,
            u_claim: E::ZERO,
            cur_t: [E::ZERO; 3],
            msg: [E::ZERO; 4],
            second: None,
            spare: Default::default(),
        };
        if rows > 1 {
            let DenseTables::Field([a, b, c]) = &dense.tables else { unreachable!() };
            let (lo, hi) = Self::eq_factors(tau, 0);
            let [t0, t1, tinf] = par::fold_range(
                rows / 2, 1024, || [E::ZERO; 3],
                |mut acc, i| {
                    let [j, k] = [2 * i, 2 * i + 1];
                    if a[j] != E::ZERO || a[k] != E::ZERO || c[j] != E::ZERO || c[k] != E::ZERO {
                        let weight = lo[i % lo.len()] * hi[i / lo.len()];
                        acc[0] ^= weight * ((a[j] * b[j]) ^ c[j]);
                        acc[1] ^= weight * ((a[k] * b[k]) ^ c[k]);
                        acc[2] ^= weight * ((a[j] ^ a[k]) * (b[j] ^ b[k]));
                    }
                    acc
                },
                |x, y| core::array::from_fn(|i| x[i] ^ y[i]),
            );
            dense.set_eq_message(tau[0], E::ONE, t0, t1, tinf);
        }
        dense
    }

    /// The region after its bit rounds bound `rho`: `e = eq(tau_j, rho) e_row`. `words` are its
    /// words on the device, from its bit sums.
    #[allow(clippy::too_many_arguments)]
    fn new(
        tau_j: &[E],
        rho: &[E],
        u_claim: E,
        weight: RowWeight<E>,
        words: RegionRows<'a>,
        #[cfg_attr(not(feature = "vulkan"), allow(unused_mut, unused_variables))] mut device: Option<RegionWords>,
    ) -> Self {
        let eq6: [E; 64] = eq_table(rho).try_into().expect("six bound variables");
        let e6 = dot(&eq6, &eq_table(tau_j));
        let RowWeight::Eq(tau_rows) = weight;
        let rows = 1usize << tau_rows.len();
        let weight = DenseWeight::Eq { tau_rows, k: e6 };
        #[cfg(feature = "vulkan")]
        if let DenseWeight::Eq { tau_rows, .. } = &weight
            && let RegionRows::Packed([a, b, c]) = &words
            && let Some(mut session) = crate::gpu::maybe_start_zerocheck_words(device.take(), a, b, c, &eq6)
        {
            let (lo, hi) = Self::eq_factors(tau_rows, 0);
            let pending = Some(GpuSums::Eq(session.sums(lo, hi)));
            let tables = DenseTables::Gpu { session, rows, start: crate::slab::Span::now(), pending, scale: E::ONE };
            return Self { tables, weight, round: 0, u_claim, cur_t: [E::ZERO; 3], msg: [E::ZERO; 4], second: None, spare: Default::default() };
        }
        let mut region = Self {
            tables: DenseTables::Words { weights: vec![eq6], pending: Vec::new(), words },
            weight,
            round: 0,
            u_claim,
            cur_t: [E::ZERO; 3],
            msg: [E::ZERO; 4],
            second: None,
            spare: Default::default(),
        };
        if rows >= 2 {
            region.words_pass();
        }
        region
    }

    /// Bind a GPU region's variable to `r`: the device folds the tables and computes the next
    /// round's `[T0, Tinf]`, queued; [`Self::settle`] collects them.
    #[cfg(feature = "vulkan")]
    fn bind_gpu(&mut self, r: E) {
        let DenseTables::Gpu { session, pending, .. } = &mut self.tables else { unreachable!("a GPU region") };
        assert!(pending.is_none(), "a GPU region's round is settled before its bind");
        let has_next = session.len() / 2 >= 2;
        let DenseWeight::Eq { tau_rows, k } = &mut self.weight;
        let [t0, t1, tinf] = self.cur_t;
        self.u_claim = t0 ^ (r * ((t0 ^ t1) ^ ((E::ONE ^ r) * tinf)));
        *k *= E::ONE ^ tau_rows[self.round] ^ r;
        self.round += 1;
        let factors = has_next.then(|| Self::eq_factors(tau_rows, self.round));
        *pending = Some(GpuSums::Eq(session.bind(r, factors)));
    }

    /// Collect a GPU region's queued sums into the round's message; the tables come to the host
    /// once they are [`crate::gpu::ZEROCHECK_CPU_TAIL_ROWS`] long. Nothing for a CPU region.
    fn settle(&mut self) {
        #[cfg(feature = "vulkan")]
        if let DenseTables::Gpu { session, rows, start, pending, scale } = &mut self.tables
            && let Some(sums) = pending.take()
        {
            let scale = *scale;
            let sums = sums
                .wait()
                .unwrap_or_else(|e| panic!("Vulkan zerocheck round failed inside try_with_gpu scope: {e}"))
                .map(|s| s.map(|x| scale * x));
            if session.len() <= crate::gpu::ZEROCHECK_CPU_TAIL_ROWS {
                fn download_failed<T>(e: dsig_vulkan::Error) -> T {
                    panic!("Vulkan zerocheck download failed inside try_with_gpu scope: {e}")
                }
                let (tables, ms) = session.download().unwrap_or_else(download_failed);
                crate::gpu::record_zerocheck_kernel_ms(ms);
                if crate::slab::trace_enabled() {
                    let (log_rows, rounds) = (rows.trailing_zeros(), self.round);
                    crate::slab::trace("zerocheck: GPU region", *start, format_args!("2^{log_rows} rows, {rounds} rounds, kernels {ms:.3} ms"));
                }
                self.tables = DenseTables::Field(tables);
            }
            match sums {
                Some(sums) => self.set_message(sums),
                None => self.msg = [E::ZERO; 4],
            }
        }
    }

    /// Whether the tables are on the GPU.
    fn on_gpu(&self) -> bool {
        #[cfg(feature = "vulkan")]
        if let DenseTables::Gpu { .. } = self.tables {
            return true;
        }
        false
    }

    /// The tables' length.
    fn len(&self) -> usize {
        match &self.tables {
            DenseTables::Words { weights, pending, words } => words.len() / (weights.len() << pending.len()),
            DenseTables::Field(t) => t[0].len(),
            #[cfg(feature = "vulkan")]
            DenseTables::Gpu { session, .. } => session.len(),
        }
    }

    /// `[A, B, C]` at the region's point, once its tables are one entry.
    fn finals(&self) -> [E; 3] {
        match &self.tables {
            DenseTables::Words { weights, pending, words } => {
                let reader = PositionReader::new(weights, pending);
                words.sides().map(|side| {
                    let mut value = [E::ZERO];
                    if !side.is_empty() {
                        reader.read(side, &mut value, &mut Default::default());
                    }
                    value[0]
                })
            }
            DenseTables::Field(t) => [t[0][0], t[1][0], t[2].first().copied().unwrap_or(E::ZERO)],
            #[cfg(feature = "vulkan")]
            DenseTables::Gpu { .. } => unreachable!("a GPU region's tables reach the host before one entry"),
        }
    }

    /// `e` at the region's point, once its tables are one entry.
    fn final_weight(&self) -> E {
        let DenseWeight::Eq { k, .. } = &self.weight;
        *k
    }

    /// The factored `eq(tau_rows[round + 1..], .)` of the current round's pairs: `(lo, hi)`.
    fn eq_factors(tau_rows: &[E], round: usize) -> (Vec<E>, Vec<E>) {
        let rest = &tau_rows[round + 1..];
        let k = rest.len().min(DENSE_EQ_LO);
        (eq_table(&rest[..k]), eq_table(&rest[k..]))
    }

    /// Direct `T1` fallback for the 1-in-`2^320` case `tau_rows[round] == 0`.
    fn direct_t1(&self, tau_rows: &[E]) -> E {
        let eq = StreamingEq::new(&tau_rows[self.round + 1..]);
        let pairs = self.len() / 2;
        match &self.tables {
            DenseTables::Words { .. } => unreachable!("a pass over the words stores the tables of a round whose coordinate is zero"),
            DenseTables::Field(t) => Self::field_t1(&eq, pairs, t),
            #[cfg(feature = "vulkan")]
            DenseTables::Gpu { session, .. } => {
                let (t, _) = session.download().unwrap_or_else(|e| panic!("Vulkan zerocheck download failed inside try_with_gpu scope: {e}"));
                Self::field_t1(&eq, pairs, &t)
            }
        }
    }

    fn field_t1(eq: &StreamingEq<E>, pairs: usize, t: &[Vec<E>; 3]) -> E {
        (0..pairs).fold(E::ZERO, |acc, j| {
            let c1 = t[2].get(2 * j + 1).copied().unwrap_or(E::ZERO);
            acc ^ (eq.eval_at(j) * ((t[0][2 * j + 1] * t[1][2 * j + 1]) ^ c1))
        })
    }

    /// Block sums to the message at the nodes `0..=3`, recovering `T1` from `u_claim` in `O(1)`.
    fn set_message(&mut self, sums: DenseSums<E>) {
        let DenseWeight::Eq { tau_rows, k } = &self.weight;
        let tau = tau_rows[self.round];
        let [t0, _, tinf, _] = sums;
        let t1 = if tau != E::ZERO {
            (self.u_claim ^ ((E::ONE ^ tau) * t0)) * tau.inverse()
        } else {
            self.direct_t1(tau_rows)
        };
        self.set_eq_message(tau, *k, t0, t1, tinf);
    }

    fn set_eq_message(&mut self, tau: E, k: E, t0: E, t1: E, tinf: E) {
        self.cur_t = [t0, t1, tinf];
        let x2 = E::domain_node(2);
        let x3 = E::domain_node(3);
        let one_tau = E::ONE ^ tau;
        let dq = t0 ^ t1;
        let q2 = t0 ^ dq.mul_node(2) ^ tinf.mul_node(6);
        let q3 = q2 ^ dq;
        self.msg = [
            k * one_tau * t0,
            k * tau * t1,
            k * (one_tau ^ x2) * q2,
            k * (one_tau ^ x3) * q3,
        ];
    }

    /// The current round's message in one pass over the packed words, with the next round's ([`Self::second`]) or
    /// with the field tables stored. It stores them once a row variable is bound and they are at most
    /// [`WORD_ROUND_ROWS`] long, or [`WORD_ROUND_VARS`] variables are bound, and where two rounds cannot
    /// be answered: at the last variable, and where a coordinate of the two is zero (one case in `2^BITS`), so that
    /// the claim does not give `T1`.
    fn words_pass(&mut self) {
        let n = self.len();
        let DenseWeight::Eq { tau_rows, .. } = &self.weight;
        let t = self.round;
        let two = n >= 4 && (t == 0 || (n > WORD_ROUND_ROWS && t < WORD_ROUND_VARS)) && tau_rows[t] != E::ZERO && tau_rows[t + 1] != E::ZERO;
        let DenseTables::Words { weights, pending, .. } = &mut self.tables else { unreachable!("the words before the tables are stored") };
        while !pending.is_empty() && weights.len() < WORD_ROUND_WEIGHTS {
            // Two groups of `weights.len()` words become one of twice as many.
            let r = pending.remove(0);
            *weights = [E::ONE ^ r, r].into_iter().flat_map(|s| weights.iter().map(move |w| w.map(|x| s * x))).collect();
        }
        let DenseTables::Words { weights, pending, words } = &self.tables else { unreachable!() };
        let reader = PositionReader::new(weights, pending);
        let per = reader.words();
        let len = (2 * DENSE_PAIRS).min(n).min(LANE_ROWS_UNIT / per);
        let has_c = words.has_c();
        let live = [true, true, has_c];
        let sides = if has_c { 3 } else { 2 };
        dsig_field::traffic::stream(sides * n * per * 8, if two { 0 } else { sides * n * BIN_EXT_BYTES });
        let mut out: [Vec<E>; 3] = live.map(|l| if l && !two { Vec::with_capacity(n) } else { Vec::new() });
        let dst: Vec<Option<par::DisjointOut<E>>> =
            out.iter_mut().zip(live).map(|(v, l)| (l && !two).then(|| par::DisjointOut::new(v, n))).collect();
        let factors = Self::eq_factors(tau_rows, if two { t + 1 } else { t });
        let (sums, ..) = words.fold_blocks(
            len * per,
            || ([E::ZERO; 8], core::array::from_fn::<Vec<E>, 3, _>(|_| vec![E::ZERO; len]), DenseScratch::new(len / 2), <[Vec<E>; 2]>::default()),
            |(mut acc, mut v, mut s, mut room), blk, rows| {
                let at = blk * len;
                // Without a `C` side `v[2]` stays the zeros it was made with.
                for ((rows, v), d) in rows.into_iter().zip(&mut v).zip(&dst) {
                    if !rows.is_empty() {
                        reader.read(rows, v, &mut room);
                    }
                    if let Some(d) = d {
                        // SAFETY: block `blk` alone writes entries `at .. at + len <= n` of its side.
                        unsafe { d.put(at, v) };
                    }
                }
                if two {
                    let BlockWeight::Eq { lo, hi } = self.block_weight(&factors, at / 4, len / 4);
                    let mut part = [E::ZERO; 8];
                    for (q, w) in lo.chunks(QUADS).enumerate() {
                        let of = 4 * QUADS * q..4 * (QUADS * q + w.len());
                        let sums = quad_sums(w, [&v[0][of.clone()], &v[1][of.clone()], &v[2][of]]);
                        part = core::array::from_fn(|i| part[i] ^ sums[i]);
                    }
                    acc = core::array::from_fn(|i| acc[i] ^ (hi * part[i]));
                } else {
                    let part = dense_block_sums(&v[0], &v[1], &v[2], self.block_weight(&factors, at / 2, len / 2), &mut s);
                    acc[..4].iter_mut().zip(part).for_each(|(x, y)| *x ^= y);
                }
                (acc, v, s, room)
            },
            |(x, v, s, room), (y, ..)| (core::array::from_fn(|i| x[i] ^ y[i]), v, s, room),
        );
        drop(dst);
        if two {
            let ([t0, tinf], second) = two_rounds(sums, tau_rows[t + 1]);
            self.second = Some(second);
            self.set_message([t0, E::ZERO, tinf, E::ZERO]);
        } else {
            for (v, l) in out.iter_mut().zip(live) {
                if l {
                    // SAFETY: the blocks tile `0 .. n` and every one was written.
                    unsafe { v.set_len(n) };
                }
            }
            self.tables = DenseTables::Field(out);
            self.set_message([sums[0], sums[1], sums[2], sums[3]]);
        }
    }

    /// The weight of the block of `pairs` pairs from pair `x0`.
    fn block_weight<'b>(&self, (lo, hi): &'b (Vec<E>, Vec<E>), x0: usize, pairs: usize) -> BlockWeight<'b, E> {
        let off = x0 % lo.len();
        BlockWeight::Eq { lo: &lo[off..off + pairs], hi: hi[x0 / lo.len()] }
    }

    /// Bind the current round's variable to `r`: field tables fold in one pass that reads the next round's
    /// message off each folded block; the packed words are read again only when the next round waits for it.
    fn bind(&mut self, r: E) {
        #[cfg(feature = "vulkan")]
        if matches!(self.tables, DenseTables::Gpu { .. }) {
            return self.bind_gpu(r);
        }
        let h = self.len() / 2;
        let len = (2 * DENSE_PAIRS).min(h);
        let has_next = h >= 2;
        // The weight and unscaled claim first: `k` takes the bound variable's factor.
        let DenseWeight::Eq { tau_rows, k } = &mut self.weight;
        let [t0, t1, tinf] = self.cur_t;
        self.u_claim = t0 ^ (r * ((t0 ^ t1) ^ ((E::ONE ^ r) * tinf)));
        *k *= E::ONE ^ tau_rows[self.round] ^ r;
        self.round += 1;
        if let DenseTables::Words { pending, .. } = &mut self.tables {
            pending.push(r);
            if !has_next {
                self.msg = [E::ZERO; 4];
            } else if let Some(second) = self.second.take() {
                let [t0, tinf] = second_round(second, r);
                self.set_message([t0, E::ZERO, tinf, E::ZERO]);
            } else {
                self.words_pass();
            }
            return;
        }
        let DenseWeight::Eq { tau_rows, .. } = &self.weight;
        let factors = has_next.then(|| Self::eq_factors(tau_rows, self.round));
        let DenseTables::Field(src) = &self.tables else { unreachable!("the packed rows and the device's tables are bound above") };
        // Table `i` of `out` is written when `live[i]`: `out[2]` is `C`, unless the region has none.
        let live = [true, true, !src[2].is_empty()];
        let sides = live.iter().filter(|&&l| l).count();
        dsig_field::traffic::stream(2 * sides * h * BIN_EXT_BYTES, sides * h * BIN_EXT_BYTES);
        // Short tables of the round before last are written again: a round's tables are at most half
        // theirs, so no later round allocates (fresh tables each round cost page faults that grow with the
        // threads).
        let mut out: [Vec<E>; 3] = core::array::from_fn(|i| {
            let mut v = core::mem::take(&mut self.spare[i]);
            v.clear();
            if live[i] && v.capacity() < h {
                v = Vec::with_capacity(h);
            }
            v
        });
        let dst: Vec<Option<par::DisjointOut<E>>> =
            out.iter_mut().zip(live).map(|(v, l)| l.then(|| par::DisjointOut::new(v, h))).collect();
        let sums = par::fold_range(
            h / len,
            1,
            || ([E::ZERO; 4], core::array::from_fn::<Vec<E>, 3, _>(|_| vec![E::ZERO; len]), DenseScratch::new(len / 2)),
            |(acc, mut t, mut s), blk| {
                let at = blk * len;
                for (src, t) in src.iter().zip(&mut t).take(sides) {
                    fold_slice(&src[2 * at..2 * (at + len)], r, t);
                }
                for (i, d) in dst.iter().enumerate() {
                    if let Some(d) = d {
                        // SAFETY: block `blk` alone writes entries `at .. at + len <= h` of table `i`.
                        unsafe { d.put(at, &t[i]) };
                    }
                }
                let part = match &factors {
                    Some(factors) => dense_block_sums(&t[0], &t[1], &t[2], self.block_weight(factors, at / 2, len / 2), &mut s),
                    None => [E::ZERO; 4],
                };
                (add_sums(acc, part), t, s)
            },
            |(x, t, s), (y, _, _)| (add_sums(x, y), t, s),
        )
        .0;
        drop(dst);
        for (v, l) in out.iter_mut().zip(live) {
            if l {
                // SAFETY: the blocks tile `0 .. h` and every one was written.
                unsafe { v.set_len(h) };
            }
        }
        if let DenseTables::Field(old) = core::mem::replace(&mut self.tables, DenseTables::Field(out)) {
            self.spare = if old[0].len() * E::BYTES <= SPARE_COLUMN_BYTES { old } else { Default::default() };
        }
        if has_next {
            self.set_message(sums);
        } else {
            self.msg = [E::ZERO; 4];
        }
    }
}

/// A system's flat rows for the device as they are ([`crate::gpu::RowTerms`]): row `i`'s side
/// `s` weighs `eq(r, flat_base + i) sides[s]` (its `eq` factor and the three scaled sides pushed
/// onto `tables`); each shift's group is `base` plus its number in `shifts`. `None` without
/// flat rows.
#[cfg(feature = "vulkan")]
fn flat_row_terms<'s, E: ChallengeField>(sys: &'s WordSystem, r: &[E], sides: [E; 3], shifts: &mut ShiftIndex<'_, E>, base: usize, tables: &mut Vec<E>) -> Option<crate::gpu::RowTerms<'s>> {
    const CHUNK: usize = 1 << 14;
    let f = sys.consts.len();
    if f == 0 {
        return None;
    }
    let layout = RowLayout::from_system(sys);
    let fv = layout.flat_vars;
    let flat_scale = eq_at_index(&r[fv..], layout.flat_base >> fv);
    let eq_flat = eq_table(&r[..fv]);
    let (eq_at, side_at) = (tables.len() as u32, (tables.len() + f) as u32);
    tables.extend_from_slice(&eq_flat[..f]);
    tables.extend(sides.map(|s| flat_scale * s));
    let terms = &sys.terms[..sys.row_offs[3 * f] as usize];
    // Each shift of the terms with its number of terms, in increasing packed order.
    let count = |set: &mut Vec<(u32, u32)>, op: u32, n: u32| match set.binary_search_by_key(&op, |e| e.0) {
        Ok(at) => set[at].1 += n,
        Err(at) => set.insert(at, (op, n)),
    };
    let ops: Vec<(u32, u32)> = par::fold_range(
        terms.len().div_ceil(CHUNK),
        1,
        Vec::new,
        |mut set, c| {
            let part = &terms[c * CHUNK..((c + 1) * CHUNK).min(terms.len())];
            let mut k = 0;
            while k < part.len() {
                let op = part[k].op;
                let run = part[k..].iter().take_while(|t| t.op == op).count();
                count(&mut set, op, run as u32);
                k += run;
            }
            set
        },
        |mut a, b| {
            b.into_iter().for_each(|(op, n)| count(&mut a, op, n));
            a
        },
    );
    // SAFETY: `PackedWordTerm` is `repr(C)` of two `u32`s (8 bytes, asserted at its
    // definition), so its slice is the `u32` slice twice as long.
    let words: &[u32] = unsafe { core::slice::from_raw_parts(terms.as_ptr().cast::<u32>(), 2 * terms.len()) };
    Some(crate::gpu::RowTerms {
        terms: words,
        offsets: &sys.row_offs[..=3 * f],
        sides: 3,
        a_at: eq_at,
        b_at: side_at,
        ops: ops.into_iter().map(|(op, n)| (op, (base + shifts.index(op)) as u32, n)).collect(),
    })
}

/// The step weights `W_step(j, w) = sum_op P_op[j] Q_op[w]` as a block the device expands into
/// entries ([`crate::gpu::BlockExpand`]), each a `(word, a, b)` pair of indices into the returned
/// factor table under its shift's number: a flat row's term `eq_flat[i] scaled[side]` (the flat
/// rows' terms as they are, [`crate::gpu::RowTerms`]), a job's instance `s_r c` (an affine run a
/// job); the shifts' bit profiles `P_op` beside them. The CPU sums the same products into `Q_op`
/// ([`factor_word_step_weights`]).
#[cfg(feature = "vulkan")]
fn word_step_entries<'s, E: ChallengeField>(
    sys: &'s WordSystem,
    eq_r_j: &[E],
    r_i: &[E],
    scale_data: E,
    gamma: E,
    lin: Option<Lin<'s, E>>,
) -> (Vec<[E; 64]>, crate::gpu::BlockExpand<'s>, Vec<E>) {
    let layout = RowLayout::from_system(sys);
    let g1 = scale_data * gamma;
    let sides = [scale_data, g1, g1 * gamma];
    let mut shifts = ShiftIndex::new(eq_r_j);
    let mut tables: Vec<E> = Vec::new();
    let mut rows: Vec<crate::gpu::RowTerms<'s>> = flat_row_terms(sys, r_i, sides, &mut shifts, 0, &mut tables).into_iter().collect();
    let (inst_weights, jobs) = block_ref_jobs(sys, &layout, r_i, sides, &mut shifts);
    let inst_at: Vec<u32> = inst_weights
        .iter()
        .map(|s| {
            tables.extend_from_slice(s);
            (tables.len() - s.len()) as u32
        })
        .collect();
    let mut runs = Vec::with_capacity(jobs.iter().map(Vec::len).sum());
    for (oi, js) in jobs.iter().enumerate() {
        for j in js {
            runs.push([oi as u32, j.off as u32, j.stride as u32, j.count as u32, inst_at[j.weights], tables.len() as u32]);
            tables.push(j.c);
        }
    }
    let mut p_ops = shifts.p_ops;
    // The linear rows at their own point `(tau_j, tau_i)`, after the product rows' shifts: their
    // `C` sides weigh `gamma^5` and their shifts' bit profiles are at `tau_j`
    // ([`factor_word_step_weights`]).
    if let Some(Lin { sys: lsys, tau }) = lin {
        let eq_tau_j = eq_table(&tau[..BIT_VARS]);
        let mut lshifts = ShiftIndex::new(&eq_tau_j);
        let c_side = sides[2] * gamma * gamma * gamma;
        rows.extend(flat_row_terms(lsys, &tau[BIT_VARS..], [E::ZERO, E::ZERO, c_side], &mut lshifts, p_ops.len(), &mut tables));
        p_ops.extend(lshifts.p_ops);
    }
    assert!(tables.len() <= u32::MAX as usize, "factor tables indexed by u32");
    (p_ops, crate::gpu::BlockExpand { runs, rows }, tables)
}

/// [`prove_word_inner_factored`] without lanes on the device of a scope: the step weights go
/// there as entries by shift ([`word_step_entries`]), each shift's bit profile is its 64 cross
/// sums against the segment's words, and after the six bit rounds the device builds `w_word` at
/// the shifts' bit-round values and runs the word rounds; the words cross the bus once. `None`
/// (nothing sent) outside a scope.
#[cfg(feature = "vulkan")]
#[allow(clippy::too_many_arguments)]
fn prove_word_inner_on_device<E: ChallengeField>(
    sys: &WordSystem,
    eq_r_j: &[E],
    r_i: &[E],
    scale_data: E,
    gamma: E,
    lin: Option<Lin<'_, E>>,
    seg_words: &[u64],
    label: &[u8],
    tx: &mut Tx<'_, E>,
) -> Option<(Vec<[E; 2]>, Vec<E>, E)> {
    let mut phase = crate::slab::PhaseTimer::start();
    let mut p_ops = Vec::new();
    let (gpu, placed) = crate::gpu::maybe_word_inner_block(seg_words, || {
        let (p, expand, tables) = word_step_entries(sys, eq_r_j, r_i, scale_data, gamma, lin);
        if crate::slab::trace_enabled() {
            let runs: usize = expand.runs.iter().map(|r| r[3] as usize).sum();
            let terms: usize = expand.rows.iter().map(|r| r.terms.len() / 2).sum();
            eprintln!(
                "word inner on the device: {} shifts, {} affine runs of {runs} entries, {terms} row terms, {} factors, {} words",
                p.len(),
                expand.runs.len(),
                tables.len(),
                seg_words.len()
            );
        }
        p_ops = p;
        (expand, tables)
    })?;
    phase.lap("word inner: step weight entries and bit profiles on the device");
    // A shift's group is its number; a shift with no entry has no group and a zero profile.
    let mut s_ops: Vec<Vec<E>> = (0..p_ops.len())
        .map(|oi| match placed.raw.binary_search(&(oi as u32)) {
            Ok(g) => placed.sums[64 * g..64 * g + 64].to_vec(),
            Err(_) => vec![E::ZERO; 64],
        })
        .collect();
    let mut p_vecs: Vec<Vec<E>> = p_ops.iter().map(|p| p.to_vec()).collect();
    let mut rounds = Vec::with_capacity(BIT_VARS + seg_words.len().trailing_zeros() as usize);
    let mut point = Vec::with_capacity(rounds.capacity());
    for _ in 0..BIT_VARS {
        let mut msg = [E::ZERO; 2];
        for (p, s) in p_vecs.iter().zip(&s_ops) {
            let [c0, c2] = pair_products_c02(p, s);
            msg[0] ^= c0;
            msg[1] ^= c2;
        }
        rounds.push(tx.send_pair(label, msg));
        let r = tx.draw_challenge();
        point.push(r);
        for p in &mut p_vecs {
            *p = fold(p, r);
        }
        for s in &mut s_ops {
            *s = fold(s, r);
        }
    }
    let eq_j: [E; 64] = eq_table(&point[..BIT_VARS]).try_into().expect("64 bit weights");
    let scales: Vec<E> = placed.raw.iter().map(|&g| p_vecs.get(g as usize).map_or(E::ZERO, |p| p[0])).collect();
    let seg_val = crate::quad::prove_c02_rounds_on_wiring_block(
        &gpu,
        0,
        &scales,
        seg_words,
        &eq_j,
        || unreachable!("an explicit scope's word rounds finish on the device"),
        label,
        tx,
        &mut rounds,
        &mut point,
    )
    .expect("the device holds the segment's block");
    phase.lap("word inner: word rounds on the device");
    Some((rounds, point, seg_val))
}

/// Word-granular shift-profiled inner sumcheck (`64×` inner RAM & `clmul` cut, 0 wire change):
///
/// 1. Factors `W_step(j, w) = sum_{op} P_op[j] * Q_op[w]` over distinct [`ShiftOp`]s.
/// 2. Streams packed `u64` words through `transpose64` + 2.5 KiB L1-resident [`WordBitMap::eval8`]
///    to build 64-entry bit profiles `S_op[0..64]` without ever allocating `2^{6 + wv}` bit-level
///    `BinExt` arrays (`5,120 B`/word -> `80 B`/word).
/// 3. Runs the 6 bit-in-word rounds on length-`64 -> 1` vectors, then materializes word-granular
///    `w_word` and `m_word` (length `2^wv`) via 8-wide `WordBitMap::eval8` and finishes the `wv`
///    word rounds.
#[allow(clippy::too_many_arguments)]
fn prove_word_inner_factored<E: ChallengeField>(
    sys: &WordSystem,
    eq_r_j: &[E],
    r_i: &[E],
    scale_data: E,
    gamma: E,
    seg_words: &[u64],
    eq_rho_lane: Option<&[E]>,
    lin: Option<Lin<'_, E>>,
    label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (Vec<[E; 2]>, Vec<E>, E) {
    #[cfg(feature = "vulkan")]
    if eq_rho_lane.is_none()
        && let Some(out) = prove_word_inner_on_device(sys, eq_r_j, r_i, scale_data, gamma, lin, seg_words, label, tx)
    {
        return out;
    }
    let wv = sys.transparent_word_vars();
    let num_words = 1usize << wv;
    let mut phase = crate::slab::PhaseTimer::start();
    let mut inner = WordInner::start(sys, eq_r_j, r_i, scale_data, gamma, seg_words, eq_rho_lane, lin, &mut phase);
    // Step 2: Run the 6 bit-in-word sumcheck rounds (`64 -> 32 -> ... -> 1`).
    let mut rounds = Vec::with_capacity(BIT_VARS + wv);
    let mut point = Vec::with_capacity(BIT_VARS + wv);
    for _ in 0..BIT_VARS {
        rounds.push(tx.send_pair(label, inner.bit_message()));
        let r = tx.draw_challenge();
        point.push(r);
        inner.bind_bit(r);
    }

    phase.lap("word inner: six bit rounds");
    // Step 3: Materialize word-granular `w_word` and `m_word` (`40 B`/word instead of `2,560 B`/word).
    let w_word = inner.word_weights(num_words);

    let eq_j: [E; 64] = eq_table(&point[..BIT_VARS]).try_into().expect("64 bit weights");
    // Without lanes `m_word` is the segment's words at `eq_j`: the word rounds read it off the
    // words (on a GPU the device expands them, `8 B` a word over the bus).
    if eq_rho_lane.is_none() {
        phase.lap("word inner: word tables");
        let (mut word_rounds, mut word_point) = (Vec::with_capacity(wv), Vec::with_capacity(wv));
        let start = tx.round_start(seg_words.len().trailing_zeros() as usize);
        let (_, seg_val) = crate::quad::c02_rounds_on_words(w_word, seg_words, &eq_j, start, |msg| {
            word_rounds.push(tx.send_pair(label, msg));
            let r = tx.draw_challenge();
            word_point.push(r);
            r
        });
        phase.lap("word inner: word rounds");
        rounds.extend(word_rounds);
        point.extend(word_point);
        return (rounds, point, seg_val);
    }
    let m_word = inner.word_values(&eq_j, seg_words, eq_rho_lane, wv);

    phase.lap("word inner: word tables");
    // Step 4: Run the remaining `wv` word rounds on `w_word, m_word`.
    let (word_rounds, word_point, seg_val) = crate::quad::prove_c02_rounds(w_word, m_word, label, tx);
    phase.lap("word inner: word rounds");
    rounds.extend(word_rounds);
    point.extend(word_point);
    (rounds, point, seg_val)
}

/// An inner sum-check of `sum_(j, w) W_step(j, w) m(j, w)` before and through its six rounds over the bits of a word: the step
/// weight factored by shift, and by shift the 64 sums of the segment's bits it weighs ([`prove_word_inner_factored`]). After those
/// rounds it gives the two tables of the rounds over the words.
struct WordInner<E: ChallengeField> {
    factored: FactoredWordWeights<E>,
    /// The segment folded over its lanes on the device that holds it, when it did.
    folded: Option<Vec<E>>,
    /// By shift: the weight's bit profile and the segment's, each bound to the challenges so far.
    p_vecs: Vec<Vec<E>>,
    s_ops: Vec<Vec<E>>,
}

impl<E: ChallengeField> WordInner<E> {
    #[allow(clippy::too_many_arguments)]
    fn start(
        sys: &WordSystem,
        eq_r_j: &[E],
        r_i: &[E],
        scale_data: E,
        gamma: E,
        seg_words: &[u64],
        eq_rho_lane: Option<&[E]>,
        lin: Option<Lin<'_, E>>,
        phase: &mut crate::slab::PhaseTimer,
    ) -> Self {
        let wv = sys.transparent_word_vars();
        let num_words = 1usize << wv;
        // The segment folded over its lanes on the device that holds it: `folded[64 w + b]` is bit `b`
        // of word `w` at the lanes' point, which both the bit profiles and the word table are read off.
        #[cfg(feature = "vulkan")]
        let folded: Option<Vec<E>> = eq_rho_lane.and_then(|eq_l| crate::gpu::maybe_lane_fold(seg_words, num_words, || eq_l.to_vec()));
        #[cfg(not(feature = "vulkan"))]
        let folded: Option<Vec<E>> = None;
        phase.lap("word inner: lanes folded on the device");
        let transpose = folded.is_none() && eq_rho_lane.is_some_and(|lanes| lanes.len() >= num_words);
        let factored = factor_word_step_weights(sys, eq_r_j, r_i, scale_data, gamma, transpose, lin);
        if crate::slab::trace_enabled() {
            let dense = factored.q_ops.iter().filter(|q| matches!(q, WordCoefficients::Dense(_))).count();
            let entries: usize = factored.q_ops.iter().map(|q| if let WordCoefficients::Sparse(row) = q { row.len() } else { 0 }).sum();
            eprintln!("word inner: {} shifts, {dense} dense, sparse entries {entries}, {} words", factored.q_ops.len(), 1usize << wv);
        }
        phase.lap("word inner: factored step weights");
        let k_op = factored.p_ops.len();

        // Step 1: Build 64-entry bit profiles `s_ops[0..k_op]` with zero `64 * num_words` allocation.
        let s_ops: Vec<Vec<E>> = if k_op == 0 {
            Vec::new()
        } else {
            match eq_rho_lane {
                _ if let Some(folded) = &folded => par::map_range(k_op, 1, |oi| {
                    let mut s = vec![E::ZERO; 64];
                    factored.q_ops[oi].for_nonzero(|w, c| mul_add_slice(c, &folded[64 * w..64 * w + 64], &mut s));
                    s
                }),
                None => {
                    debug_assert_eq!(seg_words.len(), num_words);
                    // A dense shift batch by batch of 64 words, a sparse one 64 of its entries at a time.
                    const CHUNK: usize = 1 << 12;
                    let add = |mut a: [E; 64], b: [E; 64]| {
                        a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
                        a
                    };
                    let sums = |n: usize, part: &(dyn Fn(usize, usize) -> [E; 64] + Sync)| {
                        par::fold_range(n.div_ceil(CHUNK), 1, || [E::ZERO; 64], |acc, c| add(acc, part(c * CHUNK, CHUNK.min(n - c * CHUNK))), add)
                    };
                    factored
                        .q_ops
                        .iter()
                        .map(|q| {
                            match q {
                                WordCoefficients::Dense(row) => {
                                    sums(num_words, &|at, len| bit_column_sums(len, |k, out| out.copy_from_slice(&row[at + k..at + k + out.len()]), |k| seg_words[at + k]))
                                }
                                WordCoefficients::Sparse(row) => {
                                    sums(row.len(), &|at, len| bit_column_sums(len, |k, out| out.copy_from_slice(&row.values[at + k..at + k + out.len()]), |k| seg_words[row.words[at + k]]))
                                }
                            }
                            .to_vec()
                        })
                        .collect()
                }
                Some(eq_l) => {
                    let num_lanes = eq_l.len();
                    debug_assert_eq!(seg_words.len(), num_lanes * num_words);
                    if num_lanes < num_words {
                        // Lane-outer: transpose 64-word batches per lane with prebuilt 2.5 KiB `WordBitMap`s.
                        let word_batches = num_words.div_ceil(64);
                        let batch_maps: Vec<Vec<(usize, WordBitMap<E>)>> = (0..word_batches)
                            .map(|b| {
                                let lo = b * 64;
                                let take = (num_words - lo).min(64);
                                let mut out = Vec::new();
                                for oi in 0..k_op {
                                    if let Some(map) = factored.q_ops[oi].bit_map(lo, take) {
                                        out.push((oi, map));
                                    }
                                }
                                out
                            })
                            .collect();
                        par::fold_range(
                            num_lanes,
                            1,
                            || (vec![vec![E::ZERO; 64]; k_op], vec![[E::ZERO; 64]; k_op]),
                            |(mut acc, mut tmp), lane| {
                                let el = eq_l[lane];
                                if el == E::ZERO {
                                    return (acc, tmp);
                                }
                                for t in &mut tmp {
                                    t.fill(E::ZERO);
                                }
                                let lane_base = lane << wv;
                                for b in 0..word_batches {
                                    if batch_maps[b].is_empty() {
                                        continue;
                                    }
                                    let lo = b * 64;
                                    let take = (num_words - lo).min(64);
                                    let mut planes = [0u64; 64];
                                    let mut or_all = 0u64;
                                    for (i, slot) in planes.iter_mut().take(take).enumerate() {
                                        let w = seg_words[lane_base + lo + i];
                                        *slot = w;
                                        or_all |= w;
                                    }
                                    if or_all == 0 {
                                        continue;
                                    }
                                    transpose64(&mut planes);
                                    for (oi, map) in &batch_maps[b] {
                                        let dst = &mut tmp[*oi];
                                        for c in 0..8usize {
                                            let chunk: &[u64; 8] = planes[8 * c..8 * c + 8].try_into().unwrap();
                                            if chunk.iter().any(|&x| x != 0) {
                                                let ev = map.eval8(chunk);
                                                for i in 0..8 {
                                                    dst[8 * c + i] ^= ev[i];
                                                }
                                            }
                                        }
                                    }
                                }
                                for oi in 0..k_op {
                                    mul_add_slice(el, &tmp[oi], &mut acc[oi]);
                                }
                                (acc, tmp)
                            },
                            |(mut a, tmp), (b, _)| {
                                for (x, y) in a.iter_mut().zip(&b) {
                                    for (u, v) in x.iter_mut().zip(y) {
                                        *u ^= *v;
                                    }
                                }
                                (a, tmp)
                            },
                        )
                        .0
                    } else {
                        // Word-outer: prebuild 2.5 KiB `WordBitMap`s over 64-lane batches of `eq_l`,
                        // fold each active word `w` into a stack-local `[E; 64]` in L1, and accumulate.
                        let lane_batches = num_lanes.div_ceil(64);
                        let lane_maps: Vec<WordBitMap<E>> = (0..lane_batches)
                            .map(|b| {
                                let lo = b * 64;
                                let take = (num_lanes - lo).min(64);
                                let mut wts = [E::ZERO; 64];
                                wts[..take].copy_from_slice(&eq_l[lo..lo + take]);
                                WordBitMap::new(&wts)
                            })
                            .collect();
                        par::fold_range(
                            num_words,
                            4,
                            || (vec![vec![E::ZERO; 64]; k_op], [E::ZERO; 64]),
                            |(mut acc, mut m_w), w| {
                                if factored.word_terms[w].is_empty() {
                                    return (acc, m_w);
                                }
                                m_w.fill(E::ZERO);
                                let mut any = false;
                                for (b, map) in lane_maps.iter().enumerate() {
                                    let lo = b * 64;
                                    let take = (num_lanes - lo).min(64);
                                    let mut planes = [0u64; 64];
                                    let mut or_all = 0u64;
                                    for (i, dst) in planes.iter_mut().take(take).enumerate() {
                                        let val = seg_words[((lo + i) << wv) | w];
                                        *dst = val;
                                        or_all |= val;
                                    }
                                    if or_all == 0 {
                                        continue;
                                    }
                                    any = true;
                                    transpose64(&mut planes);
                                    for c in 0..8usize {
                                        let chunk: &[u64; 8] = planes[8 * c..8 * c + 8].try_into().unwrap();
                                        if chunk.iter().any(|&x| x != 0) {
                                            let ev = map.eval8(chunk);
                                            for i in 0..8 {
                                                m_w[8 * c + i] ^= ev[i];
                                            }
                                        }
                                    }
                                }
                                if any {
                                    for &(oi, coeff) in &factored.word_terms[w] {
                                        mul_add_slice(coeff, &m_w, &mut acc[oi]);
                                    }
                                }
                                (acc, m_w)
                            },
                            |(mut a, m_w), (b, _)| {
                                for (x, y) in a.iter_mut().zip(&b) {
                                    for (u, v) in x.iter_mut().zip(y) {
                                        *u ^= *v;
                                    }
                                }
                                (a, m_w)
                            },
                        )
                        .0
                    }
                }
            }
        };

        phase.lap("word inner: bit profiles");
        let p_vecs = factored.p_ops.iter().map(|p| p.to_vec()).collect();
        Self { factored, folded, p_vecs, s_ops }
    }

    /// The message of the next round over a bit of the word.
    fn bit_message(&self) -> [E; 2] {
        let mut msg = [E::ZERO; 2];
        for (p, s) in self.p_vecs.iter().zip(&self.s_ops) {
            let [c0, c2] = pair_products_c02(p, s);
            msg[0] ^= c0;
            msg[1] ^= c2;
        }
        msg
    }

    /// Bind that bit to `r`.
    fn bind_bit(&mut self, r: E) {
        for p in &mut self.p_vecs {
            *p = fold(p, r);
        }
        for s in &mut self.s_ops {
            *s = fold(s, r);
        }
    }

    /// After the six bits: the step weight by word.
    fn word_weights(&self, num_words: usize) -> Vec<E> {
        par::fill_vec(num_words, E::ZERO, 1 << 12, |off, chunk| {
            for (oi, pv) in self.p_vecs.iter().enumerate() {
                let p0 = pv[0];
                if p0 != E::ZERO {
                    self.factored.q_ops[oi].add_scaled_at(p0, off, chunk);
                }
            }
        })
    }

    /// After the six bits, bound to the point whose `eq` table is `eq_j`: the segment by word, its lanes at `eq_rho_lane`.
    fn word_values(&self, eq_j: &[E; 64], seg_words: &[u64], eq_rho_lane: Option<&[E]>, wv: usize) -> Vec<E> {
        let num_words = 1usize << wv;
        let folded = &self.folded;
        let lut_j = WordBitMap::new(eq_j);
        let eval_words = |src: &[u64], out: &mut [E]| {
            let mut chunks = out.chunks_exact_mut(8);
            let mut idx = 0usize;
            for chunk in &mut chunks {
                let w8: [u64; 8] = core::array::from_fn(|k| src[idx + k]);
                if w8.iter().any(|&w| w != 0) {
                    chunk.copy_from_slice(&lut_j.eval8(&w8));
                } else {
                    chunk.fill(E::ZERO);
                }
                idx += 8;
            }
            for o in chunks.into_remainder() {
                let w = src[idx];
                *o = if w == 0 { E::ZERO } else { lut_j.eval(w) };
                idx += 1;
            }
        };
        match eq_rho_lane {
            _ if let Some(folded) = folded => par::map_range(num_words, 64, |w| dot(eq_j, &folded[64 * w..64 * w + 64])),
            None => {
                let mut out = vec![E::ZERO; num_words];
                eval_words(seg_words, &mut out);
                out
            }
            Some(eq_l) => par::fold_range(
                eq_l.len(),
                16,
                || (vec![E::ZERO; num_words], vec![E::ZERO; num_words]),
                |(mut acc, mut lane_buf), lane| {
                    let el = eq_l[lane];
                    if el == E::ZERO {
                        return (acc, lane_buf);
                    }
                    let base = lane << wv;
                    eval_words(&seg_words[base..base + num_words], &mut lane_buf);
                    mul_add_slice(el, &lane_buf, &mut acc);
                    (acc, lane_buf)
                },
                |(mut a, tmp), (b, _)| {
                    for (x, y) in a.iter_mut().zip(&b) {
                        *x ^= *y;
                    }
                    (a, tmp)
                },
            )
            .0,
        }
    }
}

/// One region of a transparent outer zerocheck: `2^(w_m - 6)` packed word rows (row index the
/// low variables after the six bit variables) with row weights `rows` (without `eq(tau_j, .)`),
/// scaled by `weight`.
struct OuterRegion<'a, E: ChallengeField> {
    w_m: usize,
    weight: E,
    rows: RowWeight<E>,
    words: RegionRows<'a>,
    /// The three sides already on the device ([`lane_sides`]); the host's are then empty.
    device: Option<RegionWords>,
}

/// The three sides of `sys`'s rows in every lane of `seg_words` ([`WordSystem::eval_lane_rows`]):
/// on the device that holds the segment, when it takes the region, else on the host; there a region
/// of more than twice [`WORD_ROUND_ROWS`] flat rows is made as the passes read it.
fn lane_sides<'a>(sys: &'a WordSystem, seg_words: &'a [u64], lane_stride: usize, num_lanes: usize, row_vars: usize) -> (RegionRows<'a>, Option<RegionWords>) {
    assert_eq!(seg_words.len(), num_lanes * lane_stride, "a segment of whole lanes");
    #[cfg(feature = "vulkan")]
    if num_lanes << row_vars >= DENSE_ALONE
        && let Some(words) = crate::gpu::maybe_lane_rows(seg_words, lane_stride, num_lanes, row_vars, || sys.device_rows())
    {
        return (RegionRows::Packed(Default::default()), Some(words));
    }
    let rows = RegionRows::Lanes { sys, seg: seg_words, lane_stride, row_vars };
    #[cfg(feature = "vulkan")]
    let host = !crate::gpu::in_scope();
    #[cfg(not(feature = "vulkan"))]
    let host = true;
    if host && sys.blocks.is_empty() && rows.len() > 2 * WORD_ROUND_ROWS { (rows, None) } else { (rows.pack(), None) }
}

/// The transparent outer zerocheck of one or more regions over `w_max` shared rounds:
/// `sum_{x in {0,1}^W} sum_m weight_m chi_m(x_{w_m..W}) eq(tau_<6, x_<6) e_m(x_{6..w_m}) (A_m B_m + C_m)(x_<w_m) = 0`
/// with `chi_m(y) = prod_q eq(tau_q, y_q) (1 + y_q)` the zero-suffix selector of a smaller region
/// (`O(sum_m 2^{w_m})` work, nothing padded to `2^W`). Rounds `0..6` from the bit sums, then
/// the dense rounds ([`DenseRegion`]); a region whose tables reach one entry at round `w_m` joins
/// one scalar that the later rounds carry. Returns the round messages as sent, the point and
/// each region's `(A, B, C)` there.
fn prove_outer_zerocheck<E: ChallengeField>(
    w_max: usize,
    tau: &[E],
    regions: Vec<OuterRegion<'_, E>>,
    label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (Vec<Vec<E>>, Vec<E>, Vec<[E; 3]>) {
    assert_eq!(tau.len(), w_max);
    prove_joint_outer(tau, regions, Vec::new(), label, tx)
}

/// Mixed ragged degree-three zerocheck. The packed regions contain
/// little-endian Boolean bits in words; the field regions start dense.
/// Each triple of equal-length power-of-two tables (A,B,C) contributes
/// eq(tau,x) (A(x) B(x) + C(x)), scaled by successive powers of alpha in
/// packed-then-field order. Missing high variables select the zero suffix.
/// Returns the common messages, point and final triples in the same order.
pub fn prove_mixed_zerocheck<E: ChallengeField>(
    tau: &[E],
    alpha: E,
    words: Vec<[Vec<u64>; 3]>,
    fields: Vec<[Vec<E>; 3]>,
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<Vec<E>>, Vec<E>, Vec<[E; 3]>) {
    prove_mixed_zerocheck_in(tau, alpha, words, fields, label, &mut Tx::plain(t))
}

/// [`prove_mixed_zerocheck`] in the mode of `tx`: the messages are returned as sent, the final
/// triples as they are.
pub fn prove_mixed_zerocheck_in<E: ChallengeField>(
    tau: &[E],
    alpha: E,
    words: Vec<[Vec<u64>; 3]>,
    fields: Vec<[Vec<E>; 3]>,
    label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (Vec<Vec<E>>, Vec<E>, Vec<[E; 3]>) {
    let mut power = E::ONE;
    let mut next = || {
        let scale = power;
        power *= alpha;
        scale
    };
    let packed = words.into_iter().map(|[a_words, b_words, c_words]| {
        let w_m = BIT_VARS + a_words.len().trailing_zeros() as usize;
        OuterRegion { w_m, weight: next(), rows: RowWeight::Eq(tau[BIT_VARS..w_m].to_vec()), words: RegionRows::Packed([a_words, b_words, c_words]), device: None }
    }).collect();
    let dense = fields.into_iter().map(|tables| (next(), tables)).collect();
    prove_joint_outer(tau, packed, dense, label, tx)
}

fn prove_joint_outer<E: ChallengeField>(
    tau: &[E],
    regions: Vec<OuterRegion<'_, E>>,
    fields: Vec<(E, [Vec<E>; 3])>,
    label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (Vec<Vec<E>>, Vec<E>, Vec<[E; 3]>) {
    let w_max = tau.len();
    let k_words = regions.len();
    let k_total = k_words + fields.len();
    let x2 = E::domain_node(2);
    let x3 = E::domain_node(3);
    // Active regions omit the missing high variables; their pins contribute
    // the suffix factor until they finish. A finished region contributes
    // eq(tau_j, r_j) (1+r_j) for each remaining variable.
    let mut suf = vec![E::ONE; w_max + 1];
    for q in (0..w_max).rev() {
        suf[q] = suf[q + 1] * (E::ONE ^ tau[q]);
    }
    let mut finals = vec![[E::ZERO; 3]; k_total];
    let mut finished = E::ZERO;
    let mut active = Vec::with_capacity(k_total);
    let mut finish = |m: usize, weight: E, dense: &DenseRegion<'_, E>| {
        let fin = dense.finals();
        finals[m] = fin;
        weight * dense.final_weight() * ((fin[0] * fin[1]) ^ fin[2])
    };
    for (i, (weight, tables)) in fields.into_iter().enumerate() {
        let m = k_words + i;
        let vars = tables[0].len().trailing_zeros() as usize;
        let dense = DenseRegion::from_fields(&tau[..vars], tables);
        if vars == 0 {
            finished ^= finish(m, weight, &dense);
        } else {
            active.push((m, weight, weight * suf[vars], dense));
        }
    }

    // While field regions bind the first six variables one by one, the
    // packed regions answer the same challenges from 729 ternary sums.
    let mut phase = crate::slab::PhaseTimer::start();
    let mut acc = vec![E::ZERO; TERN];
    let mut packed = Vec::with_capacity(k_words);
    for mut reg in regions {
        let words_m = 1usize << (reg.w_m - BIT_VARS);
        assert!(reg.device.is_some() || reg.words.len() == words_m);
        if let RegionRows::Packed([a, b, c]) = &reg.words {
            assert!(b.len() == a.len() && c.len() == a.len(), "three sides of one length");
        }
        let RowWeight::Eq(tau_rows) = &reg.rows;
        assert_eq!(tau_rows.len(), reg.w_m - BIT_VARS);
        let scale = reg.weight * suf[reg.w_m];
        // A region the device takes uploads its words once: its bit sums run there and its
        // session starts there from the same words after the six bit rounds.
        #[cfg(feature = "vulkan")]
        let words = reg.device.take().or_else(|| match &reg.words {
            RegionRows::Packed([a, b, c]) => crate::gpu::maybe_upload_zerocheck_words(a, b, c),
            RegionRows::Lanes { .. } => None,
        });
        #[cfg(not(feature = "vulkan"))]
        let words: Option<RegionWords> = reg.device.take();
        let reg_acc = match &words {
            #[cfg(feature = "vulkan")]
            Some(words) => {
                let RowWeight::Eq(tau_rows) = &reg.rows;
                let k = tau_rows.len().min(BIT_SUM_LO_VARS);
                crate::gpu::zerocheck_bit_sums(words, &eq_table(&tau_rows[..k]), &eq_table(&tau_rows[k..]))
            }
            #[cfg(not(feature = "vulkan"))]
            Some(never) => match *never {},
            None => bit_round_sums(&reg.rows, &reg.words),
        };
        mul_add_slice(scale, &reg_acc, &mut acc);
        packed.push((reg, reg_acc, words));
    }
    phase.lap("zerocheck: bit sums of the packed regions");
    let mut rounds = Vec::with_capacity(w_max);
    let mut challenges = Vec::with_capacity(w_max);
    for round_idx in 0..w_max {
        // GPU regions' queued work of the last round (or their start) becomes their message.
        active.iter_mut().for_each(|(_, _, _, dense)| dense.settle());
        let mut sums = if packed.is_empty() {
            [E::ZERO; 4]
        } else {
            bit_round_evals(&acc, &tau[..BIT_VARS], &challenges)
        };
        let one_plus_tau = E::ONE ^ tau[round_idx];
        let scale = finished * suf[round_idx + 1];
        sums[0] ^= scale * one_plus_tau;
        sums[2] ^= scale * (one_plus_tau ^ x2) * (E::ONE ^ x2);
        sums[3] ^= scale * (one_plus_tau ^ x3) * (E::ONE ^ x3);
        for (_, _, scale, dense) in &active {
            for (sum, value) in sums.iter_mut().zip(dense.msg) {
                *sum ^= *scale * value;
            }
        }
        let msg = encode_round_evals(&sums);
        rounds.push(tx.send(label, &msg));
        let r = tx.draw_challenge();
        challenges.push(r);
        finished *= (one_plus_tau ^ r) * (E::ONE ^ r);
        on_regions(&mut active, |(_, _, _, dense)| dense.len(), |(_, _, _, dense)| dense.bind(r));
        active.retain(|(m, weight, _, dense)| {
            if dense.len() == 1 {
                finished ^= finish(*m, *weight, dense);
                false
            } else {
                true
            }
        });

        if challenges.len() == BIT_VARS {
            // Each packed region becomes dense: `(m, weight, w_m, region words or dense region)`.
            let mut becoming: Vec<(usize, E, usize, Becoming<'_, E>)> = packed
                .drain(..)
                .enumerate()
                .map(|(m, (reg, reg_acc, words))| (m, reg.weight, reg.w_m, Becoming::Words(reg, reg_acc, words)))
                .collect();
            on_regions(
                &mut becoming,
                |(_, _, _, b)| match b {
                    Becoming::Words(reg, _, _) => 1usize << (reg.w_m - BIT_VARS),
                    Becoming::Dense(dense) => dense.len(),
                    Becoming::Taken => 0,
                },
                |(_, _, _, b)| {
                    let Becoming::Words(reg, reg_acc, words) = core::mem::replace(b, Becoming::Taken) else { unreachable!("each region once") };
                    let start = crate::slab::Span::now();
                    let rows = 1usize << (reg.w_m - BIT_VARS);
                    let claim = eval_bit_claim(&reg_acc, &challenges);
                    let dense = DenseRegion::new(&tau[..BIT_VARS], &challenges, claim, reg.rows, reg.words, words);
                    if crate::slab::trace_enabled() {
                        let on = if dense.on_gpu() { "GPU start" } else { "CPU message" };
                        crate::slab::trace("zerocheck: first dense message", start, format_args!("{rows} rows, {on}"));
                    }
                    *b = Becoming::Dense(dense);
                },
            );
            phase.lap("zerocheck: six bit rounds and the first dense message from the words");
            for (m, weight, w_m, b) in becoming {
                let Becoming::Dense(dense) = b else { unreachable!("every region made dense") };
                if w_m == BIT_VARS {
                    finished ^= finish(m, weight, &dense);
                } else {
                    active.push((m, weight, weight * suf[w_m], dense));
                }
            }
        }
    }
    phase.lap("zerocheck: dense rounds");
    (rounds, challenges, finals)
}

/// A packed region on its way to [`DenseRegion`] after the six bit rounds.
enum Becoming<'a, E: ChallengeField> {
    Words(OuterRegion<'a, E>, Vec<E>, Option<RegionWords>),
    Taken,
    Dense(DenseRegion<'a, E>),
}

/// Regions with fewer table entries than this run one to a task, side by side on the pool; larger
/// ones run one at a time, each split across the pool by its own blocks.
const DENSE_ALONE: usize = 1 << 15;

/// `f` on every region, in an order that leaves the results unchanged (each region's work is its
/// own): the large ones first, one at a time, then the small ones as tasks of the pool.
fn on_regions<T: Send>(regions: &mut [T], len: impl Fn(&T) -> usize, f: impl Fn(&mut T) + Sync) {
    let mut small: Vec<&mut T> = Vec::with_capacity(regions.len());
    for region in regions.iter_mut() {
        if len(region) >= DENSE_ALONE {
            f(region);
        } else {
            small.push(region);
        }
    }
    par::for_each_chunk_mut(&mut small, 1, |_, chunk| chunk.iter_mut().for_each(|region| f(region)));
}

/// Field elements a region sends after its finals: two a round of the inner sum-check over the
/// `6 + word_vars` variables of a lane, and the segment's value.
const fn inner_sends(word_vars: usize) -> usize {
    2 * (BIT_VARS + word_vars) + 1
}

/// The finals `(A, B, C)` of a region as the mode's values, and the gate `A B + C` they must
/// satisfy at the outer point: the one product of two sent values in these protocols.
fn recv_finals<E: MulField, A: Algebra<E>>(a: &mut A, t: &mut BinTranscript, label: &[u8], finals: &[E; 3]) -> ([A::V; 3], A::V) {
    let v = a.recv(t, label, finals);
    let fin = [v[0].clone(), v[1].clone(), v[2].clone()];
    let gate = a.mul(fin[0].clone(), fin[1].clone()) + fin[2].clone();
    (fin, gate)
}

fn write_quad_rounds<E: ChallengeField>(w: &mut Writer, rounds: &[[E; 2]]) {
    w.count(rounds.len());
    for pair in rounds {
        w.exts(pair);
    }
}

fn read_quad_rounds<E: ChallengeField>(r: &mut Reader<'_>) -> Option<Vec<[E; 2]>> {
    let count = r.count()?;
    let elems = r.fields(count.checked_mul(2)?)?;
    Some(elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect())
}

// ------------------------------------------------------------------------------------------------
// Transparent single-lane coprocessor (`WordAndCo`)
// ------------------------------------------------------------------------------------------------

/// Transparent proof produced by [`WordAndCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordAndProof<E: ChallengeField = BinExt> {
    /// `6 + row_vars` degree-3 zerocheck rounds (`3` elements per round).
    pub outer: Vec<Vec<E>>,
    /// `[A~(r), B~(r), C~(r)]` at `r = (r_j, r_i)`.
    pub finals: [E; 3],
    /// `6 + word_vars` degree-2 transpose sumcheck rounds (`[c0, c2]` per round).
    pub inner: Vec<[E; 2]>,
    /// Final committed segment evaluation `m_seg~(rho)`.
    pub seg_val: E,
}

impl<E: ChallengeField> WordAndProof<E> {
    pub fn byte_len(&self) -> usize {
        let outer_elems: usize = self.outer.iter().map(Vec::len).sum();
        E::BYTES * (outer_elems + 3 + 2 * self.inner.len() + 1)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.rounds(&self.outer);
        w.exts(&self.finals);
        write_quad_rounds(&mut w, &self.inner);
        w.ext(self.seg_val);
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`] over `E`; [`WordAndProof::from_bytes`] is its form at
    /// `GF(2^320)`, which callers name without a field.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let outer = r.field_rounds()?;
        let finals: [E; 3] = r.fields(3)?.try_into().ok()?;
        let inner = read_quad_rounds(&mut r)?;
        let seg_val = r.field()?;
        r.finish()?;
        Some(Self { outer, finals, inner, seg_val })
    }
}

impl WordAndProof {
    /// [`WordAndProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

/// [`WordSystem::split_linear`] of a system, the zerocheck's rows and the linear rows, with the
/// receiver's program of them once a verifier has made it.
#[derive(Clone, Debug)]
pub(crate) struct SplitRows {
    pub(crate) prod: WordSystem,
    pub(crate) lin: WordSystem,
    program: std::sync::OnceLock<Option<crate::native::word_rows::Program>>,
}

impl PartialEq for SplitRows {
    fn eq(&self, other: &Self) -> bool {
        self.prod == other.prod && self.lin == other.lin
    }
}

impl Eq for SplitRows {}

impl SplitRows {
    pub(crate) fn new(system: &WordSystem) -> Self {
        let (prod, lin) = system.split_linear();
        Self { prod, lin, program: std::sync::OnceLock::new() }
    }

    /// The compiled receiver's statement for `2^lanes` lanes.
    pub(crate) fn words(&self, lanes: usize) -> Vec<u64> {
        crate::word_rows_lean::words_lin(&self.prod, &self.lin, lanes)
    }

    /// The receiver's program; `None` when it refuses the rows.
    pub(crate) fn program(&self) -> Option<&crate::native::word_rows::Program> {
        self.program.get_or_init(|| crate::native::word_rows::Program::new(&self.words(0))).as_ref()
    }
}

/// 64-bit word `BitAnd`/`Shift` coprocessor on one `6 + word_vars`-bit segment, transparent or
/// hiding ([`Coprocessor`]); no blinding half, so half the segment of [`WordAndZkCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordAndCo<'a, E: MulField = BinExt> {
    pub system: &'a WordSystem,
    pub seg: SegId,
    /// The system's digest, which `bind` absorbs; none when the caller has bound the system.
    digest: Option<[u8; 32]>,
    /// The challenge field the proof runs over ([`Self::over`]).
    field: core::marker::PhantomData<E>,
    rows: std::sync::Arc<SplitRows>,
}

impl<'a> WordAndCo<'a> {
    pub fn segment_vars(system: &WordSystem) -> usize {
        system.transparent_segment_vars()
    }

    pub fn new(layout: &Layout, name: &str, system: &'a WordSystem) -> Result<Self, WordOpsError> {
        let co = Self::bound(layout, name, system)?;
        Ok(Self { digest: Some(system.digest()), ..co })
    }

    /// [`Self::new`] for a system the caller's transcript has already bound (a statement that
    /// names the whole program by one digest): `bind` absorbs its label and no digest, and the
    /// system is not hashed.
    pub fn bound(layout: &Layout, name: &str, system: &'a WordSystem) -> Result<Self, WordOpsError> {
        system.validate()?;
        Self::bound_split(layout, name, system, std::sync::Arc::new(SplitRows::new(system)))
    }

    /// [`Self::bound`] for a system that was validated and split before (`rows`).
    pub(crate) fn bound_split(layout: &Layout, name: &str, system: &'a WordSystem, rows: std::sync::Arc<SplitRows>) -> Result<Self, WordOpsError> {
        let seg = layout.id(name).ok_or(WordOpsError::Segment)?;
        if layout.segment(seg).vars != system.transparent_segment_vars() {
            return Err(WordOpsError::Segment);
        }
        Ok(Self { system, seg, digest: None, field: core::marker::PhantomData, rows })
    }
}

impl<'a, E: MulField> WordAndCo<'a, E> {
    /// The same coprocessor over the challenge field `F` (made over `GF(2^320)` by [`WordAndCo::new`]
    /// and [`WordAndCo::bound`]): the rows, the segment and the header are the field's alone.
    pub fn over<F: MulField>(self) -> WordAndCo<'a, F> {
        WordAndCo { system: self.system, seg: self.seg, digest: self.digest, field: core::marker::PhantomData, rows: self.rows }
    }

    /// The segment holding the witness words.
    pub fn segment(&self) -> crate::layout::SegId {
        self.seg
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

    /// The header: the system's digest (or nothing, for a system the statement binds) and the
    /// segment's index. The verifier's receiver draws `tau` itself.
    fn bind_header(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(), WordOpsError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.system.transparent_segment_vars()) {
            return Err(WordOpsError::Segment);
        }
        match &self.digest {
            Some(d) => t.absorb_digest32(LABEL_PLAIN, d),
            None => t.absorb_words(LABEL_PLAIN, &[]),
        }
        t.absorb_word(LABEL_PLAIN, self.seg.0 as u64);
        Ok(())
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(Vec<E>, Vec<E>), WordOpsError> {
        self.bind_header(layout, t)?;
        let tau_j = t.draw_fields(BIT_VARS);
        let tau_i = t.draw_fields(self.rows.prod.transparent_row_vars());
        Ok((tau_j, tau_i))
    }

    /// The shape a transparent verifier of this coprocessor reads, as the natural numbers
    /// `PanZk.Zkvm.TransparentWords.parse` takes; `None` when `bind` absorbs the system's digest
    /// (not [`Self::bound`]) or the system has uniform blocks (only flat rows are written). A
    /// shift is its packed form ([`ShiftOp::pack`]):
    ///
    /// ```text
    /// bit_vars seg_vars seg_sel seg word_count rows
    ///   per row, per side A B C: terms (word_idx packed_op)..
    ///   per row: const_a const_b const_c
    /// ```
    pub fn transparent_shape(&self, layout: &Layout) -> Option<Vec<u64>> {
        let sys = self.system;
        if self.digest.is_some() || !sys.blocks.is_empty() {
            return None;
        }
        let s = &layout.segments()[self.seg.0];
        let mut out = vec![layout.bit_vars() as u64, s.vars as u64, (s.offset >> s.vars) as u64, self.seg.0 as u64];
        out.extend([sys.word_count as u64, sys.consts.len() as u64]);
        for (i, consts) in sys.consts.iter().enumerate() {
            for side in 0..3 {
                let terms = sys.row_terms(i, side);
                out.push(terms.len() as u64);
                out.extend(terms.iter().flat_map(|t| [u64::from(t.word_idx), u64::from(t.op)]));
            }
            out.extend(consts);
        }
        Some(out)
    }
}

impl<E: MulField> CoProver<E> for WordAndCo<'_, E> {
    type Proof = WordAndProof<E>;
    type Error = WordOpsError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WordAndProof<E>, Vec<Claim<E>>), WordOpsError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: MulField> CoVerifier<E> for WordAndCo<'_, E> {
    type Proof = WordAndProof<E>;
    type Error = WordOpsError;

    fn verify(&self, layout: &Layout, proof: &WordAndProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, WordOpsError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for the transparent and the hiding mode ([`crate::hidden`]). In the hiding
/// mode the round messages, the finals and the segment's value are padded, and the gate
/// `A B + C` at the outer point is the one product of hidden values. The verifier is the Lean
/// definition `Dsig.Verifier.WordRowsC.receive`, run by [`crate::native::word_rows`], after the
/// header this module absorbs.
impl<E: MulField> Coprocessor<E> for WordAndCo<'_, E> {
    type Proof = WordAndProof<E>;
    type Error = WordOpsError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let outer = BIT_VARS + self.rows.prod.transparent_row_vars();
        HiddenShape { sends: 3 * outer + 3 + inner_sends(self.system.transparent_word_vars()), products: 1 }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(WordAndProof<E>, Vec<Claim<E>>), WordOpsError> {
        let (tau_j, tau_i) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let seg_words = table.segment(self.seg);
        let sys = &self.rows.prod;
        let row_layout = RowLayout::from_system(sys);
        let mut phase = crate::slab::PhaseTimer::start();
        let rv = row_layout.row_vars_transparent();
        let rows_pad = 1usize << rv;

        // Each product row's `(A, B, C)` words across the pool, every task writing its own range of
        // rows of the three sides.
        const ROWS_JOB: usize = 1 << 12;
        // Zeroed pages from the allocator, written row by row below: no huge-page advice. Huge pages
        // buy nothing here (each side is written once and read once), and on a host whose memory
        // is fragmented every advised fault stalls in compaction: on hbox the three 32 MB sides took
        // 1.2 s at one thread that way (24,579 faults), against 0.11 s for all the rows' words.
        let mut a_words = vec![0u64; rows_pad];
        let mut b_words = vec![0u64; rows_pad];
        let mut c_words = vec![0u64; rows_pad];
        if crate::slab::trace_enabled() {
            let flat = sys.row_offs.get(3 * sys.consts.len()).copied().unwrap_or(0);
            let block_terms: usize = sys.blocks.iter().map(|b| b.count * b.terms.len()).sum();
            eprintln!(
                "word_and rows: 2^{rv} padded, {} blocks ({block_terms} instance terms), {} flat rows ({flat} terms)",
                row_layout.blocks.len(),
                sys.consts.len()
            );
        }
        phase.lap("word_and: row sides allocated");
        {
            struct Sides(*mut u64, *mut u64);
            // SAFETY: tasks write only the rows of their own chunk of `a_words` (below).
            unsafe impl Sync for Sides {}
            impl Sides {
                /// # Safety
                /// `row < rows_pad`, and no other task writes `row`.
                unsafe fn put(&self, row: usize, vb: u64, vc: u64) {
                    unsafe {
                        *self.0.add(row) = vb;
                        *self.1.add(row) = vc;
                    }
                }
            }
            let bc = Sides(b_words.as_mut_ptr(), c_words.as_mut_ptr());
            par::for_each_chunk_mut(&mut a_words, ROWS_JOB, |off, chunk| {
                row_layout.visit_active_in(sys, off, off + chunk.len(), |row, at| {
                    let [va, vb, vc] = match at {
                        Some((blk, r, t)) => blk.eval_instance_row(r, t, seg_words),
                        None => sys.eval_flat_row(row - row_layout.flat_base, seg_words),
                    };
                    chunk[row - off] = va;
                    // SAFETY: `row` lies in this task's chunk `off .. off + chunk.len()` of rows,
                    // inside `b_words` and `c_words` (each `rows_pad` long), and no other task writes it.
                    unsafe { bc.put(row, vb, vc) };
                });
            });
        }
        phase.lap("word_and: row words");
        // Every row of the row space is weighed: a padding row's sides are zero, so it holds.
        let rows_weight = RowWeight::Eq(tau_i.clone());

        let tau: Vec<E> = tau_j.iter().chain(&tau_i).copied().collect();
        let region = OuterRegion { w_m: BIT_VARS + rv, weight: E::ONE, rows: rows_weight, words: RegionRows::Packed([a_words, b_words, c_words]), device: None };
        let (outer, r_outer, finals) = prove_outer_zerocheck(BIT_VARS + rv, &tau, vec![region], LABEL_PLAIN_OUTER, tx);
        phase.lap("word_and: outer zerocheck");
        let finals: [E; 3] = tx.send(LABEL_PLAIN_FINALS, &finals[0]).try_into().expect("three finals sent");
        // The linear rows' point (six bit coordinates and their row variables), then `gamma`.
        let tau_lin: Vec<E> = (0..crate::word_rows_lean::lin_vars(&self.rows.lin)).map(|_| tx.draw_challenge()).collect();
        let gamma = tx.draw_challenge();

        let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
        let r_i = &r_outer[BIT_VARS..];
        let lin = (!self.rows.lin.consts.is_empty()).then_some(Lin { sys: &self.rows.lin, tau: &tau_lin });
        let (inner, rho, seg_val) = prove_word_inner_factored(
            &self.rows.prod,
            &eq_r_j,
            r_i,
            E::ONE,
            gamma,
            seg_words,
            None,
            lin,
            LABEL_PLAIN_INNER,
            tx,
        );
        let sent_val = tx.send(LABEL_PLAIN_VAL, &[seg_val])[0];
        phase.lap("word_and: inner sum-check");

        let claim = (table.layout.lift(self.seg, &rho), seg_val);
        Ok((WordAndProof { outer, finals, inner, seg_val: sent_val }, vec![claim]))
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &WordAndProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, WordOpsError> {
        self.bind_header(layout, &mut PublicHeader::new(t))?;
        let sent = self.sent(proof)?;
        let (rho, val) = crate::native::word_rows::run(a, t, &self.rows, 0, crate::word_rows_lean::LABELS, &sent)
            .ok_or(WordOpsError::Refused)?;
        Ok(vec![(layout.lift(self.seg, &rho), val)])
    }
}

impl<E: MulField> WordAndCo<'_, E> {
    /// The proof's values in the order `WordRowsC.receive` takes them: the outer rounds, the
    /// finals, the inner rounds, the segment's value.
    fn sent(&self, proof: &WordAndProof<E>) -> Result<Vec<E>, WordOpsError> {
        let outer = BIT_VARS + self.rows.prod.transparent_row_vars();
        if proof.outer.len() != outer
            || proof.outer.iter().any(|m| m.len() != 3)
            || proof.inner.len() != BIT_VARS + self.system.transparent_word_vars()
        {
            return Err(WordOpsError::ProofShape);
        }
        Ok(proof.outer.iter().flatten().chain(&proof.finals).chain(proof.inner.iter().flatten()).chain([&proof.seg_val]).copied().collect())
    }

    /// This coprocessor's run of the flat verifier (`crate::flat_lean`): the header's words and
    /// the claim of [`Coprocessor::verify_in`], the segment's value (pushed last) at the inner
    /// sum-check's point, the receiver's last `6 + word_vars` draws.
    pub(crate) fn flat_run<'p, A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &WordAndProof<E>,
    ) -> Result<crate::flat_lean::FlatRun<'p, A, E>, WordOpsError> {
        use crate::flat_lean::{ClaimAt, FlatRun, HidRun, Kind};
        let mut header = Vec::new();
        let mut h = PublicHeader::recording(&mut header);
        self.bind_header(layout, &mut h)?;
        if h.drew() {
            return Err(WordOpsError::Refused);
        }
        let inner = BIT_VARS + self.system.transparent_word_vars();
        Ok(FlatRun {
            kind: Kind::WordRows,
            receive: crate::word_rows_lean::receive_raw::<A, _>,
            a: 0,
            b: 0,
            header,
            claims: vec![ClaimAt::lifted(layout, self.seg, 0, (inner, inner), (0, 0))],
            statement: crate::flat_lean::Statement::Rows(self.rows.clone()),
            labels: crate::word_rows_lean::LABELS,
            sent: self.sent(proof)?,
            hid: HidRun::default(),
        })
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
        let mut w = Writer::new();
        w.rounds(&self.outer);
        w.exts(&self.finals);
        write_quad_rounds(&mut w, &self.inner);
        w.ext(self.seg_val);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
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
    /// The system's digest, which `bind` absorbs; none when the caller has bound the system.
    digest: Option<[u8; 32]>,
    rows: std::sync::Arc<SplitRows>,
}

type SimdChallenges = (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>);

impl<'a> SimdWordAndCo<'a> {
    pub fn segment_vars(system: &WordSystem, lane_vars: usize) -> usize {
        system.simd_segment_vars(lane_vars)
    }

    pub fn new(layout: &Layout, name: &str, system: &'a WordSystem, lane_vars: usize) -> Result<Self, WordOpsError> {
        let co = Self::bound(layout, name, system, lane_vars)?;
        Ok(Self { digest: Some(system.digest()), ..co })
    }

    /// [`Self::new`] for a system the caller's transcript has already bound: `bind` absorbs its
    /// label and no digest, and the system is not hashed ([`WordAndCo::bound`]).
    pub fn bound(layout: &Layout, name: &str, system: &'a WordSystem, lane_vars: usize) -> Result<Self, WordOpsError> {
        system.validate()?;
        let seg = layout.id(name).ok_or(WordOpsError::Segment)?;
        if layout.segment(seg).vars != system.simd_segment_vars(lane_vars) {
            return Err(WordOpsError::Segment);
        }
        Ok(Self { system, seg, lane_vars, digest: None, rows: std::sync::Arc::new(SplitRows::new(system)) })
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

    /// The header: the system's digest (or nothing, for a system the statement binds), the lane
    /// variables and the segment's index. The verifier's receiver draws `tau` itself.
    fn bind_header(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(), WordOpsError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.system.simd_segment_vars(self.lane_vars)) {
            return Err(WordOpsError::Segment);
        }
        match &self.digest {
            Some(d) => t.absorb_digest32(LABEL_SIMD, d),
            None => t.absorb_words(LABEL_SIMD, &[]),
        }
        t.absorb_word(LABEL_SIMD, self.lane_vars as u64);
        t.absorb_word(LABEL_SIMD, self.seg.0 as u64);
        Ok(())
    }

    /// The words the header absorbs, in order: what a recursive verifier replaying this
    /// coprocessor's transcript absorbs before the compiled receiver's messages.
    pub fn header_words(&self, layout: &Layout) -> Result<Vec<u64>, WordOpsError> {
        let mut out = Vec::new();
        self.bind_header(layout, &mut PublicHeader::recording(&mut out))?;
        Ok(out)
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<SimdChallenges, WordOpsError> {
        self.bind_header(layout, t)?;
        let tau_j = t.draw_challenges(BIT_VARS);
        let tau_i = t.draw_challenges(self.rows.prod.transparent_row_vars());
        let tau_l = t.draw_challenges(self.lane_vars);
        Ok((tau_j, tau_i, tau_l))
    }
}

impl CoProver for SimdWordAndCo<'_> {
    type Proof = SimdWordAndProof;
    type Error = WordOpsError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(SimdWordAndProof, Vec<Claim>), WordOpsError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for SimdWordAndCo<'_> {
    type Proof = SimdWordAndProof;
    type Error = WordOpsError;

    fn verify(&self, layout: &Layout, proof: &SimdWordAndProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WordOpsError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for both modes, as [`WordAndCo`]'s: one product of hidden values. The
/// verifier is the same receiver (`Dsig.Verifier.WordRowsC.receive`) with the lane
/// variables in its words, after the header this module absorbs.
impl Coprocessor for SimdWordAndCo<'_> {
    type Proof = SimdWordAndProof;
    type Error = WordOpsError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let outer = BIT_VARS + self.rows.prod.transparent_row_vars() + self.lane_vars;
        HiddenShape { sends: 3 * outer + 3 + inner_sends(self.system.transparent_word_vars()), products: 1 }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(SimdWordAndProof, Vec<Claim>), WordOpsError> {
        let (tau_j, tau_i, tau_l) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let seg_words = table.segment(self.seg);
        let wv = self.system.transparent_word_vars();
        let rv = self.rows.prod.transparent_row_vars();
        let lv = self.lane_vars;
        let lane_stride = 1usize << wv;
        let num_lanes = 1usize << lv;

        let mut phase = crate::slab::PhaseTimer::start();
        // The product rows' `(A, B, C)` across all `2^lane_vars` lanes, in 64-lane batches.
        let (words, device) = lane_sides(&self.rows.prod, seg_words, lane_stride, num_lanes, rv);
        phase.lap("simd word_and: row words");

        // Every row of the row space is weighed: a padding row's sides are zero, so it holds.
        let tau: Vec<BinExt> = tau_j.iter().chain(&tau_i).chain(&tau_l).copied().collect();
        let w = BIT_VARS + rv + lv;
        let rows_weight = RowWeight::Eq(tau[BIT_VARS..w].to_vec());

        let region = OuterRegion { w_m: w, weight: BinExt::ONE, rows: rows_weight, words, device };
        let (outer, r_outer, finals) = prove_outer_zerocheck(w, &tau, vec![region], LABEL_SIMD_OUTER, tx);
        phase.lap("simd word_and: outer zerocheck");
        let finals: [BinExt; 3] = tx.send(LABEL_SIMD_FINALS, &finals[0]).try_into().expect("three finals sent");
        // The linear rows' point (six bit coordinates and their row variables), then `gamma`.
        let tau_lin: Vec<BinExt> = (0..crate::word_rows_lean::lin_vars(&self.rows.lin)).map(|_| tx.draw_challenge()).collect();
        let gamma = tx.draw_challenge();

        let r_j = &r_outer[..BIT_VARS];
        let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
        let rho_lane = &r_outer[BIT_VARS + rv..];

        debug_assert_eq!(seg_words.len(), num_lanes << wv);
        let eq_r_j = eq_table(r_j);
        let eq_lane = (lv > 0).then(|| eq_table(rho_lane));
        let lin = (!self.rows.lin.consts.is_empty()).then_some(Lin { sys: &self.rows.lin, tau: &tau_lin });
        let (inner, rho_step, seg_val) = prove_word_inner_factored(
            &self.rows.prod,
            &eq_r_j,
            r_i,
            BinExt::ONE,
            gamma,
            seg_words,
            eq_lane.as_deref(),
            lin,
            LABEL_SIMD_INNER,
            tx,
        );
        let mut rho_full = Vec::with_capacity(BIT_VARS + wv + lv);
        rho_full.extend_from_slice(&rho_step);
        rho_full.extend_from_slice(rho_lane);
        let sent_val = tx.send(LABEL_SIMD_VAL, &[seg_val])[0];
        phase.lap("simd word_and: inner sum-check");

        let claim = (table.layout.lift(self.seg, &rho_full), seg_val);
        Ok((SimdWordAndProof { outer, finals, inner, seg_val: sent_val }, vec![claim]))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &SimdWordAndProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, WordOpsError> {
        self.bind_header(layout, &mut PublicHeader::new(t))?;
        let outer = BIT_VARS + self.rows.prod.transparent_row_vars() + self.lane_vars;
        if proof.outer.len() != outer
            || proof.outer.iter().any(|m| m.len() != 3)
            || proof.inner.len() != BIT_VARS + self.system.transparent_word_vars()
        {
            return Err(WordOpsError::ProofShape);
        }
        let sent: Vec<BinExt> = proof
            .outer
            .iter()
            .flatten()
            .chain(&proof.finals)
            .chain(proof.inner.iter().flatten())
            .chain([&proof.seg_val])
            .copied()
            .collect();
        let (rho_full, val) =
            crate::native::word_rows::run(a, t, &self.rows, self.lane_vars, crate::word_rows_lean::LABELS_SIMD, &sent)
                .ok_or(WordOpsError::Refused)?;
        Ok(vec![(layout.lift(self.seg, &rho_full), val)])
    }
}

// ------------------------------------------------------------------------------------------------
// Ragged characteristic-2 multi-region SIMD coprocessor (`RaggedSimdWordAndCo`)
// ------------------------------------------------------------------------------------------------

/// The inner half of a ragged batch: one sum-check of
/// `sum_x sum_m gamma^(3m) chi_m(x_(n_m..)) W_m(x_(..n_m)) seg_m(x_(..n_m), lanes_m)` over `6 + max_m word_vars_m`
/// variables, `n_m = 6 + word_vars_m` those of region `m`, `W_m` its step weight at the outer point with the sides
/// `(1, gamma, gamma^2)`, and `chi_m(y) = prod_q (1 + y_q)` the zero-suffix selector that leaves the region's own sum. The
/// six rounds over the bits of a word are every region's ([`WordInner`]); a region whose tables reach one entry is from
/// then on that product times `1 + X`. Returns the rounds as sent, the point, and each region's segment at its prefix of
/// the point and its lanes' coordinates of `r_outer`.
fn prove_ragged_inner<E: ChallengeField>(
    regions: &[RaggedRegionSpec<'_>],
    table: &Bits<'_>,
    r_outer: &[E],
    gamma: E,
    tx: &mut Tx<'_, E>,
) -> (Vec<[E; 2]>, Vec<E>, Vec<E>) {
    struct Region<'a, E: ChallengeField> {
        inner: WordInner<E>,
        seg_words: &'a [u64],
        eq_lane: Option<Vec<E>>,
        wv: usize,
        /// The step weight and the segment by word, bound to the challenges so far.
        w: Vec<E>,
        m: Vec<E>,
        /// Once both are one entry: their product, times `1 + r` of each challenge since.
        left: E,
    }
    let mut phase = crate::slab::PhaseTimer::start();
    let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
    let g3 = gamma * gamma * gamma;
    let mut scale = E::ONE;
    let mut rs: Vec<Region<'_, E>> = Vec::with_capacity(regions.len());
    for r in regions {
        let seg_words = table.segment(r.seg);
        let (wv, rv) = (r.system.transparent_word_vars(), r.system.transparent_row_vars());
        let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
        let eq_lane = (r.lane_vars > 0).then(|| eq_table(&r_outer[BIT_VARS + rv..BIT_VARS + rv + r.lane_vars]));
        let inner = WordInner::start(r.system, &eq_r_j, r_i, scale, gamma, seg_words, eq_lane.as_deref(), None, &mut phase);
        rs.push(Region { inner, seg_words, eq_lane, wv, w: Vec::new(), m: Vec::new(), left: E::ZERO });
        scale *= g3;
    }
    let word_rounds = rs.iter().map(|r| r.wv).max().unwrap_or(0);
    let mut rounds = Vec::with_capacity(BIT_VARS + word_rounds);
    let mut point = Vec::with_capacity(BIT_VARS + word_rounds);
    let add = |msg: &mut [E; 2], [c0, c2]: [E; 2]| {
        msg[0] ^= c0;
        msg[1] ^= c2;
    };
    for _ in 0..BIT_VARS {
        let mut msg = [E::ZERO; 2];
        rs.iter().for_each(|r| add(&mut msg, r.inner.bit_message()));
        rounds.push(tx.send_pair(LABEL_RAGGED_INNER, msg));
        let c = tx.draw_challenge();
        point.push(c);
        rs.iter_mut().for_each(|r| r.inner.bind_bit(c));
    }
    phase.lap("ragged inner: six bit rounds");
    let eq_j: [E; 64] = eq_table(&point[..BIT_VARS]).try_into().expect("64 bit weights");
    for r in &mut rs {
        r.w = r.inner.word_weights(1 << r.wv);
        r.m = r.inner.word_values(&eq_j, r.seg_words, r.eq_lane.as_deref(), r.wv);
        if r.wv == 0 {
            r.left = r.w[0] * r.m[0];
        }
    }
    phase.lap("ragged inner: word tables");
    for t in 0..word_rounds {
        let mut msg = [E::ZERO; 2];
        for r in &rs {
            if t < r.wv {
                add(&mut msg, crate::quad::message(&r.w, &r.m));
            } else {
                // `left (1 + X)`: the value at zero, and no square.
                msg[0] ^= r.left;
            }
        }
        rounds.push(tx.send_pair(LABEL_RAGGED_INNER, msg));
        let c = tx.draw_challenge();
        point.push(c);
        for r in &mut rs {
            if t < r.wv {
                (r.w, r.m) = (fold(&r.w, c), fold(&r.m, c));
                if t + 1 == r.wv {
                    r.left = r.w[0] * r.m[0];
                }
            } else {
                r.left *= E::ONE ^ c;
            }
        }
    }
    phase.lap("ragged inner: word rounds");
    (rounds, point, rs.iter().map(|r| r.m[0]).collect())
}

/// [`prove_ragged_inner`]'s check in the mode of `a`. `targets[m]` is region `m`'s claim, its `A + gamma B + gamma^2 C` at
/// the outer point less the constants, and `weight(m, rho)` its step weight at the inner point `rho` of its own
/// `6 + word_vars[m]` coordinates. The claims weighed by `gamma^(3m)` are the sum-check's; after its rounds each region's
/// segment value is received, and what the rounds leave is `sum_m gamma^(3m) chi_m val_m weight_m`, `chi_m` the product of
/// `1 + rho_q` over the point's coordinates past the region's. Returns the point and the values.
#[allow(clippy::too_many_arguments)]
fn verify_ragged_inner_in<E: MulField, A: Algebra<E>>(
    a: &mut A,
    t: &mut BinTranscript,
    word_vars: &[usize],
    targets: Vec<A::V>,
    gamma: E,
    rounds: &[[E; 2]],
    seg_vals: &[E],
    mut weight: impl FnMut(usize, &[E]) -> Result<E, WordOpsError>,
) -> Result<(Vec<E>, Vec<A::V>), WordOpsError> {
    let vars = BIT_VARS + word_vars.iter().copied().max().unwrap_or(0);
    if targets.len() != word_vars.len() || seg_vals.len() != word_vars.len() {
        return Err(WordOpsError::ProofShape);
    }
    let g3 = gamma * gamma * gamma;
    let mut scales = Vec::with_capacity(word_vars.len());
    let mut target = A::V::from(E::ZERO);
    for claim in targets {
        let scale = scales.last().map_or(E::ONE, |s: &E| *s * g3);
        target = target + claim * scale;
        scales.push(scale);
    }
    let (rho, f_inner) = hidden::verify_quad_rounds(a, t, LABEL_RAGGED_INNER, target, rounds, vars).ok_or(WordOpsError::ProofShape)?;
    // `chi[j] = prod_(j <= q < vars) (1 + rho_q)`.
    let mut chi = vec![E::ONE; vars + 1];
    for j in (0..vars).rev() {
        chi[j] = chi[j + 1] * (E::ONE ^ rho[j]);
    }
    let mut left = A::V::from(E::ZERO);
    let mut vals = Vec::with_capacity(word_vars.len());
    for (m, (&wv, seg_val)) in word_vars.iter().zip(seg_vals).enumerate() {
        let val = a.recv(t, LABEL_RAGGED_VAL, core::slice::from_ref(seg_val)).pop().expect("one value received");
        let n = BIT_VARS + wv;
        left = left + val.clone() * (weight(m, &rho[..n])? * scales[m] * chi[n]);
        vals.push(val);
    }
    if !a.zero(f_inner + left) {
        return Err(WordOpsError::InnerFinal);
    }
    Ok((rho, vals))
}

/// Region descriptor for [`RaggedSimdWordAndCo`], pairing a committed spine segment [`SegId`],
/// `lane_vars` (`B_m = 2^lane_vars` lanes), and its CSR [`WordSystem`].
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
pub struct RaggedSimdWordAndProof<E: ChallengeField = BinExt> {
    /// `W = max_m (6 + row_vars_m + lane_vars_m)` shared degree-3 zerocheck rounds (`3` elements per round).
    pub outer: Vec<Vec<E>>,
    /// Per-region `[A_m~(r_m), B_m~(r_m), C_m~(r_m)]` at `r_m = r_outer[..w_m]`.
    pub finals: Vec<[E; 3]>,
    /// The `6 + max_m word_vars_m` degree-2 rounds of the one inner sumcheck of all regions.
    pub inner: Vec<[E; 2]>,
    /// Per-region final committed segment evaluation `m_{seg,m}~(rho_{..6 + word_vars_m} || rho_{lane,m})`,
    /// `rho` the inner point.
    pub seg_vals: Vec<E>,
}

impl<E: ChallengeField> RaggedSimdWordAndProof<E> {
    /// Number of active regions proved in this ragged batch.
    #[inline]
    pub fn num_regions(&self) -> usize {
        self.finals.len()
    }

    /// Field-element payload byte length (excluding `u32` framing headers).
    pub fn byte_len(&self) -> usize {
        let outer_elems: usize = self.outer.iter().map(Vec::len).sum();
        let k = self.finals.len();
        E::BYTES * (outer_elems + 4 * k + 2 * self.inner.len())
    }

    /// Canonical little-endian binary serialization.
    pub fn to_bytes(&self) -> Vec<u8> {
        let k = self.finals.len();
        assert!(k >= 1 && self.seg_vals.len() == k);
        let mut w = Writer::new();
        w.rounds(&self.outer);
        w.count(k);
        for fin in &self.finals {
            w.exts(fin);
        }
        write_quad_rounds(&mut w, &self.inner);
        w.exts(&self.seg_vals);
        w.finish()
    }

    /// Canonical little-endian binary decoder over `E`; rejects empty region lists, truncated/trailing
    /// bytes, and oversized headers prior to buffer allocation. [`RaggedSimdWordAndProof::from_bytes`]
    /// is its form at `GF(2^320)`, which callers name without a field.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let outer = r.field_rounds()?;
        let k = r.count_within(usize::MAX, 4 * E::BYTES + COUNT_BYTES)?;
        if k == 0 {
            return None;
        }
        let flat_finals: Vec<E> = r.fields(k.checked_mul(3)?)?;
        let finals: Vec<[E; 3]> = flat_finals.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let inner = read_quad_rounds(&mut r)?;
        let seg_vals = r.fields(k)?;
        r.finish()?;
        Some(Self { outer, finals, inner, seg_vals })
    }
}

impl RaggedSimdWordAndProof {
    /// [`RaggedSimdWordAndProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

/// Ragged characteristic-2 multi-region SIMD 64-bit word `BitAnd`/`Shift` coprocessor.
///
/// Batches `K >= 1` active regions of arbitrary heterogeneous `(lane_vars, row_vars, word_vars)`
/// dimensions into **one** shared `W = max_m w_m`-round degree-3 outer sumcheck over the challenge field
/// (`w_m = 6 + row_vars_m + lane_vars_m`) weighted by batching power `alpha^m` and the degree-1
/// characteristic-2 zero-suffix selector `chi_m(x_{w_m..W}) = prod_{j=w_m}^{W-1} (1 + x_j)`.
///
/// * **Zero padding memory & work (`O(sum_m 2^{w_m})`):** smaller regions fold only over their
///   native `w_m` coordinates and then collapse into a single shared scalar accumulator for rounds
///   `w_m .. W - 1`.
/// * **Compact outer proof (`3 * W` elements):** replaces `sum_m w_m` outer rounds across `K`
///   separate [`SimdWordAndCo`] instances with `max_m w_m` rounds.
/// * **One rank-1 collapsed inner sumcheck:** region `m`'s inner sum is over `6 + word_vars_m`
///   variables, independent of `B_m = 2^{lane_vars_m}`; the regions' sums are one sumcheck of
///   `6 + max_m word_vars_m` quadratic rounds, region `m` weighed by `gamma^(3m)` and laid in the
///   longest by the same zero-suffix selector. Every region's inner point is a prefix of one point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaggedSimdWordAndCo<'a, E: MulField = BinExt> {
    pub regions: Vec<RaggedRegionSpec<'a>>,
    max_outer_vars: usize,
    /// The digest of the regions' descriptions, which `bind` absorbs; none when the caller has
    /// bound them.
    digest: Option<[u8; 32]>,
    /// The challenge field the proof runs over ([`Self::over`]).
    field: core::marker::PhantomData<E>,
}

impl<'a> RaggedSimdWordAndCo<'a> {
    pub fn new(layout: &Layout, regions: &[RaggedRegionSpec<'a>]) -> Result<Self, WordOpsError> {
        Self::build(layout, regions, true)
    }

    /// [`Self::new`] for regions the caller's transcript has already bound, systems, lane counts
    /// and segments (a statement that names the whole program by one digest and carries the
    /// trace's shape): `bind` absorbs its label and no digest, and no system is hashed.
    pub fn bound(layout: &Layout, regions: &[RaggedRegionSpec<'a>]) -> Result<Self, WordOpsError> {
        Self::build(layout, regions, false)
    }

    fn build(layout: &Layout, regions: &[RaggedRegionSpec<'a>], described: bool) -> Result<Self, WordOpsError> {
        if regions.is_empty() {
            return Err(WordOpsError::Segment);
        }
        let mut max_outer_vars = 0usize;
        let mut desc_bytes = Vec::with_capacity(8 + regions.len() * 48);
        desc_bytes.extend_from_slice(&(regions.len() as u64).to_le_bytes());
        for r in regions {
            r.system.validate()?;
            let sv = r.segment_vars();
            let ov = r.outer_vars();
            if sv > 40 || ov > 40 {
                return Err(WordOpsError::Segment);
            }
            if layout.segments().get(r.seg.0).is_none_or(|s| s.vars != sv) {
                return Err(WordOpsError::Segment);
            }
            max_outer_vars = max_outer_vars.max(ov);
            if described {
                desc_bytes.extend_from_slice(&r.system.digest());
                desc_bytes.extend_from_slice(&(r.lane_vars as u64).to_le_bytes());
                desc_bytes.extend_from_slice(&(r.seg.0 as u64).to_le_bytes());
            }
        }
        let digest = described.then(|| {
            let mut digest = [0u8; 32];
            dsig_field::keccak::turboshake256(&desc_bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
            digest
        });
        Ok(Self { regions: regions.to_vec(), max_outer_vars, digest, field: core::marker::PhantomData })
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
}

impl<'a, E: MulField> RaggedSimdWordAndCo<'a, E> {
    /// The same coprocessor over the challenge field `F` (made over `GF(2^320)` by
    /// [`RaggedSimdWordAndCo::new`] and [`RaggedSimdWordAndCo::bound`]).
    pub fn over<F: MulField>(self) -> RaggedSimdWordAndCo<'a, F> {
        RaggedSimdWordAndCo { regions: self.regions, max_outer_vars: self.max_outer_vars, digest: self.digest, field: core::marker::PhantomData }
    }

    #[inline]
    pub fn num_regions(&self) -> usize {
        self.regions.len()
    }

    #[inline]
    pub fn max_outer_vars(&self) -> usize {
        self.max_outer_vars
    }

    /// The most word variables a region has: the inner sum-check has six more rounds.
    pub fn max_word_vars(&self) -> usize {
        self.regions.iter().map(|r| r.system.transparent_word_vars()).max().unwrap_or(0)
    }

    /// The shape a transparent verifier of this coprocessor reads, as the natural numbers
    /// `PanZk.Zkvm.TransparentWords.parseRagged` takes; `None` when `bind` absorbs the regions'
    /// digest (not [`Self::bound`]) or a region's system has uniform blocks (only flat rows are
    /// written). Each region's rows are as in [`WordAndCo::transparent_shape`]:
    ///
    /// ```text
    /// bit_vars max_outer_vars regions
    ///   per region: seg_vars seg_sel lane_vars word_count rows
    ///     per row, per side A B C: terms (word_idx packed_op)..
    ///     per row: const_a const_b const_c
    /// ```
    pub fn transparent_shape(&self, layout: &Layout) -> Option<Vec<u64>> {
        if self.digest.is_some() || self.regions.iter().any(|r| !r.system.blocks.is_empty()) {
            return None;
        }
        let mut out = vec![layout.bit_vars() as u64, self.max_outer_vars as u64, self.regions.len() as u64];
        for r in &self.regions {
            let (sys, s) = (r.system, &layout.segments()[r.seg.0]);
            out.extend([s.vars as u64, (s.offset >> s.vars) as u64, r.lane_vars as u64]);
            out.extend([sys.word_count as u64, sys.consts.len() as u64]);
            for (i, consts) in sys.consts.iter().enumerate() {
                for side in 0..3 {
                    let terms = sys.row_terms(i, side);
                    out.push(terms.len() as u64);
                    out.extend(terms.iter().flat_map(|t| [u64::from(t.word_idx), u64::from(t.op)]));
                }
                out.extend(consts);
            }
        }
        Some(out)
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

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(Vec<E>, Vec<E>), WordOpsError> {
        if self.regions.is_empty() {
            return Err(WordOpsError::Segment);
        }
        for r in &self.regions {
            if layout.segments().get(r.seg.0).is_none_or(|s| s.vars != r.segment_vars()) {
                return Err(WordOpsError::Segment);
            }
        }
        match &self.digest {
            Some(d) => t.absorb_digest32(LABEL_RAGGED, d),
            None => t.absorb_words(LABEL_RAGGED, &[]),
        }
        t.absorb_count(LABEL_RAGGED, self.regions.len());
        let tau: Vec<E> = t.draw_fields(self.max_outer_vars);
        let alpha: E = t.draw_field();
        let mut alpha_pow = Vec::with_capacity(self.regions.len());
        let mut cur = E::ONE;
        for idx in 0..self.regions.len() {
            alpha_pow.push(cur);
            if idx + 1 < self.regions.len() {
                cur *= alpha;
            }
        }
        Ok((tau, alpha_pow))
    }
}

impl<E: MulField> CoProver<E> for RaggedSimdWordAndCo<'_, E> {
    type Proof = RaggedSimdWordAndProof<E>;
    type Error = WordOpsError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(RaggedSimdWordAndProof<E>, Vec<Claim<E>>), WordOpsError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: MulField> CoVerifier<E> for RaggedSimdWordAndCo<'_, E> {
    type Proof = RaggedSimdWordAndProof<E>;
    type Error = WordOpsError;

    fn verify(&self, layout: &Layout, proof: &RaggedSimdWordAndProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, WordOpsError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for both modes. In the hiding mode the shared outer rounds, every region's
/// finals, inner rounds and segment value are padded, and each region's gate `A_m B_m + C_m` is
/// one product of hidden values.
impl<E: MulField> Coprocessor<E> for RaggedSimdWordAndCo<'_, E> {
    type Proof = RaggedSimdWordAndProof<E>;
    type Error = WordOpsError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        // Three a round of the outer sum-check; each region's three finals; two a round of the inner one; each region's value.
        let inner = 2 * (BIT_VARS + self.max_word_vars());
        HiddenShape { sends: 3 * self.max_outer_vars + 4 * self.regions.len() + inner, products: self.regions.len() }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(RaggedSimdWordAndProof<E>, Vec<Claim<E>>), WordOpsError> {
        let (tau, alpha_pow) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let k_reg = self.regions.len();

        let mut packed_regions = Vec::with_capacity(k_reg);
        for (r, &weight) in self.regions.iter().zip(&alpha_pow) {
            let seg_words = table.segment(r.seg);
            let wv = r.system.transparent_word_vars();
            let rv = r.system.transparent_row_vars();
            let lv = r.lane_vars;
            let lane_stride = 1usize << wv;
            let num_lanes = 1usize << lv;
            let (words, device) = lane_sides(r.system, seg_words, lane_stride, num_lanes, rv);
            let w_m = BIT_VARS + rv + lv;
            packed_regions.push(OuterRegion {
                w_m,
                weight,
                // Ragged verification uses the full equality polynomial.
                // eval_lane_rows puts zero in all three sides of every padding row.
                rows: RowWeight::Eq(tau[BIT_VARS..w_m].to_vec()),
                words,
                device,
            });
        }

        let (outer, r_outer, finals) =
            prove_outer_zerocheck(self.max_outer_vars, &tau, packed_regions, LABEL_RAGGED_OUTER, tx);
        let finals: Vec<[E; 3]> =
            finals.iter().map(|fin| tx.send(LABEL_RAGGED_FINALS, fin).try_into().expect("three finals sent")).collect();
        let gamma = tx.draw_challenge();

        let (inner, rho, values) = prove_ragged_inner(&self.regions, table, &r_outer, gamma, tx);
        let mut seg_vals = Vec::with_capacity(k_reg);
        let mut claims = Vec::with_capacity(k_reg);
        for (r, seg_val) in self.regions.iter().zip(values) {
            let wv = r.system.transparent_word_vars();
            let rv = r.system.transparent_row_vars();
            let mut rho_full = rho[..BIT_VARS + wv].to_vec();
            rho_full.extend_from_slice(&r_outer[BIT_VARS + rv..BIT_VARS + rv + r.lane_vars]);
            seg_vals.push(tx.send(LABEL_RAGGED_VAL, &[seg_val])[0]);
            claims.push((table.layout.lift(r.seg, &rho_full), seg_val));
        }

        Ok((RaggedSimdWordAndProof { outer, finals, inner, seg_vals }, claims))
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &RaggedSimdWordAndProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, WordOpsError> {
        let (tau, alpha_pow) = self.bind(layout, &mut PublicHeader::new(t))?;
        let k_reg = self.regions.len();
        if proof.finals.len() != k_reg || proof.seg_vals.len() != k_reg {
            return Err(WordOpsError::ProofShape);
        }

        let w_max = self.max_outer_vars;
        let (r_outer, f_outer) =
            hidden::verify_rounds(a, t, LABEL_RAGGED_OUTER, A::V::from(E::ZERO), &proof.outer, w_max, 3)
                .ok_or(WordOpsError::ProofShape)?;
        let mut fins = Vec::with_capacity(k_reg);
        let mut gates = Vec::with_capacity(k_reg);
        for fin in &proof.finals {
            let (fin, gate) = recv_finals(a, t, LABEL_RAGGED_FINALS, fin);
            fins.push(fin);
            gates.push(gate);
        }
        let gamma: E = t.challenge_field();

        // Suffix zero-selector products `suf_chi[w] = prod_{j = w .. W - 1} (1 + r_outer[j])`.
        let mut suf_chi = vec![E::ONE; w_max + 1];
        for j in (0..w_max).rev() {
            suf_chi[j] = suf_chi[j + 1] * (E::ONE ^ r_outer[j]);
        }
        // Note: `eq(tau[..w_m], r_outer[..w_m]) * prod_{j = w_m .. W - 1} eq(tau[j], r_outer[j]) == eq(tau, r_outer)`.
        let eq_tau_rho = eq_eval(&tau, &r_outer);
        let mut weighted_gate_sum = A::V::from(E::ZERO);
        for ((r, gate), &weight) in self.regions.iter().zip(gates).zip(&alpha_pow) {
            weighted_gate_sum = weighted_gate_sum + gate * (weight * suf_chi[r.outer_vars()]);
        }
        if !a.zero(f_outer + weighted_gate_sum * eq_tau_rho) {
            return Err(WordOpsError::OuterFinal);
        }

        let r_j = &r_outer[..BIT_VARS];
        let sides = [E::ONE, gamma, gamma * gamma];
        let mut evs = Vec::with_capacity(k_reg);
        let mut targets = Vec::with_capacity(k_reg);
        for (r, fin) in self.regions.iter().zip(&fins) {
            let mut ev = WordRowsEval::new(r.system).ok_or(WordOpsError::Weights)?;
            let r_i = &r_outer[BIT_VARS..BIT_VARS + ev.row_vars()];
            let const_sum = ev.const_sum(r_j, r_i, sides).ok_or(WordOpsError::Weights)?;
            targets.push(fin[0].clone() + fin[1].clone() * sides[1] + fin[2].clone() * sides[2] + A::V::from(const_sum));
            evs.push(ev);
        }
        let word_vars: Vec<usize> = evs.iter().map(WordRowsEval::word_vars).collect();
        let (rho, vals) = verify_ragged_inner_in(a, t, &word_vars, targets, gamma, &proof.inner, &proof.seg_vals, |m, rho| {
            let r_i = &r_outer[BIT_VARS..BIT_VARS + evs[m].row_vars()];
            evs[m].step_weight(r_j, r_i, &rho[..BIT_VARS], &rho[BIT_VARS..], sides).ok_or(WordOpsError::Weights)
        })?;
        let mut claims = Vec::with_capacity(k_reg);
        for ((r, val), ev) in self.regions.iter().zip(vals).zip(&evs) {
            let mut rho_full = rho[..BIT_VARS + ev.word_vars()].to_vec();
            let lanes = BIT_VARS + ev.row_vars();
            rho_full.extend_from_slice(&r_outer[lanes..lanes + r.lane_vars]);
            claims.push((layout.lift(r.seg, &rho_full), val));
        }

        Ok(claims)
    }
}

/// Prover-supplied advice for deferred/holographic verification of [`RaggedSimdWordAndCo`]:
/// per region `m`, `(w_sides, c_sides)` give the three linear-wiring evaluations
/// `[W_0~, W_1~, W_2~]` and three constant-vector evaluations `[C_0~, C_1~, C_2~]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaggedDeferredAdvice {
    pub regions: Vec<([BinExt; 3], [BinExt; 3])>,
}

impl RaggedSimdWordAndCo<'_> {
    /// Precompute `(wiring_matrix_id, const_matrix_id)` for each region in `self.regions`.
    /// These IDs name matrix obligations. [`Self::verify_deferred`] checks their order
    /// against the current systems before touching the transcript or accumulator.
    pub fn matrix_ids(&self) -> Vec<(dsig_binfield::BinDigest, dsig_binfield::BinDigest)> {
        self.regions
            .iter()
            .map(|r| {
                (
                    crate::carried_public::word_system_wiring_matrix_id(r.system),
                    crate::carried_public::word_system_const_matrix_id(r.system),
                )
            })
            .collect()
    }

    /// Compute honest [`RaggedDeferredAdvice`] by replaying `proof` once on the prover side.
    pub fn collect_deferred_advice(
        &self,
        layout: &Layout,
        proof: &RaggedSimdWordAndProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<Claim>, RaggedDeferredAdvice), WordOpsError> {
        let (tau, alpha_pow) = self.bind(layout, &mut PublicHeader::new(t))?;
        let k_reg = self.regions.len();
        if proof.finals.len() != k_reg || proof.seg_vals.len() != k_reg {
            return Err(WordOpsError::ProofShape);
        }
        let w_max = self.max_outer_vars;
        let (r_outer, f_outer) =
            hidden::verify_rounds(&mut Plain, t, LABEL_RAGGED_OUTER, BinExt::ZERO, &proof.outer, w_max, 3)
                .ok_or(WordOpsError::ProofShape)?;
        let mut fins = Vec::with_capacity(k_reg);
        let mut gates = Vec::with_capacity(k_reg);
        for fin in &proof.finals {
            let (fin, gate) = recv_finals(&mut Plain, t, LABEL_RAGGED_FINALS, fin);
            fins.push(fin);
            gates.push(gate);
        }
        let gamma = t.challenge_ext();

        let mut suf_chi = vec![BinExt::ONE; w_max + 1];
        for j in (0..w_max).rev() {
            suf_chi[j] = suf_chi[j + 1] * (BinExt::ONE ^ r_outer[j]);
        }
        let eq_tau_rho = eq_eval(&tau, &r_outer);
        let mut weighted_gate_sum = BinExt::ZERO;
        for ((r, gate), &weight) in self.regions.iter().zip(gates).zip(&alpha_pow) {
            weighted_gate_sum ^= gate * (weight * suf_chi[r.outer_vars()]);
        }
        if f_outer != weighted_gate_sum * eq_tau_rho {
            return Err(WordOpsError::OuterFinal);
        }

        let r_j = &r_outer[..BIT_VARS];
        let g2 = gamma * gamma;
        let units = [[BinExt::ONE, BinExt::ZERO, BinExt::ZERO], [BinExt::ZERO, BinExt::ONE, BinExt::ZERO], [BinExt::ZERO, BinExt::ZERO, BinExt::ONE]];
        let by_side = |x: &[BinExt; 3]| x[0] ^ gamma * x[1] ^ g2 * x[2];
        let mut evs = Vec::with_capacity(k_reg);
        let mut regions: Vec<([BinExt; 3], [BinExt; 3])> = Vec::with_capacity(k_reg);
        let mut targets = Vec::with_capacity(k_reg);
        for (r, fin) in self.regions.iter().zip(&fins) {
            let mut ev = WordRowsEval::new(r.system).ok_or(WordOpsError::Weights)?;
            let r_i = &r_outer[BIT_VARS..BIT_VARS + ev.row_vars()];
            let mut c_sides = [BinExt::ZERO; 3];
            for (c, sides) in c_sides.iter_mut().zip(units) {
                *c = ev.const_sum(r_j, r_i, sides).ok_or(WordOpsError::Weights)?;
            }
            targets.push(by_side(fin) ^ by_side(&c_sides));
            regions.push(([BinExt::ZERO; 3], c_sides));
            evs.push(ev);
        }
        let word_vars: Vec<usize> = evs.iter().map(WordRowsEval::word_vars).collect();
        let (rho, vals) = verify_ragged_inner_in(&mut Plain, t, &word_vars, targets, gamma, &proof.inner, &proof.seg_vals, |m, rho| {
            let r_i = &r_outer[BIT_VARS..BIT_VARS + evs[m].row_vars()];
            let (rho_j, rho_w) = rho.split_at(BIT_VARS);
            for (w, sides) in regions[m].0.iter_mut().zip(units) {
                *w = evs[m].step_weight(r_j, r_i, rho_j, rho_w, sides).ok_or(WordOpsError::Weights)?;
            }
            Ok(by_side(&regions[m].0))
        })?;
        let mut claims = Vec::with_capacity(k_reg);
        for ((r, val), ev) in self.regions.iter().zip(vals).zip(&evs) {
            let mut rho_full = rho[..BIT_VARS + ev.word_vars()].to_vec();
            let lanes = BIT_VARS + ev.row_vars();
            rho_full.extend_from_slice(&r_outer[lanes..lanes + r.lane_vars]);
            claims.push((layout.lift(r.seg, &rho_full), val));
        }

        Ok((claims, RaggedDeferredAdvice { regions }))
    }

    /// Deferred/holographic verifier for [`RaggedSimdWordAndCo`]: replays the exact same
    /// Fiat-Shamir transcript and sum-checks as [`CoVerifier::verify`] WITHOUT evaluating
    /// the step weight or the constant offset. Instead it consumes `advice` and emits typed
    /// [`crate::carried_public::PublicMatrixClaim`] obligations for each region's fixed
    /// `WordSystemWiring` and `WordSystemConst` matrices into `acc`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_deferred(
        &self,
        layout: &Layout,
        proof: &RaggedSimdWordAndProof,
        region_ids: &[(dsig_binfield::BinDigest, dsig_binfield::BinDigest)],
        advice: &RaggedDeferredAdvice,
        acc: &mut dyn crate::carried_public::DeferredPublicEval,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, WordOpsError> {
        if region_ids.len() != self.regions.len() || self.matrix_ids().as_slice() != region_ids {
            return Err(WordOpsError::ProofShape);
        }
        let (tau, alpha_pow) = self.bind(layout, &mut PublicHeader::new(t))?;
        let k_reg = self.regions.len();
        if proof.finals.len() != k_reg || proof.seg_vals.len() != k_reg || advice.regions.len() != k_reg {
            return Err(WordOpsError::ProofShape);
        }

        let w_max = self.max_outer_vars;
        let (r_outer, f_outer) =
            hidden::verify_rounds(&mut Plain, t, LABEL_RAGGED_OUTER, BinExt::ZERO, &proof.outer, w_max, 3)
                .ok_or(WordOpsError::ProofShape)?;
        let mut fins = Vec::with_capacity(k_reg);
        let mut gates = Vec::with_capacity(k_reg);
        for fin in &proof.finals {
            let (fin, gate) = recv_finals(&mut Plain, t, LABEL_RAGGED_FINALS, fin);
            fins.push(fin);
            gates.push(gate);
        }
        let gamma = t.challenge_ext();

        let mut suf_chi = vec![BinExt::ONE; w_max + 1];
        for j in (0..w_max).rev() {
            suf_chi[j] = suf_chi[j + 1] * (BinExt::ONE ^ r_outer[j]);
        }
        let eq_tau_rho = eq_eval(&tau, &r_outer);
        let mut weighted_gate_sum = BinExt::ZERO;
        for ((r, gate), &weight) in self.regions.iter().zip(gates).zip(&alpha_pow) {
            weighted_gate_sum ^= gate * (weight * suf_chi[r.outer_vars()]);
        }
        if f_outer != weighted_gate_sum * eq_tau_rho {
            return Err(WordOpsError::OuterFinal);
        }

        let g2 = gamma * gamma;
        let r_j = &r_outer[..BIT_VARS];
        let by_side = |x: &[BinExt; 3]| x[0] ^ gamma * x[1] ^ g2 * x[2];
        let word_vars: Vec<usize> = self.regions.iter().map(|r| r.system.transparent_word_vars()).collect();
        let targets = fins.iter().zip(&advice.regions).map(|(fin, (_, c_sides))| by_side(fin) ^ by_side(c_sides)).collect();
        let (rho, vals) =
            verify_ragged_inner_in(&mut Plain, t, &word_vars, targets, gamma, &proof.inner, &proof.seg_vals, |m, _| Ok(by_side(&advice.regions[m].0)))?;
        let mut claims = Vec::with_capacity(k_reg);

        for ((m, r), val) in self.regions.iter().enumerate().zip(vals) {
            let rv = r.system.transparent_row_vars();
            let wv = r.system.transparent_word_vars();
            let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
            let rho_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + r.lane_vars];
            let (w_sides, c_sides) = advice.regions[m];
            let (w_id, c_id) = region_ids[m];
            let mut rho_full = rho[..BIT_VARS + wv].to_vec();

            let wiring_kind = crate::carried_public::PublicMatrixKind::WordSystemWiring { row_vars: rv, word_vars: wv };
            let const_kind = crate::carried_public::PublicMatrixKind::WordSystemConst { row_vars: rv };
            for side in 0..3usize {
                let s0 = BinExt::from_bit((side & 1) == 1);
                let s1 = BinExt::from_bit(((side >> 1) & 1) == 1);
                let mut w_pt = Vec::with_capacity(BIT_VARS + wv + BIT_VARS + rv + 2);
                w_pt.extend_from_slice(&rho_full);
                w_pt.extend_from_slice(r_j);
                w_pt.extend_from_slice(r_i);
                w_pt.extend_from_slice(&[s0, s1]);
                acc.defer(crate::carried_public::PublicMatrixClaim {
                    matrix_id: w_id,
                    kind: wiring_kind.clone(),
                    point: w_pt,
                    claimed_val: w_sides[side],
                });

                let mut c_pt = Vec::with_capacity(BIT_VARS + rv + 2);
                c_pt.extend_from_slice(r_j);
                c_pt.extend_from_slice(r_i);
                c_pt.extend_from_slice(&[s0, s1]);
                acc.defer(crate::carried_public::PublicMatrixClaim {
                    matrix_id: c_id,
                    kind: const_kind.clone(),
                    point: c_pt,
                    claimed_val: c_sides[side],
                });
            }

            rho_full.extend_from_slice(rho_lane);
            claims.push((layout.lift(r.seg, &rho_full), val));
        }

        Ok(claims)
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_field::Field;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use crate::zk::{ZkSlabProver, ZkSlabVerifier};
    use dsig_binfield::BinTarget;
    use dsig_field::sumcheck::verify_rounds;

    /// Every `Rsm` the decoders accept: `apply` copies exactly the bits `src_bit` names, the
    /// packed form roundtrips, `sll16` is the four-lane shift, and the zero and sign extensions
    /// (Lean `MaskCode.low32`, `SlabShiftOp.sext32`) are what they say.
    #[test]
    fn rsm_apply_matches_src_bit_and_packs() {
        let xs = [0x8123_4567_89AB_CDEFu64, 0x7FFF_0000_FFFF_0001, u64::MAX, 1, 0x8000_0000_0000_0000];
        for k in 0..7u8 {
            let p = 1u8 << k;
            for (start, lenm1) in [(0, 0), (0, p - 1), (p - 1, 0), (p / 2, p / 2), (1 % p, p.saturating_sub(2))] {
                let mask = MaskCode { k, start, lenm1 };
                for (rot, ash) in [(0, 0), (1, 0), (63, 0), (32, 32), (7, 13), (0, 63)] {
                    let op = ShiftOp::Rsm { rot, ash, mask };
                    assert_eq!(ShiftOp::unpack(op.pack()), Some(op));
                    let field = rot == 0 && k == 6 && start == 0;
                    assert_eq!(op.encode_lean_tag(), field.then_some((0x40 + lenm1, ash)));
                    if let Some((tag, arg)) = op.encode_lean_tag() {
                        assert_eq!(ShiftOp::decode_lean_tag(tag, arg), Some(op));
                    }
                    for &x in &xs {
                        let y = op.apply(x);
                        for d in 0..64 {
                            let want = op.src_bit(d).map_or(false, |s| (x >> s) & 1 == 1);
                            assert_eq!((y >> d) & 1 == 1, want, "{op:?} x={x:#x} bit {d}");
                        }
                    }
                }
            }
        }
        for s in 0..16u8 {
            let keep = ((0xFFFFu64 << s) & 0xFFFF) * 0x0001_0001_0001_0001;
            for &x in &xs {
                assert_eq!(ShiftOp::sll16(s).apply(x), (x << s) & keep);
            }
        }
        let zext = ShiftOp::Rsm { rot: 0, ash: 0, mask: MaskCode { k: 6, start: 0, lenm1: 31 } };
        let sext = ShiftOp::Rsm { rot: 32, ash: 32, mask: MaskCode { k: 0, start: 0, lenm1: 0 } };
        for &x in &xs {
            assert_eq!(zext.apply(x), x & 0xFFFF_FFFF);
            assert_eq!(sext.apply(x), x as u32 as i32 as i64 as u64);
        }
        // Lean `SlabShiftOp.pack (.rsm 61 0 ⟨6, 3, 28⟩)`: 128 + 6 + 256·61 + 2^20·3 + 2^26·28.
        let op = ShiftOp::Rsm { rot: 61, ash: 0, mask: MaskCode { k: 6, start: 3, lenm1: 28 } };
        assert_eq!(op.pack(), 128 + 6 + 256 * 61 + (1 << 20) * 3 + (1 << 26) * 28);
        // Tags 0x87 and above, and `k = 7`, name no operation.
        assert_eq!(ShiftOp::unpack(0x87), None);
        // The two-byte tags: a field starts inside the word, and nothing lies between the families.
        for (tag, arg) in [(0x40, 64), (0x7F, 255), (0x10, 0), (0x3F, 0), (0x80, 0)] {
            assert_eq!(ShiftOp::decode_lean_tag(tag, arg), None);
        }
    }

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
        assert_eq!(WordAndCo::segment_vars(&sys), sys.segment_vars(), "hiding and transparent share one segment size");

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
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"st", &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let raw = proof.to_bytes();
        let dec = WordAndProof::from_bytes(&raw).expect("decodes");
        assert_eq!(dec, proof);
        assert!(WordAndProof::<BinExt>::from_bytes(&raw[..raw.len() - 1]).is_none());
        assert!(WordAndProof::<BinExt>::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

        let mut tv = BinTranscript::new(b"test-word-and-plain");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"st", &mut tv).unwrap();
        sv.run(&co, &dec, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // 1-bit witness tamper rejected!
        let mut bad_words = words;
        let bit_pos = co.bit_position(&layout, ch_layout.keystream[4], 23);
        bad_words[bit_pos / 64] ^= 1 << (bit_pos % 64);
        let mut tp2 = BinTranscript::new(b"test-word-and-plain-bad");
        let mut sp2 = SlabProver::commit(layout.clone(), bad_words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"st", &mut tp2).unwrap();
        let bad_proof = sp2.run(&co, &mut rng, &mut tp2).unwrap();
        let bad_opening = sp2.open(&mut tp2).unwrap();
        let mut tv2 = BinTranscript::new(b"test-word-and-plain-bad");
        let mut sv2 = SlabVerifier::new(layout, &bad_opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"st", &mut tv2).unwrap();
        assert_eq!(sv2.run(&co, &bad_proof, &mut tv2), Err(SlabError::Coprocessor(WordOpsError::Refused)));
    }

    #[test]
    fn sparse_shift_rows_stay_sparse_and_match_dense() {
        let mut sys = WordSystem::new(1 << 16);
        for i in 0..64 {
            sys.push_lin(&WordLin::shifted(i * 1024, ShiftOp::Rotr64(i as u8)), &WordLin::from_const(0), &WordLin::from_const(0));
        }
        let beta = BinExt([dsig_binfield::GF2_64(2); 5]);
        let weights = factor_word_step_weights(
            &sys, &[BinExt::ONE; 64], &vec![beta; sys.transparent_row_vars()],
            BinExt::ONE, BinExt::ONE, false, None,
        );
        assert_eq!(weights.q_ops.len(), 64);
        assert!(weights.word_terms.is_empty());
        assert!(weights.q_ops.iter().all(|q| matches!(q, WordCoefficients::Sparse(_))));
        let mut sparse = std::collections::BTreeMap::new();
        let mut dense = vec![BinExt::ZERO; 128];
        for i in 0..64u64 {
            let j = (i as usize) * 7 % 128;
            *sparse.entry(j).or_insert(BinExt::ZERO) ^= beta.mul_node(i + 1);
            dense[j] ^= beta.mul_node(i + 1);
        }
        let sparse = SparseRow { words: sparse.keys().copied().collect(), values: sparse.values().copied().collect() };
        let (sparse, dense) = (WordCoefficients::Sparse(sparse), WordCoefficients::Dense(dsig_field::arena::copied(&dense)));
        for (off, len) in [(0, 128), (5, 64), (64, 64), (100, 3)] {
            let (mut got, mut want) = (vec![BinExt::ONE; len], vec![BinExt::ONE; len]);
            sparse.add_scaled_at(beta, off, &mut got);
            dense.add_scaled_at(beta, off, &mut want);
            assert_eq!(got, want, "words {off}..{}", off + len);
        }
    }

    #[test]
    fn compact_lane_rows_match_flat_and_verify() {
        let mut compact = WordSystem::new(6);
        let mut block = UniformWordBlock::new(3, 7, vec![
            WordBlockRef::Affine { off: 0, stride: 2 },
            WordBlockRef::Index,
            WordBlockRef::Affine { off: 1, stride: 2 },
        ]);
        block.push_lin(&WordLin::word(0), &WordLin::word(1), &WordLin::word(2));
        compact.push_block(block);
        let mut flat = WordSystem::new(6);
        for r in 0..3 {
            flat.push_lin(&WordLin::word(2*r), &WordLin::from_const(7+r as u64), &WordLin::word(2*r+1));
        }
        let mut rng = XofRng::from_seed([0x69; 32]);
        for lv in [0, 4, 8] {
            let layout = Layout::new(&[("co", compact.simd_segment_vars(lv))]).unwrap();
            let mut table = vec![0; layout.words()];
            for lane in table.chunks_mut(8) {
                for r in 0..3 {
                    lane[2*r] = rng.next_u64();
                    lane[2*r+1] = lane[2*r] & (7+r as u64);
                }
            }
            let rows = |sys: &WordSystem| sys.eval_lane_rows(&table, 8, 1 << lv, sys.transparent_row_vars());
            assert_eq!(rows(&compact), rows(&flat));
            let bits = Bits { layout: &layout, words: &table };
            let tr = || BinTranscript::new(b"compact-lanes");
            let prove = |sys: &WordSystem, rng: &mut XofRng| {
                let co = SimdWordAndCo::bound(&layout, "co", sys, lv).unwrap();
                let (proof, claims) = co.prove(&bits, rng, &mut tr()).unwrap();
                assert_eq!(co.verify(&layout, &proof, &mut tr()).unwrap(), claims);
                let ragged = RaggedSimdWordAndCo::bound(&layout, &[RaggedRegionSpec::new(SegId(0), lv, sys)]).unwrap();
                let (rp, rc) = ragged.prove(&bits, rng, &mut tr()).unwrap();
                assert_eq!(ragged.verify(&layout, &rp, &mut tr()).unwrap(), rc);
                (proof, claims, rp, rc)
            };
            assert_eq!(prove(&compact, &mut rng), prove(&flat, &mut rng));
        }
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
            let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"simd", &mut tp).unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();

            // Rank-1 collapse check: inner round count MUST be `6 + word_vars`, independent of `B`!
            assert_eq!(proof.inner.len(), BIT_VARS + sys.transparent_word_vars());
            assert_eq!(proof.outer.len(), BIT_VARS + sys.split_linear().0.transparent_row_vars() + lane_vars);
            inner_rounds_by_b.push(proof.inner.len());

            // Codec roundtrip & strict rejection.
            let raw = proof.to_bytes();
            let dec = SimdWordAndProof::from_bytes(&raw).expect("decodes");
            assert_eq!(dec, proof);
            assert!(SimdWordAndProof::from_bytes(&raw[..raw.len() - 1]).is_none());
            assert!(SimdWordAndProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

            let mut tv = BinTranscript::new(b"test-simd-word-and");
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"simd", &mut tv).unwrap();
            sv.run(&co, &dec, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();

            // 1-bit tamper in the last lane must be caught!
            let mut bad_words = words;
            let p = co.bit_position(&layout, b_lanes - 1, 4, 37);
            bad_words[p / 64] ^= 1 << (p % 64);
            let mut tp2 = BinTranscript::new(b"test-simd-word-and-bad");
            let mut sp2 = SlabProver::commit(layout.clone(), bad_words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"simd", &mut tp2).unwrap();
            let bad_proof = sp2.run(&co, &mut rng, &mut tp2).unwrap();
            let bad_opening = sp2.open(&mut tp2).unwrap();
            let mut tv2 = BinTranscript::new(b"test-simd-word-and-bad");
            let mut sv2 = SlabVerifier::new(layout, &bad_opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"simd", &mut tv2).unwrap();
            assert_eq!(sv2.run(&co, &bad_proof, &mut tv2), Err(SlabError::Coprocessor(WordOpsError::Refused)));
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

        // End-to-end hiding spine proof & verification via `WordAndCo` + `run_hidden` + `Uniform`.
        let layout = Layout::new(&[("chacha", WordAndCo::segment_vars(&sys))]).unwrap();
        let co = WordAndCo::new(&layout, "chacha", &sys).unwrap();
        let mut data = vec![0u64; layout.words()];
        co.fill(&layout, &witness, &mut data);
        harness::run(&layout, &data, &co, Variant::default()).unwrap();

        // Flipping a bit in any intermediate sum, keystream, or ciphertext word must be rejected!
        for bad_word in [ch_layout.intermediates[17], ch_layout.keystream[3], ch_layout.ciphertext[7]] {
            let mut bad_w = witness.clone();
            bad_w[bad_word] ^= 1 << 19;
            assert!(!sys.eval_check(&bad_w));
            let mut bad_data = vec![0u64; layout.words()];
            co.fill(&layout, &bad_w, &mut bad_data);
            assert!(
                harness::run(&layout, &bad_data, &co, Variant::default()).is_err(),
                "corrupted word {bad_word} must be rejected"
            );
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
            SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ragged", &mut tp).unwrap();
        let proof = sp.run(&ragged, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        // Shared outer sumcheck uses `max_m w_m = 19` rounds instead of `6 + 18 + 19 = 43` rounds!
        assert_eq!(proof.outer.len(), 19);
        assert_eq!(proof.num_regions(), 3);
        // One inner sumcheck for the three regions, of the rounds of the one with the most words.
        let most = [&sys0, &sys1, &sys2].map(|s| s.transparent_word_vars()).into_iter().max().unwrap();
        assert!([&sys0, &sys1, &sys2].iter().any(|s| s.transparent_word_vars() < most), "regions of different lengths");
        assert_eq!(proof.inner.len(), BIT_VARS + most);

        // Canonical binary codec roundtrip & strict malformed rejection.
        let raw = proof.to_bytes();
        let dec = RaggedSimdWordAndProof::from_bytes(&raw).expect("valid ragged proof decodes");
        assert_eq!(dec, proof);
        assert!(RaggedSimdWordAndProof::from_bytes(&raw[..raw.len() - 1]).is_none());
        assert!(RaggedSimdWordAndProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());
        let k_off = 2 * COUNT_BYTES + 19 * 3 * BIN_EXT_BYTES;
        let mut zero_k = raw.clone();
        zero_k[k_off..k_off + COUNT_BYTES].copy_from_slice(&0u64.to_le_bytes());
        assert!(RaggedSimdWordAndProof::from_bytes(&zero_k).is_none());
        let mut huge_k = raw[..k_off + COUNT_BYTES].to_vec();
        huge_k[k_off..k_off + COUNT_BYTES].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(RaggedSimdWordAndProof::from_bytes(&huge_k).is_none());

        let mut tv = BinTranscript::new(b"test-ragged-simd-word-and");
        let mut sv =
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ragged", &mut tv)
                .unwrap();
        sv.run(&ragged, &dec, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // Forged proof fields (`finals` and `seg_vals`) in any region must be rejected directly by verifier.
        for m in 0..3 {
            let mut bad_fin = dec.clone();
            bad_fin.finals[m][2] ^= BinExt::ONE;
            let mut tv_f = BinTranscript::new(b"test-ragged-simd-word-and");
            let mut sv_f =
                SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ragged", &mut tv_f)
                    .unwrap();
            assert_eq!(
                sv_f.run(&ragged, &bad_fin, &mut tv_f),
                Err(SlabError::Coprocessor(WordOpsError::OuterFinal))
            );

            // A changed round of the one inner sum-check is every region's.
            let mut bad_round = dec.clone();
            bad_round.inner[m][m % 2] ^= BinExt::ONE;
            let mut tv_r = BinTranscript::new(b"test-ragged-simd-word-and");
            let mut sv_r =
                SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ragged", &mut tv_r)
                    .unwrap();
            assert_eq!(sv_r.run(&ragged, &bad_round, &mut tv_r), Err(SlabError::Coprocessor(WordOpsError::InnerFinal)));

            let mut bad_val = dec.clone();
            bad_val.seg_vals[m] ^= BinExt::ONE;
            let mut tv_v = BinTranscript::new(b"test-ragged-simd-word-and");
            let mut sv_v =
                SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ragged", &mut tv_v)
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
                SlabProver::commit(layout.clone(), bad_words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ragged", &mut tp_bad)
                    .unwrap();
            let bad_proof = sp_bad.run(&ragged, &mut rng, &mut tp_bad).unwrap();
            let bad_open = sp_bad.open(&mut tp_bad).unwrap();

            let mut tv_bad = BinTranscript::new(b"test-ragged-simd-word-and-bad");
            let mut sv_bad = SlabVerifier::new(
                layout.clone(),
                &bad_open.commitment,
                BinTarget::Everyday80,
                dsig_binfield::Destination::Offchain,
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

    /// The bit transpose and the `{0, 1, inf}` extension behind the bit rounds and the lane fold,
    /// against their definitions on random words.
    #[test]
    fn transpose64_and_tern_extend_match_their_definitions() {
        let mut rng = XofRng::from_seed([0x71; 32]);
        let rows: [u64; 64] = core::array::from_fn(|_| rng.next_u64());
        let mut t = rows;
        transpose64(&mut t);
        for (c, &col) in t.iter().enumerate() {
            for (r, &row) in rows.iter().enumerate() {
                assert_eq!((col >> r) & 1, (row >> c) & 1, "bit ({r}, {c})");
            }
        }
        let (mut ext, mut lin) = ([0u64; TERN], [0u64; TERN]);
        tern_extend(&t, true, &mut ext);
        tern_extend(&t, false, &mut lin);
        for v in 0..TERN {
            let digits: Vec<usize> = (0..BIT_VARS).map(|k| (v / 3usize.pow(k as u32)) % 3).collect();
            // `A(v)`: the XOR over the binary points that agree with `v` off its `inf` coordinates.
            let mut want = 0u64;
            for j in 0..64usize {
                if digits.iter().enumerate().all(|(k, &d)| d == 2 || d == (j >> k) & 1) {
                    want ^= t[j];
                }
            }
            assert_eq!(ext[v], want, "v = {digits:?}");
            assert_eq!(lin[v], if digits.contains(&2) { 0 } else { want }, "v = {digits:?}");
        }
    }

    #[test]
    fn mixed_zerocheck_matches_direct_cubic_rounds_and_draws() {
        // Arbitrary A,B,C, including nonzero residuals. One field region
        // finishes immediately, one in the middle of the packed prefix,
        // and a third after the word rows. Exercise tau_j=0 as well.
        use dsig_binfield::poly::mle_eval;
        let mut rng = XofRng::from_seed([19; 32]);
        let words: Vec<[Vec<u64>; 3]> = [1, 2].into_iter()
            .map(|n| core::array::from_fn(|_| (0..n).map(|_| rng.next_u64()).collect())).collect();
        let mut a = BinTranscript::new(b"mixed-outer");
        let fields: Vec<[Vec<BinExt>; 3]> = [1, 4, 256].into_iter()
            .map(|n| core::array::from_fn(|_| a.challenge_exts(n))).collect();
        let mut tau = a.challenge_exts(8);
        tau[1] = BinExt::ZERO;
        let alpha = a.challenge_ext();
        let mut b = a.clone();
        let label = b"outer";
        let (rounds, point, finals) = prove_mixed_zerocheck(&tau, alpha, words.clone(), fields.clone(), label, &mut a);
        let mut tables: Vec<[Vec<BinExt>; 3]> = words.into_iter().map(|abc| abc.map(|v| {
            (0..v.len() * 64).map(|i| BinExt::from_bit((v[i / 64] >> (i % 64)) & 1 != 0)).collect()
        })).collect();
        tables.extend(fields);
        let at = |x: &[BinExt]| {
            let mut scale = BinExt::ONE;
            let mut sum = BinExt::ZERO;
            for abc in &tables {
                let vars = abc[0].len().trailing_zeros() as usize;
                let [av, bv, cv] = abc.each_ref().map(|v| mle_eval(v, &x[..vars]));
                sum ^= scale * eq_at_index(&x[vars..], 0) * (av * bv ^ cv);
                scale *= alpha;
            }
            eq_eval(&tau, x) * sum
        };
        assert_eq!(rounds.len(), tau.len());
        for (j, round) in rounds.iter().enumerate() {
            let msg = [0, 2, 3].map(|node| {
                let mut sum = BinExt::ZERO;
                for high in 0usize..1 << (tau.len() - j - 1) {
                    let mut x = point[..j].to_vec();
                    x.push(BinExt::domain_node(node));
                    x.extend((0..tau.len() - j - 1).map(|i| BinExt::from_bit((high >> i) & 1 != 0)));
                    sum ^= at(&x);
                }
                sum
            });
            assert_eq!(round, &msg);
            b.absorb_ext(label, &msg);
            assert_eq!(point[j], b.challenge_ext());
        }
        assert_eq!(finals.len(), tables.len());
        for (fin, abc) in finals.iter().zip(&tables) {
            let vars = abc[0].len().trailing_zeros() as usize;
            assert_eq!(*fin, abc.each_ref().map(|v| mle_eval(v, &point[..vars])));
        }
        assert_eq!(a.challenge_ext(), b.challenge_ext());
    }

    /// The dense rounds of a region of `2^v` rows against the plain algorithm, whose tables are field elements
    /// from the first round: every message, the finals and the final weight, over both challenge fields, with and
    /// without a `C` side, and with a zero coordinate of `tau` in either round of a pass.
    #[test]
    fn rounds_made_from_the_packed_words_are_those_of_the_folded_tables() {
        fn check<E: ChallengeField>(v: usize, has_c: bool, zero_at: Option<usize>) {
            let mut t = BinTranscript::new(b"dense-rounds");
            t.absorb_count(b"case", 64 * v + 2 * zero_at.map_or(31, |z| z) + usize::from(has_c));
            let mut draw = |n: usize| -> Vec<E> { (0..n).map(|_| t.challenge_field()).collect() };
            let (tau_j, rho, mut tau, rs) = (draw(BIT_VARS), draw(BIT_VARS), draw(v), draw(v));
            if let Some(z) = zero_at {
                tau[z] = E::ZERO;
            }
            let mut rng = XofRng::from_seed([v as u8; 32]);
            // A third of the rows are padding, some at the end and some between others.
            let mut side = |live: bool| -> Vec<u64> {
                (0..if live { 1usize << v } else { 0 }).map(|x| if x % 8 == 3 || x >= 3 << v >> 2 { 0 } else { rng.next_u64() }).collect()
            };
            let words = [side(true), side(true), side(has_c)];
            let eq6 = eq_table(&rho);
            let mut tables = words.each_ref().map(|w| {
                let value = |w: u64| (0..64).filter(|j| w >> j & 1 == 1).fold(E::ZERO, |acc, j| acc ^ eq6[j]);
                let mut t: Vec<E> = w.iter().map(|&w| value(w)).collect();
                t.resize(1 << v, E::ZERO);
                t
            });
            let eq = eq_table(&tau);
            let claim = (0..1usize << v).fold(E::ZERO, |acc, x| acc ^ (eq[x] * ((tables[0][x] * tables[1][x]) ^ tables[2][x])));
            let mut weight: Vec<E> = eq.into_iter().map(|e| e * dot(&eq6, &eq_table(&tau_j))).collect();
            let mut region = DenseRegion::new(&tau_j, &rho, claim, RowWeight::Eq(tau.clone()), RegionRows::Packed(words), None);
            for (round, &r) in rs.iter().enumerate() {
                let line = |t: &[E], x: usize, at: E| t[2 * x] ^ (at * (t[2 * x] ^ t[2 * x + 1]));
                let want: [E; 4] = core::array::from_fn(|n| {
                    let at = E::domain_node(n as u64);
                    (0..weight.len() / 2).fold(E::ZERO, |acc, x| {
                        let [a, b, c] = tables.each_ref().map(|t| line(t, x, at));
                        acc ^ (line(&weight, x, at) * ((a * b) ^ c))
                    })
                });
                assert_eq!(region.msg, want, "2^{v} rows, C side {has_c}, zero {zero_at:?}, round {round}");
                region.bind(r);
                for t in tables.iter_mut().chain([&mut weight]) {
                    *t = (0..t.len() / 2).map(|x| line(t, x, r)).collect();
                }
            }
            assert_eq!(region.finals(), tables.each_ref().map(|t| t[0]), "2^{v} rows");
            assert_eq!(region.final_weight(), weight[0]);
        }
        for v in 0..=12 {
            for has_c in [true, false] {
                check::<BinExt>(v, has_c, None);
                check::<dsig_binfield::BinExt192>(v, has_c, None);
            }
        }
        for z in 0..11 {
            check::<BinExt>(11, true, Some(z));
        }
    }

    /// A region whose rows are made as the passes read them, over several units of lanes, has the rounds of the
    /// same rows in memory.
    #[test]
    fn rows_made_as_they_are_read_have_the_rounds_of_rows_in_memory() {
        let sys = WordSystem::from_entries(4, WordSystem::add32_pair(0, 1, 2, 3));
        let (row_vars, lanes) = (sys.row_vars(), 1usize << 18 >> sys.row_vars());
        let mut rng = XofRng::from_seed([0x4c; 32]);
        let seg: Vec<u64> = (0..4 * lanes).map(|_| rng.next_u64()).collect();
        let made = || RegionRows::Lanes { sys: &sys, seg: &seg, lane_stride: 4, row_vars };
        assert!(made().len() > LANE_ROWS_UNIT, "more than one unit");
        let v = made().len().trailing_zeros() as usize;
        let mut t = BinTranscript::new(b"lanes");
        let (rho, tau, rs) = (t.challenge_exts(BIT_VARS), t.challenge_exts(v), t.challenge_exts(v));
        let claim = t.challenge_ext();
        let region = |rows| DenseRegion::new(&rho, &rho, claim, RowWeight::Eq(tau.clone()), rows, None);
        let (mut x, mut y) = (region(made()), region(made().pack()));
        for (round, &r) in rs.iter().enumerate() {
            assert_eq!(x.msg, y.msg, "round {round}");
            x.bind(r);
            y.bind(r);
        }
        assert_eq!(x.finals(), y.finals());
    }

    /// The ragged batch over `GF(2^192)` as over `GF(2^320)`: two regions of unequal lanes prove, decode and verify at either,
    /// the proof at three words a value is three fifths of the other, and a changed value is refused where it is checked.
    #[test]
    fn ragged_rows_prove_at_192_as_at_320() {
        fn at<E: MulField>() -> usize {
            let mut one = WordSystem::new(3);
            one.push(BitAndEntry {
                a: WordLin::word(0),
                b: WordLin::shifted(1, ShiftOp::Rotr64(19)),
                c: WordLin::word(2).xor_with(&WordLin::from_const(0xCAFE_BABE_DEAD_BEEF)),
            });
            let mut many = WordSystem::from_entries(5, WordSystem::add32_pair(0, 1, 2, 3));
            many.push(BitAndEntry {
                a: WordLin::word(2),
                b: WordLin::shifted(0, ShiftOp::Rotr64(13)),
                c: WordLin::word(4).xor_with(&WordLin::from_const(0x1357_9BDF_2468_ACE0)),
            });
            let lv = 4usize;
            let layout = Layout::new(&[("r0", SimdWordAndCo::segment_vars(&one, 0)), ("r1", SimdWordAndCo::segment_vars(&many, lv))]).unwrap();
            let co = RaggedSimdWordAndCo::from_named(&layout, &[("r0", 0, &one), ("r1", lv, &many)]).unwrap().over::<E>();
            let mut rng = XofRng::from_seed([0x19; 32]);
            let (a, b) = (rng.next_u64(), rng.next_u64());
            let lanes0 = vec![vec![a, b, (a & b.rotate_right(19)) ^ 0xCAFE_BABE_DEAD_BEEF]];
            let lanes1: Vec<Vec<u64>> = (0..1usize << lv)
                .map(|_| {
                    let (a, b) = (rng.next_u64(), rng.next_u64());
                    let (sum, carry) = add32_pair_witness(a, b);
                    let w = vec![a, b, sum, carry, (sum & a.rotate_right(13)) ^ 0x1357_9BDF_2468_ACE0];
                    assert!(many.eval_check(&w));
                    w
                })
                .collect();
            let mut words = vec![0u64; layout.words()];
            co.fill_region(&layout, 0, &lanes0, &mut words);
            co.fill_region(&layout, 1, &lanes1, &mut words);
            let (target, dest) = (BinTarget::Everyday80, dsig_binfield::Destination::Offchain);
            let mut tp = BinTranscript::new(b"test-ragged-widths");
            let mut sp = SlabProver::commit(layout.clone(), words, target, dest, b"ragged", &mut tp).unwrap().over::<E>();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open_direct(&mut tp).unwrap();
            assert_eq!(RaggedSimdWordAndProof::<E>::decode(&proof.to_bytes()).as_ref(), Some(&proof));
            let verifier = |t: &mut BinTranscript| SlabVerifier::new(layout.clone(), &opening.commitment, target, dest, b"ragged", t).unwrap().over::<E>();
            let mut tv = BinTranscript::new(b"test-ragged-widths");
            let mut sv = verifier(&mut tv);
            sv.run(&co, &proof, &mut tv).unwrap();
            sv.finish_direct(&opening, &mut tv).unwrap();
            for m in 0..2 {
                let mut bad = proof.clone();
                bad.finals[m][2] ^= E::ONE;
                let mut t = BinTranscript::new(b"test-ragged-widths");
                assert_eq!(verifier(&mut t).run(&co, &bad, &mut t), Err(SlabError::Coprocessor(WordOpsError::OuterFinal)));
                let mut bad = proof.clone();
                bad.seg_vals[m] ^= E::ONE;
                let mut t = BinTranscript::new(b"test-ragged-widths");
                assert_eq!(verifier(&mut t).run(&co, &bad, &mut t), Err(SlabError::Coprocessor(WordOpsError::InnerFinal)));
            }
            proof.byte_len()
        }
        let (narrow, wide) = (at::<dsig_binfield::BinExt192>(), at::<BinExt>());
        assert_eq!(5 * narrow, 3 * wide);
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

        let region = |w_m: usize, weight: BinExt, a: &[u64], b: &[u64], c: &[u64]| OuterRegion {
            w_m,
            weight,
            rows: RowWeight::Eq(tau[BIT_VARS..w_m].to_vec()),
            words: RegionRows::Packed([a, b, c].map(<[u64]>::to_vec)),
            device: None,
        };
        let regions = vec![region(6, alpha_pow[0], &a0, &b0, &c0), region(8, alpha_pow[1], &a1, &b1, &c1)];
        let t0 = std::time::Instant::now();
        let (rounds, r_out, finals) = prove_outer_zerocheck(w_max, &tau, regions, LABEL_RAGGED_OUTER, &mut Tx::plain(&mut tp));
        let dt = t0.elapsed();
        assert!(dt.as_millis() < 200, "skewed w_max=26 ragged outer zerocheck took {dt:?}");

        let mut tv = BinTranscript::new(b"test-ragged-oom-guard");
        let tau_v = tv.challenge_exts(w_max);
        let alpha_v = tv.challenge_ext();
        assert_eq!(tau_v, tau);
        let (r_v, f_outer) =
            verify_rounds(&mut tv, LABEL_RAGGED_OUTER, BinExt::ZERO, &rounds, w_max, 3).unwrap();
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
        // Exercise every Lean ShiftOp tag (0..=15, the lane rotations' flags riding in tags 8..=15),
        // constants, non-trivial WordAndRows, and explicit IntMul64Rows with shifted+constant
        // linear operands.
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
            c: WordLin {
                terms: core::iter::once((3, ShiftOp::Id))
                    .chain((0u8..8).map(|f| {
                        let op = ShiftOp::LaneRot32 { src_hi: f & 1 != 0, dst_hi: f & 2 != 0, rotr: 3 + f, sll1: f & 4 != 0 };
                        (usize::from(f % 3), op)
                    }))
                    .collect(),
                constant: 0,
            },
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
        // non-zero arg for ShiftOp::Id, tag >= 16, non-monotonic offset, OOB word index, OOM header.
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
        // Tag 8 on the last term `(7, Id)` is now the lane rotation with no flags and rotation 0.
        let mut lane_tag = raw.clone();
        lane_tag[terms_base + 6 * (total_terms - 1) + 4] = 8;
        let lane = WordCircuitBundle::from_lean_wprg_bytes(&lane_tag).expect("tag 8 decodes");
        assert_eq!(
            lane.mul_rows[1].hi.terms,
            vec![(7, ShiftOp::LaneRot32 { src_hi: false, dst_hi: false, rotr: 0, sll1: false })]
        );
        // Tags 16 and above are refused, as Lean `ShiftOp.decodeTag` refuses them.
        for tag in [16u8, 17, 0x80, 0xFF] {
            let mut bad_tag = raw.clone();
            bad_tag[terms_base + 6 * (total_terms - 1) + 4] = tag;
            assert_eq!(WordCircuitBundle::from_lean_wprg_bytes(&bad_tag), Err(WordOpsError::Codec));
        }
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
        use crate::intmul::{IntMulCo, IntMulError, MulShape};
        use crate::wiring::Wiring;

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
        // The second row's operands are linear forms, materialized as two projection words.
        assert_eq!(lowered.and_system.word_count, 11);
        assert_eq!(lowered.mul_rows(), vec![0, 1, 4, 5, 9, 10, 6, 7]);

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

        // A witness whose and rows hold and whose first product is false: `p0_hi` changed, with
        // `final_out` updated so the and rows still hold.
        let mut false_base = base_witness.clone();
        false_base[5] ^= 1;
        false_base[8] = false_base[5].wrapping_add(p1_lo);
        assert!(bundle.and_system.eval_check(&false_base));
        assert!(!bundle.eval_check(&false_base));
        let false_ext = lowered.extend_witness(&false_base);

        // The multiplier reads its rows' words in place from the word segment; its own segment is
        // the mask.
        let layout = Layout::new(&[
            ("word", WordAndCo::segment_vars(&lowered.and_system)),
            ("mulmask", MulShape::WORD.mask_segment_vars()),
        ])
        .unwrap();
        let word_co = WordAndCo::new(&layout, "word", &lowered.and_system).unwrap();
        let mul_co = IntMulCo::new(&layout, "word", "mulmask", MulShape::WORD, lowered.mul_rows()).unwrap();
        assert_eq!(mul_co.rows(), 2);
        let mut wiring = Wiring::default();
        wiring.fix_word(word_co.bit_position(&layout, 8, 0), final_out, 64);

        let mut rng = XofRng::from_seed([0x41; 32]);
        let fill = |ext: &[u64], rng: &mut XofRng| {
            let mut words = vec![0u64; layout.words()];
            word_co.fill(&layout, ext, &mut words);
            mul_co.fill_mask(&layout, &mut words, rng);
            words
        };
        let words = fill(&ext_witness, &mut rng);
        assert!(wiring.holds(&Bits { layout: &layout, words: &words }));

        // 1. Transparent SlabProver / SlabVerifier end-to-end (WordAndCo + IntMulCo + Wiring).
        let mut tp = BinTranscript::new(b"test-lean-wprg-plain");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"wprg", &mut tp).unwrap();
        let wp = sp.run(&word_co, &mut rng, &mut tp).unwrap();
        let mp = sp.run(&mul_co, &mut rng, &mut tp).unwrap();
        let wire_p = sp.run(&wiring, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"test-lean-wprg-plain");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"wprg", &mut tv).unwrap();
        sv.run(&word_co, &wp, &mut tv).unwrap();
        sv.run(&mul_co, &mp, &mut tv).unwrap();
        sv.run(&wiring, &wire_p, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // The false product is refused by the multiplier: by the prover's replay under debug
        // assertions, otherwise by the verifier.
        let bad_words = fill(&false_ext, &mut rng);
        let mut tp_bad = BinTranscript::new(b"test-lean-wprg-plain-bad");
        let mut sp_bad = SlabProver::commit(layout.clone(), bad_words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"wprg", &mut tp_bad).unwrap();
        let wp_bad = sp_bad.run(&word_co, &mut rng, &mut tp_bad).unwrap();
        match sp_bad.run(&mul_co, &mut rng, &mut tp_bad) {
            Err(e) => {
                assert!(cfg!(debug_assertions), "only the debug replay refuses in the prover");
                assert_eq!(e, SlabError::Coprocessor(IntMulError::Rejected));
            }
            Ok(mp_bad) => {
                assert!(!cfg!(debug_assertions), "the debug replay refuses a false product");
                let mut tv_bad = BinTranscript::new(b"test-lean-wprg-plain-bad");
                let mut sv_bad =
                    SlabVerifier::new(layout.clone(), sp_bad.commitment(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"wprg", &mut tv_bad).unwrap();
                sv_bad.run(&word_co, &wp_bad, &mut tv_bad).unwrap();
                assert_eq!(sv_bad.run(&mul_co, &mp_bad, &mut tv_bad), Err(SlabError::Coprocessor(IntMulError::Rejected)));
            }
        }

        // 2. Zero-knowledge ZkSlabProver / ZkSlabVerifier end-to-end (`WordAndCo` + `IntMulCo` +
        // `Wiring` via `run_hidden` + `Uniform`).
        let data_zk = fill(&ext_witness, &mut rng);
        let shapes = vec![
            word_co.hidden_shape(&layout).mask_shape(),
            mul_co.hidden_shape(&layout).mask_shape(),
            wiring.hidden_shape(&layout).mask_shape(),
        ];
        let mut tp_zk = BinTranscript::new(b"test-lean-wprg-zk");
        let mut sp_zk = ZkSlabProver::commit_uniform(layout.clone(), &data_zk, &shapes, b"wprg-zk", dsig_binfield::BinZkProfile::Everyday80, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut tp_zk).unwrap();
        let wp_zk = sp_zk.run_hidden(&word_co, &mut rng, &mut tp_zk).unwrap();
        let mp_zk = sp_zk.run_hidden(&mul_co, &mut rng, &mut tp_zk).unwrap();
        let wire_zk_p = sp_zk.run_hidden(&wiring, &mut rng, &mut tp_zk).unwrap();
        let open_zk = sp_zk.open_uniform(&mut tp_zk).unwrap();

        let mut tv_zk = BinTranscript::new(b"test-lean-wprg-zk");
        let mut sv_zk = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &open_zk, b"wprg-zk", dsig_binfield::BinZkProfile::Everyday80, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut tv_zk).unwrap();
        sv_zk.run_hidden(&word_co, &wp_zk, &mut tv_zk).unwrap();
        sv_zk.run_hidden(&mul_co, &mp_zk, &mut tv_zk).unwrap();
        sv_zk.run_hidden(&wiring, &wire_zk_p, &mut tv_zk).unwrap();
        sv_zk.finish_uniform(&open_zk, &mut tv_zk).unwrap();

        // The hiding prover refuses the false product.
        let bad_zk = fill(&false_ext, &mut rng);
        let mut tp_zk_bad = BinTranscript::new(b"test-lean-wprg-zk-bad");
        let mut sp_zk_bad = ZkSlabProver::commit_uniform(layout.clone(), &bad_zk, &shapes, b"wprg-zk", dsig_binfield::BinZkProfile::Everyday80, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut tp_zk_bad).unwrap();
        let _ = sp_zk_bad.run_hidden(&word_co, &mut rng, &mut tp_zk_bad).unwrap();
        assert!(sp_zk_bad.run_hidden(&mul_co, &mut rng, &mut tp_zk_bad).is_err(), "a false product is refused in the hiding mode");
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

        // 1. Full UniformWordBlock (odd, even, power-of-2, zero strides + Index ref + flat rows):
        //    the compiled constant offset and step weight against explicit
        //    brute-force summation over the exact placed row hypercube.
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
        let r_i = rand_vec(&mut rng, rv);
        let r_j = rand_vec(&mut rng, BIT_VARS);
        let rho_j = rand_vec(&mut rng, BIT_VARS);
        let rho_w = rand_vec(&mut rng, wv);
        let scale_data = rand_ext(&mut rng);
        let gamma = rand_ext(&mut rng);
        let g2 = gamma * gamma;

        let sides = [scale_data, scale_data * gamma, scale_data * g2];
        let (brute_const, brute_weight) = brute_word_weights(&sys, &r_i, &r_j, &rho_j, &rho_w, sides);
        let mut ev = WordRowsEval::new(&sys).expect("placed");
        assert_eq!(ev.const_sum(&r_j, &r_i, sides), Some(brute_const));
        assert_eq!(ev.step_weight(&r_j, &r_i, &rho_j, &rho_w, sides), Some(brute_weight));

        // 2. End-to-end ZK prove/verify + tamper rejection on a compact UniformWordBlock WordSystem.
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

        let layout = Layout::new(&[("w", WordAndCo::segment_vars(&zk_sys))]).unwrap();
        let co = WordAndCo::new(&layout, "w", &zk_sys).unwrap();
        let mut data = vec![0u64; layout.words()];
        co.fill(&layout, &witness, &mut data);
        harness::run(&layout, &data, &co, Variant::default()).unwrap();

        // Tamper one bit in the last block instance -> rejected!
        let mut bad_w = witness;
        bad_w[(n_inst - 1) * stride + 2] ^= 1 << 13;
        assert!(!zk_sys.eval_check(&bad_w));
        let mut bad_data = vec![0u64; layout.words()];
        co.fill(&layout, &bad_w, &mut bad_data);
        assert!(harness::run(&layout, &bad_data, &co, Variant::default()).is_err());
    }

    // --------------------------------------------------------------------------------------------
    // The transparent word coprocessors in the hiding mode (`crate::hidden`)
    // --------------------------------------------------------------------------------------------

    use crate::hidden::harness::{self, Variant};

    /// The 5-word system of the SIMD test: a 32-bit pair addition and one shifted AND.
    fn add_shift_system() -> WordSystem {
        let mut sys = WordSystem::from_entries(5, WordSystem::add32_pair(0, 1, 2, 3));
        sys.push(BitAndEntry {
            a: WordLin::word(2),
            b: WordLin::shifted(0, ShiftOp::Rotr64(13)),
            c: WordLin::word(4).xor_with(&WordLin::from_const(0x1357_9BDF_2468_ACE0)),
        });
        sys
    }

    /// `lanes` witnesses of [`add_shift_system`]; their first four words satisfy the pair addition alone.
    fn add_shift_lanes(lanes: usize, seed: u8) -> Vec<Vec<u64>> {
        let sys = add_shift_system();
        let mut rng = XofRng::from_seed([seed; 32]);
        (0..lanes)
            .map(|_| {
                let (a, b) = (rng.next_u64(), rng.next_u64());
                let (sum, carry) = add32_pair_witness(a, b);
                let w = vec![a, b, sum, carry, (sum & a.rotate_right(13)) ^ 0x1357_9BDF_2468_ACE0];
                assert!(sys.eval_check(&w));
                w
            })
            .collect()
    }

    /// One lane of `sys` in a segment of its own.
    fn one_lane<'a>(sys: &'a WordSystem, seed: u8) -> (Layout, Vec<u64>, WordAndCo<'a>) {
        let layout = Layout::new(&[("w", WordAndCo::segment_vars(sys))]).unwrap();
        let co = WordAndCo::new(&layout, "w", sys).unwrap();
        let mut table = vec![0u64; layout.words()];
        co.fill(&layout, &add_shift_lanes(1, seed)[0], &mut table);
        (layout, table, co)
    }

    /// Sixteen lanes of `sys` in one segment.
    fn sixteen_lanes<'a>(sys: &'a WordSystem, seed: u8) -> (Layout, Vec<u64>, SimdWordAndCo<'a>) {
        let layout = Layout::new(&[("w", SimdWordAndCo::segment_vars(sys, 4))]).unwrap();
        let co = SimdWordAndCo::new(&layout, "w", sys, 4).unwrap();
        let mut table = vec![0u64; layout.words()];
        co.fill(&layout, &add_shift_lanes(16, seed), &mut table);
        (layout, table, co)
    }

    /// Two regions in one ragged batch: sixteen lanes of `sys` and one lane of the pair addition `pair`.
    fn two_regions<'a>(sys: &'a WordSystem, pair: &'a WordSystem, seed: u8) -> (Layout, Vec<u64>, RaggedSimdWordAndCo<'a>) {
        let layout = Layout::new(&[("a", sys.simd_segment_vars(4)), ("b", pair.simd_segment_vars(0))]).unwrap();
        let co = RaggedSimdWordAndCo::from_named(&layout, &[("a", 4, sys), ("b", 0, pair)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        co.fill_region(&layout, 0, &add_shift_lanes(16, seed), &mut table);
        let short: Vec<Vec<u64>> = add_shift_lanes(1, seed ^ 0x80).into_iter().map(|w| w[..4].to_vec()).collect();
        assert!(pair.eval_check(&short[0]));
        co.fill_region(&layout, 1, &short, &mut table);
        (layout, table, co)
    }

    fn flip(table: &mut [u64], position: usize) {
        table[position / 64] ^= 1 << (position % 64);
    }

    /// The field elements of a proof in the order the prover sent them.
    fn sent_one(outer: &[Vec<BinExt>], finals: &[BinExt; 3], inner: &[[BinExt; 2]], seg_val: BinExt) -> Vec<BinExt> {
        let mut v: Vec<BinExt> = outer.iter().flatten().copied().collect();
        v.extend(finals);
        v.extend(inner.iter().flatten());
        v.push(seg_val);
        v
    }

    fn sent_ragged(p: &RaggedSimdWordAndProof) -> Vec<BinExt> {
        let mut v: Vec<BinExt> = p.outer.iter().flatten().copied().collect();
        v.extend(p.finals.iter().flatten());
        v.extend(p.inner.iter().flatten());
        v.extend(&p.seg_vals);
        v
    }

    /// The three coprocessors run hiding on their transparent segments, on both openings. The
    /// coprocessor's part of a hiding proof has the transparent proof's bytes; a region adds the
    /// three field elements of its one product; every sent element used one pad.
    #[test]
    fn the_word_coprocessors_run_hiding_on_their_transparent_segments() {
        let (sys, pair) = (add_shift_system(), WordSystem::from_entries(4, WordSystem::add32_pair(0, 1, 2, 3)));
        let plain_bytes = |layout: &Layout, table: &[u64], prove: &dyn Fn(&Bits<'_>, &mut BinTranscript) -> usize| {
            prove(&Bits { layout, words: table }, &mut BinTranscript::new(b"plain"))
        };
        {
            let (layout, table, co) = one_lane(&sys, 1);
            let proof = harness::run(&layout, &table, &co, Variant::default()).unwrap_or_else(|e| panic!("{e}"));
            let sent = sent_one(&proof.inner.outer, &proof.inner.finals, &proof.inner.inner, proof.inner.seg_val);
            assert_eq!((sent.len(), 1), (co.hidden_shape(&layout).sends, co.hidden_shape(&layout).products));
            assert_eq!((proof.products.len(), proof.cross.len(), proof.opened.len()), (1, 1, 1));
            let plain = plain_bytes(&layout, &table, &|bits, t| CoProver::<BinExt>::prove(&co, bits, &mut XofRng::from_seed([1; 32]), t).unwrap().0.to_bytes().len());
            assert_eq!(proof.inner.to_bytes().len(), plain);

            let (layout, table, co) = sixteen_lanes(&sys, 2);
            let proof = harness::run(&layout, &table, &co, Variant::default()).unwrap_or_else(|e| panic!("{e}"));
            let sent = sent_one(&proof.inner.outer, &proof.inner.finals, &proof.inner.inner, proof.inner.seg_val);
            assert_eq!(sent.len(), co.hidden_shape(&layout).sends);
            assert_eq!(proof.products.len(), 1);
            let plain = plain_bytes(&layout, &table, &|bits, t| co.prove(bits, &mut XofRng::from_seed([1; 32]), t).unwrap().0.to_bytes().len());
            assert_eq!(proof.inner.to_bytes().len(), plain);

            let (layout, table, co) = two_regions(&sys, &pair, 3);
            let proof = harness::run(&layout, &table, &co, Variant::default()).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(sent_ragged(&proof.inner).len(), co.hidden_shape(&layout).sends);
            assert_eq!((proof.products.len(), co.hidden_shape(&layout).products), (2, 2));
            let plain = plain_bytes(&layout, &table, &|bits, t| co.prove(bits, &mut XofRng::from_seed([1; 32]), t).unwrap().0.to_bytes().len());
            assert_eq!(proof.inner.to_bytes().len(), plain);
        }
    }

    /// A table with one false product row, on each coprocessor and both openings
    /// ([`harness::false_table_outcomes`]): the honest prover refuses it; a prover that skips the outer final
    /// check (check `0` of each verifier: the gate `A B + C` at the outer point) is refused at the
    /// opening; with that check skipped by both parties the false table is accepted; and a prover
    /// that makes every check and goes on is refused by the verifier. (Word `4` is read by the
    /// product row alone; a lie in a linear row is the inner final check's, check `1`:
    /// [`linear_rows_are_checked_at_their_own_point`].)
    #[test]
    fn a_false_row_is_refused_hiding_and_accepted_without_the_outer_final_check() {
        let (sys, pair) = (add_shift_system(), WordSystem::from_entries(4, WordSystem::add32_pair(0, 1, 2, 3)));

        let (layout, mut table, co) = one_lane(&sys, 4);
        flip(&mut table, co.bit_position(&layout, 4, 37));
        harness::false_table_outcomes(&layout, &table, &co, 0);

        let (layout, mut table, co) = sixteen_lanes(&sys, 5);
        flip(&mut table, co.bit_position(&layout, 15, 4, 11));
        harness::false_table_outcomes(&layout, &table, &co, 0);

        // The lie is in the small region; the shared outer zerocheck carries it.
        let (layout, mut table, co) = two_regions(&sys, &pair, 6);
        flip(&mut table, co.bit_position(&layout, 1, 0, 3, 5));
        harness::false_table_outcomes(&layout, &table, &co, 0);
    }

    /// A hiding proof binds what it sends: one padded element changed after proving (a round
    /// message, a final, the segment's value, a product's message) is refused, at the opening
    /// when the change leaves the proof's shape and public checks intact.
    #[test]
    fn a_changed_element_of_a_hiding_word_proof_is_refused() {
        let sys = add_shift_system();
        let (layout, table, co) = sixteen_lanes(&sys, 7);
        type P = crate::hidden::HiddenProof<SimdWordAndProof>;
        let changes: [(&str, &dyn Fn(&mut P)); 5] = [
            ("an outer round", &|p| p.inner.outer[3][1] += BinExt::ONE),
            ("a final", &|p| p.inner.finals[2] += BinExt::ONE),
            ("an inner round", &|p| p.inner.inner[0][0] += BinExt::ONE),
            ("the segment's value", &|p| p.inner.seg_val += BinExt::ONE),
            ("a product's opened value", &|p| p.opened[0] += BinExt::ONE),
        ];
        for (what, change) in changes {
            let verdict = harness::run_changed(&layout, &table, &co, Variant::default(), change).map(|_| ()).unwrap_err();
            assert!(verdict.starts_with("finish: "), "{what}: {verdict}");
        }
    }

    /// Two tables that satisfy one system give one view under suitably shifted pads, for each
    /// coprocessor ([`harness::one_view_two_witnesses`]): what a hiding run shows before the
    /// opening does not depend on the table.
    #[test]
    fn the_pads_of_one_table_explain_the_view_of_another() {
        let (sys, pair) = (add_shift_system(), WordSystem::from_entries(4, WordSystem::add32_pair(0, 1, 2, 3)));
        let (layout, wa, co) = one_lane(&sys, 8);
        harness::one_view_two_witnesses(&layout, &co, &wa, &one_lane(&sys, 9).1, &|p| sent_one(&p.outer, &p.finals, &p.inner, p.seg_val));
        let (layout, wa, co) = sixteen_lanes(&sys, 10);
        harness::one_view_two_witnesses(&layout, &co, &wa, &sixteen_lanes(&sys, 11).1, &|p| sent_one(&p.outer, &p.finals, &p.inner, p.seg_val));
        let (layout, wa, co) = two_regions(&sys, &pair, 12);
        harness::one_view_two_witnesses(&layout, &co, &wa, &two_regions(&sys, &pair, 13).1, &sent_ragged);
    }

    /// [`add_shift_system`] with a sixth word `w5 = w0 ^ w1` checked by rows a product does not
    /// constrain: `A = B = 0` and `C = w5 + w0 + w1`, then `A = w3`, `B = 0` and `C` the same sum
    /// rotated by seven.
    fn linear_rows_system() -> WordSystem {
        let base = add_shift_system();
        let mut sys = WordSystem::new(6);
        for i in 0..base.consts.len() {
            let side = |s: usize| WordLin {
                terms: base.row_terms(i, s).iter().map(|t| (t.word_index(), t.shift_op())).collect(),
                constant: base.consts[i][s],
            };
            sys.push_lin(&side(0), &side(1), &side(2));
        }
        let sum = WordLin::word(5).xor_with(&WordLin::word(0)).xor_with(&WordLin::word(1));
        let rot = |w: usize| WordLin::shifted(w, ShiftOp::Rotr64(7));
        sys.push_lin(&WordLin::zero(), &WordLin::zero(), &sum);
        sys.push_lin(&WordLin::word(3), &WordLin::zero(), &rot(5).xor_with(&rot(0)).xor_with(&rot(1)));
        sys
    }

    fn linear_rows_lanes(lanes: usize, seed: u8) -> Vec<Vec<u64>> {
        add_shift_lanes(lanes, seed)
            .into_iter()
            .map(|mut w| {
                w.push(w[0] ^ w[1]);
                w
            })
            .collect()
    }

    /// Transparent proof of `co` over `table`, then the verifier's run: `Ok` or its refusal.
    fn transparent_verdict<C>(layout: &Layout, table: &[u64], co: &C) -> Result<(), SlabError<WordOpsError>>
    where
        C: CoProver<Error = WordOpsError> + CoVerifier<Error = WordOpsError, Proof = <C as CoProver>::Proof>,
    {
        let mut rng = XofRng::from_seed([0x21; 32]);
        let mut tp = BinTranscript::new(b"test-word-linear-rows");
        let mut sp = SlabProver::commit(layout.clone(), table.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"st", &mut tp).unwrap();
        let proof = sp.run(co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"test-word-linear-rows");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"st", &mut tv).unwrap();
        sv.run(co, &proof, &mut tv)?;
        sv.finish(&opening, &mut tv).map_err(|_| SlabError::Coprocessor(WordOpsError::Refused))
    }

    /// The rows whose `A` or `B` side is zero leave the zerocheck: `split_linear` keeps each as its
    /// `C` side, and the word coprocessors check them as a linear claim at a point of their own.
    /// A witness true of every row proves; one that breaks only a linear row is refused by the
    /// transparent verifier and, hiding, by the inner final check (check `1`; with it skipped by
    /// both parties the false table is accepted, [`harness::false_table_outcomes`]), one lane or
    /// sixteen; a system of linear rows alone proves, and a lie in it is refused.
    #[test]
    fn linear_rows_are_checked_at_their_own_point() {
        let sys = linear_rows_system();
        let (prod, lin) = sys.split_linear();
        assert_eq!((prod.consts.len(), lin.consts.len()), (2, 3));
        assert!((0..3).all(|i| lin.row_terms(i, 0).is_empty() && lin.row_terms(i, 1).is_empty() && !lin.row_terms(i, 2).is_empty()));
        let w = &linear_rows_lanes(1, 31)[0];
        assert!(sys.eval_check(w) && prod.eval_check(w) && lin.eval_check(w));
        let mut bad = w.clone();
        bad[5] ^= 1 << 40;
        assert!(prod.eval_check(&bad) && !lin.eval_check(&bad) && !sys.eval_check(&bad));

        let layout = Layout::new(&[("w", WordAndCo::segment_vars(&sys))]).unwrap();
        let co = WordAndCo::new(&layout, "w", &sys).unwrap();
        let mut table = vec![0u64; layout.words()];
        co.fill(&layout, w, &mut table);
        transparent_verdict(&layout, &table, &co).unwrap_or_else(|e| panic!("{e:?}"));
        harness::run(&layout, &table, &co, Variant::default()).unwrap_or_else(|e| panic!("{e}"));
        let mut false_table = table.clone();
        flip(&mut false_table, co.bit_position(&layout, 5, 40));
        assert_eq!(transparent_verdict(&layout, &false_table, &co), Err(SlabError::Coprocessor(WordOpsError::Refused)));
        harness::false_table_outcomes(&layout, &false_table, &co, 1);

        let layout = Layout::new(&[("w", SimdWordAndCo::segment_vars(&sys, 4))]).unwrap();
        let co = SimdWordAndCo::new(&layout, "w", &sys, 4).unwrap();
        let mut table = vec![0u64; layout.words()];
        co.fill(&layout, &linear_rows_lanes(16, 32), &mut table);
        transparent_verdict(&layout, &table, &co).unwrap_or_else(|e| panic!("{e:?}"));
        harness::run(&layout, &table, &co, Variant::default()).unwrap_or_else(|e| panic!("{e}"));
        let mut false_table = table.clone();
        flip(&mut false_table, co.bit_position(&layout, 9, 5, 3));
        assert_eq!(transparent_verdict(&layout, &false_table, &co), Err(SlabError::Coprocessor(WordOpsError::Refused)));
        harness::false_table_outcomes(&layout, &false_table, &co, 1);

        let mut only = WordSystem::new(6);
        for i in 0..lin.consts.len() {
            let c = WordLin { terms: lin.row_terms(i, 2).iter().map(|t| (t.word_index(), t.shift_op())).collect(), constant: lin.consts[i][2] };
            only.push_lin(&WordLin::zero(), &WordLin::zero(), &c);
        }
        let layout = Layout::new(&[("w", WordAndCo::segment_vars(&only))]).unwrap();
        let co = WordAndCo::new(&layout, "w", &only).unwrap();
        let mut table = vec![0u64; layout.words()];
        co.fill(&layout, w, &mut table);
        transparent_verdict(&layout, &table, &co).unwrap_or_else(|e| panic!("{e:?}"));
        flip(&mut table, co.bit_position(&layout, 0, 2));
        assert_eq!(transparent_verdict(&layout, &table, &co), Err(SlabError::Coprocessor(WordOpsError::Refused)));
    }
}

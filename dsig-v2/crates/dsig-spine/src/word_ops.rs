//! Binius64-style 64-bit word bitwise-AND and shift coprocessor (`WordAndZkCo`).
//!
//! Each entry in a [`WordSystem`] enforces `(A(w) & B(w)) ^ C(w) == 0` simultaneously across all
//! 64 bits of committed 64-bit words, where `A`, `B`, `C` are `GF(2)`-linear combinations of
//! shifted words plus a 64-bit constant ([`WordLin`]).
//!
//! # Segment layout
//!
//! A segment of `segment_vars = word_vars + 7` bits (`word_vars >= 6`, so `segment_vars >= 13`)
//! stores `2^word_vars` witness words in its low half (`b = 0`) and `2^word_vars` uniform random
//! blinding words in its high half (`b = 1`):
//!
//! * bits `0..6`: bit index `j in 0..64` within a 64-bit word;
//! * bits `6..6 + word_vars`: word index `w in 0..2^word_vars`;
//! * bit `6 + word_vars`: blinding half selector `b in {0, 1}`.
//!
//! # Zero-knowledge protocol
//!
//! 1. **Outer masked zerocheck (degree 3)** over `(j: 6, i: row_vars, rb: 1)`: proves
//!    `sum_{j, i, rb} E(j, i, rb) * (A(j, i, rb) * B(j, i, rb) + C(j, i, rb)) = 0`, where `E`
//!    equals `eq(tau, (j, i))` on `rb = 0, i < M` and `0` elsewhere. On `rb = 1`, `A`, `B`, `C`
//!    read three disjoint quadrants (`00`, `01`, `10`) of the segment's blinding half `b = 1`,
//!    hiding the three final evaluations `finals = [v_a, v_b, v_c]`.
//! 2. **Inner masked sumcheck (degree 2)** over the full segment `(j, w, b)`: reduces
//!    `v_a + gamma * v_b + gamma^2 * v_c` via exact bit-shift transpose weights `W(j, w, b)` to one
//!    multilinear evaluation claim `m_seg~(rho) = val`. Quadrant `11` of `b = 1` is untouched by
//!    `finals` and hides `val`, yielding one [`Blinding::Segment`] claim on the spine.

use dsig_binfield::poly::{eq_table, fold, mle_eval_bits};
use dsig_binfield::zk_bitpcs::eq_spans_gf320;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript};
use dsig_field::Field;
use dsig_field::rng::XofRng;

use crate::layout::{Layout, SegId};
use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};

const LABEL: &[u8] = b"dsig-spine/word-ops";
const LABEL_OUTER: &[u8] = b"dsig-spine/word-ops/outer";
const LABEL_FINALS: &[u8] = b"dsig-spine/word-ops/finals";
const LABEL_INNER: &[u8] = b"dsig-spine/word-ops/inner";
const LABEL_VAL: &[u8] = b"dsig-spine/word-ops/val";

const BIT_VARS: usize = 6;
/// Minimum `word_vars` so each of the 4 blinding quadrants (`6 + (word_vars - 2) >= 10` bits) has
/// at least 1024 uniform bits to span `GF(2^320)` over `GF(2)` with overwhelming probability.
const MIN_WORD_VARS: usize = 6;
const MIN_ROW_VARS: usize = 4;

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
                (dst_bit >= s).then(|| dst_bit - s)
            }
            ShiftOp::Srl(s) => {
                let s = s as usize;
                (dst_bit + s < 64).then(|| dst_bit + s)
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

    fn encode_bytes(self, out: &mut Vec<u8>) {
        match self {
            ShiftOp::Id => out.push(0),
            ShiftOp::Sll(s) => out.extend_from_slice(&[1, s]),
            ShiftOp::Srl(s) => out.extend_from_slice(&[2, s]),
            ShiftOp::Sar(s) => out.extend_from_slice(&[3, s]),
            ShiftOp::Rotr32(s) => out.extend_from_slice(&[4, s]),
            ShiftOp::Rotr64(s) => out.extend_from_slice(&[5, s]),
            ShiftOp::Sll32(s) => out.extend_from_slice(&[6, s]),
            ShiftOp::Srl32(s) => out.extend_from_slice(&[7, s]),
            ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1 } => {
                out.extend_from_slice(&[8, src_hi as u8, dst_hi as u8, rotr, sll1 as u8]);
            }
        }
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

    fn encode_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.constant.to_le_bytes());
        out.extend_from_slice(&(self.terms.len() as u64).to_le_bytes());
        for &(w, op) in &self.terms {
            out.extend_from_slice(&(w as u64).to_le_bytes());
            op.encode_bytes(out);
        }
    }
}

/// One 64-bit word row enforcing `(a(w) & b(w)) ^ c(w) == 0` across all 64 bits simultaneously.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitAndEntry {
    pub a: WordLin,
    pub b: WordLin,
    pub c: WordLin,
}

impl BitAndEntry {
    /// Check `(a(w) & b(w)) ^ c(w) == 0` on `words`.
    pub fn holds(&self, words: &[u64]) -> bool {
        (self.a.eval(words) & self.b.eval(words)) ^ self.c.eval(words) == 0
    }
}

/// A collection of 64-bit word `(A & B) ^ C == 0` entries over `word_count` committed 64-bit words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordSystem {
    pub word_count: usize,
    pub entries: Vec<BitAndEntry>,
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
    /// Check that every entry in the system holds on `words`.
    pub fn eval_check(&self, words: &[u64]) -> bool {
        if words.len() < self.word_count {
            return false;
        }
        self.entries.iter().all(|e| e.holds(words))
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
            // 1. a += b; d ^= a; d <<<= 16 (Rotr32(16))
            let a1 = alloc();
            intermediates.push(a1);
            entries.push(add32_single_entry(a, b, a1));
            *a = WordLin::word(a1);
            *d = d.xor_with(a).apply_rotr32(16);

            // 2. c += d; b ^= c; b <<<= 12 (Rotr32(20))
            let c1 = alloc();
            intermediates.push(c1);
            entries.push(add32_single_entry(c, d, c1));
            *c = WordLin::word(c1);
            *b = b.xor_with(c).apply_rotr32(20);

            // 3. a += b; d ^= a; d <<<= 8 (Rotr32(24))
            let a2 = alloc();
            intermediates.push(a2);
            entries.push(add32_single_entry(a, b, a2));
            *a = WordLin::word(a2);
            *d = d.xor_with(a).apply_rotr32(24);

            // 4. c += d; b ^= c; b <<<= 7 (Rotr32(25))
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
            // Column round: two parallel 2x32-bit quarter-round pairs.
            let [mut r00, mut r01, mut r10, mut r11, mut r20, mut r21, mut r30, mut r31] = st;
            qr_pair(&mut r00, &mut r10, &mut r20, &mut r30, &mut alloc, &mut intermediates, &mut entries);
            qr_pair(&mut r01, &mut r11, &mut r21, &mut r31, &mut alloc, &mut intermediates, &mut entries);

            // Diagonal shuffle (0 entries: pure lane remix).
            let (mut d10, mut d11) = rot_row_left1(&r10, &r11);
            let (mut d20, mut d21) = (r21, r20);
            let (mut d30, mut d31) = rot_row_right1(&r30, &r31);

            // Diagonal round.
            qr_pair(&mut r00, &mut d10, &mut d20, &mut d30, &mut alloc, &mut intermediates, &mut entries);
            qr_pair(&mut r01, &mut d11, &mut d21, &mut d31, &mut alloc, &mut intermediates, &mut entries);

            // Unshuffle back to column alignment.
            let (u10, u11) = rot_row_right1(&d10, &d11);
            let (u20, u21) = (d21, d20);
            let (u30, u31) = rot_row_left1(&d30, &d31);
            st = [r00, r01, u10, u11, u20, u21, u30, u31];
        }

        // Feed-forward: keystream[i] = state_20[i] +_32 init[i] (8 entries).
        let keystream: [usize; 8] = core::array::from_fn(|i| {
            let ks_w = alloc();
            entries.push(add32_single_entry(&st[i], &init[i], ks_w));
            ks_w
        });

        // Ciphertext: ciphertext[i] = keystream[i] ^ plaintext[i] (8 linear entries).
        let ciphertext: [usize; 8] = core::array::from_fn(|i| {
            let ct_w = alloc();
            entries.push(BitAndEntry {
                a: WordLin::zero(),
                b: WordLin::zero(),
                c: WordLin::word(keystream[i]).xor_with(&WordLin::word(plaintext[i])).xor_with(&WordLin::word(ct_w)),
            });
            ct_w
        });

        let sys = WordSystem { word_count: next_word, entries };
        let layout = ChaCha20Layout { key, ctr_nonce, keystream, plaintext, ciphertext, intermediates };
        (sys, layout)
    }

    /// Number of word index variables (`>= 6`, so each of the 4 blinding quadrants holds `>= 1024`
    /// uniform random bits).
    pub fn word_vars(&self) -> usize {
        self.word_count.max(1 << MIN_WORD_VARS).next_power_of_two().trailing_zeros() as usize
    }

    /// Number of row index variables (`>= 4`).
    pub fn row_vars(&self) -> usize {
        self.entries.len().max(1 << MIN_ROW_VARS).next_power_of_two().trailing_zeros() as usize
    }

    /// Total segment bit variables (`6` bit-within-word + `word_vars` + `1` blinding half bit).
    pub fn segment_vars(&self) -> usize {
        BIT_VARS + self.word_vars() + 1
    }

    fn digest(&self) -> [u8; 32] {
        let mut buf = Vec::new();
        buf.extend_from_slice(&(self.word_count as u64).to_le_bytes());
        buf.extend_from_slice(&(self.entries.len() as u64).to_le_bytes());
        for e in &self.entries {
            e.a.encode_bytes(&mut buf);
            e.b.encode_bytes(&mut buf);
            e.c.encode_bytes(&mut buf);
        }
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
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
// Zero-knowledge coprocessor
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
}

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
        let seg = layout.id(name).ok_or(WordOpsError::Segment)?;
        if layout.segment(seg).vars != system.segment_vars() {
            return Err(WordOpsError::Segment);
        }
        let max_w = system.word_count;
        for e in &system.entries {
            if e.a.terms.iter().chain(&e.b.terms).chain(&e.c.terms).any(|&(w, _)| w >= max_w) {
                return Err(WordOpsError::Segment);
            }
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

/// Degree-3 sumcheck oracle for `sum_x e(x) * (a(x) * b(x) + c(x))`.
struct WordOuterOracle {
    e: Vec<BinExt>,
    a: Vec<BinExt>,
    b: Vec<BinExt>,
    c: Vec<BinExt>,
}

impl RoundOracle for WordOuterOracle {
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
            let (c0, c1) = (self.c[2 * k], self.c[2 * k + 1]);
            s0 ^= e0 * ((a0 * b0) ^ c0);
            s1 ^= e1 * ((a1 * b1) ^ c1);
            let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
            let (e2, a2, b2, c2) = (e0 ^ (x2 * de), a0 ^ (x2 * da), b0 ^ (x2 * db), c0 ^ (x2 * dc));
            s2 ^= e2 * ((a2 * b2) ^ c2);
            let (e3, a3, b3, c3) = (e0 ^ (x3 * de), a0 ^ (x3 * da), b0 ^ (x3 * db), c0 ^ (x3 * dc));
            s3 ^= e3 * ((a3 * b3) ^ c3);
        }
        vec![s0, s1, s2, s3]
    }

    fn bind(&mut self, r: BinExt) {
        self.e = fold(&self.e, r);
        self.a = fold(&self.a, r);
        self.b = fold(&self.b, r);
        self.c = fold(&self.c, r);
    }
}

/// Degree-2 sumcheck oracle for `sum_x w(x) * m(x)`.
struct WordInnerOracle {
    w: Vec<BinExt>,
    m: Vec<BinExt>,
}

impl RoundOracle for WordInnerOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 2);
        let x2 = BinExt::domain_node(2);
        let half = self.w.len() / 2;
        let (mut s0, mut s1, mut s2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for k in 0..half {
            let (w0, w1) = (self.w[2 * k], self.w[2 * k + 1]);
            let (m0, m1) = (self.m[2 * k], self.m[2 * k + 1]);
            s0 ^= w0 * m0;
            s1 ^= w1 * m1;
            let w2 = w0 ^ (x2 * (w0 ^ w1));
            let m2 = m0 ^ (x2 * (m0 ^ m1));
            s2 ^= w2 * m2;
        }
        vec![s0, s1, s2]
    }

    fn bind(&mut self, r: BinExt) {
        self.w = fold(&self.w, r);
        self.m = fold(&self.m, r);
    }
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

/// Compute `sum_{j=0..64 : (c >> j) & 1 == 1} eq_r_j[j]`.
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

/// Compute the public constant offset `const_sum` of `vA + gamma * vB + gamma^2 * vC`.
fn compute_const_sum(
    sys: &WordSystem,
    eq_r_j: &[BinExt],
    eq_r_i: &[BinExt],
    r_rb: BinExt,
    gamma: BinExt,
) -> BinExt {
    let scale_data = BinExt::ONE ^ r_rb;
    let g2 = gamma * gamma;
    let mut acc = BinExt::ZERO;
    for (i, e) in sys.entries.iter().enumerate() {
        let ei = scale_data * eq_r_i[i];
        if e.a.constant != 0 {
            acc ^= ei * const_bit_sum(e.a.constant, eq_r_j);
        }
        if e.b.constant != 0 {
            acc ^= (ei * gamma) * const_bit_sum(e.b.constant, eq_r_j);
        }
        if e.c.constant != 0 {
            acc ^= (ei * g2) * const_bit_sum(e.c.constant, eq_r_j);
        }
    }
    acc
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

        let rv = self.system.row_vars();
        let rows_half = 1usize << rv;
        let mv = self.blind_row_vars();
        let sub = self.sub_word_vars();
        let quad_stride = 1usize << sub;
        let outer_size = 1usize << self.outer_vars();

        let eq_tau_j = eq_table(&tau_j);
        let eq_tau_i = eq_table(&tau_i);

        let mut e_tbl = vec![BinExt::ZERO; outer_size];
        let mut a_tbl = vec![BinExt::ZERO; outer_size];
        let mut b_tbl = vec![BinExt::ZERO; outer_size];
        let mut c_tbl = vec![BinExt::ZERO; outer_size];

        // Fill `rb = 0` with real entries `i < M`.
        for (i, entry) in self.system.entries.iter().enumerate() {
            let va = entry.a.eval(data_words);
            let vb = entry.b.eval(data_words);
            let vc = entry.c.eval(data_words);
            let base = i << BIT_VARS;
            let eti = eq_tau_i[i];
            for j in 0..64 {
                e_tbl[base | j] = eti * eq_tau_j[j];
                a_tbl[base | j] = BinExt::from_bit(((va >> j) & 1) == 1);
                b_tbl[base | j] = BinExt::from_bit(((vb >> j) & 1) == 1);
                c_tbl[base | j] = BinExt::from_bit(((vc >> j) & 1) == 1);
            }
        }

        // Fill `rb = 1` with 3 disjoint blinding quadrants (`00`, `01`, `10`) of `b = 1` (`e_tbl = 0`).
        let rb_off = rows_half << BIT_VARS;
        for i in 0..(1usize << mv) {
            let wa = blind_words[i];
            let wb = blind_words[quad_stride + i];
            let wc = blind_words[2 * quad_stride + i];
            let base = rb_off | (i << BIT_VARS);
            for j in 0..64 {
                a_tbl[base | j] = BinExt::from_bit(((wa >> j) & 1) == 1);
                b_tbl[base | j] = BinExt::from_bit(((wb >> j) & 1) == 1);
                c_tbl[base | j] = BinExt::from_bit(((wc >> j) & 1) == 1);
            }
        }

        // Step 1: Outer degree-3 masked zerocheck.
        let mut outer_oracle = WordOuterOracle { e: e_tbl, a: a_tbl, b: b_tbl, c: c_tbl };
        let outer_deg = vec![3; self.outer_vars()];
        let (outer_proof, r_outer) =
            zk_sumcheck::prove(BinExt::ZERO, &mut outer_oracle, &outer_deg, outer_mask, LABEL_OUTER, t);
        let finals = [outer_oracle.a[0], outer_oracle.b[0], outer_oracle.c[0]];
        t.absorb_ext(LABEL_FINALS, &finals);
        let gamma = t.challenge_ext();

        // Step 2: Build exact bit-shift transpose weight table `W(j, w, b)` for the inner sumcheck.
        let r_j = &r_outer[..BIT_VARS];
        let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
        let r_rb = r_outer[BIT_VARS + rv];
        let eq_r_j = eq_table(r_j);
        let eq_r_i = eq_table(r_i);
        let const_sum = compute_const_sum(self.system, &eq_r_j, &eq_r_i, r_rb, gamma);
        let g2 = gamma * gamma;
        let target = finals[0] ^ (gamma * finals[1]) ^ (g2 * finals[2]) ^ const_sum;

        let inner_size = 1usize << self.inner_vars();
        let mut w_tbl = vec![BinExt::ZERO; inner_size];
        let scale_data = BinExt::ONE ^ r_rb;

        // Data half (`b = 0`): transpose every shifted word term.
        for (i, entry) in self.system.entries.iter().enumerate() {
            let ei = scale_data * eq_r_i[i];
            for (lin, coeff) in [(&entry.a, ei), (&entry.b, ei * gamma), (&entry.c, ei * g2)] {
                for &(w_idx, op) in &lin.terms {
                    let base = w_idx << BIT_VARS;
                    for dst in 0..64 {
                        if let Some(src) = op.src_bit(dst) {
                            w_tbl[base | src] ^= coeff * eq_r_j[dst];
                        }
                    }
                }
            }
        }

        // Blinding half (`b = 1`): quadrants `00` (A), `01` (B), `10` (C); quadrant `11` stays 0.
        let b1_off = half_words << BIT_VARS;
        let eq_r_i_lo = eq_table(&r_i[..mv]);
        let pad_tail = r_i[mv..rv].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let scale_blind = r_rb * pad_tail;
        for i in 0..(1usize << mv) {
            let si = scale_blind * eq_r_i_lo[i];
            let base_a = b1_off | (i << BIT_VARS);
            let base_b = b1_off | ((quad_stride + i) << BIT_VARS);
            let base_c = b1_off | ((2 * quad_stride + i) << BIT_VARS);
            for j in 0..64 {
                let w_ij = si * eq_r_j[j];
                w_tbl[base_a | j] ^= w_ij;
                w_tbl[base_b | j] ^= gamma * w_ij;
                w_tbl[base_c | j] ^= g2 * w_ij;
            }
        }

        let m_tbl: Vec<BinExt> = (0..inner_size)
            .map(|idx| BinExt::from_bit(((seg_words[idx >> 6] >> (idx & 63)) & 1) == 1))
            .collect();

        let mut inner_oracle = WordInnerOracle { w: w_tbl, m: m_tbl };
        let inner_deg = vec![2; self.inner_vars()];
        let (inner_proof, rho) =
            zk_sumcheck::prove(target, &mut inner_oracle, &inner_deg, inner_mask, LABEL_INNER, t);
        let seg_val = inner_oracle.m[0];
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

        // Check outer final equation: `f_outer == E~(r_outer) * (v_a * v_b + v_c)`.
        let r_j = &r_outer[..BIT_VARS];
        let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
        let r_rb = r_outer[BIT_VARS + rv];
        let eq_tau_j = eq_table(&tau_j);
        let eq_r_j = eq_table(r_j);
        let j_dot = eq_tau_j.iter().zip(&eq_r_j).fold(BinExt::ZERO, |acc, (&a, &b)| acc ^ (a * b));
        let eq_tau_i = eq_table(&tau_i);
        let eq_r_i = eq_table(r_i);
        let i_dot = (0..self.system.entries.len())
            .fold(BinExt::ZERO, |acc, i| acc ^ (eq_tau_i[i] * eq_r_i[i]));
        let e_eval = (BinExt::ONE ^ r_rb) * j_dot * i_dot;
        let [va, vb, vc] = proof.finals;
        if f_outer != e_eval * ((va * vb) ^ vc) {
            return Err(WordOpsError::OuterFinal);
        }

        // Verify inner transpose sumcheck.
        let const_sum = compute_const_sum(self.system, &eq_r_j, &eq_r_i, r_rb, gamma);
        let g2 = gamma * gamma;
        let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;
        let inner_deg = vec![2; self.inner_vars()];
        let (rho, f_inner, q_inner) =
            zk_sumcheck::verify(target, &proof.inner, &inner_deg, LABEL_INNER, t)
                .ok_or(WordOpsError::ProofShape)?;
        t.absorb_ext(LABEL_VAL, &[proof.seg_val]);
        check_blinding_points(self, &r_outer, &rho)?;

        // Evaluate `W~(rho)` analytically in `O(total_terms + 64 + 2^mv)`.
        let wv = self.system.word_vars();
        let sub = self.sub_word_vars();
        let mv = self.blind_row_vars();
        let rho_j = &rho[..BIT_VARS];
        let rho_w = &rho[BIT_VARS..BIT_VARS + wv];
        let rho_b = rho[BIT_VARS + wv];
        let eq_rho_j = eq_table(rho_j);
        let eq_rho_w = eq_table(rho_w);

        let scale_data = BinExt::ONE ^ r_rb;
        let mut w_data = BinExt::ZERO;
        for (i, entry) in self.system.entries.iter().enumerate() {
            let ei = scale_data * eq_r_i[i];
            for (lin, coeff) in [(&entry.a, ei), (&entry.b, ei * gamma), (&entry.c, ei * g2)] {
                for &(w_idx, op) in &lin.terms {
                    w_data ^= coeff * eq_rho_w[w_idx] * shift_bilinear(op, &eq_r_j, &eq_rho_j);
                }
            }
        }

        // Blinding half weight `W_blind~(rho)` factors cleanly by tensor coordinates.
        let eq_r_i_lo = eq_table(&r_i[..mv]);
        let eq_rho_w_lo = eq_table(&rho_w[..mv]);
        let j_inner = eq_r_j.iter().zip(&eq_rho_j).fold(BinExt::ZERO, |acc, (&a, &b)| acc ^ (a * b));
        let i_inner = eq_r_i_lo.iter().zip(&eq_rho_w_lo).fold(BinExt::ZERO, |acc, (&a, &b)| acc ^ (a * b));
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
    use crate::zk::{ZkSpineProver, ZkSpineVerifier};

    #[test]
    fn add32_pair_handles_carries_without_cross_lane_leak() {
        let sys = WordSystem { word_count: 4, entries: WordSystem::add32_pair(0, 1, 2, 3).to_vec() };
        for (a, b) in [
            (0u64, 0u64),
            (0xFFFF_FFFFu64, 1u64),
            (0xFFFF_FFFF_FFFF_FFFFu64, 0x0000_0001_0000_0001u64),
            (0x8000_0000_7FFF_FFFFu64, 0x8000_0000_0000_0001u64),
            (0x1234_5678_9ABC_DEF0u64, 0xFEDC_BA98_7654_3210u64),
        ] {
            let (sum, carry) = add32_pair_witness(a, b);
            // Low 32-bit overflow must NOT carry into bit 32!
            let expect_lo = (a as u32).wrapping_add(b as u32);
            let expect_hi = ((a >> 32) as u32).wrapping_add((b >> 32) as u32);
            assert_eq!(sum, (expect_lo as u64) | ((expect_hi as u64) << 32));
            assert!(sys.eval_check(&[a, b, sum, carry]));
            // Flipping any bit in sum or carry breaks eval_check.
            assert!(!sys.eval_check(&[a, b, sum ^ (1 << 32), carry]));
            assert!(!sys.eval_check(&[a, b, sum ^ 1, carry]));
            assert!(!sys.eval_check(&[a, b, sum, carry ^ (1 << 7)]));
        }
    }

    #[test]
    fn chacha20_rfc8439_witness_and_zk_spine_roundtrip() {
        let (sys, ch_layout) = WordSystem::chacha20_block_system();
        assert!(sys.entries.len() <= 180, "expected <= 180 entries, got {}", sys.entries.len());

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
        let mut sp = ZkSpineProver::commit(layout.clone(), &data, &shapes, b"chacha20", &mut rng, &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"test-chacha-zk");
        let mut sv = ZkSpineVerifier::new(layout.clone(), &shapes, &opening, b"chacha20", &mut tv).unwrap();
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
            let mut sp2 = ZkSpineProver::commit(layout.clone(), &bad_data, &shapes, b"chacha20", &mut rng, &mut tp2).unwrap();
            let bad_proof = sp2.run(&co, &mut rng, &mut tp2).unwrap();
            let bad_opening = sp2.open(&mut tp2).unwrap();
            let mut tv2 = BinTranscript::new(b"test-chacha-zk-bad");
            let mut sv2 = ZkSpineVerifier::new(layout.clone(), &shapes, &bad_opening, b"chacha20", &mut tv2).unwrap();
            let res = sv2.run(&co, &bad_proof, &mut tv2);
            assert!(res.is_err(), "corrupted word {bad_word} must be rejected");
        }
    }
}

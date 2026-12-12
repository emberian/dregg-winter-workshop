//! `GF(2^320)` extension-field multiplication and zero-gate Frobenius coprocessors
//! ([`BinExtMulCo`], [`SimdBinExtMulCo`], and [`BinExtMulZkCo`]) over a flat CSR [`BinExtSystem`].
//!
//! Each slot `s in 0..2^slot_vars` occupies `SLOT_WORD_STRIDE = 8` aligned 64-bit words (`512`
//! bits, `SLOT_BIT_VARS = 9`):
//! * words `0..5` (`bits 0..320`) hold the canonical basis representation of `X_s in GF(2^320)`,
//! * words `5..8` (`bits 320..512`) are canonically zero, enforced inside the same `(9 + slot_vars)`
//!   inner linear sumcheck with zero extra sumcheck rounds and `O(slot_vars)` verifier cost.
//!
//! Because Frobenius `x -> x^{2^f}` (`0 <= f < 320`) is `GF(2)`-linear over `GF(2^320)`, every
//! [`PackedBinExtTerm`] applies an arbitrary power-of-two Frobenius automorphism to its referenced
//! slot at zero extra gates, and [`tilde_beta_frob`] evaluates the transposed Frobenius basis
//! multilinear extension at any point `rho_bit in E^9` in `O(1)` (`~10` operations, zero matrices)
//! via the exact rank-1 tensor factorization across `Y` (`GF(2^64)[Y]/(Y^5 + Y^2 + 1)`) and the 6
//! binary powers of `X` (`GF(2)[X]/(X^64 + X^4 + X^3 + X + 1)`).

use std::sync::OnceLock;

use dsig_binfield::ext::{dot, pair_products_c02};
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold, mle_eval_bits};
use dsig_binfield::zk_bitpcs::eq_spans_gf320;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{Reader, Writer};
use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};

/// Eight 64-bit words (`512` bits) per slot: words `0..5` hold `BinExt` (`320` bits), words `5..8` are zero.
pub const SLOT_WORD_STRIDE: usize = 8;
/// Log2 of bits per slot (`2^9 = 512` bits).
pub const SLOT_BIT_VARS: usize = 9;

const BINEXT_BITS: usize = 320;
const MIN_ROW_VARS: usize = 4;
const MIN_ZK_SLOT_VARS: usize = 2;
const MAX_SLOT_VARS: usize = 30;
/// Maximum `slot_vars` for dense `eq_table(rho_slot)` materialization in [`eval_step_weight`].
const MAX_DENSE_SLOT_EQ_VARS: usize = 14;

const BXPR_MAGIC: &[u8; 4] = b"BXPR";
const BXPR_VERSION: u32 = 2;
const BXPR_HEADER_BYTES: usize = 20;
const BXPR_TERM_BYTES: usize = 6 + BIN_EXT_BYTES;

pub const LABEL_BINEXT_MUL: &[u8] = b"dsig-spine/binext-mul";
pub const LABEL_BINEXT_MUL_OUTER: &[u8] = b"dsig-spine/binext-mul/outer";
pub const LABEL_BINEXT_MUL_FINALS: &[u8] = b"dsig-spine/binext-mul/finals";
pub const LABEL_BINEXT_MUL_INNER: &[u8] = b"dsig-spine/binext-mul/inner";
pub const LABEL_BINEXT_MUL_VAL: &[u8] = b"dsig-spine/binext-mul/val";

pub const LABEL_SIMD_BINEXT_MUL: &[u8] = b"dsig-spine/simd-binext-mul";
pub const LABEL_SIMD_BINEXT_MUL_OUTER: &[u8] = b"dsig-spine/simd-binext-mul/outer";
pub const LABEL_SIMD_BINEXT_MUL_FINALS: &[u8] = b"dsig-spine/simd-binext-mul/finals";
pub const LABEL_SIMD_BINEXT_MUL_INNER: &[u8] = b"dsig-spine/simd-binext-mul/inner";
pub const LABEL_SIMD_BINEXT_MUL_VAL: &[u8] = b"dsig-spine/simd-binext-mul/val";

const LABEL_PLAIN: &[u8] = LABEL_BINEXT_MUL;
const LABEL_PLAIN_OUTER: &[u8] = LABEL_BINEXT_MUL_OUTER;
const LABEL_PLAIN_FINALS: &[u8] = LABEL_BINEXT_MUL_FINALS;
const LABEL_PLAIN_INNER: &[u8] = LABEL_BINEXT_MUL_INNER;
const LABEL_PLAIN_VAL: &[u8] = LABEL_BINEXT_MUL_VAL;

const LABEL_SIMD: &[u8] = LABEL_SIMD_BINEXT_MUL;
const LABEL_SIMD_OUTER: &[u8] = LABEL_SIMD_BINEXT_MUL_OUTER;
const LABEL_SIMD_FINALS: &[u8] = LABEL_SIMD_BINEXT_MUL_FINALS;
const LABEL_SIMD_INNER: &[u8] = LABEL_SIMD_BINEXT_MUL_INNER;
const LABEL_SIMD_VAL: &[u8] = LABEL_SIMD_BINEXT_MUL_VAL;

const LABEL_ZK: &[u8] = b"dsig-spine/binext-mul-zk";
const LABEL_ZK_OUTER: &[u8] = b"dsig-spine/binext-mul-zk/outer";
const LABEL_ZK_FINALS: &[u8] = b"dsig-spine/binext-mul-zk/finals";
const LABEL_ZK_INNER: &[u8] = b"dsig-spine/binext-mul-zk/inner";
const LABEL_ZK_VAL: &[u8] = b"dsig-spine/binext-mul-zk/val";

// ------------------------------------------------------------------------------------------------
// Frobenius algebra & rank-1 basis evaluation
// ------------------------------------------------------------------------------------------------

struct FrobTables {
    /// `y_pows[f][k] = (Y^{2^f})^k` for `f in 0..320`, `k in 0..5`.
    y_pows: Box<[[BinExt; 5]; BINEXT_BITS]>,
    /// `x_frob[t] = X^{2^t}` in `GF(2^64)` for `t in 0..64` (since `X^{2^64} = X`).
    x_frob: [GF2_64; 64],
    /// `x_pow_frob[t][j] = (X^{2^t})^j` in `GF(2^64)` for `t in 0..64`, `j in 0..64`.
    x_pow_frob: Box<[[GF2_64; 64]; 64]>,
}

fn frob_tables() -> &'static FrobTables {
    static TAB: OnceLock<FrobTables> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut y_pows = Box::new([[BinExt::ZERO; 5]; BINEXT_BITS]);
        let mut y_cur = BinExt::Y;
        for f in 0..BINEXT_BITS {
            let mut p = BinExt::ONE;
            for k in 0..5 {
                y_pows[f][k] = p;
                if k + 1 < 5 {
                    p *= y_cur;
                }
            }
            y_cur = y_cur.square();
        }

        let mut x_frob = [GF2_64::ZERO; 64];
        let mut x_pow_frob = Box::new([[GF2_64::ZERO; 64]; 64]);
        let mut x_cur = GF2_64(2);
        for t in 0..64 {
            x_frob[t] = x_cur;
            let mut p = GF2_64::ONE;
            for j in 0..64 {
                x_pow_frob[t][j] = p;
                if j + 1 < 64 {
                    p *= x_cur;
                }
            }
            x_cur = x_cur.square();
        }

        FrobTables { y_pows, x_frob, x_pow_frob }
    })
}

/// Apply the `GF(2)`-linear Frobenius automorphism `x -> x^{2^frob}` in `GF(2^320)`.
#[inline]
pub fn apply_frob(x: BinExt, frob: u16) -> BinExt {
    let f = (frob as usize) % BINEXT_BITS;
    if f == 0 {
        return x;
    }
    let r = f & 63;
    let q = f >> 6;
    let mut cur = x;
    for _ in 0..r {
        cur = cur.square();
    }
    if q != 0 {
        cur = cur.frobenius(q);
    }
    cur
}

/// Stack-allocated `eq_table` on 3 variables `[r0, r1, r2]` in 4 multiplications (`0` heap allocs).
#[inline(always)]
fn eq3_array(r: &[BinExt]) -> [BinExt; 8] {
    let (a0, b0, c0) = (BinExt::ONE ^ r[0], BinExt::ONE ^ r[1], BinExt::ONE ^ r[2]);
    let c0b0 = c0 * b0;
    let c0b1 = c0 ^ c0b0;
    let c1b0 = b0 ^ c0b0;
    let c1b1 = BinExt::ONE ^ c0 ^ b0 ^ c0b0;
    let e0 = c0b0 * a0;
    let e2 = c0b1 * a0;
    let e4 = c1b0 * a0;
    let e6 = c1b1 * a0;
    [e0, c0b0 ^ e0, e2, c0b1 ^ e2, e4, c1b0 ^ e4, e6, c1b1 ^ e6]
}

/// Low 5 entries `eq_3[0..5]` on `[r0, r1, r2]` in 4 multiplications (`0` heap allocs).
#[inline(always)]
fn eq3_prefix5(r: &[BinExt]) -> [BinExt; 5] {
    let (a0, b0, c0) = (BinExt::ONE ^ r[0], BinExt::ONE ^ r[1], BinExt::ONE ^ r[2]);
    let c0b0 = c0 * b0;
    let c0b1 = c0 ^ c0b0;
    let c1b0 = b0 ^ c0b0;
    let e0 = c0b0 * a0;
    let e2 = c0b1 * a0;
    let e4 = c1b0 * a0;
    [e0, c0b0 ^ e0, e2, c0b1 ^ e2, e4]
}

/// Rank-1 evaluation of `sum_{b=0..511} eq(rho_bit, b) * beta(b)^{2^frob}` for `rho_bit in E^9`.
///
/// Bit `b = j + 64 * k` (`j in 0..64`, `k in 0..8`) has low 6 coordinates `rho_bit[0..6]` for `j`
/// and high 3 coordinates `rho_bit[6..9]` for `k`, with `beta(b) = Y^k * X^j` for `k < 5` and `0`
/// for `k in 5..8`.
#[inline]
pub fn tilde_beta_frob(frob: u16, rho_bit: &[BinExt]) -> BinExt {
    assert_eq!(rho_bit.len(), SLOT_BIT_VARS);
    let eq_k5 = eq3_prefix5(&rho_bit[6..9]);
    tilde_beta_frob_with_eq_k5(frob, &rho_bit[..6], &eq_k5)
}

#[inline]
fn tilde_beta_frob_with_eq_k5(frob: u16, rho_j: &[BinExt], eq_k5: &[BinExt; 5]) -> BinExt {
    let tab = frob_tables();
    let f = (frob as usize) % BINEXT_BITS;
    let yp = &tab.y_pows[f];
    let y_part = eq_k5[0] ^ dot(&eq_k5[1..5], &yp[1..5]);

    let term = |u: usize| -> BinExt {
        let ru = rho_j[u];
        (BinExt::ONE ^ ru) ^ ru.mul_gf64(tab.x_frob[(f + u) & 63])
    };
    let p01 = term(0) * term(1);
    let p23 = term(2) * term(3);
    let p45 = term(4) * term(5);
    y_part * ((p01 * p23) * p45)
}

// ------------------------------------------------------------------------------------------------
// CSR `BinExtSystem` & `BXPR` v2 binary codec
// ------------------------------------------------------------------------------------------------

/// Compact CSR term `coef * X_slot^{2^frob}`: a public constant times a committed `BinExt` slot
/// under the `GF(2)`-linear Frobenius `x^{2^frob}`. A product by a constant is a coefficient, not a
/// row: `coef * X^{2^frob} = sum_b x_b * coef * beta(b)^{2^frob}` only scales each bit's weight.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PackedBinExtTerm {
    pub slot: u32,
    /// `0..320`: applies `GF(2)`-linear Frobenius `x -> x^{2^frob}` in `GF(2^320)` at zero extra gates.
    pub frob: u16,
    pub coef: BinExt,
}

impl PackedBinExtTerm {
    #[inline]
    pub const fn id(slot: u32) -> Self {
        Self { slot, frob: 0, coef: BinExt::ONE }
    }

    #[inline]
    pub const fn frob(slot: u32, frob: u16) -> Self {
        Self { slot, frob, coef: BinExt::ONE }
    }

    #[inline]
    pub const fn scaled(slot: u32, frob: u16, coef: BinExt) -> Self {
        Self { slot, frob, coef }
    }

    #[inline]
    pub const fn canonical(self) -> Self {
        Self { slot: self.slot, frob: self.frob % (BINEXT_BITS as u16), coef: self.coef }
    }

    /// `coef * x` (no product when `coef = 1`).
    #[inline]
    pub fn scale(&self, x: BinExt) -> BinExt {
        if self.coef == BinExt::ONE { x } else { self.coef * x }
    }
}

/// `GF(2^320)` affine form `constant ^ sum_t t.coef * X_{t.slot}^{2^{t.frob}}`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BinExtLin {
    pub terms: Vec<PackedBinExtTerm>,
    pub constant: BinExt,
}

impl BinExtLin {
    pub fn zero() -> Self {
        Self { terms: Vec::new(), constant: BinExt::ZERO }
    }

    pub fn constant(c: BinExt) -> Self {
        Self { terms: Vec::new(), constant: c }
    }

    pub fn slot(slot: u32) -> Self {
        Self { terms: vec![PackedBinExtTerm::id(slot)], constant: BinExt::ZERO }
    }

    pub fn slot_frob(slot: u32, frob: u16) -> Self {
        Self { terms: vec![PackedBinExtTerm::frob(slot, frob % (BINEXT_BITS as u16))], constant: BinExt::ZERO }
    }

    pub fn with_term(mut self, slot: u32, frob: u16) -> Self {
        self.terms.push(PackedBinExtTerm::frob(slot, frob % (BINEXT_BITS as u16)));
        self
    }

    pub fn with_slot(self, slot: u32) -> Self {
        self.with_term(slot, 0)
    }

    /// Add the term `coef * X_slot^{2^frob}`.
    pub fn with_scaled_term(mut self, slot: u32, frob: u16, coef: BinExt) -> Self {
        self.terms.push(PackedBinExtTerm::scaled(slot, frob % (BINEXT_BITS as u16), coef));
        self
    }

    pub fn with_const(mut self, c: BinExt) -> Self {
        self.constant ^= c;
        self
    }

    /// XOR another `BinExtLin` into `self`, merging terms with the same `(slot, frob % 320)`.
    pub fn xor_with(&self, other: &Self) -> Self {
        let mut out = Self {
            terms: Vec::with_capacity(self.terms.len() + other.terms.len()),
            constant: self.constant ^ other.constant,
        };
        out.terms.extend(self.terms.iter().map(|t| t.canonical()));
        out.terms.extend(other.terms.iter().map(|t| t.canonical()));
        out.canonicalize();
        out
    }

    /// Canonicalize Frobenius exponents modulo 320, sort terms by `(slot, frob)`, add the
    /// coefficients of terms on the same `(slot, frob)` and drop those that cancel.
    pub fn canonicalize(&mut self) {
        for t in &mut self.terms {
            *t = t.canonical();
        }
        self.terms.sort_unstable_by_key(|t| (t.slot, t.frob));
        let mut compact: Vec<PackedBinExtTerm> = Vec::with_capacity(self.terms.len());
        for &t in &self.terms {
            match compact.last_mut() {
                Some(last) if last.slot == t.slot && last.frob == t.frob => last.coef ^= t.coef,
                _ => compact.push(t),
            }
        }
        compact.retain(|t| t.coef != BinExt::ZERO);
        self.terms = compact;
    }

    /// Evaluate this affine form on a slice of slot values.
    pub fn eval_slots(&self, slots: &[BinExt]) -> BinExt {
        let mut acc = self.constant;
        for &t in &self.terms {
            acc ^= t.scale(apply_frob(slots[t.slot as usize], t.frob));
        }
        acc
    }
}

/// Flat CSR constraint system enforcing `A_i(X) * B_i(X) ^ C_i(X) == 0` over `2^slot_vars`
/// committed `BinExt` slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinExtSystem {
    pub slot_vars: usize,
    pub terms: Vec<PackedBinExtTerm>,
    /// Length `3 * num_rows + 1`.
    pub row_offs: Vec<u32>,
    pub consts: Vec<[BinExt; 3]>,
}

impl BinExtSystem {
    pub fn new(slot_vars: usize) -> Self {
        assert!(slot_vars <= MAX_SLOT_VARS, "slot_vars exceeds maximum");
        Self { slot_vars, terms: Vec::new(), row_offs: vec![0], consts: Vec::new() }
    }

    #[inline]
    pub fn num_slots(&self) -> usize {
        1usize << self.slot_vars
    }

    #[inline]
    pub fn num_rows(&self) -> usize {
        self.consts.len()
    }

    #[inline]
    pub fn num_terms(&self) -> usize {
        self.terms.len()
    }

    /// Row index variable count (`log2(num_rows.max(16).next_power_of_two())`).
    #[inline]
    pub fn row_vars(&self) -> usize {
        self.consts.len().max(1 << MIN_ROW_VARS).next_power_of_two().trailing_zeros() as usize
    }

    /// Segment variable count for transparent [`BinExtMulCo`] (`9 + slot_vars`).
    #[inline]
    pub fn segment_vars(&self) -> usize {
        SLOT_BIT_VARS + self.slot_vars
    }

    /// Segment variable count for transparent [`BinExtMulCo`] (`9 + slot_vars`).
    #[inline]
    pub fn transparent_segment_vars(&self) -> usize {
        SLOT_BIT_VARS + self.slot_vars
    }

    /// Segment variable count for [`SimdBinExtMulCo`] (`9 + slot_vars + lane_vars`).
    #[inline]
    pub fn simd_segment_vars(&self, lane_vars: usize) -> usize {
        SLOT_BIT_VARS + self.slot_vars + lane_vars
    }

    /// Segment variable count for [`BinExtMulZkCo`] (`9 + slot_vars + 1`).
    #[inline]
    pub fn zk_segment_vars(&self) -> usize {
        SLOT_BIT_VARS + self.slot_vars + 1
    }

    /// Append one `A(X) * B(X) ^ C(X) == 0` constraint row and return its row index.
    pub fn push_mul_eq(&mut self, mut a: BinExtLin, mut b: BinExtLin, mut c: BinExtLin) -> usize {
        if self.row_offs.is_empty() {
            self.row_offs.push(0);
        }
        let num_slots = self.num_slots();
        let row_idx = self.consts.len();
        a.canonicalize();
        b.canonicalize();
        c.canonicalize();
        for lin in [&a, &b, &c] {
            for &term in &lin.terms {
                assert!((term.slot as usize) < num_slots, "slot index {} >= num_slots {}", term.slot, num_slots);
                self.terms.push(term);
            }
            let off = u32::try_from(self.terms.len()).expect("term count fits u32");
            self.row_offs.push(off);
        }
        self.consts.push([a.constant, b.constant, c.constant]);
        row_idx
    }

    /// Append one linear equation `C(X) == 0` (encoded as `0 * 0 ^ C(X) == 0`) and return its row index.
    pub fn push_linear_eq(&mut self, c: BinExtLin) -> usize {
        self.push_mul_eq(BinExtLin::zero(), BinExtLin::zero(), c)
    }

    /// Pad `num_rows` up to `num_rows.max(16).next_power_of_two()` with zero rows.
    pub fn pad_to_power_of_two(&mut self) {
        if self.row_offs.is_empty() {
            self.row_offs.push(0);
        }
        let target = self.consts.len().max(1 << MIN_ROW_VARS).next_power_of_two();
        let end_off = u32::try_from(self.terms.len()).expect("term count fits u32");
        while self.consts.len() < target {
            self.row_offs.extend_from_slice(&[end_off, end_off, end_off]);
            self.consts.push([BinExt::ZERO; 3]);
        }
    }

    /// Slice of packed CSR terms for `(row, side)` where `side in 0..3` (`0 = A, 1 = B, 2 = C`).
    #[inline]
    pub fn row_terms(&self, row: usize, side: usize) -> &[PackedBinExtTerm] {
        debug_assert!(row < self.num_rows() && side < 3);
        let idx = row.wrapping_mul(3).wrapping_add(side);
        let lo = self.row_offs[idx] as usize;
        let hi = self.row_offs[idx.wrapping_add(1)] as usize;
        &self.terms[lo..hi]
    }

    /// Validate CSR invariants, `slot_vars` range, `slot < 2^slot_vars`, and `frob < 320`.
    pub fn validate(&self) -> Result<(), BinExtMulError> {
        if self.slot_vars > MAX_SLOT_VARS {
            return Err(BinExtMulError::Segment);
        }
        let expected_offs =
            self.consts.len().checked_mul(3).and_then(|v| v.checked_add(1)).ok_or(BinExtMulError::Segment)?;
        if self.row_offs.len() != expected_offs || self.row_offs[0] != 0 {
            return Err(BinExtMulError::Segment);
        }
        let mut prev = 0u32;
        for &off in &self.row_offs[1..] {
            if off < prev {
                return Err(BinExtMulError::Segment);
            }
            prev = off;
        }
        if prev as usize != self.terms.len() {
            return Err(BinExtMulError::Segment);
        }
        let num_slots = self.num_slots();
        for &term in &self.terms {
            if (term.slot as usize) >= num_slots || (term.frob as usize) >= BINEXT_BITS {
                return Err(BinExtMulError::Segment);
            }
        }
        Ok(())
    }

    /// Write `val` into `slot` of a single-lane segment slice `seg_words` (`words 0..5 = val`, `words 5..8 = 0`).
    #[inline]
    pub fn write_slot(seg_words: &mut [u64], slot: usize, val: BinExt) {
        let base = slot.checked_mul(SLOT_WORD_STRIDE).expect("slot word offset");
        let dst = &mut seg_words[base..base + SLOT_WORD_STRIDE];
        for k in 0..5 {
            dst[k] = val.0[k].0;
        }
        dst[5] = 0;
        dst[6] = 0;
        dst[7] = 0;
    }

    /// Read `BinExt` from `slot` of a single-lane segment slice `seg_words` (`words 0..5`).
    #[inline]
    pub fn read_slot(seg_words: &[u64], slot: usize) -> BinExt {
        let base = slot.checked_mul(SLOT_WORD_STRIDE).expect("slot word offset");
        let src = &seg_words[base..base + 5];
        BinExt([GF2_64(src[0]), GF2_64(src[1]), GF2_64(src[2]), GF2_64(src[3]), GF2_64(src[4])])
    }

    /// Evaluate `(A_i(slots), B_i(slots), C_i(slots))` for row `i` given slot values `slots`.
    #[inline]
    pub fn eval_row_slots(&self, row: usize, slots: &[BinExt]) -> [BinExt; 3] {
        let mut acc = self.consts[row];
        let base = row.wrapping_mul(3);
        for side in 0..3 {
            let lo = self.row_offs[base.wrapping_add(side)] as usize;
            let hi = self.row_offs[base.wrapping_add(side).wrapping_add(1)] as usize;
            let mut v = acc[side];
            for &term in &self.terms[lo..hi] {
                v ^= term.scale(apply_frob(slots[term.slot as usize], term.frob));
            }
            acc[side] = v;
        }
        acc
    }

    /// Check that every row satisfies `A_i * B_i ^ C_i == 0` AND every slot has zero tail words `5..8`.
    ///
    /// Returns `Err(row_idx)` if row `row_idx` fails, or `Err(num_rows + slot_idx)` if slot
    /// `slot_idx` has nonzero tail bits in words `5..8` (or `Err(0)` if `seg_words` is too short).
    pub fn check_witness(&self, seg_words: &[u64]) -> Result<(), usize> {
        let num_slots = self.num_slots();
        let need_words = num_slots.checked_mul(SLOT_WORD_STRIDE).ok_or(0usize)?;
        if seg_words.len() < need_words || self.validate().is_err() {
            return Err(0);
        }
        let slots: Vec<BinExt> = (0..num_slots).map(|s| Self::read_slot(seg_words, s)).collect();
        for i in 0..self.num_rows() {
            let [va, vb, vc] = self.eval_row_slots(i, &slots);
            if (va * vb) ^ vc != BinExt::ZERO {
                return Err(i);
            }
        }
        for s in 0..num_slots {
            let base = s * SLOT_WORD_STRIDE;
            if seg_words[base + 5] != 0 || seg_words[base + 6] != 0 || seg_words[base + 7] != 0 {
                return Err(self.num_rows() + s);
            }
        }
        Ok(())
    }

    /// Canonical little-endian `b"BXPR"` v2 binary encoding.
    ///
    /// Layout:
    /// * `[0..4]`: `b"BXPR"`
    /// * `[4..8]`: version `2u32` (LE)
    /// * `[8..12]`: `slot_vars: u32` (LE)
    /// * `[12..16]`: `num_rows: u32` (LE)
    /// * `[16..20]`: `num_terms: u32` (LE)
    /// * `row_offs`: `(3 * num_rows + 1)` × `u32` (LE)
    /// * `consts`: `num_rows` × `3` × `40`-byte [`BinExt`] (LE)
    /// * `terms`: `num_terms` × (`slot: u32` LE, `frob: u16` LE, canonicalized `frob % 320`,
    ///   `coef`: `40`-byte [`BinExt`])
    pub fn to_bytes(&self) -> Vec<u8> {
        let slot_vars = u32::try_from(self.slot_vars).expect("slot_vars fits u32");
        let num_rows = u32::try_from(self.consts.len()).expect("num_rows fits u32");
        let num_terms = u32::try_from(self.terms.len()).expect("num_terms fits u32");
        assert_eq!(self.row_offs.len(), 3 * self.consts.len() + 1, "valid CSR row_offs");
        let total = BXPR_HEADER_BYTES
            + self.row_offs.len() * 4
            + self.consts.len() * 3 * BIN_EXT_BYTES
            + self.terms.len() * BXPR_TERM_BYTES;
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(BXPR_MAGIC);
        out.extend_from_slice(&BXPR_VERSION.to_le_bytes());
        out.extend_from_slice(&slot_vars.to_le_bytes());
        out.extend_from_slice(&num_rows.to_le_bytes());
        out.extend_from_slice(&num_terms.to_le_bytes());
        for &off in &self.row_offs {
            out.extend_from_slice(&off.to_le_bytes());
        }
        for &[ca, cb, cc] in &self.consts {
            out.extend_from_slice(&ca.to_bytes());
            out.extend_from_slice(&cb.to_bytes());
            out.extend_from_slice(&cc.to_bytes());
        }
        for &term in &self.terms {
            let ct = term.canonical();
            out.extend_from_slice(&ct.slot.to_le_bytes());
            out.extend_from_slice(&ct.frob.to_le_bytes());
            out.extend_from_slice(&ct.coef.to_bytes());
        }
        debug_assert_eq!(out.len(), total);
        out
    }

    /// Decode and strictly validate a `b"BXPR"` v2 binary program (`frob < 320`,
    /// `slot < (1 << slot_vars)`, monotonic `row_offs`, exact length).
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < BXPR_HEADER_BYTES || &bytes[0..4] != BXPR_MAGIC {
            return None;
        }
        let read_u32 = |off: usize| u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
        if read_u32(4) != BXPR_VERSION {
            return None;
        }
        let slot_vars = read_u32(8) as usize;
        if slot_vars > MAX_SLOT_VARS {
            return None;
        }
        let num_slots = 1usize << slot_vars;
        let num_rows = read_u32(12) as usize;
        let num_terms = read_u32(16) as usize;

        let offs_len = num_rows.checked_mul(3)?.checked_add(1)?;
        let offs_bytes = offs_len.checked_mul(4)?;
        let consts_bytes = num_rows.checked_mul(3 * BIN_EXT_BYTES)?;
        let terms_bytes = num_terms.checked_mul(BXPR_TERM_BYTES)?;
        let expected = BXPR_HEADER_BYTES.checked_add(offs_bytes)?.checked_add(consts_bytes)?.checked_add(terms_bytes)?;
        if bytes.len() != expected {
            return None;
        }

        let mut cursor = BXPR_HEADER_BYTES;
        let mut row_offs = Vec::with_capacity(offs_len);
        let mut prev = 0u32;
        for idx in 0..offs_len {
            let v = u32::from_le_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
            cursor += 4;
            if (idx == 0 && v != 0) || v < prev || (v as usize) > num_terms {
                return None;
            }
            prev = v;
            row_offs.push(v);
        }
        if prev as usize != num_terms {
            return None;
        }

        let mut consts = Vec::with_capacity(num_rows);
        for _ in 0..num_rows {
            let ca = BinExt::from_bytes(bytes[cursor..cursor + BIN_EXT_BYTES].try_into().unwrap());
            let cb = BinExt::from_bytes(bytes[cursor + BIN_EXT_BYTES..cursor + 2 * BIN_EXT_BYTES].try_into().unwrap());
            let cc = BinExt::from_bytes(bytes[cursor + 2 * BIN_EXT_BYTES..cursor + 3 * BIN_EXT_BYTES].try_into().unwrap());
            cursor += 3 * BIN_EXT_BYTES;
            consts.push([ca, cb, cc]);
        }

        let mut terms = Vec::with_capacity(num_terms);
        for _ in 0..num_terms {
            let slot = u32::from_le_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
            let frob = u16::from_le_bytes(bytes[cursor + 4..cursor + 6].try_into().unwrap());
            let coef = BinExt::from_bytes(bytes[cursor + 6..cursor + BXPR_TERM_BYTES].try_into().unwrap());
            cursor += BXPR_TERM_BYTES;
            if (slot as usize) >= num_slots || (frob as usize) >= BINEXT_BITS {
                return None;
            }
            terms.push(PackedBinExtTerm { slot, frob, coef });
        }
        debug_assert_eq!(cursor, bytes.len());
        Some(Self { slot_vars, terms, row_offs, consts })
    }

    /// Canonical 32-byte `TurboSHAKE256` (`DOMAIN_GATE_TABLE`) digest of `self.to_bytes()`.
    pub fn digest(&self) -> [u8; 32] {
        let buf = self.to_bytes();
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    }
}

// ------------------------------------------------------------------------------------------------
// Shared algebraic & sumcheck helpers
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BinExtMulError {
    /// Segment missing or wrong size, or CSR validation failed.
    Segment,
    /// Proof or mask shape mismatch.
    ProofShape,
    /// Randomness degeneracy in blinding span checks.
    Blinding,
    /// Outer degree-3 zerocheck final identity failed.
    OuterFinal,
    /// Inner transpose + canonical zero-tail sumcheck final identity failed.
    InnerFinal,
    /// Malformed or out-of-bounds binary encoding.
    Codec,
}

/// `DSIG_SLAB_TRACE=1`: the wall time of a prover phase, by name `<co>/<phase>`.
fn lap(phase: &mut crate::slab::Span, what: &str) {
    if crate::slab::trace_enabled() {
        crate::slab::trace(what, *phase, format_args!(""));
    }
    *phase = crate::slab::Span::now();
}

fn compute_const_sum(sys: &BinExtSystem, eq_r_i: &[BinExt], scale_data: BinExt, gamma: BinExt) -> BinExt {
    let g2 = gamma.square();
    let mut acc = BinExt::ZERO;
    for (i, &[ca, cb, cc]) in sys.consts.iter().enumerate() {
        let row_const = ca ^ (gamma * cb) ^ (g2 * cc);
        if row_const != BinExt::ZERO {
            acc ^= (scale_data * eq_r_i[i]) * row_const;
        }
    }
    acc
}

/// Expand `coeff * beta(b)^{2^frob}` (`b in 0..320`) into `slot_dst[0..320]`.
#[inline]
fn expand_term_into_slot(slot_dst: &mut [BinExt], frob: u16, coeff: BinExt) {
    if coeff == BinExt::ZERO {
        return;
    }
    let f = (frob as usize) % BINEXT_BITS;
    if f == 0 {
        let mut x_acc = coeff;
        for j in 0..64 {
            let y0 = x_acc;
            let y1 = y0.mul_y();
            let y2 = y1.mul_y();
            let y3 = y2.mul_y();
            let y4 = y3.mul_y();
            slot_dst[j] ^= y0;
            slot_dst[64 + j] ^= y1;
            slot_dst[128 + j] ^= y2;
            slot_dst[192 + j] ^= y3;
            slot_dst[256 + j] ^= y4;
            if j + 1 < 64 {
                x_acc = x_acc.mul_x();
            }
        }
        return;
    }
    let tab = frob_tables();
    let yp = &tab.y_pows[f];
    let xp = &tab.x_pow_frob[f & 63];
    let yk = [coeff, coeff * yp[1], coeff * yp[2], coeff * yp[3], coeff * yp[4]];
    for k in 0..5 {
        let y_c = yk[k];
        let base = k << 6;
        slot_dst[base] ^= y_c;
        for j in 1..64 {
            slot_dst[base + j] ^= y_c.mul_gf64(xp[j]);
        }
    }
}

/// Accumulate both algebraic Frobenius transpose weights (`b in 0..320`) and canonical tail-zeroing
/// weights (`b in 320..512`, scaled by `gamma^3`) into `dst` (length `512 * num_slots`).
fn accumulate_step_weights(
    sys: &BinExtSystem,
    eq_r_i: &[BinExt],
    tau_tail_bit: &[BinExt],
    tau_tail_slot: &[BinExt],
    scale_data: BinExt,
    gamma: BinExt,
    dst: &mut [BinExt],
) {
    let g2 = gamma.square();
    let g3 = g2 * gamma;
    let num_slots = sys.num_slots();
    assert_eq!(dst.len(), num_slots << SLOT_BIT_VARS);

    // Coalesce coefficients per `(slot, frob)` so each distinct pair expands into 320 bit weights once.
    let mut id_slot_acc = vec![BinExt::ZERO; num_slots];
    let mut frob_terms: Vec<(u32, u16, BinExt)> = Vec::new();
    for i in 0..sys.num_rows() {
        let ei = scale_data * eq_r_i[i];
        if ei == BinExt::ZERO {
            continue;
        }
        let coeffs = [ei, ei * gamma, ei * g2];
        for (side, &c) in coeffs.iter().enumerate() {
            for &term in sys.row_terms(i, side) {
                let f = term.frob % (BINEXT_BITS as u16);
                let ct = term.scale(c);
                if f == 0 {
                    id_slot_acc[term.slot as usize] ^= ct;
                } else {
                    frob_terms.push((term.slot, f, ct));
                }
            }
        }
    }

    for (s, &coeff) in id_slot_acc.iter().enumerate() {
        if coeff != BinExt::ZERO {
            let off = s << SLOT_BIT_VARS;
            expand_term_into_slot(&mut dst[off..off + BINEXT_BITS], 0, coeff);
        }
    }

    if !frob_terms.is_empty() {
        frob_terms.sort_unstable_by_key(|&(s, f, _)| (s, f));
        let mut idx = 0usize;
        while idx < frob_terms.len() {
            let (s, f, mut coeff) = frob_terms[idx];
            idx += 1;
            while idx < frob_terms.len() && frob_terms[idx].0 == s && frob_terms[idx].1 == f {
                coeff ^= frob_terms[idx].2;
                idx += 1;
            }
            if coeff != BinExt::ZERO {
                let off = (s as usize) << SLOT_BIT_VARS;
                expand_term_into_slot(&mut dst[off..off + BINEXT_BITS], f, coeff);
            }
        }
    }

    // Canonical tail zeroing on bits `320..512` (`k in 5..8`) folded at `gamma^3`.
    let eq_tail_bit = eq_table(tau_tail_bit);
    let eq_tail_slot = eq_table(tau_tail_slot);
    let tail_scale = scale_data * g3;
    for s in 0..num_slots {
        let es = tail_scale * eq_tail_slot[s];
        if es == BinExt::ZERO {
            continue;
        }
        let off = s << SLOT_BIT_VARS;
        for b in BINEXT_BITS..(1usize << SLOT_BIT_VARS) {
            dst[off | b] ^= es * eq_tail_bit[b];
        }
    }
}

/// Evaluate `W_step~(rho_bit, rho_slot)` (algebraic rank-1 Frobenius terms + O(1) tail zeroing)
/// analytically for the verifier.
///
/// Materializes `eq_table(rho_slot)` only when `slot_vars <= 14` and the system is dense
/// (`terms.len() >= 2^(slot_vars - 1)`); otherwise evaluates `eq_at_index(rho_slot, term.slot)`
/// with an 8-entry stack cache (0 bytes heap allocation even at `slot_vars = 30`).
fn eval_step_weight(
    sys: &BinExtSystem,
    eq_r_i: &[BinExt],
    tau_tail_bit: &[BinExt],
    tau_tail_slot: &[BinExt],
    rho_bit: &[BinExt],
    rho_slot: &[BinExt],
    scale_data: BinExt,
    gamma: BinExt,
) -> BinExt {
    let g2 = gamma.square();
    let g3 = g2 * gamma;
    let eq_rho_k = eq3_array(&rho_bit[6..9]);
    let eq_rho_k5 = [eq_rho_k[0], eq_rho_k[1], eq_rho_k[2], eq_rho_k[3], eq_rho_k[4]];
    let mut beta_cache: [Option<BinExt>; BINEXT_BITS] = [None; BINEXT_BITS];
    let mut get_beta = |frob: u16| -> BinExt {
        let f = (frob as usize) % BINEXT_BITS;
        if let Some(v) = beta_cache[f] {
            v
        } else {
            let v = tilde_beta_frob_with_eq_k5(f as u16, &rho_bit[..6], &eq_rho_k5);
            beta_cache[f] = Some(v);
            v
        }
    };

    let eq_rho_slot_dense: Option<Vec<BinExt>> = if !sys.terms.is_empty()
        && sys.slot_vars <= MAX_DENSE_SLOT_EQ_VARS
        && sys.terms.len() >= (1usize << sys.slot_vars) / 2
    {
        Some(eq_table(rho_slot))
    } else {
        None
    };
    let mut slot_cache: [(u32, BinExt); 8] = [(u32::MAX, BinExt::ZERO); 8];
    let mut get_eq_slot = |slot: u32| -> BinExt {
        if let Some(ref tbl) = eq_rho_slot_dense {
            tbl[slot as usize]
        } else {
            let bucket = (slot as usize) & 7;
            if slot_cache[bucket].0 == slot {
                slot_cache[bucket].1
            } else {
                let v = eq_at_index(rho_slot, slot as usize);
                slot_cache[bucket] = (slot, v);
                v
            }
        }
    };

    let mut alg_acc = BinExt::ZERO;
    for i in 0..sys.num_rows() {
        let ei = scale_data * eq_r_i[i];
        if ei == BinExt::ZERO {
            continue;
        }
        let coeffs = [ei, ei * gamma, ei * g2];
        for (side, &coeff) in coeffs.iter().enumerate() {
            let mut side_sum = BinExt::ZERO;
            for &term in sys.row_terms(i, side) {
                side_sum ^= term.scale(get_eq_slot(term.slot) * get_beta(term.frob));
            }
            if side_sum != BinExt::ZERO {
                alg_acc ^= coeff * side_sum;
            }
        }
    }

    // O(slot_vars) closed-form tail weight `sum_{s, b >= 320} scale_data * g3 * eq(tau_s, s) eq(rho_s, s) eq(tau_b, b) eq(rho_b, b)`.
    let low6_dot = (0..6).fold(BinExt::ONE, |acc, u| acc * (BinExt::ONE ^ tau_tail_bit[u] ^ rho_bit[u]));
    let eq_tau_k = eq3_array(&tau_tail_bit[6..9]);
    let high3_dot = (eq_tau_k[5] * eq_rho_k[5]) ^ (eq_tau_k[6] * eq_rho_k[6]) ^ (eq_tau_k[7] * eq_rho_k[7]);
    let slot_dot = eq_eval(tau_tail_slot, rho_slot);
    let tail_acc = scale_data * g3 * slot_dot * low6_dot * high3_dot;

    alg_acc ^ tail_acc
}

/// Degree-3 outer zerocheck prover over `BinExt` tables `e, a, b, c` of length `2^vars`.
fn prove_ext_outer_zerocheck(
    vars: usize,
    mut e: Vec<BinExt>,
    mut a: Vec<BinExt>,
    mut b: Vec<BinExt>,
    mut c: Vec<BinExt>,
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<Vec<BinExt>>, Vec<BinExt>, [BinExt; 3]) {
    assert_eq!(e.len(), 1usize << vars);
    let x2 = BinExt::domain_node(2);
    let x3 = BinExt::domain_node(3);
    let mut rounds = Vec::with_capacity(vars);
    let mut challenges = Vec::with_capacity(vars);

    for _ in 0..vars {
        let half = e.len() / 2;
        let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for k in 0..half {
            let (e0, e1) = (e[2 * k], e[2 * k + 1]);
            let (a0, a1) = (a[2 * k], a[2 * k + 1]);
            let (b0, b1) = (b[2 * k], b[2 * k + 1]);
            let (c0, c1) = (c[2 * k], c[2 * k + 1]);
            s0 ^= e0 * ((a0 * b0) ^ c0);
            s1 ^= e1 * ((a1 * b1) ^ c1);
            let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
            s2 ^= (e0 ^ (x2 * de)) * (((a0 ^ (x2 * da)) * (b0 ^ (x2 * db))) ^ (c0 ^ (x2 * dc)));
            s3 ^= (e0 ^ (x3 * de)) * (((a0 ^ (x3 * da)) * (b0 ^ (x3 * db))) ^ (c0 ^ (x3 * dc)));
        }
        let msg = encode_round_evals(&[s0, s1, s2, s3]);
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

#[inline]
fn quad_next_claim(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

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
        if word == 0 {
            continue;
        }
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
    w.count(rounds.len());
    for pair in rounds {
        w.exts(pair);
    }
}

fn read_quad_rounds(r: &mut Reader<'_>) -> Option<Vec<[BinExt; 2]>> {
    let count = r.count()?;
    let elems = r.exts(count.checked_mul(2)?)?;
    Some(elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect())
}

fn write_zk_sumcheck(w: &mut Writer, p: &ZkSumcheckProof) {
    w.ext(p.mask_sum);
    w.rounds(&p.rounds);
    w.count(p.mask_evals.len());
    w.exts(&p.mask_evals);
}

fn read_zk_sumcheck(r: &mut Reader<'_>) -> Option<ZkSumcheckProof> {
    let mask_sum = r.ext()?;
    let rounds = r.rounds()?;
    let eval_count = r.count()?;
    if eval_count != rounds.len() {
        return None;
    }
    let mask_evals = r.exts(eval_count)?;
    Some(ZkSumcheckProof { mask_sum, rounds, mask_evals })
}

// ------------------------------------------------------------------------------------------------
// Transparent single-lane coprocessor (`BinExtMulCo`)
// ------------------------------------------------------------------------------------------------

/// Transparent proof produced by [`BinExtMulCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinExtMulProof {
    /// `row_vars` degree-3 zerocheck rounds (`3` elements per round).
    pub outer: Vec<Vec<BinExt>>,
    /// `[A~(r_i), B~(r_i), C~(r_i)]`.
    pub finals: [BinExt; 3],
    /// `9 + slot_vars` degree-2 transpose + tail-zeroing sumcheck rounds (`[c0, c2]` per round).
    pub inner: Vec<[BinExt; 2]>,
    /// Final committed segment evaluation `m_seg~(rho)`.
    pub seg_val: BinExt,
}

impl BinExtMulProof {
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

/// Transparent `GF(2^320)` multiplication & zero-gate Frobenius coprocessor on one
/// `9 + slot_vars`-bit segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinExtMulCo<'a> {
    pub system: &'a BinExtSystem,
    pub seg: SegId,
    digest: [u8; 32],
}

impl<'a> BinExtMulCo<'a> {
    pub fn segment_vars(system: &BinExtSystem) -> usize {
        system.transparent_segment_vars()
    }

    pub fn new(layout: &Layout, name: &str, system: &'a BinExtSystem) -> Result<Self, BinExtMulError> {
        let seg = layout.id(name).ok_or(BinExtMulError::Segment)?;
        Self::from_seg(layout, seg, system)
    }

    pub fn from_seg(layout: &Layout, seg: SegId, system: &'a BinExtSystem) -> Result<Self, BinExtMulError> {
        system.validate()?;
        if layout.segments().get(seg.0).is_none_or(|s| s.vars != system.transparent_segment_vars()) {
            return Err(BinExtMulError::Segment);
        }
        Ok(Self { system, seg, digest: system.digest() })
    }

    /// Global 64-bit word index in `table.words` of word `limb in 0..8` of `slot`.
    pub fn word_index(&self, layout: &Layout, slot: usize, limb: usize) -> usize {
        assert!(slot < self.system.num_slots() && limb < SLOT_WORD_STRIDE);
        layout.word_range(self.seg).start + slot * SLOT_WORD_STRIDE + limb
    }

    /// Global bit position in the spine table of `bit_in_slot in 0..512` of `slot`.
    pub fn bit_position(&self, layout: &Layout, slot: usize, bit_in_slot: usize) -> usize {
        assert!(slot < self.system.num_slots() && bit_in_slot < (1 << SLOT_BIT_VARS));
        layout.position(self.seg, (slot << SLOT_BIT_VARS) | bit_in_slot)
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, BinExtMulError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.system.transparent_segment_vars()) {
            return Err(BinExtMulError::Segment);
        }
        t.absorb_digest32(LABEL_PLAIN, &self.digest);
        t.absorb_word(LABEL_PLAIN, self.seg.0 as u64);
        Ok(t.challenge_exts(self.system.row_vars()))
    }
}

impl CoProver for BinExtMulCo<'_> {
    type Proof = BinExtMulProof;
    type Error = BinExtMulError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(BinExtMulProof, Vec<Claim>), BinExtMulError> {
        let mut phase = crate::slab::Span::now();
        let tau_i = self.bind(table.layout, t)?;
        let seg_words = table.segment(self.seg);
        let rv = self.system.row_vars();
        let rows_pad = 1usize << rv;
        let m = self.system.num_rows();
        let num_slots = self.system.num_slots();

        let slots: Vec<BinExt> = (0..num_slots).map(|s| BinExtSystem::read_slot(seg_words, s)).collect();
        let eq_tau_i = eq_table(&tau_i);
        let mut e_tbl = vec![BinExt::ZERO; rows_pad];
        let mut a_tbl = vec![BinExt::ZERO; rows_pad];
        let mut b_tbl = vec![BinExt::ZERO; rows_pad];
        let mut c_tbl = vec![BinExt::ZERO; rows_pad];
        for i in 0..m {
            e_tbl[i] = eq_tau_i[i];
            let [va, vb, vc] = self.system.eval_row_slots(i, &slots);
            a_tbl[i] = va;
            b_tbl[i] = vb;
            c_tbl[i] = vc;
        }

        let (outer, r_i, finals) = prove_ext_outer_zerocheck(rv, e_tbl, a_tbl, b_tbl, c_tbl, LABEL_PLAIN_OUTER, t);
        lap(&mut phase, "binext/outer");
        t.absorb_ext(LABEL_PLAIN_FINALS, &finals);
        let gamma = t.challenge_ext();
        let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
        let tau_tail_slot = t.challenge_exts(self.system.slot_vars);

        let eq_r_i = eq_table(&r_i);
        let mut w_tbl = vec![BinExt::ZERO; 1usize << self.system.transparent_segment_vars()];
        accumulate_step_weights(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            BinExt::ONE,
            gamma,
            &mut w_tbl,
        );
        lap(&mut phase, "binext/weights");

        let (inner, rho, seg_val) = prove_quad_inner_bits(w_tbl, seg_words, LABEL_PLAIN_INNER, t);
        lap(&mut phase, "binext/inner");
        debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho));
        t.absorb_ext(LABEL_PLAIN_VAL, &[seg_val]);

        let claim = (table.layout.lift(self.seg, &rho), seg_val);
        Ok((BinExtMulProof { outer, finals, inner, seg_val }, vec![claim]))
    }
}

impl CoVerifier for BinExtMulCo<'_> {
    type Proof = BinExtMulProof;
    type Error = BinExtMulError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &BinExtMulProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, BinExtMulError> {
        let tau_i = self.bind(layout, t)?;
        let rv = self.system.row_vars();
        let (r_i, f_outer) = verify_rounds(t, LABEL_PLAIN_OUTER, BinExt::ZERO, &proof.outer, rv, 3)
            .ok_or(BinExtMulError::ProofShape)?;
        t.absorb_ext(LABEL_PLAIN_FINALS, &proof.finals);
        let gamma = t.challenge_ext();
        let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
        let tau_tail_slot = t.challenge_exts(self.system.slot_vars);

        let eq_r_i = eq_table(&r_i);
        let e_eval = if self.system.num_rows() == (1usize << rv) {
            eq_eval(&tau_i, &r_i)
        } else {
            let eq_tau_i = eq_table(&tau_i);
            (0..self.system.num_rows()).fold(BinExt::ZERO, |acc, i| acc ^ (eq_tau_i[i] * eq_r_i[i]))
        };
        let [va, vb, vc] = proof.finals;
        if f_outer != e_eval * ((va * vb) ^ vc) {
            return Err(BinExtMulError::OuterFinal);
        }

        let const_sum = compute_const_sum(self.system, &eq_r_i, BinExt::ONE, gamma);
        let g2 = gamma.square();
        let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;

        let inner_vars = self.system.transparent_segment_vars();
        let (rho, f_inner) =
            verify_quad_inner(target, &proof.inner, inner_vars, LABEL_PLAIN_INNER, t).ok_or(BinExtMulError::ProofShape)?;
        t.absorb_ext(LABEL_PLAIN_VAL, &[proof.seg_val]);

        let rho_bit = &rho[..SLOT_BIT_VARS];
        let rho_slot = &rho[SLOT_BIT_VARS..];
        let w_rho = eval_step_weight(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            rho_bit,
            rho_slot,
            BinExt::ONE,
            gamma,
        );
        if f_inner != w_rho * proof.seg_val {
            return Err(BinExtMulError::InnerFinal);
        }

        Ok(vec![(layout.lift(self.seg, &rho), proof.seg_val)])
    }
}

// ------------------------------------------------------------------------------------------------
// Transparent SIMD multi-lane coprocessor (`SimdBinExtMulCo`)
// ------------------------------------------------------------------------------------------------

/// Transparent SIMD proof produced by [`SimdBinExtMulCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdBinExtMulProof {
    /// `row_vars + lane_vars` degree-3 zerocheck rounds (`3` elements per round).
    pub outer: Vec<Vec<BinExt>>,
    /// `[A~(r_i, rho_lane), B~(r_i, rho_lane), C~(r_i, rho_lane)]`.
    pub finals: [BinExt; 3],
    /// `9 + slot_vars` degree-2 rank-1 collapsed inner sumcheck rounds (independent of `lane_vars`!).
    pub inner: Vec<[BinExt; 2]>,
    /// Final committed segment evaluation `m_seg~(rho_lane || rho_bit || rho_slot)`.
    pub seg_val: BinExt,
}

impl SimdBinExtMulProof {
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

/// Transparent SIMD coprocessor proving `B = 2^lane_vars` independent lanes of [`BinExtSystem`].
///
/// The segment is `2^lane_vars` lanes of `2^lane_bit_vars` bits each, lane-major (the layout of a
/// `sem_vm` region's lanes, [`crate::word_ops::RaggedSimdWordAndCo`]): lane `l` is bits
/// `l << lane_bit_vars ..`. In every lane the system's `2^slot_vars` slots are the aligned block
/// `block` of `2^(9 + slot_vars)` bits, so bit `b` of slot `s` of lane `l` is segment bit
/// `(l << lane_bit_vars) | (block << (9 + slot_vars)) | (s << 9) | b`. The rest of each lane is
/// not read. A rank-1 inner collapse folds the lanes, so the inner sumcheck runs in
/// `9 + slot_vars` rounds whatever `B`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdBinExtMulCo<'a> {
    pub system: &'a BinExtSystem,
    pub seg: SegId,
    pub lane_vars: usize,
    pub lane_bit_vars: usize,
    pub block: usize,
    /// The system's digest, which `bind` absorbs; none when the caller has bound the system.
    digest: Option<[u8; 32]>,
}

impl<'a> SimdBinExtMulCo<'a> {
    /// Segment variable count when a lane is exactly the slot block (`9 + slot_vars + lane_vars`).
    pub fn segment_vars(system: &BinExtSystem, lane_vars: usize) -> usize {
        system.simd_segment_vars(lane_vars)
    }

    /// Lanes that are exactly the slot block.
    pub fn new(layout: &Layout, name: &str, system: &'a BinExtSystem, lane_vars: usize) -> Result<Self, BinExtMulError> {
        let seg = layout.id(name).ok_or(BinExtMulError::Segment)?;
        Self::from_seg(layout, seg, system, lane_vars, SLOT_BIT_VARS + system.slot_vars, 0)
    }

    /// Lanes of `2^lane_bit_vars` bits whose slots are block `block`.
    pub fn from_seg(
        layout: &Layout,
        seg: SegId,
        system: &'a BinExtSystem,
        lane_vars: usize,
        lane_bit_vars: usize,
        block: usize,
    ) -> Result<Self, BinExtMulError> {
        let co = Self::from_seg_bound(layout, seg, system, lane_vars, lane_bit_vars, block)?;
        Ok(Self { digest: Some(system.digest()), ..co })
    }

    /// [`Self::from_seg`] for a system the caller's transcript has already bound (a statement that
    /// names the whole program by one digest): `bind` absorbs its label and no digest, and the
    /// system is not hashed.
    pub fn from_seg_bound(
        layout: &Layout,
        seg: SegId,
        system: &'a BinExtSystem,
        lane_vars: usize,
        lane_bit_vars: usize,
        block: usize,
    ) -> Result<Self, BinExtMulError> {
        system.validate()?;
        let co = Self { system, seg, lane_vars, lane_bit_vars, block, digest: None };
        co.check_layout(layout)?;
        Ok(co)
    }

    fn step_vars(&self) -> usize {
        SLOT_BIT_VARS + self.system.slot_vars
    }

    fn check_layout(&self, layout: &Layout) -> Result<(), BinExtMulError> {
        let sv = self.step_vars();
        if self.lane_bit_vars < sv
            || self.lane_bit_vars >= usize::BITS as usize - 1
            || ((self.block + 1) << sv) > (1usize << self.lane_bit_vars)
            || layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.lane_bit_vars + self.lane_vars)
        {
            return Err(BinExtMulError::Segment);
        }
        Ok(())
    }

    pub fn num_lanes(&self) -> usize {
        1usize << self.lane_vars
    }

    /// Word offset, inside the segment, of word `limb in 0..8` of `slot` in `lane`.
    pub fn lane_slot_word(&self, lane: usize, slot: usize, limb: usize) -> usize {
        assert!(lane < self.num_lanes() && slot < self.system.num_slots() && limb < SLOT_WORD_STRIDE);
        (lane << (self.lane_bit_vars - 6)) + (self.block << (self.step_vars() - 6)) + slot * SLOT_WORD_STRIDE + limb
    }

    /// Global bit position in the spine table of `bit_in_slot in 0..512` of `(lane, slot)`.
    pub fn bit_position(&self, layout: &Layout, lane: usize, slot: usize, bit_in_slot: usize) -> usize {
        assert!(lane < self.num_lanes() && slot < self.system.num_slots() && bit_in_slot < (1 << SLOT_BIT_VARS));
        let idx = (lane << self.lane_bit_vars) | (self.block << self.step_vars()) | (slot << SLOT_BIT_VARS) | bit_in_slot;
        layout.position(self.seg, idx)
    }

    /// The segment point of `(rho_step, rho_lane)`: the block's index bits are constants.
    fn full_point(&self, rho_step: &[BinExt], rho_lane: &[BinExt]) -> Vec<BinExt> {
        let mut rho = Vec::with_capacity(self.lane_bit_vars + self.lane_vars);
        rho.extend_from_slice(rho_step);
        for i in 0..self.lane_bit_vars - self.step_vars() {
            rho.push(if (self.block >> i) & 1 == 1 { BinExt::ONE } else { BinExt::ZERO });
        }
        rho.extend_from_slice(rho_lane);
        rho
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), BinExtMulError> {
        self.check_layout(layout)?;
        match &self.digest {
            Some(d) => t.absorb_digest32(LABEL_SIMD, d),
            None => t.absorb_words(LABEL_SIMD, &[]),
        }
        t.absorb_word(LABEL_SIMD, self.lane_vars as u64);
        t.absorb_word(LABEL_SIMD, self.lane_bit_vars as u64);
        t.absorb_word(LABEL_SIMD, self.block as u64);
        t.absorb_word(LABEL_SIMD, self.seg.0 as u64);
        let tau_i = t.challenge_exts(self.system.row_vars());
        let tau_l = t.challenge_exts(self.lane_vars);
        Ok((tau_i, tau_l))
    }
}

impl CoProver for SimdBinExtMulCo<'_> {
    type Proof = SimdBinExtMulProof;
    type Error = BinExtMulError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(SimdBinExtMulProof, Vec<Claim>), BinExtMulError> {
        let mut phase = crate::slab::Span::now();
        let (tau_i, tau_l) = self.bind(table.layout, t)?;
        let seg_words = table.segment(self.seg);
        let rv = self.system.row_vars();
        let sv = self.system.slot_vars;
        let lv = self.lane_vars;
        let num_lanes = 1usize << lv;
        let num_slots = self.system.num_slots();
        let m = self.system.num_rows();
        let outer_size = 1usize << (rv + lv);
        let block_words = num_slots * SLOT_WORD_STRIDE;
        let lane_block = |lane: usize| -> &[u64] {
            let base = self.lane_slot_word(lane, 0, 0);
            &seg_words[base..base + block_words]
        };

        let eq_tau_i = eq_table(&tau_i);
        let eq_tau_l = eq_table(&tau_l);
        let mut e_tbl = vec![BinExt::ZERO; outer_size];
        let mut a_tbl = vec![BinExt::ZERO; outer_size];
        let mut b_tbl = vec![BinExt::ZERO; outer_size];
        let mut c_tbl = vec![BinExt::ZERO; outer_size];
        let mut lane_slots = vec![BinExt::ZERO; num_slots];

        for lane in 0..num_lanes {
            let blk = lane_block(lane);
            for (s, dst) in lane_slots.iter_mut().enumerate() {
                *dst = BinExtSystem::read_slot(blk, s);
            }
            let etl = eq_tau_l[lane];
            let base = lane << rv;
            for i in 0..m {
                e_tbl[base | i] = etl * eq_tau_i[i];
                let [va, vb, vc] = self.system.eval_row_slots(i, &lane_slots);
                a_tbl[base | i] = va;
                b_tbl[base | i] = vb;
                c_tbl[base | i] = vc;
            }
        }

        let (outer, r_outer, finals) =
            prove_ext_outer_zerocheck(rv + lv, e_tbl, a_tbl, b_tbl, c_tbl, LABEL_SIMD_OUTER, t);
        lap(&mut phase, "simd-binext/outer");
        t.absorb_ext(LABEL_SIMD_FINALS, &finals);
        let gamma = t.challenge_ext();
        let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
        let tau_tail_slot = t.challenge_exts(sv);

        let r_i = &r_outer[..rv];
        let rho_lane = &r_outer[rv..];

        // Fold the lanes' blocks at `rho_lane` (the high variables): every set bit of lane `l`
        // adds `eq(rho_lane, l)` to its step entry, with no field multiplications.
        let step_bits = 1usize << (SLOT_BIT_VARS + sv);
        let eq_rho_lane = eq_table(rho_lane);
        let mut m_folded = vec![BinExt::ZERO; step_bits];
        for (lane, &e) in eq_rho_lane.iter().enumerate() {
            for (w_idx, &word) in lane_block(lane).iter().enumerate() {
                let mut x = word;
                while x != 0 {
                    let b = x.trailing_zeros() as usize;
                    m_folded[(w_idx << 6) | b] ^= e;
                    x &= x - 1;
                }
            }
        }
        lap(&mut phase, "simd-binext/fold");

        let eq_r_i = eq_table(r_i);
        let mut w_step = vec![BinExt::ZERO; step_bits];
        accumulate_step_weights(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            BinExt::ONE,
            gamma,
            &mut w_step,
        );
        lap(&mut phase, "simd-binext/weights");

        let (inner, rho_step, seg_val) = prove_quad_inner(w_step, m_folded, LABEL_SIMD_INNER, t);
        lap(&mut phase, "simd-binext/inner");
        let rho_full = self.full_point(&rho_step, rho_lane);
        debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho_full));
        t.absorb_ext(LABEL_SIMD_VAL, &[seg_val]);

        let claim = (table.layout.lift(self.seg, &rho_full), seg_val);
        Ok((SimdBinExtMulProof { outer, finals, inner, seg_val }, vec![claim]))
    }
}

impl CoVerifier for SimdBinExtMulCo<'_> {
    type Proof = SimdBinExtMulProof;
    type Error = BinExtMulError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &SimdBinExtMulProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, BinExtMulError> {
        let (tau_i, tau_l) = self.bind(layout, t)?;
        let rv = self.system.row_vars();
        let sv = self.system.slot_vars;
        let lv = self.lane_vars;

        let (r_outer, f_outer) =
            verify_rounds(t, LABEL_SIMD_OUTER, BinExt::ZERO, &proof.outer, rv + lv, 3)
                .ok_or(BinExtMulError::ProofShape)?;
        t.absorb_ext(LABEL_SIMD_FINALS, &proof.finals);
        let gamma = t.challenge_ext();
        let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
        let tau_tail_slot = t.challenge_exts(sv);

        let r_i = &r_outer[..rv];
        let rho_lane = &r_outer[rv..];
        let eq_r_i = eq_table(r_i);
        let i_dot = if self.system.num_rows() == (1usize << rv) {
            eq_eval(&tau_i, r_i)
        } else {
            let eq_tau_i = eq_table(&tau_i);
            (0..self.system.num_rows()).fold(BinExt::ZERO, |acc, i| acc ^ (eq_tau_i[i] * eq_r_i[i]))
        };
        let e_eval = i_dot * eq_eval(&tau_l, rho_lane);
        let [va, vb, vc] = proof.finals;
        if f_outer != e_eval * ((va * vb) ^ vc) {
            return Err(BinExtMulError::OuterFinal);
        }

        // Rank-1 inner collapse (`sum_lane eq(rho_lane, lane) == 1`): `const_sum` and `eval_step_weight`
        // run once, in `O(|terms| + slot_vars)`, whatever `B = 2^lane_vars`.
        let const_sum = compute_const_sum(self.system, &eq_r_i, BinExt::ONE, gamma);
        let g2 = gamma.square();
        let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;

        let (rho_step, f_inner) =
            verify_quad_inner(target, &proof.inner, SLOT_BIT_VARS + sv, LABEL_SIMD_INNER, t)
                .ok_or(BinExtMulError::ProofShape)?;
        t.absorb_ext(LABEL_SIMD_VAL, &[proof.seg_val]);

        let rho_bit = &rho_step[..SLOT_BIT_VARS];
        let rho_slot = &rho_step[SLOT_BIT_VARS..];
        let w_rho = eval_step_weight(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            rho_bit,
            rho_slot,
            BinExt::ONE,
            gamma,
        );
        if f_inner != w_rho * proof.seg_val {
            return Err(BinExtMulError::InnerFinal);
        }

        Ok(vec![(layout.lift(self.seg, &self.full_point(&rho_step, rho_lane)), proof.seg_val)])
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge coprocessor (`BinExtMulZkCo`)
// ------------------------------------------------------------------------------------------------

/// Zero-knowledge proof produced by [`BinExtMulZkCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinExtMulZkProof {
    pub outer: ZkSumcheckProof,
    /// Blinded outer final evaluations `[A~(r), B~(r), C~(r)]`.
    pub finals: [BinExt; 3],
    pub inner: ZkSumcheckProof,
    /// Final segment evaluation `m_seg~(rho)`.
    pub seg_val: BinExt,
}

impl BinExtMulZkProof {
    pub fn byte_len(&self) -> usize {
        self.outer.byte_len() + self.inner.byte_len() + 4 * BIN_EXT_BYTES
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        write_zk_sumcheck(&mut w, &self.outer);
        w.exts(&self.finals);
        write_zk_sumcheck(&mut w, &self.inner);
        w.ext(self.seg_val);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let outer = read_zk_sumcheck(&mut r)?;
        let finals: [BinExt; 3] = r.exts(3)?.try_into().ok()?;
        let inner = read_zk_sumcheck(&mut r)?;
        let seg_val = r.ext()?;
        r.finish()?;
        Some(Self { outer, finals, inner, seg_val })
    }
}

struct BinExtOuterOracle {
    e: Vec<BinExt>,
    a: Vec<BinExt>,
    b: Vec<BinExt>,
    c: Vec<BinExt>,
}

impl RoundOracle for BinExtOuterOracle {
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
            s2 ^= (e0 ^ (x2 * de)) * (((a0 ^ (x2 * da)) * (b0 ^ (x2 * db))) ^ (c0 ^ (x2 * dc)));
            s3 ^= (e0 ^ (x3 * de)) * (((a0 ^ (x3 * da)) * (b0 ^ (x3 * db))) ^ (c0 ^ (x3 * dc)));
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

struct BinExtInnerOracle {
    w: Vec<BinExt>,
    m: Vec<BinExt>,
}

impl RoundOracle for BinExtInnerOracle {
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

/// Zero-knowledge `GF(2^320)` multiplication & Frobenius coprocessor on one
/// `9 + slot_vars + 1`-bit segment (`slot_vars >= 2`).
///
/// The `b = 1` blinding half is partitioned into 4 disjoint quadrants (`sub = slot_vars - 2`):
/// quadrants `00`, `01`, `10` supply independent uniform `BinExt` pads `(U_A, U_B, U_C)` hiding
/// `finals`, while quadrant `11` (`W = 0`) hides the [`Blinding::Segment`] claim `m_seg~(rho)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinExtMulZkCo<'a> {
    pub system: &'a BinExtSystem,
    pub seg: SegId,
    digest: [u8; 32],
}

impl<'a> BinExtMulZkCo<'a> {
    pub fn segment_vars(system: &BinExtSystem) -> usize {
        system.zk_segment_vars()
    }

    pub fn new(layout: &Layout, name: &str, system: &'a BinExtSystem) -> Result<Self, BinExtMulError> {
        let seg = layout.id(name).ok_or(BinExtMulError::Segment)?;
        Self::from_seg(layout, seg, system)
    }

    pub fn from_seg(layout: &Layout, seg: SegId, system: &'a BinExtSystem) -> Result<Self, BinExtMulError> {
        system.validate()?;
        if system.slot_vars < MIN_ZK_SLOT_VARS {
            return Err(BinExtMulError::Segment);
        }
        if layout.segments().get(seg.0).is_none_or(|s| s.vars != system.zk_segment_vars()) {
            return Err(BinExtMulError::Segment);
        }
        Ok(Self { system, seg, digest: system.digest() })
    }

    /// Fill the `b = 1` blinding half of `self.seg` inside `table_words` with uniform random `u64` words.
    pub fn fill_blinding(&self, layout: &Layout, table_words: &mut [u64], rng: &mut XofRng) {
        let range = layout.word_range(self.seg);
        let half_words = self.system.num_slots() * SLOT_WORD_STRIDE;
        assert_eq!(range.len(), 2 * half_words);
        let seg_words = &mut table_words[range];
        for slot in &mut seg_words[half_words..] {
            *slot = rng.next_u64();
        }
    }

    /// Write witness slots into `b = 0` (zeroing unused slots and tail words) and randomize `b = 1`.
    pub fn fill(&self, layout: &Layout, slots: &[BinExt], table_words: &mut [u64], rng: &mut XofRng) {
        assert!(slots.len() <= self.system.num_slots());
        let range = layout.word_range(self.seg);
        let half_words = self.system.num_slots() * SLOT_WORD_STRIDE;
        assert_eq!(range.len(), 2 * half_words);
        let seg_words = &mut table_words[range];
        seg_words[..half_words].fill(0);
        for (s, &val) in slots.iter().enumerate() {
            BinExtSystem::write_slot(&mut seg_words[..half_words], s, val);
        }
        for w in &mut seg_words[half_words..] {
            *w = rng.next_u64();
        }
    }

    /// Global 64-bit word index in `table_words` of word `limb in 0..8` of data `slot`.
    pub fn word_index(&self, layout: &Layout, slot: usize, limb: usize) -> usize {
        assert!(slot < self.system.num_slots() && limb < SLOT_WORD_STRIDE);
        layout.word_range(self.seg).start + slot * SLOT_WORD_STRIDE + limb
    }

    /// Global bit position in the spine data half of `bit_in_slot in 0..512` of data `slot`.
    pub fn bit_position(&self, layout: &Layout, slot: usize, bit_in_slot: usize) -> usize {
        assert!(slot < self.system.num_slots() && bit_in_slot < (1 << SLOT_BIT_VARS));
        layout.position(self.seg, (slot << SLOT_BIT_VARS) | bit_in_slot)
    }

    fn outer_vars(&self) -> usize {
        self.system.row_vars() + 1
    }

    fn inner_vars(&self) -> usize {
        self.system.zk_segment_vars()
    }

    fn sub_slot_vars(&self) -> usize {
        self.system.slot_vars - 2
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, BinExtMulError> {
        if self.system.slot_vars < MIN_ZK_SLOT_VARS
            || layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.system.zk_segment_vars())
        {
            return Err(BinExtMulError::Segment);
        }
        t.absorb_digest32(LABEL_ZK, &self.digest);
        t.absorb_word(LABEL_ZK, self.seg.0 as u64);
        Ok(t.challenge_exts(self.system.row_vars()))
    }

    fn check_blinding_points(&self, r_outer: &[BinExt], rho: &[BinExt]) -> Result<(), BinExtMulError> {
        let rv = self.system.row_vars();
        let sv = self.system.slot_vars;
        let sub = self.sub_slot_vars();
        let r_rb = r_outer[rv];
        if r_rb == BinExt::ZERO || r_rb == BinExt::ONE {
            return Err(BinExtMulError::Blinding);
        }
        let rho_slot = &rho[SLOT_BIT_VARS..SLOT_BIT_VARS + sv];
        let rho_b = rho[SLOT_BIT_VARS + sv];
        if rho_b == BinExt::ZERO || rho_slot[sub] == BinExt::ZERO || rho_slot[sub + 1] == BinExt::ZERO {
            return Err(BinExtMulError::Blinding);
        }
        if !eq_spans_gf320(&rho[..SLOT_BIT_VARS + sub]) {
            return Err(BinExtMulError::Blinding);
        }
        Ok(())
    }

    fn build_claim(&self, layout: &Layout, rho: &[BinExt], val: BinExt) -> ZkClaim {
        let mut point = layout.lift(self.seg, rho);
        point.push(BinExt::ZERO);
        let data_vars = SLOT_BIT_VARS + self.system.slot_vars;
        ZkClaim {
            point,
            value: val,
            blind: Blinding::Segment { coord: data_vars, span: 0..data_vars },
        }
    }
}

impl ZkCoProver for BinExtMulZkCo<'_> {
    type Proof = BinExtMulZkProof;
    type Error = BinExtMulError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![3; self.outer_vars()], vec![2; self.inner_vars()]]
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<BinExtMulZkProof>, BinExtMulError> {
        let [outer_mask, inner_mask] = masks else { return Err(BinExtMulError::ProofShape) };
        let tau_i = self.bind(table.layout, t)?;
        let seg_words = &table.data_words[table.layout.word_range(self.seg)];
        let num_slots = self.system.num_slots();
        let half_words = num_slots * SLOT_WORD_STRIDE;
        let data_words = &seg_words[..half_words];
        let blind_words = &seg_words[half_words..2 * half_words];

        let rv = self.system.row_vars();
        let rows_half = 1usize << rv;
        let sub = self.sub_slot_vars();
        let quad_stride = 1usize << sub;
        let outer_size = 1usize << self.outer_vars();

        let eq_tau_i = eq_table(&tau_i);
        let slots: Vec<BinExt> = (0..num_slots).map(|s| BinExtSystem::read_slot(data_words, s)).collect();
        let u_a = BinExtSystem::read_slot(blind_words, 0);
        let u_b = BinExtSystem::read_slot(blind_words, quad_stride);
        let u_c = BinExtSystem::read_slot(blind_words, 2 * quad_stride);

        let mut e_tbl = vec![BinExt::ZERO; outer_size];
        let mut a_tbl = vec![BinExt::ZERO; outer_size];
        let mut b_tbl = vec![BinExt::ZERO; outer_size];
        let mut c_tbl = vec![BinExt::ZERO; outer_size];

        for i in 0..self.system.num_rows() {
            e_tbl[i] = eq_tau_i[i];
            let [va, vb, vc] = self.system.eval_row_slots(i, &slots);
            a_tbl[i] = va;
            b_tbl[i] = vb;
            c_tbl[i] = vc;
        }
        // On `rb = 1`, `e_tbl = 0` and `(A, B, C)` is constant `(U_A, U_B, U_C)` across all `i`,
        // so `sum_i eq(r_i, i) * U == U` unconditionally hides `finals` with zero `r_i` degeneracy!
        for i in 0..rows_half {
            a_tbl[rows_half | i] = u_a;
            b_tbl[rows_half | i] = u_b;
            c_tbl[rows_half | i] = u_c;
        }

        let mut outer_oracle = BinExtOuterOracle { e: e_tbl, a: a_tbl, b: b_tbl, c: c_tbl };
        let outer_deg = vec![3; self.outer_vars()];
        let (outer_proof, r_outer) =
            zk_sumcheck::prove(BinExt::ZERO, &mut outer_oracle, &outer_deg, outer_mask, LABEL_ZK_OUTER, t);
        let finals = [outer_oracle.a[0], outer_oracle.b[0], outer_oracle.c[0]];
        t.absorb_ext(LABEL_ZK_FINALS, &finals);
        let gamma = t.challenge_ext();
        let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
        let tau_tail_slot = t.challenge_exts(self.system.slot_vars);

        let r_i = &r_outer[..rv];
        let r_rb = r_outer[rv];
        let eq_r_i = eq_table(r_i);
        let scale_data = BinExt::ONE ^ r_rb;
        let const_sum = compute_const_sum(self.system, &eq_r_i, scale_data, gamma);
        let g2 = gamma.square();
        let target = finals[0] ^ (gamma * finals[1]) ^ (g2 * finals[2]) ^ const_sum;

        let inner_size = 1usize << self.inner_vars();
        let b1_off = num_slots << SLOT_BIT_VARS;
        let mut w_tbl = vec![BinExt::ZERO; inner_size];
        accumulate_step_weights(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            scale_data,
            gamma,
            &mut w_tbl[..b1_off],
        );

        // Blinding half (`b = 1`): slots `0`, `quad_stride`, `2 * quad_stride` (`b < 320`); quadrant `11` stays 0.
        let off_a = b1_off;
        let off_b = b1_off | (quad_stride << SLOT_BIT_VARS);
        let off_c = b1_off | ((2 * quad_stride) << SLOT_BIT_VARS);
        expand_term_into_slot(&mut w_tbl[off_a..off_a + BINEXT_BITS], 0, r_rb);
        expand_term_into_slot(&mut w_tbl[off_b..off_b + BINEXT_BITS], 0, r_rb * gamma);
        expand_term_into_slot(&mut w_tbl[off_c..off_c + BINEXT_BITS], 0, r_rb * g2);

        let m_tbl: Vec<BinExt> = (0..inner_size)
            .map(|idx| BinExt::from_bit(((seg_words[idx >> 6] >> (idx & 63)) & 1) == 1))
            .collect();
        let mut inner_oracle = BinExtInnerOracle { w: w_tbl, m: m_tbl };
        let inner_deg = vec![2; self.inner_vars()];
        let (inner_proof, rho) =
            zk_sumcheck::prove(target, &mut inner_oracle, &inner_deg, inner_mask, LABEL_ZK_INNER, t);
        let seg_val = inner_oracle.m[0];
        debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho));
        t.absorb_ext(LABEL_ZK_VAL, &[seg_val]);

        self.check_blinding_points(&r_outer, &rho)?;

        let q_outer = MaskQueries { point: r_outer, evals: outer_proof.mask_evals.clone() };
        let q_inner = MaskQueries { point: rho.clone(), evals: inner_proof.mask_evals.clone() };
        let claim = self.build_claim(table.layout, &rho, seg_val);
        Ok((
            BinExtMulZkProof { outer: outer_proof, finals, inner: inner_proof, seg_val },
            vec![claim],
            vec![q_outer, q_inner],
        ))
    }
}

impl ZkCoVerifier for BinExtMulZkCo<'_> {
    type Proof = BinExtMulZkProof;
    type Error = BinExtMulError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![3; self.outer_vars()], vec![2; self.inner_vars()]]
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &BinExtMulZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), BinExtMulError> {
        let tau_i = self.bind(layout, t)?;
        let rv = self.system.row_vars();
        let sv = self.system.slot_vars;
        let sub = self.sub_slot_vars();
        let outer_deg = vec![3; self.outer_vars()];
        let (r_outer, f_outer, q_outer) =
            zk_sumcheck::verify(BinExt::ZERO, &proof.outer, &outer_deg, LABEL_ZK_OUTER, t)
                .ok_or(BinExtMulError::ProofShape)?;
        t.absorb_ext(LABEL_ZK_FINALS, &proof.finals);
        let gamma = t.challenge_ext();
        let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
        let tau_tail_slot = t.challenge_exts(sv);

        let r_i = &r_outer[..rv];
        let r_rb = r_outer[rv];
        let eq_r_i = eq_table(r_i);
        let i_dot = if self.system.num_rows() == (1usize << rv) {
            eq_eval(&tau_i, r_i)
        } else {
            let eq_tau_i = eq_table(&tau_i);
            (0..self.system.num_rows()).fold(BinExt::ZERO, |acc, i| acc ^ (eq_tau_i[i] * eq_r_i[i]))
        };
        let scale_data = BinExt::ONE ^ r_rb;
        let e_eval = scale_data * i_dot;
        let [va, vb, vc] = proof.finals;
        if f_outer != e_eval * ((va * vb) ^ vc) {
            return Err(BinExtMulError::OuterFinal);
        }

        let const_sum = compute_const_sum(self.system, &eq_r_i, scale_data, gamma);
        let g2 = gamma.square();
        let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;

        let inner_deg = vec![2; self.inner_vars()];
        let (rho, f_inner, q_inner) =
            zk_sumcheck::verify(target, &proof.inner, &inner_deg, LABEL_ZK_INNER, t)
                .ok_or(BinExtMulError::ProofShape)?;
        t.absorb_ext(LABEL_ZK_VAL, &[proof.seg_val]);
        self.check_blinding_points(&r_outer, &rho)?;

        let rho_bit = &rho[..SLOT_BIT_VARS];
        let rho_slot = &rho[SLOT_BIT_VARS..SLOT_BIT_VARS + sv];
        let rho_b = rho[SLOT_BIT_VARS + sv];

        let w_data = eval_step_weight(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            rho_bit,
            rho_slot,
            scale_data,
            gamma,
        );

        let pad_slot = rho_slot[..sub].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let eq_quad = eq_table(&rho_slot[sub..sv]);
        let quad_factor = eq_quad[0] ^ (gamma * eq_quad[1]) ^ (g2 * eq_quad[2]);
        let w_blind = r_rb * pad_slot * quad_factor * tilde_beta_frob(0, rho_bit);

        let w_rho = ((BinExt::ONE ^ rho_b) * w_data) ^ (rho_b * w_blind);
        if f_inner != w_rho * proof.seg_val {
            return Err(BinExtMulError::InnerFinal);
        }

        let claim = self.build_claim(layout, &rho, proof.seg_val);
        Ok((vec![claim], vec![q_outer, q_inner]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use crate::wiring::WordWiring;
    use crate::zk::{ZkSlabProver, ZkSlabVerifier};
    use dsig_binfield::BinTarget;
    use dsig_binfield::zk_ligero::BinZkProfile;
    use std::time::Instant;

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    fn brute_pow2(mut x: BinExt, frob: usize) -> BinExt {
        for _ in 0..frob {
            x = x.square();
        }
        x
    }

    /// Build a rich non-trivial `GF(2^320)` constraint system exercising Frobenius automorphisms
    /// (`f = 1, 2, 7, 63, 64, 65, 192, 319`), constants, multi-term affine combinations, and
    /// `push_linear_eq` assertions over `16` slots (`slot_vars = 4`).
    fn sample_system_and_slots(rng: &mut XofRng) -> (BinExtSystem, Vec<BinExt>) {
        let mut sys = BinExtSystem::new(4); // 16 slots
        let mut s = vec![BinExt::ZERO; sys.num_slots()];
        for slot in s.iter_mut().take(6) {
            *slot = rand_ext(rng);
        }
        let c0 = rand_ext(rng);
        let c1 = rand_ext(rng);
        let c2 = rand_ext(rng);

        // Row 0: `(s0 + c0) * (s1^{2^1} + s2^{2^64}) = s6`
        let a0 = BinExtLin::slot(0).with_const(c0);
        let b0 = BinExtLin::slot_frob(1, 1).with_term(2, 64);
        s[6] = a0.eval_slots(&s) * b0.eval_slots(&s);
        sys.push_mul_eq(a0, b0, BinExtLin::slot(6));

        // Row 1: Frobenius tower conjugate step `s0^{2^64} * s0^{2^128} = s7`
        s[7] = apply_frob(s[0], 64) * apply_frob(s[0], 128);
        sys.push_mul_eq(BinExtLin::slot_frob(0, 64), BinExtLin::slot_frob(0, 128), BinExtLin::slot(7));

        // Row 2: `(s7 * s0^{2^192}) ^ c1 = s8`
        s[8] = (s[7] * apply_frob(s[0], 192)) ^ c1;
        sys.push_mul_eq(BinExtLin::slot(7), BinExtLin::slot_frob(0, 192), BinExtLin::slot(8).with_const(c1));

        // Row 3: Cross-boundary Frobenius shifts `f = 7, 63, 65, 319` + 4-term linear combination.
        let a3 = BinExtLin::slot_frob(3, 7).with_term(4, 63).with_term(5, 65).with_const(c2);
        let b3 = BinExtLin::slot_frob(2, 319).with_slot(8);
        s[9] = a3.eval_slots(&s) * b3.eval_slots(&s) ^ apply_frob(s[1], 13);
        let c3 = BinExtLin::slot(9).with_term(1, 13);
        sys.push_mul_eq(a3, b3, c3);

        // Row 4: Squaring relation via multiplication vs Frobenius `s3 * s3 ^ s3^{2^1} == 0` (zero extra witness slot!).
        sys.push_mul_eq(BinExtLin::slot(3), BinExtLin::slot(3), BinExtLin::slot_frob(3, 1));

        // Row 5: Pure linear equation `s10 == s6 ^ s8^{2^5} ^ s9^{2^200} ^ c0 ^ c2`.
        s[10] = s[6] ^ apply_frob(s[8], 5) ^ apply_frob(s[9], 200) ^ c0 ^ c2;
        sys.push_linear_eq(
            BinExtLin::slot(10)
                .with_slot(6)
                .with_term(8, 5)
                .with_term(9, 200)
                .with_const(c0 ^ c2),
        );

        // Row 6: Duplicate-term cancellation check (`with_term(4, 9)` twice cancels cleanly).
        let a6 = BinExtLin::slot(4).with_term(4, 9).with_term(4, 9).with_slot(5);
        s[11] = (s[4] ^ s[5]) * s[10];
        sys.push_mul_eq(a6, BinExtLin::slot(10), BinExtLin::slot(11));

        // Row 7: coefficients on both factors, `(k1 s0^{2^5} + s1) * (k2 s2) = s12`.
        let (k1, k2, k3, k4) = (rand_ext(rng), rand_ext(rng), rand_ext(rng), rand_ext(rng));
        let a7 = BinExtLin::zero().with_scaled_term(0, 5, k1).with_slot(1);
        let b7 = BinExtLin::zero().with_scaled_term(2, 0, k2);
        s[12] = a7.eval_slots(&s) * b7.eval_slots(&s);
        sys.push_mul_eq(a7, b7, BinExtLin::slot(12));

        // Row 8: a linear row with coefficients, `s13 == k3 s3 + k4 s4^{2^70}`.
        s[13] = k3 * s[3] ^ k4 * apply_frob(s[4], 70);
        sys.push_linear_eq(BinExtLin::slot(13).with_scaled_term(3, 0, k3).with_scaled_term(4, 70, k4));

        (sys, s)
    }

    #[test]
    fn frobenius_and_rank1_tilde_beta_frob_match_bruteforce() {
        let mut rng = XofRng::from_seed([0x42; 32]);
        let x = rand_ext(&mut rng);
        for f in 0..=BINEXT_BITS {
            assert_eq!(apply_frob(x, f as u16), brute_pow2(x, f), "apply_frob mismatch at f={f}");
        }
        assert_eq!(apply_frob(x, 320), x, "x^(2^320) == x in GF(2^320)");

        // Exhaustively check all 320 Frobenius shifts against brute-force 512-bit hypercube sum at random rho,
        // plus random (f, rho) pairs and boolean corner points.
        let rho_main: Vec<BinExt> = (0..SLOT_BIT_VARS).map(|_| rand_ext(&mut rng)).collect();
        let eq_main = eq_table(&rho_main);
        for f in 0..BINEXT_BITS {
            let mut brute = BinExt::ZERO;
            for b in 0..BINEXT_BITS {
                brute ^= eq_main[b] * brute_pow2(BinExt::basis(b), f);
            }
            assert_eq!(tilde_beta_frob(f as u16, &rho_main), brute, "tilde_beta_frob mismatch at f={f}");
        }

        for trial in 0..32 {
            let f = (rng.next_u64() as usize) % BINEXT_BITS;
            let rho: Vec<BinExt> = if trial < 4 {
                (0..SLOT_BIT_VARS).map(|u| BinExt::from_bit(((trial + u) & 1) == 1)).collect()
            } else {
                (0..SLOT_BIT_VARS).map(|_| rand_ext(&mut rng)).collect()
            };
            let mut brute = BinExt::ZERO;
            for b in 0..BINEXT_BITS {
                brute ^= eq_at_index(&rho, b) * apply_frob(BinExt::basis(b), f as u16);
            }
            assert_eq!(tilde_beta_frob(f as u16, &rho), brute, "random trial={trial} f={f}");
        }

        // Micro-benchmark 10,000 evaluations of `tilde_beta_frob`.
        let iters = 10_000usize;
        let t0 = Instant::now();
        let mut sink = BinExt::ZERO;
        for i in 0..iters {
            sink ^= tilde_beta_frob((i % BINEXT_BITS) as u16, &rho_main);
        }
        let elapsed = t0.elapsed();
        assert_ne!(sink, BinExt([GF2_64(0xdead); 5]));
        eprintln!(
            "[bench] tilde_beta_frob: {:.1} ns/call ({iters} calls in {:?})",
            elapsed.as_nanos() as f64 / iters as f64,
            elapsed
        );
    }

    #[test]
    fn bxpr_codec_roundtrip_and_strict_validation() {
        let mut rng = XofRng::from_seed([0x19; 32]);
        let (mut sys, slots) = sample_system_and_slots(&mut rng);
        sys.pad_to_power_of_two();
        assert_eq!(sys.num_rows(), 16);
        assert_eq!(sys.row_vars(), 4);

        let mut seg_words = vec![0u64; sys.num_slots() * SLOT_WORD_STRIDE];
        for (idx, &v) in slots.iter().enumerate() {
            BinExtSystem::write_slot(&mut seg_words, idx, v);
        }
        assert_eq!(sys.check_witness(&seg_words), Ok(()));

        // Corrupt row 2 output -> returns Err(2).
        let mut bad_row = seg_words.clone();
        bad_row[8 * SLOT_WORD_STRIDE] ^= 1;
        assert_eq!(sys.check_witness(&bad_row), Err(2));

        // Corrupt tail word 6 of slot 3 -> returns Err(num_rows + 3).
        let mut bad_tail = seg_words;
        bad_tail[3 * SLOT_WORD_STRIDE + 6] = 1 << 41;
        assert_eq!(sys.check_witness(&bad_tail), Err(sys.num_rows() + 3));

        let raw = sys.to_bytes();
        assert_eq!(&raw[0..4], b"BXPR");
        let dec = BinExtSystem::from_bytes(&raw).expect("valid BXPR v2");
        assert_eq!(dec, sys);

        // Reject truncated, trailing, bad magic, bad version, frob >= 320, slot >= num_slots, bad row_offs.
        assert!(BinExtSystem::from_bytes(&raw[..raw.len() - 1]).is_none());
        assert!(BinExtSystem::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());
        let mut bad_magic = raw.clone();
        bad_magic[0] ^= 0xFF;
        assert!(BinExtSystem::from_bytes(&bad_magic).is_none());
        let mut bad_ver = raw.clone();
        bad_ver[4] = 1;
        assert!(BinExtSystem::from_bytes(&bad_ver).is_none());
        let mut bad_frob = raw.clone();
        let last_frob = bad_frob.len() - BIN_EXT_BYTES - 2;
        bad_frob[last_frob..last_frob + 2].copy_from_slice(&320u16.to_le_bytes());
        assert!(BinExtSystem::from_bytes(&bad_frob).is_none());
        let mut bad_slot = raw.clone();
        let last_slot = bad_slot.len() - BXPR_TERM_BYTES;
        bad_slot[last_slot..last_slot + 4].copy_from_slice(&(sys.num_slots() as u32).to_le_bytes());
        assert!(BinExtSystem::from_bytes(&bad_slot).is_none());
        let mut bad_offs = raw;
        bad_offs[20..24].copy_from_slice(&1u32.to_le_bytes()); // row_offs[0] != 0
        assert!(BinExtSystem::from_bytes(&bad_offs).is_none());
    }

    /// Prove and verify `sys` on `slots` with [`BinExtMulCo`].
    fn prove_verify_system(sys: &BinExtSystem, slots: &[BinExt]) -> Result<(), SlabError<BinExtMulError>> {
        let mut rng = XofRng::from_seed([0x5c; 32]);
        let layout = Layout::new(&[("bx", BinExtMulCo::segment_vars(sys))]).unwrap();
        let co = BinExtMulCo::new(&layout, "bx", sys).unwrap();
        let bx_range = layout.word_range(co.seg);
        let mut words = vec![0u64; layout.words()];
        for (idx, &v) in slots.iter().enumerate() {
            BinExtSystem::write_slot(&mut words[bx_range.clone()], idx, v);
        }
        let mut tp = BinTranscript::new(b"test-binext-coef");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Classical128, b"bx", &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"test-binext-coef");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"bx", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv)?;
        sv.finish(&opening, &mut tv).expect("the opening of an honest commitment verifies");
        Ok(())
    }

    /// A product by a constant is a coefficient: `s1 = k s0` and `s3 = s0 * k' s2` take no row of
    /// their own for the constants. A witness that drops a coefficient (`s1 = s0`) is refused; with
    /// the coefficients replaced by `1` on both sides (the check removed) the same witness proves.
    #[test]
    fn coefficients_cost_no_row_and_are_load_bearing() {
        let mut rng = XofRng::from_seed([0x3e; 32]);
        let (k, k2) = (rand_ext(&mut rng), rand_ext(&mut rng));
        let x = rand_ext(&mut rng);
        let y = rand_ext(&mut rng);
        let mut sys = BinExtSystem::new(2);
        sys.push_linear_eq(BinExtLin::slot(1).with_scaled_term(0, 0, k));
        sys.push_mul_eq(BinExtLin::slot(0), BinExtLin::zero().with_scaled_term(2, 0, k2), BinExtLin::slot(3));
        assert_eq!(sys.num_rows(), 2);
        sys.pad_to_power_of_two();
        let honest = [x, k * x, y, x * (k2 * y)];
        assert_eq!(prove_verify_system(&sys, &honest), Ok(()));

        let dropped = [x, x, y, x * y];
        assert_eq!(prove_verify_system(&sys, &dropped), Err(SlabError::Coprocessor(BinExtMulError::OuterFinal)));

        let mut no_coef = sys.clone();
        for t in &mut no_coef.terms {
            t.coef = BinExt::ONE;
        }
        assert_eq!(prove_verify_system(&no_coef, &dropped), Ok(()), "with the coefficients ignored, the lie proves");
    }

    #[test]
    fn binext_mul_co_frobenius_word_wiring_and_forgery_rejections() {
        let mut rng = XofRng::from_seed([0x27; 32]);
        let (mut sys, slots) = sample_system_and_slots(&mut rng);
        sys.pad_to_power_of_two();

        let layout = Layout::new(&[("bx", BinExtMulCo::segment_vars(&sys)), ("io", 9)]).unwrap();
        let co = BinExtMulCo::new(&layout, "bx", &sys).unwrap();
        let bx_range = layout.word_range(co.seg);
        let io_range = layout.word_range(layout.id("io").unwrap());

        let mut words = vec![0u64; layout.words()];
        for (idx, &v) in slots.iter().enumerate() {
            BinExtSystem::write_slot(&mut words[bx_range.clone()], idx, v);
        }
        assert_eq!(sys.check_witness(&words[bx_range.clone()]), Ok(()));

        // Also wire public slot 0 limbs into `io` via `WordWiring`!
        for k in 0..5 {
            words[io_range.start + k] = words[co.word_index(&layout, 0, k)];
        }
        let mut ww = WordWiring::new();
        ww.equal_word_run(co.word_index(&layout, 0, 0), io_range.start, 5);
        ww.fix_word(co.word_index(&layout, 0, 5), 0);

        let t_prove = Instant::now();
        let mut tp = BinTranscript::new(b"test-binext-mul");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"bx", &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let ww_proof = sp.run(&ww, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let prove_elapsed = t_prove.elapsed();

        let raw = proof.to_bytes();
        let dec = BinExtMulProof::from_bytes(&raw).expect("valid BinExtMulProof");
        assert_eq!(dec, proof);
        assert!(BinExtMulProof::from_bytes(&raw[..raw.len() - 1]).is_none());
        assert!(BinExtMulProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

        let t_ver = Instant::now();
        let mut tv = BinTranscript::new(b"test-binext-mul");
        let mut sv =
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"bx", &mut tv).unwrap();
        sv.run(&co, &dec, &mut tv).unwrap();
        sv.run(&ww, &ww_proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();
        eprintln!("[bench] BinExtMulCo + WordWiring spine: prove={prove_elapsed:?}, verify={:?}", t_ver.elapsed());

        // 1. Wrong product bit in slot 6 -> `OuterFinal` rejection!
        let mut bad_prod = words.clone();
        let p_prod = co.bit_position(&layout, 6, 137);
        bad_prod[p_prod / 64] ^= 1u64 << (p_prod % 64);
        let mut tp1 = BinTranscript::new(b"bad-prod");
        let mut sp1 = SlabProver::commit(layout.clone(), bad_prod, BinTarget::Classical128, b"bx", &mut tp1).unwrap();
        let pr1 = sp1.run(&co, &mut rng, &mut tp1).unwrap();
        let op1 = sp1.open(&mut tp1).unwrap();
        let mut tv1 = BinTranscript::new(b"bad-prod");
        let mut sv1 =
            SlabVerifier::new(layout.clone(), &op1.commitment, BinTarget::Classical128, b"bx", &mut tv1).unwrap();
        assert_eq!(sv1.run(&co, &pr1, &mut tv1), Err(SlabError::Coprocessor(BinExtMulError::OuterFinal)));

        // 2. Wrong Frobenius input slot 2 (used under frob=64 and frob=319) -> `OuterFinal` rejection!
        let mut bad_frob = words.clone();
        let p_frob = co.bit_position(&layout, 2, 299);
        bad_frob[p_frob / 64] ^= 1u64 << (p_frob % 64);
        let mut tp2 = BinTranscript::new(b"bad-frob");
        let mut sp2 = SlabProver::commit(layout.clone(), bad_frob, BinTarget::Classical128, b"bx", &mut tp2).unwrap();
        let pr2 = sp2.run(&co, &mut rng, &mut tp2).unwrap();
        let op2 = sp2.open(&mut tp2).unwrap();
        let mut tv2 = BinTranscript::new(b"bad-frob");
        let mut sv2 =
            SlabVerifier::new(layout.clone(), &op2.commitment, BinTarget::Classical128, b"bx", &mut tv2).unwrap();
        assert_eq!(sv2.run(&co, &pr2, &mut tv2), Err(SlabError::Coprocessor(BinExtMulError::OuterFinal)));

        // 3. Nonzero high tail bit in `320..511` (`words 5, 6, 7`) -> `InnerFinal` rejection!
        for tail_bit in [320usize, 413, 511] {
            let mut bad_tail = words.clone();
            let p_tail = co.bit_position(&layout, 11, tail_bit);
            bad_tail[p_tail / 64] ^= 1u64 << (p_tail % 64);
            let mut tp3 = BinTranscript::new(b"bad-tail");
            let mut sp3 =
                SlabProver::commit(layout.clone(), bad_tail, BinTarget::Classical128, b"bx", &mut tp3).unwrap();
            let pr3 = sp3.run(&co, &mut rng, &mut tp3).unwrap();
            let op3 = sp3.open(&mut tp3).unwrap();
            let mut tv3 = BinTranscript::new(b"bad-tail");
            let mut sv3 =
                SlabVerifier::new(layout.clone(), &op3.commitment, BinTarget::Classical128, b"bx", &mut tv3).unwrap();
            assert_eq!(
                sv3.run(&co, &pr3, &mut tv3),
                Err(SlabError::Coprocessor(BinExtMulError::InnerFinal)),
                "tail bit {tail_bit} must fail InnerFinal"
            );
        }
    }

    #[test]
    fn simd_binext_mul_co_lanes_2_8_64_256_rank1_collapse_and_forgery() {
        let mut rng = XofRng::from_seed([0x63; 32]);
        // Compact 4-slot Frobenius multiplication + linear system (`slot_vars = 2`, 16 padded rows).
        let c_pub = rand_ext(&mut rng);
        let mut sys = BinExtSystem::new(2);
        sys.push_mul_eq(BinExtLin::slot(0), BinExtLin::slot_frob(1, 64), BinExtLin::slot(2));
        sys.push_mul_eq(
            BinExtLin::slot_frob(2, 3).with_const(c_pub),
            BinExtLin::slot_frob(0, 129),
            BinExtLin::slot(3),
        );
        sys.push_linear_eq(BinExtLin::slot(2).with_slot(2)); // 0 == 0 sanity row
        sys.pad_to_power_of_two();

        let expected_inner_rounds = SLOT_BIT_VARS + sys.slot_vars;
        // Lanes that are exactly the block, and lanes twice the block with the slots in the upper
        // half and random words in the lower half (a `sem_vm` region lane's layout).
        for (lane_vars, extra) in [(1usize, 0usize), (3, 1), (6, 0), (8, 1)] {
            let num_lanes = 1usize << lane_vars;
            let lane_bit_vars = SLOT_BIT_VARS + sys.slot_vars + extra;
            let layout = Layout::new(&[("simd_bx", lane_bit_vars + lane_vars)]).unwrap();
            let co = if extra == 0 {
                SimdBinExtMulCo::new(&layout, "simd_bx", &sys, lane_vars).unwrap()
            } else {
                SimdBinExtMulCo::from_seg(&layout, layout.id("simd_bx").unwrap(), &sys, lane_vars, lane_bit_vars, 1).unwrap()
            };
            let seg_range = layout.word_range(co.seg);
            let mut words = vec![0u64; layout.words()];
            for w in &mut words[seg_range.clone()] {
                *w = rng.next_u64();
            }

            for lane in 0..num_lanes {
                let x0 = rand_ext(&mut rng);
                let x1 = rand_ext(&mut rng);
                let x2 = x0 * apply_frob(x1, 64);
                let x3 = (apply_frob(x2, 3) ^ c_pub) * apply_frob(x0, 129);
                let blk = seg_range.start + co.lane_slot_word(lane, 0, 0);
                for (s, val) in [x0, x1, x2, x3].into_iter().enumerate() {
                    BinExtSystem::write_slot(&mut words[blk..], s, val);
                    assert_eq!(BinExtSystem::read_slot(&words[blk..], s), val);
                }
                assert_eq!(sys.check_witness(&words[blk..]), Ok(()));
            }

            let t0 = Instant::now();
            let mut tp = BinTranscript::new(b"test-simd-bx");
            let mut sp =
                SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"sbx", &mut tp).unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();
            let dt_prove = t0.elapsed();

            // Rank-1 collapse: inner sumcheck round count is ALWAYS `9 + slot_vars`, independent of `B`!
            assert_eq!(proof.inner.len(), expected_inner_rounds);
            assert_eq!(proof.outer.len(), sys.row_vars() + lane_vars);

            let raw = proof.to_bytes();
            let dec = SimdBinExtMulProof::from_bytes(&raw).expect("valid SimdBinExtMulProof");
            assert_eq!(dec, proof);
            assert!(SimdBinExtMulProof::from_bytes(&raw[..raw.len() - 1]).is_none());
            assert!(SimdBinExtMulProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

            let t_v = Instant::now();
            let mut tv = BinTranscript::new(b"test-simd-bx");
            let mut sv =
                SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"sbx", &mut tv)
                    .unwrap();
            sv.run(&co, &dec, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();
            eprintln!(
                "[bench] SimdBinExtMulCo B={num_lanes} (lane_vars={lane_vars}): prove={dt_prove:?}, verify={:?}",
                t_v.elapsed()
            );

            // Per-lane product bit tamper in the last lane -> `OuterFinal` rejection!
            let mut bad_lane = words.clone();
            let p_bad = co.bit_position(&layout, num_lanes - 1, 3, 211);
            bad_lane[p_bad / 64] ^= 1u64 << (p_bad % 64);
            let mut tp_bad = BinTranscript::new(b"test-simd-bx-bad");
            let mut sp_bad =
                SlabProver::commit(layout.clone(), bad_lane, BinTarget::Classical128, b"sbx", &mut tp_bad).unwrap();
            let bad_proof = sp_bad.run(&co, &mut rng, &mut tp_bad).unwrap();
            let bad_open = sp_bad.open(&mut tp_bad).unwrap();
            let mut tv_bad = BinTranscript::new(b"test-simd-bx-bad");
            let mut sv_bad =
                SlabVerifier::new(layout.clone(), &bad_open.commitment, BinTarget::Classical128, b"sbx", &mut tv_bad)
                    .unwrap();
            assert_eq!(
                sv_bad.run(&co, &bad_proof, &mut tv_bad),
                Err(SlabError::Coprocessor(BinExtMulError::OuterFinal))
            );

            // Per-lane tail bit tamper (`bit 385`) in lane `num_lanes / 2` -> `InnerFinal` rejection!
            let mut bad_tail = words;
            let p_tail = co.bit_position(&layout, num_lanes / 2, 1, 385);
            bad_tail[p_tail / 64] ^= 1u64 << (p_tail % 64);
            let mut tp_tail = BinTranscript::new(b"test-simd-bx-tail");
            let mut sp_tail =
                SlabProver::commit(layout.clone(), bad_tail, BinTarget::Classical128, b"sbx", &mut tp_tail).unwrap();
            let tail_proof = sp_tail.run(&co, &mut rng, &mut tp_tail).unwrap();
            let tail_open = sp_tail.open(&mut tp_tail).unwrap();
            let mut tv_tail = BinTranscript::new(b"test-simd-bx-tail");
            let mut sv_tail = SlabVerifier::new(
                layout,
                &tail_open.commitment,
                BinTarget::Classical128,
                b"sbx",
                &mut tv_tail,
            )
            .unwrap();
            assert_eq!(
                sv_tail.run(&co, &tail_proof, &mut tv_tail),
                Err(SlabError::Coprocessor(BinExtMulError::InnerFinal))
            );
        }
    }

    #[test]
    fn binext_mul_zk_co_everyday80_standard128_and_forgery_rejection() {
        let mut rng = XofRng::from_seed([0x88; 32]);
        let (mut sys, slots) = sample_system_and_slots(&mut rng);
        sys.pad_to_power_of_two();

        let layout = Layout::new(&[("bx_zk", BinExtMulZkCo::segment_vars(&sys))]).unwrap();
        let co = BinExtMulZkCo::new(&layout, "bx_zk", &sys).unwrap();
        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];

        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let mut data = vec![0u64; layout.words()];
            co.fill(&layout, &slots, &mut data, &mut rng);

            let t0 = Instant::now();
            let mut tp = BinTranscript::new(b"test-binext-mul-zk");
            let mut sp =
                ZkSlabProver::commit_with_profile(layout.clone(), &data, &shapes, b"zk-bx", profile, &mut rng, &mut tp)
                    .unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();
            let dt_prove = t0.elapsed();

            let raw = proof.to_bytes();
            let dec = BinExtMulZkProof::from_bytes(&raw).expect("valid BinExtMulZkProof");
            assert_eq!(dec, proof);
            assert!(BinExtMulZkProof::from_bytes(&raw[..raw.len() - 1]).is_none());
            assert!(BinExtMulZkProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

            let t_v = Instant::now();
            let mut tv = BinTranscript::new(b"test-binext-mul-zk");
            let mut sv =
                ZkSlabVerifier::new_with_profile(layout.clone(), &shapes, &opening, b"zk-bx", profile, &mut tv)
                    .unwrap();
            sv.run(&co, &dec, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();
            eprintln!(
                "[bench] BinExtMulZkCo ({profile:?}): prove={dt_prove:?}, verify={:?}, co_proof={}B",
                t_v.elapsed(),
                raw.len()
            );
        }

        // Forgery 1: flip a witness product bit in `b = 0` -> rejected (`OuterFinal`).
        let mut bad_prod = vec![0u64; layout.words()];
        co.fill(&layout, &slots, &mut bad_prod, &mut rng);
        let p_prod = co.bit_position(&layout, 9, 44);
        bad_prod[p_prod / 64] ^= 1u64 << (p_prod % 64);
        let mut tp_bad = BinTranscript::new(b"test-zk-bad-prod");
        let mut sp_bad =
            ZkSlabProver::commit(layout.clone(), &bad_prod, &shapes, b"zk-bx", &mut rng, &mut tp_bad).unwrap();
        let pr_bad = sp_bad.run(&co, &mut rng, &mut tp_bad).unwrap();
        let op_bad = sp_bad.open(&mut tp_bad).unwrap();
        let mut tv_bad = BinTranscript::new(b"test-zk-bad-prod");
        let mut sv_bad = ZkSlabVerifier::new(layout.clone(), &shapes, &op_bad, b"zk-bx", &mut tv_bad).unwrap();
        assert_eq!(sv_bad.run(&co, &pr_bad, &mut tv_bad), Err(crate::zk::ZkSlabError::Coprocessor(BinExtMulError::OuterFinal)));

        // Forgery 2: flip a tail bit `320..511` in `b = 0` -> rejected (`InnerFinal`).
        let mut bad_tail = vec![0u64; layout.words()];
        co.fill(&layout, &slots, &mut bad_tail, &mut rng);
        let p_tail = co.bit_position(&layout, 4, 450);
        bad_tail[p_tail / 64] ^= 1u64 << (p_tail % 64);
        let mut tp_tail = BinTranscript::new(b"test-zk-bad-tail");
        let mut sp_tail =
            ZkSlabProver::commit(layout.clone(), &bad_tail, &shapes, b"zk-bx", &mut rng, &mut tp_tail).unwrap();
        let pr_tail = sp_tail.run(&co, &mut rng, &mut tp_tail).unwrap();
        let op_tail = sp_tail.open(&mut tp_tail).unwrap();
        let mut tv_tail = BinTranscript::new(b"test-zk-bad-tail");
        let mut sv_tail = ZkSlabVerifier::new(layout, &shapes, &op_tail, b"zk-bx", &mut tv_tail).unwrap();
        assert_eq!(sv_tail.run(&co, &pr_tail, &mut tv_tail), Err(crate::zk::ZkSlabError::Coprocessor(BinExtMulError::InnerFinal)));
    }

    #[test]
    fn sparse_high_slot_vars_eval_step_weight_zero_oom_and_exact() {
        let mut rng = XofRng::from_seed([0x99; 32]);
        let slot_vars = 28usize; // Dense `eq_table` would allocate 2^28 * 40 B = 10.7 GB!
        let mut sys = BinExtSystem::new(slot_vars);
        let max_slot = (1u32 << slot_vars) - 1;
        sys.push_mul_eq(
            BinExtLin::slot_frob(0, 0).with_term(13, 63),
            BinExtLin::slot_frob(1 << 20, 64).with_term(max_slot, 193),
            BinExtLin::slot_frob(max_slot - 7, 319).with_term(13, 1),
        );
        sys.push_linear_eq(BinExtLin::slot_frob(max_slot, 128).with_term(0, 255));
        assert!(sys.validate().is_ok());

        let rv = sys.row_vars();
        let r_i: Vec<BinExt> = (0..rv).map(|_| rand_ext(&mut rng)).collect();
        let eq_r_i = eq_table(&r_i);
        let tau_tail_bit: Vec<BinExt> = (0..SLOT_BIT_VARS).map(|_| rand_ext(&mut rng)).collect();
        let tau_tail_slot: Vec<BinExt> = (0..slot_vars).map(|_| rand_ext(&mut rng)).collect();
        let rho_bit: Vec<BinExt> = (0..SLOT_BIT_VARS).map(|_| rand_ext(&mut rng)).collect();
        let rho_slot: Vec<BinExt> = (0..slot_vars).map(|_| rand_ext(&mut rng)).collect();
        let scale_data = rand_ext(&mut rng);
        let gamma = rand_ext(&mut rng);

        let t0 = Instant::now();
        let got = eval_step_weight(
            &sys,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            &rho_bit,
            &rho_slot,
            scale_data,
            gamma,
        );
        let dt = t0.elapsed();

        // Independent direct algebraic reference using `eq_at_index` and `tilde_beta_frob`.
        let g2 = gamma.square();
        let g3 = g2 * gamma;
        let mut want = BinExt::ZERO;
        for i in 0..sys.num_rows() {
            let ei = scale_data * eq_r_i[i];
            for (side, c) in [ei, ei * gamma, ei * g2].into_iter().enumerate() {
                for &term in sys.row_terms(i, side) {
                    want ^= c * term.coef * eq_at_index(&rho_slot, term.slot as usize) * tilde_beta_frob(term.frob, &rho_bit);
                }
            }
        }
        let low6_dot = (0..6).fold(BinExt::ONE, |acc, u| acc * (BinExt::ONE ^ tau_tail_bit[u] ^ rho_bit[u]));
        let eq_tau_k = eq3_array(&tau_tail_bit[6..9]);
        let eq_rho_k = eq3_array(&rho_bit[6..9]);
        let high3_dot = (eq_tau_k[5] * eq_rho_k[5]) ^ (eq_tau_k[6] * eq_rho_k[6]) ^ (eq_tau_k[7] * eq_rho_k[7]);
        want ^= scale_data * g3 * eq_eval(&tau_tail_slot, &rho_slot) * low6_dot * high3_dot;

        assert_eq!(got, want);
        assert!(dt.as_millis() < 50, "sparse slot_vars=28 eval_step_weight took {dt:?}");

        // Also verify dense vs sparse path agreement at `slot_vars = 6`.
        let mut dense_sys = BinExtSystem::new(6);
        for s in 0..32u32 {
            dense_sys.push_mul_eq(
                BinExtLin::slot_frob(s, (s as u16 * 7) % 320),
                BinExtLin::slot_frob(s + 32, (s as u16 * 13 + 5) % 320),
                BinExtLin::slot_frob((s * 3) & 63, (s as u16 * 19 + 1) % 320),
            );
        }
        assert!(dense_sys.terms.len() >= (1usize << 6) / 2);
        let r_d: Vec<BinExt> = (0..dense_sys.row_vars()).map(|_| rand_ext(&mut rng)).collect();
        let eq_rd = eq_table(&r_d);
        let tt_s6: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
        let rh_s6: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
        let got_dense = eval_step_weight(&dense_sys, &eq_rd, &tau_tail_bit, &tt_s6, &rho_bit, &rh_s6, scale_data, gamma);
        let eq_s6 = eq_table(&rh_s6);
        let mut want_dense = BinExt::ZERO;
        for i in 0..dense_sys.num_rows() {
            let ei = scale_data * eq_rd[i];
            for (side, c) in [ei, ei * gamma, ei * g2].into_iter().enumerate() {
                for &term in dense_sys.row_terms(i, side) {
                    want_dense ^= c * term.coef * eq_s6[term.slot as usize] * tilde_beta_frob(term.frob, &rho_bit);
                }
            }
        }
        want_dense ^= scale_data * g3 * eq_eval(&tt_s6, &rh_s6) * low6_dot * high3_dot;
        assert_eq!(got_dense, want_dense);
    }
}

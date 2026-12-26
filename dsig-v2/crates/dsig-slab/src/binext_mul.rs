//! `GF(2^320)` extension-field multiplication and zero-gate Frobenius coprocessors
//! ([`BinExtMulCo`] and [`SimdBinExtMulCo`], transparent and hiding via [`crate::hidden::Coprocessor`])
//! over a flat CSR [`BinExtSystem`].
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
//!
//! [`SimdBinExtMulCo`] runs over either challenge field `E`. A slot is then the element
//! `sum_l c_l Y^l` of `E` for its five limbs `c_l` ([`limbs_in`]), `Y` the generator of `E` over
//! `GF(2^64)`: over `GF(2^320)` the element it holds, over `GF(2^192)` a linear map from its 320 bits
//! (`Y^3 = Y + 1`), and `A * B + C = 0` is an equation of `E`. A system with a Frobenius term or a
//! coefficient outside `GF(2^64)` has a meaning over `GF(2^320)` only ([`BinExtSystem::check_field`]).

use std::sync::OnceLock;

use dsig_binfield::ext::{
    dot, fold_slice, mul_add_slice, pair_products_c02, scale_slice, weighted_diff_products,
    weighted_zerocheck_t0_tinf,
};
use dsig_binfield::poly::{
    StreamingEq, WordBitMap, eq_at_index, eq_eval, eq_table, fold, transpose64,
};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, ChallengeField, GF2_64};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::encode_round_evals;

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{Reader, Writer};

/// Eight 64-bit words (`512` bits) per slot: words `0..5` hold `BinExt` (`320` bits), words `5..8` are zero.
pub const SLOT_WORD_STRIDE: usize = 8;
/// Log2 of bits per slot (`2^9 = 512` bits).
pub const SLOT_BIT_VARS: usize = 9;

const BINEXT_BITS: usize = 320;
const MIN_ROW_VARS: usize = 4;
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

// ------------------------------------------------------------------------------------------------
// Frobenius algebra & rank-1 basis evaluation
// ------------------------------------------------------------------------------------------------

struct FrobTables {
    /// `x_frob[t] = X^{2^t}` in `GF(2^64)` for `t in 0..64` (since `X^{2^64} = X`).
    x_frob: [GF2_64; 64],
    /// `x_pow_frob[t][j] = (X^{2^t})^j` in `GF(2^64)` for `t in 0..64`, `j in 0..64`.
    x_pow_frob: Box<[[GF2_64; 64]; 64]>,
}

fn frob_tables() -> &'static FrobTables {
    static TAB: OnceLock<FrobTables> = OnceLock::new();
    TAB.get_or_init(|| {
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

        FrobTables { x_frob, x_pow_frob }
    })
}

/// `(Y^{2^f})^k` in `E` for `k in 0..5`: `Y` lies in `GF(2^WORDS)`, so `f` counts modulo `WORDS`.
#[inline]
fn y_pows<E: ChallengeField>(f: usize) -> [E; 5] {
    let mut y = E::Y;
    for _ in 0..f % E::WORDS {
        y = y.square();
    }
    let y2 = y.square();
    [E::ONE, y, y2, y2 * y, y2.square()]
}

/// The element `sum_l c_l Y^l` of `E` of a slot's five limbs: over `GF(2^320)` the limbs themselves,
/// over a smaller field their reduction.
#[inline(always)]
pub fn limbs_in<E: ChallengeField>(c: &[GF2_64; 5]) -> E {
    if E::WORDS == c.len() {
        return E::from_words(c);
    }
    c.iter().rev().fold(E::ZERO, |acc, &l| acc.mul_y() ^ E::from_gf64(l))
}

/// Apply the `GF(2)`-linear Frobenius automorphism `x -> x^{2^frob}` (`frob` modulo 320) in `E`.
#[inline]
pub fn apply_frob<E: ChallengeField>(x: E, frob: u16) -> E {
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
fn eq3_array<E: ChallengeField>(r: &[E]) -> [E; 8] {
    let (a0, b0, c0) = (E::ONE ^ r[0], E::ONE ^ r[1], E::ONE ^ r[2]);
    let c0b0 = c0 * b0;
    let c0b1 = c0 ^ c0b0;
    let c1b0 = b0 ^ c0b0;
    let c1b1 = E::ONE ^ c0 ^ b0 ^ c0b0;
    let e0 = c0b0 * a0;
    let e2 = c0b1 * a0;
    let e4 = c1b0 * a0;
    let e6 = c1b1 * a0;
    [e0, c0b0 ^ e0, e2, c0b1 ^ e2, e4, c1b0 ^ e4, e6, c1b1 ^ e6]
}

/// Low 5 entries `eq_3[0..5]` on `[r0, r1, r2]` in 4 multiplications (`0` heap allocs).
#[inline(always)]
fn eq3_prefix5<E: ChallengeField>(r: &[E]) -> [E; 5] {
    let (a0, b0, c0) = (E::ONE ^ r[0], E::ONE ^ r[1], E::ONE ^ r[2]);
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
pub fn tilde_beta_frob<E: ChallengeField>(frob: u16, rho_bit: &[E]) -> E {
    assert_eq!(rho_bit.len(), SLOT_BIT_VARS);
    let eq_k5 = eq3_prefix5(&rho_bit[6..9]);
    tilde_beta_frob_with_eq_k5(frob, &rho_bit[..6], &eq_k5)
}

#[inline]
fn tilde_beta_frob_with_eq_k5<E: ChallengeField>(frob: u16, rho_j: &[E], eq_k5: &[E; 5]) -> E {
    let tab = frob_tables();
    let f = (frob as usize) % BINEXT_BITS;
    let yp = y_pows::<E>(f);
    let y_part = eq_k5[0] ^ dot(&eq_k5[1..5], &yp[1..5]);

    let term = |u: usize| -> E {
        let ru = rho_j[u];
        (E::ONE ^ ru) ^ ru.mul_gf64(tab.x_frob[(f + u) & 63])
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
    pub fn scale<E: ChallengeField>(&self, x: E) -> E {
        if self.coef == BinExt::ONE { x } else { limbs_in::<E>(&self.coef.0) * x }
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

    /// Whether the system has a meaning over `E`: always over `GF(2^320)`; over another field when no
    /// term has a Frobenius exponent and every coefficient and constant lies in `GF(2^64)`, the
    /// subfield the two share. Anything else is [`BinExtMulError::Field`].
    pub fn check_field<E: ChallengeField>(&self) -> Result<(), BinExtMulError> {
        let in_gf64 = |c: &BinExt| c.0[1..].iter().all(|&l| l == GF2_64::ZERO);
        let ok = hidden::is_320::<E>()
            || (self.terms.iter().all(|t| (t.frob as usize).is_multiple_of(BINEXT_BITS) && in_gf64(&t.coef))
                && self.consts.iter().flatten().all(in_gf64));
        if ok { Ok(()) } else { Err(BinExtMulError::Field) }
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

    /// Read `slot` of a single-lane segment slice `seg_words` (`words 0..5`) in `E` ([`limbs_in`]).
    #[inline]
    pub fn read_slot<E: ChallengeField>(seg_words: &[u64], slot: usize) -> E {
        let base = slot.checked_mul(SLOT_WORD_STRIDE).expect("slot word offset");
        let src = &seg_words[base..base + 5];
        limbs_in(&[GF2_64(src[0]), GF2_64(src[1]), GF2_64(src[2]), GF2_64(src[3]), GF2_64(src[4])])
    }

    /// Evaluate `(A_i(slots), B_i(slots), C_i(slots))` for row `i` given slot values `slots`.
    #[inline]
    pub fn eval_row_slots<E: ChallengeField>(&self, row: usize, slots: &[E]) -> [E; 3] {
        self.eval_row_with(row, |s| slots[s])
    }

    /// Evaluate one row, reading only slots named by its packed terms.
    #[inline]
    pub fn eval_row_with<E: ChallengeField>(&self, row: usize, read: impl Fn(usize) -> E) -> [E; 3] {
        let mut acc: [E; 3] = self.consts[row].map(|c| limbs_in(&c.0));
        let base = row.wrapping_mul(3);
        for side in 0..3 {
            let lo = self.row_offs[base.wrapping_add(side)] as usize;
            let hi = self.row_offs[base.wrapping_add(side).wrapping_add(1)] as usize;
            let mut v = acc[side];
            for &term in &self.terms[lo..hi] {
                v ^= term.scale(apply_frob(read(term.slot as usize), term.frob));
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
    /// The system has a Frobenius term, or a coefficient or constant outside `GF(2^64)`: it runs
    /// over `GF(2^320)` only.
    Field,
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

fn compute_const_sum<E: ChallengeField>(sys: &BinExtSystem, eq_r_i: &[E], scale_data: E, gamma: E) -> E {
    let g2 = gamma.square();
    let mut acc = E::ZERO;
    for (i, row) in sys.consts.iter().enumerate() {
        let [ca, cb, cc] = row.each_ref().map(|c| limbs_in::<E>(&c.0));
        let row_const = ca ^ (gamma * cb) ^ (g2 * cc);
        if row_const != E::ZERO {
            acc ^= (scale_data * eq_r_i[i]) * row_const;
        }
    }
    acc
}

/// Expand `coeff * beta(b)^{2^frob}` (`b in 0..320`) into `slot_dst[0..320]`.
#[inline]
fn expand_term_into_slot<E: ChallengeField>(slot_dst: &mut [E], frob: u16, coeff: E) {
    if coeff == E::ZERO {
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
    let yp = y_pows::<E>(f);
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

/// Coalesced rank-1 factorization of `W_step(b, s)` (`b in 0..512`, `s in 0..2^slot_vars`):
/// `W_step(b, s) = sum_{fi} p_frob[fi][b] * q_frob[fi][s] + p_tail[b] * q_tail[s]`.
struct FactoredStepWeights<E> {
    frob_list: Vec<u16>,
    /// Per used Frobenius `fi`: length-`num_slots` coefficient vector `q_frob[fi][s]`.
    q_frob: Vec<Vec<E>>,
    /// Per slot `s`: sparse list of `(fi, coeff)` with `coeff != 0`.
    slot_terms: Vec<Vec<(usize, E)>>,
    /// Per slot `s`: canonical tail-zeroing weight `scale_data * gamma^3 * eq(tau_tail_slot, s)`.
    q_tail: Vec<E>,
}

fn factor_step_weights<E: ChallengeField>(
    sys: &BinExtSystem,
    eq_r_i: &[E],
    tau_tail_slot: &[E],
    scale_data: E,
    gamma: E,
) -> FactoredStepWeights<E> {
    let g2 = gamma.square();
    let g3 = g2 * gamma;
    let num_slots = sys.num_slots();

    let mut frob_to_idx: [u16; BINEXT_BITS] = [u16::MAX; BINEXT_BITS];
    let mut frob_list: Vec<u16> = Vec::new();
    let mut q_frob: Vec<Vec<E>> = Vec::new();

    for i in 0..sys.num_rows() {
        let ei = scale_data * eq_r_i[i];
        if ei == E::ZERO {
            continue;
        }
        let coeffs = [ei, ei * gamma, ei * g2];
        for (side, &c) in coeffs.iter().enumerate() {
            for &term in sys.row_terms(i, side) {
                let ct = term.scale(c);
                if ct == E::ZERO {
                    continue;
                }
                let f = (term.frob as usize) % BINEXT_BITS;
                let fi = if frob_to_idx[f] == u16::MAX {
                    let idx = frob_list.len();
                    frob_to_idx[f] = idx as u16;
                    frob_list.push(f as u16);
                    q_frob.push(vec![E::ZERO; num_slots]);
                    idx
                } else {
                    frob_to_idx[f] as usize
                };
                q_frob[fi][term.slot as usize] ^= ct;
            }
        }
    }

    let mut slot_terms: Vec<Vec<(usize, E)>> = vec![Vec::new(); num_slots];
    for (fi, qv) in q_frob.iter().enumerate() {
        for (s, &c) in qv.iter().enumerate() {
            if c != E::ZERO {
                slot_terms[s].push((fi, c));
            }
        }
    }

    let eq_tail_slot = eq_table(tau_tail_slot);
    let tail_scale = scale_data * g3;
    let mut q_tail = vec![E::ZERO; num_slots];
    scale_slice(tail_scale, &eq_tail_slot, &mut q_tail);

    FactoredStepWeights { frob_list, q_frob, slot_terms, q_tail }
}

/// Evaluate `W_step~(rho_bit, rho_slot)` (algebraic rank-1 Frobenius terms + O(1) tail zeroing)
/// analytically for the verifier.
///
/// Materializes `eq_table(rho_slot)` only when `slot_vars <= 14` and the system is dense
/// (`terms.len() >= 2^(slot_vars - 1)`); otherwise evaluates `eq_at_index(rho_slot, term.slot)`
/// with an 8-entry stack cache (0 bytes heap allocation even at `slot_vars = 30`).
fn eval_step_weight<E: ChallengeField>(
    sys: &BinExtSystem,
    eq_r_i: &[E],
    tau_tail_bit: &[E],
    tau_tail_slot: &[E],
    rho_bit: &[E],
    rho_slot: &[E],
    scale_data: E,
    gamma: E,
) -> E {
    let g2 = gamma.square();
    let g3 = g2 * gamma;
    let eq_rho_k = eq3_array(&rho_bit[6..9]);
    let eq_rho_k5 = [eq_rho_k[0], eq_rho_k[1], eq_rho_k[2], eq_rho_k[3], eq_rho_k[4]];
    let mut beta_cache: [Option<E>; BINEXT_BITS] = [None; BINEXT_BITS];
    let mut get_beta = |frob: u16| -> E {
        let f = (frob as usize) % BINEXT_BITS;
        if let Some(v) = beta_cache[f] {
            v
        } else {
            let v = tilde_beta_frob_with_eq_k5(f as u16, &rho_bit[..6], &eq_rho_k5);
            beta_cache[f] = Some(v);
            v
        }
    };

    let eq_rho_slot_dense: Option<Vec<E>> = if !sys.terms.is_empty()
        && sys.slot_vars <= MAX_DENSE_SLOT_EQ_VARS
        && sys.terms.len() >= (1usize << sys.slot_vars) / 2
    {
        Some(eq_table(rho_slot))
    } else {
        None
    };
    let mut slot_cache: [(u32, E); 8] = [(u32::MAX, E::ZERO); 8];
    let mut get_eq_slot = |slot: u32| -> E {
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

    let mut alg_acc = E::ZERO;
    for i in 0..sys.num_rows() {
        let ei = scale_data * eq_r_i[i];
        if ei == E::ZERO {
            continue;
        }
        let coeffs = [ei, ei * gamma, ei * g2];
        for (side, &coeff) in coeffs.iter().enumerate() {
            let mut side_sum = E::ZERO;
            for &term in sys.row_terms(i, side) {
                side_sum ^= term.scale(get_eq_slot(term.slot) * get_beta(term.frob));
            }
            if side_sum != E::ZERO {
                alg_acc ^= coeff * side_sum;
            }
        }
    }

    // O(slot_vars) closed-form tail weight `sum_{s, b >= 320} scale_data * g3 * eq(tau_s, s) eq(rho_s, s) eq(tau_b, b) eq(rho_b, b)`.
    let low6_dot = (0..6).fold(E::ONE, |acc, u| acc * (E::ONE ^ tau_tail_bit[u] ^ rho_bit[u]));
    let eq_tau_k = eq3_array(&tau_tail_bit[6..9]);
    let high3_dot = (eq_tau_k[5] * eq_rho_k[5]) ^ (eq_tau_k[6] * eq_rho_k[6]) ^ (eq_tau_k[7] * eq_rho_k[7]);
    let slot_dot = eq_eval(tau_tail_slot, rho_slot);
    let tail_acc = scale_data * g3 * slot_dot * low6_dot * high3_dot;

    alg_acc ^ tail_acc
}

/// Block size (in pairs) for fused Gruen outer sumcheck passes (keeps `A, B, C` hot in L2).
const EXT_OUTER_BLOCK_PAIRS: usize = 1 << 11;

/// Reconstruct `[s0, s1, s2, s3]` at nodes `0..=3` from Gruen `(t0, t1, tinf)`, `k`, and `tau_t`
/// using zero full products on interpolation nodes (`mul_node(2)` / `mul_node(6)`).
#[inline(always)]
fn gruen_evals_from_t<E: ChallengeField>(k: E, tau_t: E, t0: E, t1: E, tinf: E) -> [E; 4] {
    let x2 = E::domain_node(2);
    let x3 = E::domain_node(3);
    let one_tau = E::ONE ^ tau_t;
    let dq = t0 ^ t1;
    let q2 = t0 ^ dq.mul_node(2) ^ tinf.mul_node(6);
    let q3 = q2 ^ dq;
    [
        k * one_tau * t0,
        k * tau_t * t1,
        k * (one_tau ^ x2) * q2,
        k * (one_tau ^ x3) * q3,
    ]
}

/// Fill `w_buf[0..pairs]` with `eq(tau_rest, base..base + pairs)` from a `StreamingEq`.
#[inline]
fn fill_streaming_eq<E: ChallengeField>(eq: &StreamingEq<E>, base: usize, w_buf: &mut [E]) {
    let lo_len = eq.lo_len();
    let mut done = 0usize;
    while done < w_buf.len() {
        let pos = base + done;
        let off = pos % lo_len;
        let take = (lo_len - off).min(w_buf.len() - done);
        let scale = eq.block_scale(pos / lo_len);
        if scale == E::ZERO {
            w_buf[done..done + take].fill(E::ZERO);
        } else {
            scale_slice(scale, &eq.lo_table()[off..off + take], &mut w_buf[done..done + take]);
        }
        done += take;
    }
}

/// Compute `T_1 = sum_j w[j] * (a[2j+1]*b[2j+1] ^ c[2j+1])` directly (rare `tau_t == 0` fallback).
fn direct_t1<E: ChallengeField>(eq: &StreamingEq<E>, a: &[E], b: &[E], c: &[E]) -> E {
    let pairs = a.len() / 2;
    let mut acc = E::ZERO;
    for j in 0..pairs {
        acc ^= eq.eval_at(j) * ((a[2 * j + 1] * b[2 * j + 1]) ^ c[2 * j + 1]);
    }
    acc
}

/// Parallel vectorized Gruen degree-3 outer zerocheck over `eq(tau, x) * (A(x)*B(x) ^ C(x))` with
/// zero `e_tbl` materialization, `30 clmul`s/pair on round 0 (when `zero_init`), `60 clmul`s/pair
/// (`weighted_zerocheck_t0_tinf` + `T_1` recovery from running claim `u`) on rounds `1..`, and
/// L2-cache-fused fold + next-round evaluation.
#[allow(clippy::too_many_arguments)]
fn prove_ext_outer_gruen<E: ChallengeField>(
    tau: &[E],
    mut k: E,
    mut u_claim: E,
    zero_init: bool,
    mut a: Vec<E>,
    mut b: Vec<E>,
    mut c: Vec<E>,
    label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (Vec<Vec<E>>, Vec<E>, [E; 3]) {
    let vars = tau.len();
    assert_eq!(a.len(), 1usize << vars);
    assert_eq!(b.len(), a.len());
    assert_eq!(c.len(), a.len());
    let mut rounds = Vec::with_capacity(vars);
    let mut challenges = Vec::with_capacity(vars);
    if vars == 0 {
        return (rounds, challenges, [a[0], b[0], c[0]]);
    }

    // Round 0 `[t0, tinf]` before the first fold.
    let mut cur_t0_tinf = {
        let pairs = a.len() / 2;
        let eq = StreamingEq::new(&tau[1..]);
        let blk_pairs = EXT_OUTER_BLOCK_PAIRS.min(pairs).max(1);
        let blocks = pairs.div_ceil(blk_pairs);
        par::fold_range(
            blocks,
            1,
            || ([E::ZERO; 2], vec![E::ZERO; blk_pairs]),
            |([acc0, acc2], mut w_buf), blk| {
                let start = blk * blk_pairs;
                let n = (pairs - start).min(blk_pairs);
                fill_streaming_eq(&eq, start, &mut w_buf[..n]);
                let lo = 2 * start;
                let hi = 2 * (start + n);
                if zero_init {
                    let tinf = weighted_diff_products(&w_buf[..n], &a[lo..hi], &b[lo..hi]);
                    ([acc0, acc2 ^ tinf], w_buf)
                } else {
                    let [p0, p2] = weighted_zerocheck_t0_tinf(&w_buf[..n], &a[lo..hi], &b[lo..hi], &c[lo..hi]);
                    ([acc0 ^ p0, acc2 ^ p2], w_buf)
                }
            },
            |([x0, x2], w_buf), ([y0, y2], _)| ([x0 ^ y0, x2 ^ y2], w_buf),
        )
        .0
    };

    for round in 0..vars {
        let tau_t = tau[round];
        let [t0, tinf] = cur_t0_tinf;
        let t1 = if round == 0 && zero_init {
            E::ZERO
        } else if tau_t != E::ZERO {
            (u_claim ^ ((E::ONE ^ tau_t) * t0)) * tau_t.inverse()
        } else {
            let eq = StreamingEq::new(&tau[round + 1..]);
            direct_t1(&eq, &a, &b, &c)
        };

        let evals = gruen_evals_from_t(k, tau_t, t0, t1, tinf);
        let msg = encode_round_evals(&evals);
        let sent = tx.send(label, &msg);
        let r = tx.draw_challenge();
        rounds.push(sent);
        challenges.push(r);

        // Advance unscaled running claim `u` and scalar prefix `k`.
        u_claim = t0 ^ (r * ((t0 ^ t1) ^ ((E::ONE ^ r) * tinf)));
        k *= E::ONE ^ tau_t ^ r;

        let h = a.len() / 2;
        if round + 1 == vars {
            a = fold(&a, r);
            b = fold(&b, r);
            c = fold(&c, r);
            break;
        }

        // Block-fused fold of `(a, b, c)` + immediate next-round `weighted_zerocheck_t0_tinf`.
        let next_eq = StreamingEq::new(&tau[round + 2..]);
        let blk_elems = (2 * EXT_OUTER_BLOCK_PAIRS).min(h).max(2);
        let blocks = h / blk_elems;
        let (mut na, mut nb, mut nc) = (Vec::with_capacity(h), Vec::with_capacity(h), Vec::with_capacity(h));
        let (oa, ob, oc) = (
            par::DisjointOut::new(&mut na, h),
            par::DisjointOut::new(&mut nb, h),
            par::DisjointOut::new(&mut nc, h),
        );
        cur_t0_tinf = par::fold_range(
            blocks,
            1,
            || {
                (
                    [E::ZERO; 2],
                    vec![E::ZERO; blk_elems],
                    vec![E::ZERO; blk_elems],
                    vec![E::ZERO; blk_elems],
                    vec![E::ZERO; blk_elems / 2],
                )
            },
            |([acc0, acc2], mut ba, mut bb, mut bc, mut bw), blk| {
                let at = blk * blk_elems;
                fold_slice(&a[2 * at..2 * (at + blk_elems)], r, &mut ba);
                fold_slice(&b[2 * at..2 * (at + blk_elems)], r, &mut bb);
                fold_slice(&c[2 * at..2 * (at + blk_elems)], r, &mut bc);
                // SAFETY: block `blk` alone writes `at .. at + blk_elems <= h` of `na, nb, nc`.
                unsafe {
                    oa.put(at, &ba);
                    ob.put(at, &bb);
                    oc.put(at, &bc);
                }
                let pairs = blk_elems / 2;
                fill_streaming_eq(&next_eq, at / 2, &mut bw[..pairs]);
                let [p0, p2] = weighted_zerocheck_t0_tinf(&bw[..pairs], &ba, &bb, &bc);
                ([acc0 ^ p0, acc2 ^ p2], ba, bb, bc, bw)
            },
            |([x0, x2], ba, bb, bc, bw), ([y0, y2], _, _, _, _)| ([x0 ^ y0, x2 ^ y2], ba, bb, bc, bw),
        )
        .0;
        // SAFETY: blocks tile `0 .. h` and every entry was written.
        unsafe {
            na.set_len(h);
            nb.set_len(h);
            nc.set_len(h);
        }
        a = na;
        b = nb;
        c = nc;
    }
    (rounds, challenges, [a[0], b[0], c[0]])
}

/// Parallel 0-clmul-node outer zerocheck for unpadded `m < 2^rv` systems: runs `rv` row rounds
/// against a compact `2^rv` row weight `e_i` (never materializing a `2^{rv+lv}` `e_tbl`!), then
/// switches cleanly into pure Gruen `prove_ext_outer_gruen` for the `lv` lane rounds.
#[allow(clippy::too_many_arguments)]
fn prove_ext_outer_unpadded<E: ChallengeField>(
    rv: usize,
    tau_i: &[E],
    tau_l: &[E],
    m: usize,
    mut a: Vec<E>,
    mut b: Vec<E>,
    mut c: Vec<E>,
    label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (Vec<Vec<E>>, Vec<E>, [E; 3]) {
    let lv = tau_l.len();
    let num_lanes = 1usize << lv;
    let eq_tau_i = eq_table(tau_i);
    let mut e_i = vec![E::ZERO; 1usize << rv];
    e_i[..m].copy_from_slice(&eq_tau_i[..m]);
    let eq_tau_l = eq_table(tau_l);

    let mut rounds = Vec::with_capacity(rv + lv);
    let mut challenges = Vec::with_capacity(rv + lv);
    let mut claim = E::ZERO;

    for row_round in 0..rv {
        let cur_rows = 1usize << (rv - row_round);
        let half_rows = cur_rows / 2;
        let evals = par::fold_range(
            num_lanes,
            1,
            || [E::ZERO; 4],
            |mut acc, lane| {
                let etl = eq_tau_l[lane];
                if etl == E::ZERO {
                    return acc;
                }
                let base = lane * cur_rows;
                let (mut l0, mut l1, mut l2, mut l3) = (E::ZERO, E::ZERO, E::ZERO, E::ZERO);
                for k in 0..half_rows {
                    let (e0, e1) = (e_i[2 * k], e_i[2 * k + 1]);
                    if e0 == E::ZERO && e1 == E::ZERO {
                        continue;
                    }
                    let idx = base + 2 * k;
                    let (a0, a1) = (a[idx], a[idx + 1]);
                    let (c0, c1) = (c[idx], c[idx + 1]);
                    if a0 == E::ZERO && a1 == E::ZERO && c0 == E::ZERO && c1 == E::ZERO {
                        continue;
                    }
                    let (b0, b1) = (b[idx], b[idx + 1]);
                    let q0 = (a0 * b0) ^ c0;
                    let q1 = (a1 * b1) ^ c1;
                    let pd = (a0 ^ a1) * (b0 ^ b1);
                    let dq = q0 ^ q1;
                    let q2 = q0 ^ dq.mul_node(2) ^ pd.mul_node(6);
                    let q3 = q2 ^ dq;
                    let de = e0 ^ e1;
                    let e2 = e0 ^ de.mul_node(2);
                    let e3 = e2 ^ de;
                    l0 ^= e0 * q0;
                    l1 ^= e1 * q1;
                    l2 ^= e2 * q2;
                    l3 ^= e3 * q3;
                }
                acc[0] ^= etl * l0;
                acc[1] ^= etl * l1;
                acc[2] ^= etl * l2;
                acc[3] ^= etl * l3;
                acc
            },
            |x, y| core::array::from_fn(|i| x[i] ^ y[i]),
        );

        let msg = encode_round_evals(&evals);
        let sent = tx.send(label, &msg);
        let r = tx.draw_challenge();
        rounds.push(sent);
        challenges.push(r);
        // Track exact running claim for handoff to Gruen lane rounds.
        let s1_ver = claim ^ evals[0];
        let [s0, s2, s3] = [evals[0], evals[2], evals[3]];
        claim = dsig_field::poly::interpolate_at(&[s0, s1_ver, s2, s3], r);

        e_i = fold(&e_i, r);
        a = fold(&a, r);
        b = fold(&b, r);
        c = fold(&c, r);
    }

    if lv == 0 {
        return (rounds, challenges, [a[0], b[0], c[0]]);
    }

    let k = e_i[0];
    let u_claim = if k != E::ZERO {
        claim * k.inverse()
    } else {
        (0..num_lanes).fold(E::ZERO, |acc, l| acc ^ (eq_tau_l[l] * ((a[l] * b[l]) ^ c[l])))
    };
    let (lane_rounds, lane_chal, finals) =
        prove_ext_outer_gruen(tau_l, k, u_claim, false, a, b, c, label, tx);
    rounds.extend(lane_rounds);
    challenges.extend(lane_chal);
    (rounds, challenges, finals)
}

/// Slot-granular factored inner sumcheck avoiding `512 * num_slots` (`40,960 B`/slot) bit-level
/// `BinExt` buffers during the 9 intra-slot bit rounds (`512×` inner RAM & `clmul` cut, 0 wire
/// change):
///
/// 1. Uses the exact rank-1 factorization `W_step(b, s) = sum_f beta(b)^{2^f} q_f[s] + tail(b) q_tail[s]`.
/// 2. Streams packed `u64` words through `transpose64` + L1-resident `WordBitMap::eval8` to build
///    compact 512-entry vectors `S_f[0..512]` (`20 KiB` per used Frobenius) and `S_tail[0..512]`.
/// 3. Runs the 9 bit rounds on length-`512 -> 1` vectors, then materializes slot-granular
///    `w_slot` and `m_slot` (`80 B`/slot instead of `40,960 B`/slot) via 8-wide `WordBitMap::eval8`
///    and finishes the `slot_vars` slot rounds.
#[allow(clippy::too_many_arguments)]
fn prove_binext_inner_factored<E: ChallengeField>(
    sys: &BinExtSystem,
    eq_r_i: &[E],
    tau_tail_bit: &[E],
    tau_tail_slot: &[E],
    scale_data: E,
    gamma: E,
    seg_words: &[u64],
    lane_word_stride: usize,
    block_word_offset: usize,
    eq_rho_lane: Option<&[E]>,
    label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (Vec<[E; 2]>, Vec<E>, E) {
    let sv = sys.slot_vars;
    let num_slots = sys.num_slots();
    let factored = factor_step_weights(sys, eq_r_i, tau_tail_slot, scale_data, gamma);
    let nf = factored.frob_list.len();
    let n_factors = nf + 1; // 0..nf are Frobenius factors, `nf` is canonical tail-zeroing.
    let q_all: Vec<&[E]> = factored
        .q_frob
        .iter()
        .map(Vec::as_slice)
        .chain(core::iter::once(factored.q_tail.as_slice()))
        .collect();

    let lane_word = |lane: usize, slot: usize, limb: usize| -> u64 {
        seg_words[lane * lane_word_stride + block_word_offset + slot * SLOT_WORD_STRIDE + limb]
    };

    // Step 1: Compute 512-entry folded bit profiles `s_vecs[0..n_factors]` across all 8 limbs
    // (honest zero tail limbs `5..8` skip immediately via `or_all == 0`), with zero `512 * num_slots`
    // heap allocations.
    let mut s_vecs: Vec<Vec<E>> = match eq_rho_lane {
        None => {
            let slot_batches = num_slots.div_ceil(64);
            let mut s_all = vec![vec![E::ZERO; 1 << SLOT_BIT_VARS]; n_factors];
            let batch_maps: Vec<Vec<(usize, WordBitMap<E>)>> = (0..slot_batches)
                .map(|b| {
                    let lo = b * 64;
                    let take = (num_slots - lo).min(64);
                    let mut out = Vec::new();
                    for fi in 0..n_factors {
                        let slice = &q_all[fi][lo..lo + take];
                        if slice.iter().any(|&v| v != E::ZERO) {
                            let mut wts = [E::ZERO; 64];
                            wts[..take].copy_from_slice(slice);
                            out.push((fi, WordBitMap::new(&wts)));
                        }
                    }
                    out
                })
                .collect();
            for b in 0..slot_batches {
                if batch_maps[b].is_empty() {
                    continue;
                }
                let lo = b * 64;
                let take = (num_slots - lo).min(64);
                for k in 0..SLOT_WORD_STRIDE {
                    let mut planes = [0u64; 64];
                    let mut or_all = 0u64;
                    for (i, slot) in planes.iter_mut().take(take).enumerate() {
                        let w = lane_word(0, lo + i, k);
                        *slot = w;
                        or_all |= w;
                    }
                    if or_all == 0 {
                        continue;
                    }
                    transpose64(&mut planes);
                    for (fi, map) in &batch_maps[b] {
                        let dst = &mut s_all[*fi][k << 6..(k + 1) << 6];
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
            }
            s_all
        }
        Some(eq_l) => {
            let num_lanes = eq_l.len();
            if num_lanes < num_slots {
                let slot_batches = num_slots.div_ceil(64);
                let batch_maps: Vec<Vec<(usize, WordBitMap<E>)>> = (0..slot_batches)
                    .map(|b| {
                        let lo = b * 64;
                        let take = (num_slots - lo).min(64);
                        let mut out = Vec::new();
                        for fi in 0..n_factors {
                            let slice = &q_all[fi][lo..lo + take];
                            if slice.iter().any(|&v| v != E::ZERO) {
                                let mut wts = [E::ZERO; 64];
                                wts[..take].copy_from_slice(slice);
                                out.push((fi, WordBitMap::new(&wts)));
                            }
                        }
                        out
                    })
                    .collect();
                par::fold_range(
                    num_lanes,
                    1,
                    || {
                        (
                            vec![vec![E::ZERO; 1 << SLOT_BIT_VARS]; n_factors],
                            vec![vec![E::ZERO; 1 << SLOT_BIT_VARS]; n_factors],
                        )
                    },
                    |(mut acc_f, mut tmp_f), lane| {
                        let el = eq_l[lane];
                        if el == E::ZERO {
                            return (acc_f, tmp_f);
                        }
                        for v in &mut tmp_f {
                            v.fill(E::ZERO);
                        }
                        let mut any_tail = false;
                        for b in 0..slot_batches {
                            if batch_maps[b].is_empty() {
                                continue;
                            }
                            let lo = b * 64;
                            let take = (num_slots - lo).min(64);
                            for k in 0..SLOT_WORD_STRIDE {
                                let mut planes = [0u64; 64];
                                let mut or_all = 0u64;
                                for (i, slot) in planes.iter_mut().take(take).enumerate() {
                                    let w = lane_word(lane, lo + i, k);
                                    *slot = w;
                                    or_all |= w;
                                }
                                if or_all == 0 {
                                    continue;
                                }
                                if k >= 5 {
                                    any_tail = true;
                                }
                                transpose64(&mut planes);
                                for (fi, map) in &batch_maps[b] {
                                    let dst = &mut tmp_f[*fi][k << 6..(k + 1) << 6];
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
                        }
                        let active_bits = if any_tail { 1 << SLOT_BIT_VARS } else { BINEXT_BITS };
                        for fi in 0..n_factors {
                            mul_add_slice(el, &tmp_f[fi][..active_bits], &mut acc_f[fi][..active_bits]);
                        }
                        (acc_f, tmp_f)
                    },
                    |(mut af, tmp), (bf, _)| {
                        for (a, b) in af.iter_mut().zip(&bf) {
                            for (x, y) in a.iter_mut().zip(b) {
                                *x ^= *y;
                            }
                        }
                        (af, tmp)
                    },
                )
                .0
            } else {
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
                let fold_slot_limb = |s: usize, k: usize, out: &mut [E; 64]| -> bool {
                    out.fill(E::ZERO);
                    let mut any = false;
                    for (b, map) in lane_maps.iter().enumerate() {
                        let lo = b * 64;
                        let take = (num_lanes - lo).min(64);
                        let mut planes = [0u64; 64];
                        let mut or_all = 0u64;
                        for (i, dst) in planes.iter_mut().take(take).enumerate() {
                            let w = lane_word(lo + i, s, k);
                            *dst = w;
                            or_all |= w;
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
                                    out[8 * c + i] ^= ev[i];
                                }
                            }
                        }
                    }
                    any
                };
                par::fold_range(
                    num_slots,
                    1,
                    || (vec![vec![E::ZERO; 1 << SLOT_BIT_VARS]; n_factors], [E::ZERO; 64]),
                    |(mut acc_f, mut m_sk), s| {
                        let qt = factored.q_tail[s];
                        if factored.slot_terms[s].is_empty() && qt == E::ZERO {
                            return (acc_f, m_sk);
                        }
                        for k in 0..SLOT_WORD_STRIDE {
                            if fold_slot_limb(s, k, &mut m_sk) {
                                for &(fi, coeff) in &factored.slot_terms[s] {
                                    mul_add_slice(coeff, &m_sk, &mut acc_f[fi][k << 6..(k + 1) << 6]);
                                }
                                if qt != E::ZERO {
                                    mul_add_slice(qt, &m_sk, &mut acc_f[nf][k << 6..(k + 1) << 6]);
                                }
                            }
                        }
                        (acc_f, m_sk)
                    },
                    |(mut af, m_sk), (bf, _)| {
                        for (a, b) in af.iter_mut().zip(&bf) {
                            for (x, y) in a.iter_mut().zip(b) {
                                *x ^= *y;
                            }
                        }
                        (af, m_sk)
                    },
                )
                .0
            }
        }
    };

    // Step 2: Build compact 512-entry bit-weight tables `p_vecs[0..n_factors]` and run the 9
    // intra-slot bit sumcheck rounds (`512 -> 256 -> ... -> 1`).
    let mut p_vecs: Vec<Vec<E>> = Vec::with_capacity(n_factors);
    for &frob in &factored.frob_list {
        let mut p = vec![E::ZERO; 1 << SLOT_BIT_VARS];
        expand_term_into_slot(&mut p[..BINEXT_BITS], frob, E::ONE);
        p_vecs.push(p);
    }
    let eq_tb = eq_table(tau_tail_bit);
    let mut pt = vec![E::ZERO; 1 << SLOT_BIT_VARS];
    pt[BINEXT_BITS..].copy_from_slice(&eq_tb[BINEXT_BITS..]);
    p_vecs.push(pt);

    let mut rounds = Vec::with_capacity(SLOT_BIT_VARS + sv);
    let mut point = Vec::with_capacity(SLOT_BIT_VARS + sv);
    for _ in 0..SLOT_BIT_VARS {
        let mut msg = [E::ZERO; 2];
        for (p, s) in p_vecs.iter().zip(&s_vecs) {
            let [c0, c2] = pair_products_c02(p, s);
            msg[0] ^= c0;
            msg[1] ^= c2;
        }
        let sent = tx.send_pair(label, msg);
        let r = tx.draw_challenge();
        rounds.push(sent);
        point.push(r);
        for p in &mut p_vecs {
            *p = fold(p, r);
        }
        for s in &mut s_vecs {
            *s = fold(s, r);
        }
    }

    // Step 3: Materialize slot-granular `w_slot` and `m_slot` (length `num_slots`, `512×` smaller!).
    let rho_bit = &point[..SLOT_BIT_VARS];
    let eq_j: [E; 64] = eq_table(&rho_bit[..6]).try_into().expect("64 bit weights");
    let eq_k = eq3_array(&rho_bit[6..9]);

    let mut w_slot = vec![E::ZERO; num_slots];
    for (fi, pv) in p_vecs.iter().enumerate() {
        let pf = pv[0];
        if pf != E::ZERO {
            mul_add_slice(pf, q_all[fi], &mut w_slot);
        }
    }

    let lut_j = WordBitMap::new(&eq_j);
    let eval_slot_word8 = |limbs: &[u64; 8]| -> E {
        if *limbs == [0u64; 8] {
            return E::ZERO;
        }
        let ev8 = lut_j.eval8(limbs);
        if (limbs[5] | limbs[6] | limbs[7]) == 0 {
            dot(&ev8[..5], &eq_k[..5])
        } else {
            dot(&ev8, &eq_k)
        }
    };
    let m_slot: Vec<E> = match eq_rho_lane {
        None => (0..num_slots)
            .map(|s| {
                let off = block_word_offset + s * SLOT_WORD_STRIDE;
                let limbs: &[u64; 8] = seg_words[off..off + SLOT_WORD_STRIDE].try_into().unwrap();
                eval_slot_word8(limbs)
            })
            .collect(),
        Some(eq_l) => par::fold_range(
            eq_l.len(),
            16,
            || (vec![E::ZERO; num_slots], vec![E::ZERO; num_slots]),
            |(mut acc, mut lane_buf), lane| {
                let el = eq_l[lane];
                if el == E::ZERO {
                    return (acc, lane_buf);
                }
                let base = lane * lane_word_stride + block_word_offset;
                for (s, dst) in lane_buf.iter_mut().enumerate() {
                    let off = base + s * SLOT_WORD_STRIDE;
                    let limbs: &[u64; 8] = seg_words[off..off + SLOT_WORD_STRIDE].try_into().unwrap();
                    *dst = eval_slot_word8(limbs);
                }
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
    };

    // Step 4: Run the remaining `sv` slot rounds on `w_slot, m_slot`.
    let (slot_rounds, slot_point, seg_val) = crate::quad::prove_c02_rounds(w_slot, m_slot, label, tx);
    rounds.extend(slot_rounds);
    point.extend(slot_point);
    (rounds, point, seg_val)
}

fn write_quad_rounds<E: ChallengeField>(w: &mut Writer, rounds: &[[E; 2]]) {
    w.count(rounds.len());
    for pair in rounds {
        w.exts(pair);
    }
}

fn read_quad_rounds<E: ChallengeField>(r: &mut Reader<'_>) -> Option<Vec<[E; 2]>> {
    let count = r.count()?;
    let elems: Vec<E> = r.fields(count.checked_mul(2)?)?;
    Some(elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect())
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

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<Vec<BinExt>, BinExtMulError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.system.transparent_segment_vars()) {
            return Err(BinExtMulError::Segment);
        }
        t.absorb_digest32(LABEL_PLAIN, &self.digest);
        t.absorb_word(LABEL_PLAIN, self.seg.0 as u64);
        Ok(t.draw_challenges(self.system.row_vars()))
    }
}

impl CoProver for BinExtMulCo<'_> {
    type Proof = BinExtMulProof;
    type Error = BinExtMulError;

    fn prove(
        &self,
        table: &Bits<'_>,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(BinExtMulProof, Vec<Claim>), BinExtMulError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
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
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for the transparent and the hiding mode ([`crate::hidden`]): every round
/// message, final and segment value is sent through `Tx`, and `A * B + C` at the outer point is
/// the one product of hidden values.
impl Coprocessor for BinExtMulCo<'_> {
    type Proof = BinExtMulProof;
    type Error = BinExtMulError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let outer = self.system.row_vars();
        let inner = self.system.transparent_segment_vars();
        HiddenShape { sends: 3 * outer + 3 + 2 * inner + 1, products: 1 }
    }

    fn prove_in(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        tx: &mut Tx<'_>,
    ) -> Result<(BinExtMulProof, Vec<Claim>), BinExtMulError> {
        let mut phase = crate::slab::Span::now();
        let tau_i = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let seg_words = table.segment(self.seg);
        let rv = self.system.row_vars();
        let rows_pad = 1usize << rv;
        let m = self.system.num_rows();
        let num_slots = self.system.num_slots();

        let slots: Vec<BinExt> = (0..num_slots).map(|s| BinExtSystem::read_slot(seg_words, s)).collect();
        let mut a_tbl = vec![BinExt::ZERO; rows_pad];
        let mut b_tbl = vec![BinExt::ZERO; rows_pad];
        let mut c_tbl = vec![BinExt::ZERO; rows_pad];
        for i in 0..m {
            let [va, vb, vc] = self.system.eval_row_slots(i, &slots);
            a_tbl[i] = va;
            b_tbl[i] = vb;
            c_tbl[i] = vc;
        }

        let (outer, r_i, finals) = if m == rows_pad {
            prove_ext_outer_gruen(&tau_i, BinExt::ONE, BinExt::ZERO, true, a_tbl, b_tbl, c_tbl, LABEL_PLAIN_OUTER, tx)
        } else {
            prove_ext_outer_unpadded(rv, &tau_i, &[], m, a_tbl, b_tbl, c_tbl, LABEL_PLAIN_OUTER, tx)
        };
        lap(&mut phase, "binext/outer");
        let sent_finals: [BinExt; 3] = tx.send(LABEL_PLAIN_FINALS, &finals).try_into().expect("three finals");
        let gamma = tx.draw_challenge();
        let tau_tail_bit = tx.draw_challenges(SLOT_BIT_VARS);
        let tau_tail_slot = tx.draw_challenges(self.system.slot_vars);

        let eq_r_i = eq_table(&r_i);
        let (inner, rho, seg_val) = prove_binext_inner_factored(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            BinExt::ONE,
            gamma,
            seg_words,
            0,
            0,
            None,
            LABEL_PLAIN_INNER,
            tx,
        );
        lap(&mut phase, "binext/inner");
        let sent_val = tx.send(LABEL_PLAIN_VAL, &[seg_val])[0];

        let claim = (table.layout.lift(self.seg, &rho), seg_val);
        Ok((BinExtMulProof { outer, finals: sent_finals, inner, seg_val: sent_val }, vec![claim]))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &BinExtMulProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, BinExtMulError> {
        let tau_i = self.bind(layout, &mut PublicHeader::new(t))?;
        let rv = self.system.row_vars();
        let (r_i, f_outer) = hidden::verify_rounds(a, t, LABEL_PLAIN_OUTER, A::V::from(BinExt::ZERO), &proof.outer, rv, 3)
            .ok_or(BinExtMulError::ProofShape)?;
        let fin = a.recv(t, LABEL_PLAIN_FINALS, &proof.finals);
        let [va, vb, vc] = [fin[0].clone(), fin[1].clone(), fin[2].clone()];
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
        let gate = a.mul(va.clone(), vb.clone()) + vc.clone();
        if !a.zero(f_outer + gate * e_eval) {
            return Err(BinExtMulError::OuterFinal);
        }

        let const_sum = compute_const_sum(self.system, &eq_r_i, BinExt::ONE, gamma);
        let g2 = gamma.square();
        let target = va + vb * gamma + vc * g2 + A::V::from(const_sum);

        let inner_vars = self.system.transparent_segment_vars();
        let (rho, f_inner) =
            hidden::verify_quad_rounds(a, t, LABEL_PLAIN_INNER, target, &proof.inner, inner_vars)
                .ok_or(BinExtMulError::ProofShape)?;
        let seg_val = a.recv(t, LABEL_PLAIN_VAL, &[proof.seg_val]).remove(0);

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
        if !a.zero(f_inner + seg_val.clone() * w_rho) {
            return Err(BinExtMulError::InnerFinal);
        }

        Ok(vec![(layout.lift(self.seg, &rho), seg_val)])
    }
}

// ------------------------------------------------------------------------------------------------
// Transparent SIMD multi-lane coprocessor (`SimdBinExtMulCo`)
// ------------------------------------------------------------------------------------------------

/// Transparent SIMD proof produced by [`SimdBinExtMulCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdBinExtMulProof<E: ChallengeField = BinExt> {
    /// `row_vars + lane_vars` degree-3 zerocheck rounds (`3` elements per round).
    pub outer: Vec<Vec<E>>,
    /// `[A~(r_i, rho_lane), B~(r_i, rho_lane), C~(r_i, rho_lane)]`.
    pub finals: [E; 3],
    /// `9 + slot_vars` degree-2 rank-1 collapsed inner sumcheck rounds (independent of `lane_vars`!).
    pub inner: Vec<[E; 2]>,
    /// Final committed segment evaluation `m_seg~(rho_lane || rho_bit || rho_slot)`.
    pub seg_val: E,
}

impl<E: ChallengeField> SimdBinExtMulProof<E> {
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

    /// The inverse of [`Self::to_bytes`] over `E`; [`SimdBinExtMulProof::from_bytes`] is its form at
    /// `GF(2^320)`.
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

impl SimdBinExtMulProof {
    /// [`SimdBinExtMulProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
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
///
/// Over the challenge field `E` ([`Self::over`]) a slot is read in `E` ([`limbs_in`]) and every row
/// is an equation of `E`; the tail words of every slot are zero in either field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdBinExtMulCo<'a, E: ChallengeField = BinExt> {
    pub system: &'a BinExtSystem,
    pub seg: SegId,
    pub lane_vars: usize,
    pub lane_bit_vars: usize,
    pub block: usize,
    /// The system's digest, which `bind` absorbs; none when the caller has bound the system.
    digest: Option<[u8; 32]>,
    field: core::marker::PhantomData<E>,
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
        let co = Self { system, seg, lane_vars, lane_bit_vars, block, digest: None, field: core::marker::PhantomData };
        co.check_layout(layout)?;
        Ok(co)
    }
}

impl<'a, E: ChallengeField> SimdBinExtMulCo<'a, E> {
    /// This coprocessor over the challenge field `F`: the same system, lanes and slots.
    /// [`BinExtMulError::Field`] for a system that has no meaning there
    /// ([`BinExtSystem::check_field`]).
    pub fn over<F: ChallengeField>(self) -> Result<SimdBinExtMulCo<'a, F>, BinExtMulError> {
        self.system.check_field::<F>()?;
        let Self { system, seg, lane_vars, lane_bit_vars, block, digest, field: _ } = self;
        Ok(SimdBinExtMulCo { system, seg, lane_vars, lane_bit_vars, block, digest, field: core::marker::PhantomData })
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

    /// The shape a transparent verifier of this coprocessor reads, as the natural numbers
    /// `PanZk.Zkvm.TransparentMults.parse` takes; `None` when `bind` absorbs the system's digest
    /// (not [`SimdBinExtMulCo::from_seg_bound`]). A coefficient is its five words, `c0`
    /// first, over either field:
    ///
    /// ```text
    /// bit_vars seg_vars seg_sel seg lane_vars lane_bit_vars block slot_vars rows
    ///   per row, per side A B C: terms (slot frob coef[5])..
    ///   per row: const_a[5] const_b[5] const_c[5]
    /// ```
    pub fn transparent_shape(&self, layout: &Layout) -> Option<Vec<u64>> {
        if self.digest.is_some() {
            return None;
        }
        let s = &layout.segments()[self.seg.0];
        let sys = self.system;
        let ext = |out: &mut Vec<u64>, x: &BinExt| out.extend(x.0.iter().map(|l| l.0));
        let mut out = vec![layout.bit_vars() as u64, s.vars as u64, (s.offset >> s.vars) as u64, self.seg.0 as u64];
        out.extend([self.lane_vars, self.lane_bit_vars, self.block, sys.slot_vars, sys.num_rows()].map(|x| x as u64));
        for i in 0..sys.num_rows() {
            for side in 0..3 {
                let terms = sys.row_terms(i, side);
                out.push(terms.len() as u64);
                for t in terms {
                    out.extend([u64::from(t.slot), u64::from(t.frob % BINEXT_BITS as u16)]);
                    ext(&mut out, &t.coef);
                }
            }
            for c in &sys.consts[i] {
                ext(&mut out, c);
            }
        }
        Some(out)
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
    fn full_point(&self, rho_step: &[E], rho_lane: &[E]) -> Vec<E> {
        let mut rho = Vec::with_capacity(self.lane_bit_vars + self.lane_vars);
        rho.extend_from_slice(rho_step);
        for i in 0..self.lane_bit_vars - self.step_vars() {
            rho.push(if (self.block >> i) & 1 == 1 { E::ONE } else { E::ZERO });
        }
        rho.extend_from_slice(rho_lane);
        rho
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(Vec<E>, Vec<E>), BinExtMulError> {
        self.check_layout(layout)?;
        match &self.digest {
            Some(d) => t.absorb_digest32(LABEL_SIMD, d),
            None => t.absorb_words(LABEL_SIMD, &[]),
        }
        t.absorb_word(LABEL_SIMD, self.lane_vars as u64);
        t.absorb_word(LABEL_SIMD, self.lane_bit_vars as u64);
        t.absorb_word(LABEL_SIMD, self.block as u64);
        t.absorb_word(LABEL_SIMD, self.seg.0 as u64);
        let tau_i = t.draw_fields(self.system.row_vars());
        let tau_l = t.draw_fields(self.lane_vars);
        Ok((tau_i, tau_l))
    }
}

impl<E: ChallengeField> CoProver<E> for SimdBinExtMulCo<'_, E> {
    type Proof = SimdBinExtMulProof<E>;
    type Error = BinExtMulError;

    fn prove(
        &self,
        table: &Bits<'_>,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(SimdBinExtMulProof<E>, Vec<Claim<E>>), BinExtMulError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: ChallengeField> CoVerifier<E> for SimdBinExtMulCo<'_, E> {
    type Proof = SimdBinExtMulProof<E>;
    type Error = BinExtMulError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &SimdBinExtMulProof<E>,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim<E>>, BinExtMulError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for the transparent and the hiding mode ([`crate::hidden`]): every round
/// message, final and segment value is sent through `Tx`, and `A * B + C` at the outer point is
/// the one product of hidden values.
impl<E: ChallengeField> Coprocessor<E> for SimdBinExtMulCo<'_, E> {
    type Proof = SimdBinExtMulProof<E>;
    type Error = BinExtMulError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let outer = self.system.row_vars() + self.lane_vars;
        let inner = SLOT_BIT_VARS + self.system.slot_vars;
        HiddenShape { sends: 3 * outer + 3 + 2 * inner + 1, products: 1 }
    }

    fn prove_in(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        tx: &mut Tx<'_, E>,
    ) -> Result<(SimdBinExtMulProof<E>, Vec<Claim<E>>), BinExtMulError> {
        let mut phase = crate::slab::Span::now();
        let (tau_i, tau_l) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let seg_words = table.segment(self.seg);
        let rv = self.system.row_vars();
        let sv = self.system.slot_vars;
        let lv = self.lane_vars;
        let num_lanes = 1usize << lv;
        let num_slots = self.system.num_slots();
        let m = self.system.num_rows();
        let outer_size = 1usize << (rv + lv);
        let rows_pad = 1usize << rv;
        let lane_word_stride = 1usize << (self.lane_bit_vars - 6);
        let block_word_offset = self.block << (self.step_vars() - 6);
        let block_words = num_slots * SLOT_WORD_STRIDE;

        let (mut a_tbl, mut b_tbl, mut c_tbl) = (
            Vec::with_capacity(outer_size),
            Vec::with_capacity(outer_size),
            Vec::with_capacity(outer_size),
        );
        let (oa, ob, oc) = (
            par::DisjointOut::new(&mut a_tbl, outer_size),
            par::DisjointOut::new(&mut b_tbl, outer_size),
            par::DisjointOut::new(&mut c_tbl, outer_size),
        );
        let sys = self.system;
        par::fold_range(
            num_lanes,
            16,
            || {
                (
                    vec![E::ZERO; num_slots],
                    vec![E::ZERO; rows_pad],
                    vec![E::ZERO; rows_pad],
                    vec![E::ZERO; rows_pad],
                )
            },
            |(mut lane_slots, mut la, mut lb, mut lc), lane| {
                let blk_off = lane * lane_word_stride + block_word_offset;
                let blk = &seg_words[blk_off..blk_off + block_words];
                for (s, dst) in lane_slots.iter_mut().enumerate() {
                    *dst = BinExtSystem::read_slot(blk, s);
                }
                for i in 0..m {
                    let [va, vb, vc] = sys.eval_row_slots(i, &lane_slots);
                    la[i] = va;
                    lb[i] = vb;
                    lc[i] = vc;
                }
                let base = lane << rv;
                // SAFETY: lane `lane` alone writes `base .. base + rows_pad <= outer_size`.
                unsafe {
                    oa.put(base, &la);
                    ob.put(base, &lb);
                    oc.put(base, &lc);
                }
                (lane_slots, la, lb, lc)
            },
            |acc, _| acc,
        );
        // SAFETY: lanes `0..num_lanes` tile `0..outer_size` and every entry was written.
        unsafe {
            a_tbl.set_len(outer_size);
            b_tbl.set_len(outer_size);
            c_tbl.set_len(outer_size);
        }

        let (outer, r_outer, finals) = if m == rows_pad {
            let tau_all: Vec<E> = tau_i.iter().chain(&tau_l).copied().collect();
            prove_ext_outer_gruen(&tau_all, E::ONE, E::ZERO, true, a_tbl, b_tbl, c_tbl, LABEL_SIMD_OUTER, tx)
        } else {
            prove_ext_outer_unpadded(rv, &tau_i, &tau_l, m, a_tbl, b_tbl, c_tbl, LABEL_SIMD_OUTER, tx)
        };
        lap(&mut phase, "simd-binext/outer");
        let sent_finals: [E; 3] = tx.send(LABEL_SIMD_FINALS, &finals).try_into().expect("three finals");
        let gamma = tx.draw_challenge();
        let tau_tail_bit = tx.draw_challenges(SLOT_BIT_VARS);
        let tau_tail_slot = tx.draw_challenges(sv);

        let r_i = &r_outer[..rv];
        let rho_lane = &r_outer[rv..];

        let eq_rho_lane = eq_table(rho_lane);
        let eq_r_i = eq_table(r_i);
        let (inner, rho_step, seg_val) = prove_binext_inner_factored(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            E::ONE,
            gamma,
            seg_words,
            lane_word_stride,
            block_word_offset,
            Some(&eq_rho_lane),
            LABEL_SIMD_INNER,
            tx,
        );
        lap(&mut phase, "simd-binext/inner");
        let rho_full = self.full_point(&rho_step, rho_lane);
        let sent_val = tx.send(LABEL_SIMD_VAL, &[seg_val])[0];

        let claim = (table.layout.lift(self.seg, &rho_full), seg_val);
        Ok((SimdBinExtMulProof { outer, finals: sent_finals, inner, seg_val: sent_val }, vec![claim]))
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &SimdBinExtMulProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, BinExtMulError> {
        let (tau_i, tau_l) = self.bind(layout, &mut PublicHeader::new(t))?;
        let rv = self.system.row_vars();
        let sv = self.system.slot_vars;
        let lv = self.lane_vars;

        let (r_outer, f_outer) =
            hidden::verify_rounds(a, t, LABEL_SIMD_OUTER, A::V::from(E::ZERO), &proof.outer, rv + lv, 3)
                .ok_or(BinExtMulError::ProofShape)?;
        let fin = a.recv(t, LABEL_SIMD_FINALS, &proof.finals);
        let [va, vb, vc] = [fin[0].clone(), fin[1].clone(), fin[2].clone()];
        let gamma = t.challenge_field();
        let tau_tail_bit = t.challenge_fields(SLOT_BIT_VARS);
        let tau_tail_slot = t.challenge_fields(sv);

        let r_i = &r_outer[..rv];
        let rho_lane = &r_outer[rv..];
        let eq_r_i = eq_table(r_i);
        let i_dot = if self.system.num_rows() == (1usize << rv) {
            eq_eval(&tau_i, r_i)
        } else {
            let eq_tau_i = eq_table(&tau_i);
            (0..self.system.num_rows()).fold(E::ZERO, |acc, i| acc ^ (eq_tau_i[i] * eq_r_i[i]))
        };
        let e_eval = i_dot * eq_eval(&tau_l, rho_lane);
        let gate = a.mul(va.clone(), vb.clone()) + vc.clone();
        if !a.zero(f_outer + gate * e_eval) {
            return Err(BinExtMulError::OuterFinal);
        }

        // Rank-1 inner collapse (`sum_lane eq(rho_lane, lane) == 1`): `const_sum` and `eval_step_weight`
        // run once, in `O(|terms| + slot_vars)`, whatever `B = 2^lane_vars`.
        let const_sum = compute_const_sum(self.system, &eq_r_i, E::ONE, gamma);
        let g2 = gamma.square();
        let target = va + vb * gamma + vc * g2 + A::V::from(const_sum);

        let (rho_step, f_inner) =
            hidden::verify_quad_rounds(a, t, LABEL_SIMD_INNER, target, &proof.inner, SLOT_BIT_VARS + sv)
                .ok_or(BinExtMulError::ProofShape)?;
        let seg_val = a.recv(t, LABEL_SIMD_VAL, &[proof.seg_val]).remove(0);

        let rho_bit = &rho_step[..SLOT_BIT_VARS];
        let rho_slot = &rho_step[SLOT_BIT_VARS..];
        let w_rho = eval_step_weight(
            self.system,
            &eq_r_i,
            &tau_tail_bit,
            &tau_tail_slot,
            rho_bit,
            rho_slot,
            E::ONE,
            gamma,
        );
        if !a.zero(f_inner + seg_val.clone() * w_rho) {
            return Err(BinExtMulError::InnerFinal);
        }

        Ok(vec![(layout.lift(self.seg, &self.full_point(&rho_step, rho_lane)), seg_val)])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hidden::harness::{self, Variant};
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use crate::wiring::WordWiring;
    use dsig_binfield::{BinExt192, BinTarget};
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
        let mut const_rng = XofRng::from_seed([0x11; 32]);
        let c0 = rand_ext(&mut const_rng);
        let c1 = rand_ext(&mut const_rng);
        let c2 = rand_ext(&mut const_rng);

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
        let (k1, k2, k3, k4) = (
            rand_ext(&mut const_rng),
            rand_ext(&mut const_rng),
            rand_ext(&mut const_rng),
            rand_ext(&mut const_rng),
        );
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
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"test-binext-coef");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv)?;
        sv.finish(&opening, &mut tv).expect("the opening of an honest commitment verifies");
        Ok(())
    }

    /// A product by a constant is a coefficient: `s1 = k s0` and `s3 = s0 * k' s2` take no row of
    /// their own for the constants. A witness that drops a coefficient (`s1 = s0`) is refused; with
    /// the coefficients replaced by `1` on both sides (the check removed) the same witness proves.
    /// A stored row has the value of the three forms it was made from, summed as they were written: terms in any order,
    /// on one slot twice, cancelling, with a zero coefficient, on the last slot, or none at all.
    #[test]
    fn rows_have_the_values_of_the_forms_they_were_made_from() {
        let mut rng = XofRng::from_seed([0x5d; 32]);
        let mut sys = BinExtSystem::new(4);
        let last = sys.num_slots() - 1;
        let slots: Vec<BinExt> = (0..=last).map(|_| rand_ext(&mut rng)).collect();
        let mut seg = vec![0; sys.num_slots() * SLOT_WORD_STRIDE];
        for (s, &v) in slots.iter().enumerate() {
            BinExtSystem::write_slot(&mut seg, s, v);
        }
        let mut forms = Vec::new();
        for i in 0..96 {
            forms.push([0, 1, 2].map(|side| {
                let mut lin = BinExtLin::constant(if rng.next_u64() & 1 == 0 { BinExt::ZERO } else { rand_ext(&mut rng) });
                for _ in 0..(i + side) % 7 {
                    let r = rng.next_u64();
                    let coef = match r >> 62 {
                        0 => BinExt::ONE,
                        1 => BinExt::ZERO,
                        _ => rand_ext(&mut rng),
                    };
                    // Few keys, so that they repeat, and always some on the last slot.
                    lin = lin.with_scaled_term([0, 5, last as u32][r as usize % 3], [0, 1, 319, 320][(r >> 8) as usize % 4], coef);
                }
                // A term written twice is no term.
                match lin.terms.first().copied() {
                    Some(t) if i % 5 == 0 => lin.with_scaled_term(t.slot, t.frob, t.coef),
                    _ => lin,
                }
            }));
        }
        for [a, b, c] in &forms {
            sys.push_mul_eq(a.clone(), b.clone(), c.clone());
        }
        assert!(forms.iter().flatten().any(|f| f.terms.is_empty()));
        assert!(sys.num_terms() < forms.iter().flatten().map(|f| f.terms.len()).sum::<usize>());
        for (row, f) in forms.iter().enumerate() {
            let want = [0, 1, 2].map(|side| f[side].eval_slots(&slots));
            assert_eq!(sys.eval_row_with(row, |s| BinExtSystem::read_slot::<BinExt>(&seg, s)), want, "row {row}");
            assert_eq!(sys.eval_row_slots(row, &slots), want, "row {row}");
        }
    }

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
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tp).unwrap();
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
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tv).unwrap();
        sv.run(&co, &dec, &mut tv).unwrap();
        sv.run(&ww, &ww_proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();
        eprintln!("[bench] BinExtMulCo + WordWiring spine: prove={prove_elapsed:?}, verify={:?}", t_ver.elapsed());

        // 1. Wrong product bit in slot 6 -> `OuterFinal` rejection!
        let mut bad_prod = words.clone();
        let p_prod = co.bit_position(&layout, 6, 137);
        bad_prod[p_prod / 64] ^= 1u64 << (p_prod % 64);
        let mut tp1 = BinTranscript::new(b"bad-prod");
        let mut sp1 = SlabProver::commit(layout.clone(), bad_prod, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tp1).unwrap();
        let pr1 = sp1.run(&co, &mut rng, &mut tp1).unwrap();
        let op1 = sp1.open(&mut tp1).unwrap();
        let mut tv1 = BinTranscript::new(b"bad-prod");
        let mut sv1 =
            SlabVerifier::new(layout.clone(), &op1.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tv1).unwrap();
        assert_eq!(sv1.run(&co, &pr1, &mut tv1), Err(SlabError::Coprocessor(BinExtMulError::OuterFinal)));

        // 2. Wrong Frobenius input slot 2 (used under frob=64 and frob=319) -> `OuterFinal` rejection!
        let mut bad_frob = words.clone();
        let p_frob = co.bit_position(&layout, 2, 299);
        bad_frob[p_frob / 64] ^= 1u64 << (p_frob % 64);
        let mut tp2 = BinTranscript::new(b"bad-frob");
        let mut sp2 = SlabProver::commit(layout.clone(), bad_frob, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tp2).unwrap();
        let pr2 = sp2.run(&co, &mut rng, &mut tp2).unwrap();
        let op2 = sp2.open(&mut tp2).unwrap();
        let mut tv2 = BinTranscript::new(b"bad-frob");
        let mut sv2 =
            SlabVerifier::new(layout.clone(), &op2.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tv2).unwrap();
        assert_eq!(sv2.run(&co, &pr2, &mut tv2), Err(SlabError::Coprocessor(BinExtMulError::OuterFinal)));

        // 3. Nonzero high tail bit in `320..511` (`words 5, 6, 7`) -> `InnerFinal` rejection!
        for tail_bit in [320usize, 413, 511] {
            let mut bad_tail = words.clone();
            let p_tail = co.bit_position(&layout, 11, tail_bit);
            bad_tail[p_tail / 64] ^= 1u64 << (p_tail % 64);
            let mut tp3 = BinTranscript::new(b"bad-tail");
            let mut sp3 =
                SlabProver::commit(layout.clone(), bad_tail, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tp3).unwrap();
            let pr3 = sp3.run(&co, &mut rng, &mut tp3).unwrap();
            let op3 = sp3.open(&mut tp3).unwrap();
            let mut tv3 = BinTranscript::new(b"bad-tail");
            let mut sv3 =
                SlabVerifier::new(layout.clone(), &op3.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"bx", &mut tv3).unwrap();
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
                    assert_eq!(BinExtSystem::read_slot::<BinExt>(&words[blk..], s), val);
                }
                assert_eq!(sys.check_witness(&words[blk..]), Ok(()));
            }

            let t0 = Instant::now();
            let mut tp = BinTranscript::new(b"test-simd-bx");
            let mut sp =
                SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"sbx", &mut tp).unwrap();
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
                SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"sbx", &mut tv)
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
                SlabProver::commit(layout.clone(), bad_lane, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"sbx", &mut tp_bad).unwrap();
            let bad_proof = sp_bad.run(&co, &mut rng, &mut tp_bad).unwrap();
            let bad_open = sp_bad.open(&mut tp_bad).unwrap();
            let mut tv_bad = BinTranscript::new(b"test-simd-bx-bad");
            let mut sv_bad =
                SlabVerifier::new(layout.clone(), &bad_open.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"sbx", &mut tv_bad)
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
                SlabProver::commit(layout.clone(), bad_tail, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"sbx", &mut tp_tail).unwrap();
            let tail_proof = sp_tail.run(&co, &mut rng, &mut tp_tail).unwrap();
            let tail_open = sp_tail.open(&mut tp_tail).unwrap();
            let mut tv_tail = BinTranscript::new(b"test-simd-bx-tail");
            let mut sv_tail = SlabVerifier::new(
                layout,
                &tail_open.commitment,
                BinTarget::Everyday80,
                dsig_binfield::Destination::Offchain,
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

    /// Prove `co` on `words` over `E`, send the proof through its bytes and verify it.
    fn run_simd<E: crate::intmul::MulField>(layout: &Layout, co: &SimdBinExtMulCo<'_, E>, words: &[u64]) -> Result<(), SlabError<BinExtMulError>> {
        let (target, dest) = (BinTarget::Everyday80, dsig_binfield::Destination::Offchain);
        let mut tp = BinTranscript::new(b"test-simd-bx-over");
        let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), target, dest, b"sbx", &mut tp).unwrap().over::<E>();
        let proof = sp.run(co, &mut XofRng::from_seed([0x19; 32]), &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let bytes = proof.to_bytes();
        let decoded = SimdBinExtMulProof::<E>::decode(&bytes).expect("the proof decodes");
        assert_eq!(decoded, proof);
        assert!(SimdBinExtMulProof::<E>::decode(&bytes[..bytes.len() - 1]).is_none());
        let mut tv = BinTranscript::new(b"test-simd-bx-over");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, dest, b"sbx", &mut tv).unwrap().over::<E>();
        sv.run(co, &decoded, &mut tv)?;
        sv.finish(&opening, &mut tv).map_err(SlabError::from)
    }

    /// A slot's limbs in `GF(2^192)`: `sum c_l Y^l` with `Y^3 = Y + 1`, which takes the `GF(2^320)`
    /// product of two values of degree below three to their product; in `GF(2^320)`, the limbs.
    #[test]
    fn limbs_in_a_field_are_the_powers_of_y() {
        let mut rng = XofRng::from_seed([0x71; 32]);
        let x = rand_ext(&mut rng);
        assert_eq!(limbs_in::<BinExt>(&x.0), x);
        let y = <BinExt192 as ChallengeField>::Y;
        let mut pow = BinExt192::ONE;
        let mut want = BinExt192::ZERO;
        for c in x.0 {
            want ^= BinExt192::from_gf64(c) * pow;
            pow *= y;
        }
        assert_eq!(limbs_in::<BinExt192>(&x.0), want);
        for _ in 0..32 {
            let (a, b) = (low3(rand_ext(&mut rng)), low3(rand_ext(&mut rng)));
            assert_eq!(limbs_in::<BinExt192>(&(a * b).0), limbs_in::<BinExt192>(&a.0) * limbs_in::<BinExt192>(&b.0));
        }
    }

    /// `x` with its limbs 3 and 4 cleared: a value of `GF(2^192)` in a slot.
    fn low3(x: BinExt) -> BinExt {
        BinExt([x.0[0], x.0[1], x.0[2], GF2_64::ZERO, GF2_64::ZERO])
    }

    /// Products of `GF(2^192)` values in several lanes, over `GF(2^192)`, in lanes that are the slot
    /// block and in lanes twice as long, for systems whose rows are a power of two and not, with more
    /// lanes than slots and fewer. A slot of five limbs is equal to its reduction there and not over
    /// `GF(2^320)`. A changed factor, product or tail word is refused.
    #[test]
    fn simd_binext_mul_co_over_gf192() {
        let mut rng = XofRng::from_seed([0x92; 32]);
        let (k, c) = (BinExt::from_gf64(GF2_64(rng.next_u64())), BinExt::from_gf64(GF2_64(rng.next_u64())));
        // Slots `x, y, p, q, w, v`: `x y = p`, `(k x + c) (y + p') = q` with `p'` the slot `v`, `w = v`.
        let mut sys = BinExtSystem::new(3);
        sys.push_mul_eq(BinExtLin::slot(0), BinExtLin::slot(1), BinExtLin::slot(2));
        sys.push_mul_eq(
            BinExtLin::zero().with_scaled_term(0, 0, k).with_const(c),
            BinExtLin::slot(1).with_slot(5),
            BinExtLin::slot(3),
        );
        let products = sys.clone();
        sys.push_linear_eq(BinExtLin::slot(4).with_slot(5));
        let mut padded = sys.clone();
        padded.pad_to_power_of_two();
        for (sys, lane_vars, extra) in [(&sys, 1usize, 1usize), (&sys, 4, 0), (&padded, 1, 0), (&padded, 4, 1)] {
            let lane_bit_vars = SLOT_BIT_VARS + sys.slot_vars + extra;
            let layout = Layout::new(&[("bx", lane_bit_vars + lane_vars)]).unwrap();
            let seg = SegId(0);
            let wide = SimdBinExtMulCo::from_seg_bound(&layout, seg, sys, lane_vars, lane_bit_vars, extra).unwrap();
            let co = wide.clone().over::<BinExt192>().unwrap();
            assert_eq!(co.transparent_shape(&layout), wide.transparent_shape(&layout));
            let mut words = vec![0u64; layout.words()];
            for lane in 0..1usize << lane_vars {
                let (x, y) = (low3(rand_ext(&mut rng)), low3(rand_ext(&mut rng)));
                let w = rand_ext(&mut rng);
                let r = limbs_in::<BinExt192>(&w.0).0;
                let v = BinExt([r[0], r[1], r[2], GF2_64::ZERO, GF2_64::ZERO]);
                assert_ne!(w, v);
                let at = layout.word_range(seg).start + co.lane_slot_word(lane, 0, 0);
                for (s, val) in [x, y, x * y, (k * x ^ c) * (y ^ v), w, v].into_iter().enumerate() {
                    BinExtSystem::write_slot(&mut words[at..], s, val);
                }
            }
            assert_eq!(run_simd(&layout, &co, &words), Ok(()));
            assert_eq!(run_simd(&layout, &wide, &words), Err(SlabError::Coprocessor(BinExtMulError::OuterFinal)), "w = v is of GF(2^192)");
            let lane = (1 << lane_vars) - 1;
            for (slot, bit, err) in [
                (0, 70, BinExtMulError::OuterFinal),  // a factor
                (0, 200, BinExtMulError::OuterFinal), // a factor's fourth limb
                (2, 130, BinExtMulError::OuterFinal), // a product
                (3, 319, BinExtMulError::OuterFinal), // a product's last limb
                (1, 320, BinExtMulError::InnerFinal), // the three tail words
                (6, 447, BinExtMulError::InnerFinal),
                (7, 511, BinExtMulError::InnerFinal),
            ] {
                let mut bad = words.clone();
                let at = co.bit_position(&layout, lane, slot, bit);
                bad[at / 64] ^= 1 << (at % 64);
                assert_eq!(run_simd(&layout, &co, &bad), Err(SlabError::Coprocessor(err)), "slot {slot} bit {bit}");
            }
        }

        // The products alone hold in both fields.
        let layout = Layout::new(&[("bx", SLOT_BIT_VARS + 3 + 2)]).unwrap();
        let wide = SimdBinExtMulCo::new(&layout, "bx", &products, 2).unwrap();
        let mut words = vec![0u64; layout.words()];
        for lane in 0..4 {
            let (x, y) = (low3(rand_ext(&mut rng)), low3(rand_ext(&mut rng)));
            let at = wide.lane_slot_word(lane, 0, 0);
            for (s, val) in [x, y, x * y, (k * x ^ c) * y].into_iter().enumerate() {
                BinExtSystem::write_slot(&mut words[at..], s, val);
            }
        }
        assert_eq!(run_simd(&layout, &wide, &words), Ok(()));
        assert_eq!(run_simd(&layout, &wide.over::<BinExt192>().unwrap(), &words), Ok(()));
    }

    /// A Frobenius term, or a coefficient or constant outside `GF(2^64)`, has no meaning over
    /// `GF(2^192)`: the coprocessor is refused there and runs over `GF(2^320)`.
    #[test]
    fn a_system_of_gf320_is_refused_over_gf192() {
        let layout = Layout::new(&[("bx", SLOT_BIT_VARS + 1 + 1)]).unwrap();
        let over = |lin: BinExtLin| {
            let mut sys = BinExtSystem::new(1);
            sys.push_mul_eq(BinExtLin::slot(0), lin, BinExtLin::slot(1));
            let co = SimdBinExtMulCo::new(&layout, "bx", &sys, 1).unwrap();
            assert!(co.clone().over::<BinExt>().is_ok());
            co.over::<BinExt192>().map(|_| ())
        };
        let small = BinExt::from_gf64(GF2_64(u64::MAX));
        assert_eq!(over(BinExtLin::slot(0).with_const(small)), Ok(()));
        assert_eq!(over(BinExtLin::zero().with_scaled_term(1, 0, small)), Ok(()));
        for frob in [1, 64, 192, 319] {
            assert_eq!(over(BinExtLin::slot_frob(0, frob)), Err(BinExtMulError::Field), "frob {frob}");
        }
        for limb in 1..5 {
            let mut c = small;
            c.0[limb] = GF2_64(2);
            assert_eq!(over(BinExtLin::zero().with_scaled_term(0, 0, c)), Err(BinExtMulError::Field), "coefficient limb {limb}");
            assert_eq!(over(BinExtLin::slot(0).with_const(c)), Err(BinExtMulError::Field), "constant limb {limb}");
        }
    }

    #[test]
    fn binext_mul_and_simd_hidden_roundtrip_refusals_and_two_witnesses() {
        let mut rng = XofRng::from_seed([0x88; 32]);
        let (mut sys, slots_a) = sample_system_and_slots(&mut rng);
        sys.pad_to_power_of_two();
        let (mut sys_b, slots_b) = sample_system_and_slots(&mut rng);
        sys_b.pad_to_power_of_two();
        assert_eq!(sys, sys_b);

        // 1. Single-lane `BinExtMulCo` under `run_hidden`: roundtrip on both PCS modes, refusals
        //    (wrong product -> check 0 `OuterFinal`; nonzero tail bit -> check 1 `InnerFinal`),
        //    proof tamper, and two witnesses under one view.
        let layout = Layout::new(&[("bx", BinExtMulCo::segment_vars(&sys))]).unwrap();
        let co = BinExtMulCo::new(&layout, "bx", &sys).unwrap();
        let pack_single = |slots: &[BinExt]| {
            let mut words = vec![0u64; layout.words()];
            let r = layout.word_range(co.seg);
            for (idx, &v) in slots.iter().enumerate() {
                BinExtSystem::write_slot(&mut words[r.clone()], idx, v);
            }
            words
        };
        let words_a = pack_single(&slots_a);
        let words_b = pack_single(&slots_b);
        {
            let proof = harness::run(&layout, &words_a, &co, Variant::default())
                .unwrap_or_else(|e| panic!("BinExtMulCo: {e}"));
            assert_eq!(proof.added_bytes(), 3 * BIN_EXT_BYTES);
            let err = harness::run_changed(&layout, &words_a, &co, Variant::default(), &|p| {
                p.inner.finals[0] += BinExt::ONE;
            })
            .unwrap_err();
            assert!(err.starts_with("finish: "), "{err}");
        }
        let mut bad_prod = words_a.clone();
        let p_prod = co.bit_position(&layout, 9, 44);
        bad_prod[p_prod / 64] ^= 1u64 << (p_prod % 64);
        harness::false_table_outcomes(&layout, &bad_prod, &co, 0);

        let mut bad_tail = words_a.clone();
        let p_tail = co.bit_position(&layout, 4, 450);
        bad_tail[p_tail / 64] ^= 1u64 << (p_tail % 64);
        harness::false_table_outcomes(&layout, &bad_tail, &co, 1);

        let sent_single = |p: &BinExtMulProof| {
            let mut v = Vec::new();
            v.extend(p.outer.iter().flatten().copied());
            v.extend(p.finals);
            v.extend(p.inner.iter().flatten().copied());
            v.push(p.seg_val);
            v
        };
        harness::one_view_two_witnesses(&layout, &co, &words_a, &words_b, &sent_single);

        // 2. Multi-lane `SimdBinExtMulCo` (with non-zero block offset, as in a `sem_vm` region)
        //    under `run_hidden`: roundtrip, refusals, tamper, and two witnesses under one view.
        let c_pub = rand_ext(&mut rng);
        let mut simd_sys = BinExtSystem::new(2);
        simd_sys.push_mul_eq(BinExtLin::slot(0), BinExtLin::slot_frob(1, 64), BinExtLin::slot(2));
        simd_sys.push_mul_eq(
            BinExtLin::slot_frob(2, 3).with_const(c_pub),
            BinExtLin::slot_frob(0, 129),
            BinExtLin::slot(3),
        );
        simd_sys.pad_to_power_of_two();
        let lane_vars = 2usize;
        let lane_bit_vars = SLOT_BIT_VARS + simd_sys.slot_vars + 1;
        let simd_layout = Layout::new(&[("simd_bx", lane_bit_vars + lane_vars)]).unwrap();
        let simd_co = SimdBinExtMulCo::from_seg(
            &simd_layout,
            simd_layout.id("simd_bx").unwrap(),
            &simd_sys,
            lane_vars,
            lane_bit_vars,
            1,
        )
        .unwrap();
        let make_simd_table = |rng: &mut XofRng| {
            let mut words = vec![0u64; simd_layout.words()];
            let r = simd_layout.word_range(simd_co.seg);
            for w in &mut words[r.clone()] {
                *w = rng.next_u64();
            }
            for lane in 0..simd_co.num_lanes() {
                let x0 = rand_ext(rng);
                let x1 = rand_ext(rng);
                let x2 = x0 * apply_frob(x1, 64);
                let x3 = (apply_frob(x2, 3) ^ c_pub) * apply_frob(x0, 129);
                let blk = r.start + simd_co.lane_slot_word(lane, 0, 0);
                for (s, val) in [x0, x1, x2, x3].into_iter().enumerate() {
                    BinExtSystem::write_slot(&mut words[blk..], s, val);
                }
            }
            words
        };
        let simd_a = make_simd_table(&mut rng);
        let simd_b = make_simd_table(&mut rng);
        {
            let proof = harness::run(&simd_layout, &simd_a, &simd_co, Variant::default())
                .unwrap_or_else(|e| panic!("SimdBinExtMulCo: {e}"));
            assert_eq!(proof.added_bytes(), 3 * BIN_EXT_BYTES);
            let err = harness::run_changed(&simd_layout, &simd_a, &simd_co, Variant::default(), &|p| {
                p.inner.seg_val += BinExt::ONE;
            })
            .unwrap_err();
            assert!(err.starts_with("finish: "), "{err}");
        }
        let mut simd_bad_prod = simd_a.clone();
        let p = simd_co.bit_position(&simd_layout, 3, 3, 211);
        simd_bad_prod[p / 64] ^= 1u64 << (p % 64);
        harness::false_table_outcomes(&simd_layout, &simd_bad_prod, &simd_co, 0);

        let mut simd_bad_tail = simd_a.clone();
        let p = simd_co.bit_position(&simd_layout, 2, 1, 385);
        simd_bad_tail[p / 64] ^= 1u64 << (p % 64);
        harness::false_table_outcomes(&simd_layout, &simd_bad_tail, &simd_co, 1);

        let sent_simd = |p: &SimdBinExtMulProof| {
            let mut v = Vec::new();
            v.extend(p.outer.iter().flatten().copied());
            v.extend(p.finals);
            v.extend(p.inner.iter().flatten().copied());
            v.push(p.seg_val);
            v
        };
        harness::one_view_two_witnesses(&simd_layout, &simd_co, &simd_a, &simd_b, &sent_simd);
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

//! Sums of products of committed bit runs, argued in the exponent of `E^*` for the challenge field
//! `E` ([`IntMulCo`], at `GF(2^320)` or `GF(2^192)`: [`MulField`]), and the RFC 8439 Poly1305 step
//! helpers ([`Poly1305Step`]).
//!
//! Below, `bits` is the field's `log2 |E|` (320 or 192) and the order of its group `2^bits - 1`;
//! the formulas are written at 320.
//!
//! # Relation
//!
//! A row (Lean `Dsig.Compiler.SlabSum.SumRow`) names runs of bits of one segment of 64-bit words,
//! each a little-endian run of whole words read in place (the last word of a run may be used in
//! part), and its [`SumShape`] gives every run's width and every term's weight. The coprocessor
//! enforces, for every row,
//!
//! `sum_k weight_k a_k b_k = sum_j weight_j c_j   (mod 2^320 - 1)`.
//!
//! When neither side can reach `2^320 - 1` that is the equation over the integers (Lean
//! `SumRow.exact`); [`MulShape`] is that case for one product, `a * b = c` with
//! `a_bits + b_bits <= 320` and `c_bits <= 319`. A weight `2^320 - 1 - u` puts `u c` on the left
//! ([`weight_neg`]). A product wider than the order is completed by a second row modulo a power
//! of two (Lean `SlabSum.eq_of_row_and_low`; `Dsig.Curves.Fp25519.fieldMul` is two such rows).
//! Nothing is committed for the argument per row: no copy of the operands, no power of the
//! generator.
//!
//! One coprocessor carries several GROUPS of rows ([`IntMulPart`], [`IntMulCo::batch`]), each of
//! one shape, all over the same `2^n` rows (a group with fewer rows has padding rows, which read
//! no word). Everything but each group's own tree leaves and columns is paid once per
//! coprocessor: one batched tree reduction from the root, one Frobenius sum-check, one batched
//! tree reduction of the products' bases, one bit sum-check and one gather per segment. The mask
//! segment holds one field element (`E::WORDS` words) per bit of every `b`, densely, from its first
//! word ([`mask_vars_in`]); words past those of a larger one are read by nothing.
//!
//! # Argument
//!
//! With `g` of order `2^bits - 1` ([`ChallengeField::GENERATOR`], [`verify_generator_order`]) and `sel(z, v) = 1 + z (v + 1)`,
//! product trees over `2^n` rows `x`:
//!
//! * variable base, one tree per group, its leaf columns `c = (k, i)` in the order of the group's
//!   products: `V[x] = prod_c sel(b_k[x, i], g^(weight_k a_k 2^i)) = g^(sum_k weight_k a_k b_k)`;
//! * linear, one tree per group, its leaves in the order of the runs:
//!   `C[x] = prod_j prod_s sel(c_j[x, s], g^(weight_j 2^s)) = g^(sum_j weight_j c_j)`;
//! * base, one tree per product:
//!   `Abar_k[x] = prod_s sel(a_k[x, s], g^(weight_k 2^(s + b_bits_k - 1))) = g^(weight_k a_k 2^(b_bits_k - 1))`.
//!
//! `V = C` on every row of a group is its relation (Lean
//! `Dsig.Spine.IntMulExponent.sumRow_sat_iff_roots`). The reduction, after Binius64's (blueprint
//! section 4.5), with the Frobenius step turned so that it never squares a hidden value:
//!
//! 1. **Root.** At a random row point `r0` the prover sends, per group, `y0`, claimed to be both
//!    `V~(r0)` and `C~(r0)`.
//! 2. **Trees.** A batched tree reduction ([`prove_batch`]) takes every group's variable-base and
//!    linear trees from `r0` to a claim on each tree's leaves: per layer a challenge `beta`, one
//!    cubic sum-check of `sum_y eq(point, y) sum_t beta^t a_t[y] b_t[y]` over the trees still
//!    running, their children and a line challenge.
//! 3. **Leaf columns.** The prover sends `sHat_c = LV~(c, r1) + q_c` for every column `c` of every
//!    group, in the clear: `q_c` is column `c`'s field element of the mask segment, committed with
//!    the table and used nowhere else in the clear, so `sHat_c` is uniform. That a group's columns
//!    interpolate to its tree's leaf claim is a linear claim on the mask (`A`).
//! 4. **Frobenius step.** `j = b_bits_k - 1 - i` squarings of column `(k, i)` are a sum over rows
//!    of `1 + b_k[x, i] (Abar_k[x] + 1)` with the row weights of its group's leaf point squared
//!    `j` times (Lean `twisted_leaf_column`). The verifier squares the public `sHat_c`; the
//!    squarings of `q_c` are a linear form in the mask bits (`C`), whose batched value the prover
//!    sends. One degree-3 sum-check over rows, batched over all columns by `eq(gamma, c)`, ends
//!    at `r2`; the prover sends `Abar_k~(r2)` and `B_k = sum_i W_(k,i)(r2) b_k~(i, r2)` for every
//!    product, and the check is `sum_c W_c(r2) + sum_k (Abar_k~(r2) + 1) B_k`.
//! 5. **Base trees.** The roots `Abar_k~(r2)` start a second batched tree reduction. Each leaf
//!    claim plus one is a public linear form in the bits of the runs at the tree's row point
//!    (`L_A` for an `a`, `L_C` for a group's linear runs), as `B_k` is in `b_k`.
//! 6. **Bits.** The `L_A`, `L_C`, `B_k` and the mask claims `A` (one per group) and `C`, batched
//!    by the powers of `eta`, are a sum over the six variables `j` of a bit within its word of
//!    `sum_(R, u) w_(R,u)(j) S_(R,u)(j)`, `w` the batched public coefficients of bit `64 u + j` of
//!    run `R` (a mask column's five words are runs with no rows) and `S` that bit's evaluation at
//!    the run's row point. A degree-2 sum-check over `j` ends at `theta` with one weight
//!    `w~_(R,u)(theta)` per word of every run: nothing is sent per bit.
//! 7. **Gathers.** The prover sends the mask's part of that claim. The rest is one sum over the
//!    segment's words of `Omega[w] * bits~(theta, w)`, with `Omega[w]` the sum over the rows and
//!    run words that read word `w` of `w~_(R,u)(theta)` times the row weight, and the mask's part
//!    the same sum over the mask's words. One degree-2 sum-check each gives the claim on the
//!    segment and the claim on the mask.
//!
//! The verifier takes one product of two sent values per tree and layer and one per product term
//! for the Frobenius step, and is otherwise linear in what the prover sent, so the coprocessor
//! runs unchanged in the hiding mode ([`crate::hidden`]).
//!
//! # Soundness
//!
//! A false row of a group makes its `V != C` as vectors, so its `y0` differs from `V~(r0)` or
//! `C~(r0)` except on `n / 2^320` of the `r0`. A layer of a batched tree reduction over `T` trees
//! and `d` variables lets a false claim through with probability at most `(T - 1 + 3 d + 1) / 2^320`;
//! the column batching `kb / 2^320`, the Frobenius sum-check `3 n / 2^320`, the batching of the
//! `2K + 2G + 1` bit claims `(2K + 2G) / 2^320`, the bit sum-check `12 / 2^320`, the gathers
//! `2 (m + mm) / 2^320` for `2^m` segment words and `2^mm` mask words. Lean proves the sum of
//! these, `Dsig.Spine.IntMulExponent.errorNumerator`, for the receiver composed step by step
//! (`Dsig.Spine.IntMulSound.Compose`, `Plan.chain`): `Dsig.Spine.IntMulSound.chain_count_field`
//! (in `Dsig.Spine.IntMulSound.Sound`) says that for every prover strategy, if some row of some
//! group of the committed segment does not hold, the challenge tuples on which the receiver
//! accepts with true evaluation claims on the segment and the mask are at most
//! `errorNumerator / |S|` of them. `verify_in` binds the public header
//! and runs the receiver `Dsig.Verifier.IntMulC.receive`
//! on the groups' statement words and the proof's values in the order it takes them, in Rust
//! (`crate::native::intmul`), which no theorem covers and the tests hold equal to the compiled Lean
//! (`crate::intmul_lean`); the Lean definition's kernels
//! are proved equal to their sums at the ring model (`Dsig.Verifier.IntMulCSound`) and its
//! sum-check rounds equal to `Plan.chain`'s (`Dsig.Verifier.IntMulCDyn`). Over either field the
//! count is `chain_count_field` and `Dsig.Verifier.IntMulCReceiveSound.receive_count_field` (`|S| =
//! 2^bits`); the generators' orders are `Dsig.Spine.IntMulOrder.generator_hasOrder` (320) and
//! `Dsig.Spine.IntMulOrder.F192.generator_hasOrder` (192). The rows' maps to words are bound into the
//! transcript by their digest before the first challenge, and the shapes by their widths and
//! weights.

use std::borrow::Cow;
use std::marker::PhantomData;
use std::sync::OnceLock;

use dsig_binfield::ext::{
    dot, fold_pair_slice, fold_slice, mul_slice, pair_dot_diff, pair_products_c02, scale_slice, weighted_pair_products,
    weighted_pair_products_01inf,
};
use dsig_binfield::poly::{WordBitMap, eq_eval, eq_table};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField, GF2_64};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::flat_lean::Receivers;
use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::intmul_lean::{self, GroupRows, GroupWords, Labels};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/intmul";
const LABEL_ROWS: &[u8] = b"dsig-spine/intmul/rows";
const LABEL_ROOT: &[u8] = b"dsig-spine/intmul/root";
const LABEL_TREES_ROUND: &[u8] = b"dsig-spine/intmul/trees/round";
const LABEL_TREES_CHILDREN: &[u8] = b"dsig-spine/intmul/trees/children";
const LABEL_COLUMNS: &[u8] = b"dsig-spine/intmul/columns";
const LABEL_TWIST_MASK: &[u8] = b"dsig-spine/intmul/twist/mask";
const LABEL_TWIST: &[u8] = b"dsig-spine/intmul/twist";
const LABEL_TWIST_FINALS: &[u8] = b"dsig-spine/intmul/twist/finals";
const LABEL_BASE_ROUND: &[u8] = b"dsig-spine/intmul/base/round";
const LABEL_BASE_CHILDREN: &[u8] = b"dsig-spine/intmul/base/children";
const LABEL_BITS: &[u8] = b"dsig-spine/intmul/bits";
const LABEL_MASK_PART: &[u8] = b"dsig-spine/intmul/mask/part";
const LABEL_GATHER: &[u8] = b"dsig-spine/intmul/gather";
const LABEL_GATHER_VAL: &[u8] = b"dsig-spine/intmul/gather/val";
const LABEL_MASK: &[u8] = b"dsig-spine/intmul/mask";
const LABEL_MASK_VAL: &[u8] = b"dsig-spine/intmul/mask/val";

/// The transcript label of each message tag of the compiled receiver (`IntMulC.receive`, tags as
/// `Dsig.Spine.IntMulSound.Plan.chain`), and whether the message is public: only the columns.
pub(crate) const LABELS: Labels = &[
    Some((LABEL_ROOT, false)),
    None,
    None,
    Some((LABEL_COLUMNS, true)),
    Some((LABEL_TWIST_MASK, false)),
    Some((LABEL_TWIST_FINALS, false)),
    Some((LABEL_TWIST, false)),
    None,
    None,
    None,
    Some((LABEL_TREES_ROUND, false)),
    Some((LABEL_TREES_CHILDREN, false)),
    Some((LABEL_BASE_ROUND, false)),
    Some((LABEL_BASE_CHILDREN, false)),
    None,
    None,
    Some((LABEL_BITS, false)),
    Some((LABEL_GATHER, false)),
    Some((LABEL_GATHER_VAL, false)),
    Some((LABEL_MASK_PART, false)),
    Some((LABEL_MASK, false)),
    Some((LABEL_MASK_VAL, false)),
];

/// Bits of the strict tiers' field `GF(2^320)`, whose order `2^320 - 1` the default shapes
/// ([`mask_vars`], [`MulShape::mask_segment_vars`], [`SumShape::holds`]) are written for.
const ORDER_BITS: usize = <BinExt as ChallengeField>::BITS;
/// Variables of a bit within its 64-bit word.
const BIT_VARS: usize = 6;
/// Smallest piece of a slice kernel handed to a worker.
const GRAIN: usize = 1 << 9;
/// Rows a per-row chain (a squaring chain, a table product) advances together, one slice kernel
/// per step.
const ROW_BLOCK: usize = 32;

// ------------------------------------------------------------------------------------------------
// The fields, the generator and its tables
// ------------------------------------------------------------------------------------------------

/// A challenge field the multiplier runs at: its exponent group is `E^*`, of order
/// `2^BITS - 1`, generated by [`ChallengeField::GENERATOR`]. Implemented for [`BinExt`] (the strict
/// tiers) and [`BinExt192`] (Everyday80); the tables are computed once per field.
pub trait MulField: ChallengeField {
    /// `g^(2^s)` for `s < BITS` (`g^(2^BITS) = g`).
    fn g_pow2() -> &'static [Self];
    /// `basis(t)^(2^j)` for `j, t < BITS`, row `j` at `[BITS j ..]`.
    fn basis_frobenius() -> &'static [Self];
    /// `2 GRAIN` ones: a chunk of a half past its stored values.
    fn ones() -> &'static [Self];
}

fn g_pow2_table<E: ChallengeField>() -> Vec<E> {
    let mut cur = E::GENERATOR;
    (0..E::BITS)
        .map(|_| {
            let v = cur;
            cur = cur.square();
            v
        })
        .collect()
}

fn basis_frobenius_table<E: ChallengeField>() -> Vec<E> {
    let mut out = Vec::with_capacity(E::BITS * E::BITS);
    let mut cur: Vec<E> = (0..E::BITS).map(E::basis).collect();
    for _ in 0..E::BITS {
        out.extend_from_slice(&cur);
        for x in &mut cur {
            *x = x.square();
        }
    }
    out
}

macro_rules! mul_field {
    ($e:ty) => {
        impl MulField for $e {
            fn g_pow2() -> &'static [Self] {
                static TAB: OnceLock<Vec<$e>> = OnceLock::new();
                TAB.get_or_init(g_pow2_table::<$e>)
            }
            fn basis_frobenius() -> &'static [Self] {
                static TAB: OnceLock<Vec<$e>> = OnceLock::new();
                TAB.get_or_init(basis_frobenius_table::<$e>)
            }
            fn ones() -> &'static [Self] {
                static ONES: [$e; 2 * GRAIN] = [<$e>::ONE; 2 * GRAIN];
                &ONES
            }
        }
    };
}
mul_field!(BinExt);
mul_field!(BinExt192);

/// Certify that `E`'s generator has exact multiplicative order `2^BITS - 1` from its factor list
/// ([`dsig_binfield::ext::has_full_order`]; Lean `ChallengeField.generator_hasOrder`).
pub fn verify_generator_order<E: ChallengeField>() -> bool {
    dsig_binfield::ext::has_full_order(E::GENERATOR)
}

/// `x^(2^j)`.
pub(crate) fn frobenius<E: ChallengeField>(mut x: E, j: usize) -> E {
    for _ in 0..j {
        x = x.square();
    }
    x
}

// ------------------------------------------------------------------------------------------------
// 130-bit and 260-bit unsigned integer arithmetic and the Poly1305 step helper
// ------------------------------------------------------------------------------------------------

/// Unsigned 130-bit integer `[u64; 3]` (`limbs[2] < 4`, little-endian).
pub type U130 = [u64; 3];
/// Unsigned 260-bit integer `[u64; 5]` (`limbs[4] < 16`, little-endian).
pub type U260 = [u64; 5];

/// Exact unsigned 64×64→128 multiplication helper.
#[inline]
pub const fn mul_u64_to_u128(a: u64, b: u64) -> u128 {
    (a as u128).wrapping_mul(b as u128)
}

/// Multiply two 130-bit unsigned integers `a, b < 2^130` exactly into a 260-bit integer `< 2^260`.
pub fn mul_u130(a: U130, b: U130) -> U260 {
    assert!(a[2] < 4 && b[2] < 4, "inputs must be < 2^130");
    let mut out = [0u64; 5];
    for i in 0..3 {
        let mut carry = 0u128;
        for j in 0..3 {
            let idx = i + j;
            if idx < 5 {
                let prod = (a[i] as u128)
                    .wrapping_mul(b[j] as u128)
                    .wrapping_add(out[idx] as u128)
                    .wrapping_add(carry);
                out[idx] = prod as u64;
                carry = prod >> 64;
            }
        }
        if i + 3 < 5 {
            out[i + 3] = out[i + 3].wrapping_add(carry as u64);
        }
    }
    debug_assert!(out[4] < 16);
    out
}

/// One 130×130-bit multiplication witness `a * b = c`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntMulInstance {
    pub a: U130,
    pub b: U130,
    pub c: U260,
}

impl IntMulInstance {
    pub fn from_ab(a: U130, b: U130) -> Self {
        Self { a, b, c: mul_u130(a, b) }
    }

    pub fn holds(&self) -> bool {
        self.a[2] < 4 && self.b[2] < 4 && self.c[4] < 16 && mul_u130(self.a, self.b) == self.c
    }
}

/// Poly1305 prime `p = 2^130 - 5` in little-endian 64-bit limbs.
pub const POLY1305_P: U130 = [0xFFFF_FFFF_FFFF_FFFB, 0xFFFF_FFFF_FFFF_FFFF, 0x3];

fn cmp_u130(x: U130, y: U130) -> core::cmp::Ordering {
    for i in (0..3).rev() {
        if x[i] != y[i] {
            return x[i].cmp(&y[i]);
        }
    }
    core::cmp::Ordering::Equal
}

fn add_u130(x: U130, y: U130) -> U130 {
    let (s0, c0) = x[0].overflowing_add(y[0]);
    let (s1a, c1a) = x[1].overflowing_add(y[1]);
    let (s1, c1b) = s1a.overflowing_add(c0 as u64);
    let s2 = x[2].wrapping_add(y[2]).wrapping_add((c1a || c1b) as u64);
    [s0, s1, s2]
}

fn sub_u130(x: U130, y: U130) -> U130 {
    let (d0, b0) = x[0].overflowing_sub(y[0]);
    let (d1a, b1a) = x[1].overflowing_sub(y[1]);
    let (d1, b1b) = d1a.overflowing_sub(b0 as u64);
    let d2 = x[2].wrapping_sub(y[2]).wrapping_sub((b1a || b1b) as u64);
    [d0, d1, d2]
}

fn add_u260(x: U260, y: U260) -> U260 {
    let mut out = [0u64; 5];
    let mut carry = 0u128;
    for i in 0..5 {
        let v = (x[i] as u128).wrapping_add(y[i] as u128).wrapping_add(carry);
        out[i] = v as u64;
        carry = v >> 64;
    }
    debug_assert_eq!(carry, 0);
    out
}

/// Divide a 260-bit integer `x < 2^260` by `p = 2^130 - 5`, returning `(q, rem)` with
/// `x == q * p + rem` and `rem < p`.
fn div_rem_poly1305(x: U260) -> (U130, U130) {
    let split130 = |v: U260| -> (U130, U130) {
        let lo = [v[0], v[1], v[2] & 3];
        let hi = [
            (v[2] >> 2) | (v[3] << 62),
            (v[3] >> 2) | (v[4] << 62),
            v[4] >> 2,
        ];
        (lo, hi)
    };
    let (mut rem_u260, mut q) = {
        let (lo, hi) = split130(x);
        let five_hi = mul_u130(hi, [5, 0, 0]);
        (add_u260([lo[0], lo[1], lo[2], 0, 0], five_hi), hi)
    };
    while rem_u260[3] != 0 || rem_u260[4] != 0 || rem_u260[2] >= 4 {
        let (lo, hi) = split130(rem_u260);
        q = add_u130(q, hi);
        let five_hi = mul_u130(hi, [5, 0, 0]);
        rem_u260 = add_u260([lo[0], lo[1], lo[2], 0, 0], five_hi);
    }
    let mut rem = [rem_u260[0], rem_u260[1], rem_u260[2]];
    while cmp_u130(rem, POLY1305_P) != core::cmp::Ordering::Less {
        rem = sub_u130(rem, POLY1305_P);
        q = add_u130(q, [1, 0, 0]);
    }
    (q, rem)
}

/// One Poly1305 MAC block step `((acc + block) mod p) * r_clamped = q * (2^130 - 5) + acc_next`,
/// reducing each Poly1305 step to one 130-bit multiplication row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poly1305Step {
    pub acc: U130,
    pub block: U130,
    /// `(acc + block) mod (2^130 - 5) < 2^130`.
    pub sum_mod_p: U130,
    pub sum_carry: bool,
    /// Exact integer product `sum_mod_p * r_clamped < 2^260`.
    pub product: U260,
    /// Exact quotient `q = product / (2^130 - 5) < 2^125`.
    pub quotient: U130,
    /// Next accumulator `acc_next = product mod (2^130 - 5) < 2^130 - 5`.
    pub acc_next: U130,
}

/// Alias matching the Poly1305 block helper name.
pub type Poly1305Block = Poly1305Step;

impl Poly1305Step {
    /// Compute one Poly1305 step from `(acc, block, r_clamped)`.
    pub fn compute(acc: U130, block: U130, r_clamped: U130) -> Self {
        let raw_sum = add_u130(acc, block);
        let (sum_mod_p, sum_carry) = if cmp_u130(raw_sum, POLY1305_P) != core::cmp::Ordering::Less {
            (sub_u130(raw_sum, POLY1305_P), true)
        } else {
            (raw_sum, false)
        };
        let product = mul_u130(sum_mod_p, r_clamped);
        let (quotient, acc_next) = div_rem_poly1305(product);
        Self { acc, block, sum_mod_p, sum_carry, product, quotient, acc_next }
    }

    /// Check all integer equations of this Poly1305 step (`sum_mod_p < p`, `acc_next < p`,
    /// `sum_mod_p * r_clamped == product == quotient * (2^130 - 5) + acc_next`).
    pub fn check(&self, r_clamped: U130) -> bool {
        let raw_sum = add_u130(self.acc, self.block);
        let expect_sum = if self.sum_carry { sub_u130(raw_sum, POLY1305_P) } else { raw_sum };
        if expect_sum != self.sum_mod_p || cmp_u130(self.sum_mod_p, POLY1305_P) != core::cmp::Ordering::Less {
            return false;
        }
        if cmp_u130(self.acc_next, POLY1305_P) != core::cmp::Ordering::Less {
            return false;
        }
        let prod = mul_u130(self.sum_mod_p, r_clamped);
        if prod != self.product {
            return false;
        }
        let rhs = add_u260(mul_u130(self.quotient, POLY1305_P), [self.acc_next[0], self.acc_next[1], self.acc_next[2], 0, 0]);
        prod == rhs
    }

    /// The step's multiplication witness (`r_clamped * sum_mod_p = product`).
    pub fn to_intmul_instance(&self, r_clamped: U130) -> IntMulInstance {
        IntMulInstance { a: r_clamped, b: self.sum_mod_p, c: self.product }
    }
}

/// Clamp the 16-byte Poly1305 `r` key per RFC 8439 §2.5.
pub fn clamp_poly1305_r(r_bytes: &[u8; 16]) -> U130 {
    let mut b = *r_bytes;
    b[3] &= 15;
    b[7] &= 15;
    b[11] &= 15;
    b[15] &= 15;
    b[4] &= 252;
    b[8] &= 252;
    b[12] &= 252;
    let lo = u64::from_le_bytes(b[0..8].try_into().unwrap());
    let hi = u64::from_le_bytes(b[8..16].try_into().unwrap());
    [lo, hi, 0]
}

/// Run RFC 8439 Poly1305 on `(key, msg)`, returning `(r_clamped, steps, tag)`.
pub fn poly1305_steps(key: &[u8; 32], msg: &[u8]) -> (U130, Vec<Poly1305Step>, [u8; 16]) {
    let r = clamp_poly1305_r(key[0..16].try_into().unwrap());
    let s_lo = u64::from_le_bytes(key[16..24].try_into().unwrap());
    let s_hi = u64::from_le_bytes(key[24..32].try_into().unwrap());
    let mut acc: U130 = [0, 0, 0];
    let mut steps = Vec::new();
    for chunk in msg.chunks(16) {
        let mut blk_bytes = [0u8; 24];
        blk_bytes[..chunk.len()].copy_from_slice(chunk);
        blk_bytes[chunk.len()] = 1;
        let block = [
            u64::from_le_bytes(blk_bytes[0..8].try_into().unwrap()),
            u64::from_le_bytes(blk_bytes[8..16].try_into().unwrap()),
            u64::from_le_bytes(blk_bytes[16..24].try_into().unwrap()),
        ];
        let step = Poly1305Step::compute(acc, block, r);
        acc = step.acc_next;
        steps.push(step);
    }
    let (t0, c0) = acc[0].overflowing_add(s_lo);
    let t1 = acc[1].wrapping_add(s_hi).wrapping_add(c0 as u64);
    let mut tag = [0u8; 16];
    tag[0..8].copy_from_slice(&t0.to_le_bytes());
    tag[8..16].copy_from_slice(&t1.to_le_bytes());
    (r, steps, tag)
}


// ------------------------------------------------------------------------------------------------
// Shapes
// ------------------------------------------------------------------------------------------------

/// Bit widths of the three operands of an exact product row: `a * b = c` over the integers with
/// `a < 2^a_bits`, `b < 2^b_bits`, `c < 2^c_bits`. The [`SumShape`] of one product and one run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MulShape {
    pub a_bits: usize,
    pub b_bits: usize,
    pub c_bits: usize,
}

/// Variables of a product tree over `bits` leaves (at least one).
const fn tree_vars(bits: usize) -> usize {
    let k = bits.next_power_of_two().trailing_zeros() as usize;
    if k == 0 { 1 } else { k }
}

impl MulShape {
    /// `64 x 64 -> 128`: one word times one word is two words.
    pub const WORD: Self = Self { a_bits: 64, b_bits: 64, c_bits: 128 };
    /// `128 x 128 -> 256`: two words times two words is four words.
    pub const WIDE: Self = Self { a_bits: 128, b_bits: 128, c_bits: 256 };

    /// Neither side of `g^(a b) = g^c` reaches the order `2^bits - 1` of the field of `bits` bits,
    /// so the row is the equation over the integers (Lean `SumRow.ExactAt bits` of the row: `a + b
    /// <= bits` and `c < bits`). `64 x 64 -> 128` is exact in both fields, `128 x 128 -> 256` at
    /// 320 bits only.
    pub const fn valid_at(&self, bits: usize) -> bool {
        self.a_bits >= 1 && self.b_bits >= 1 && self.c_bits >= 1 && self.a_bits + self.b_bits <= bits && self.c_bits < bits
    }

    /// [`Self::valid_at`] in `GF(2^320)`.
    pub const fn valid(&self) -> bool {
        self.valid_at(ORDER_BITS)
    }

    pub const fn a_words(&self) -> usize {
        self.a_bits.div_ceil(64)
    }

    pub const fn b_words(&self) -> usize {
        self.b_bits.div_ceil(64)
    }

    pub const fn c_words(&self) -> usize {
        self.c_bits.div_ceil(64)
    }

    /// Word indices a row names: those of `a`, then `b`, then `c`, each little-endian.
    pub const fn row_words(&self) -> usize {
        self.a_words() + self.b_words() + self.c_words()
    }

    /// Variables of the mask segment of a coprocessor at `E` of rows of this shape alone
    /// ([`mask_vars_in`]).
    pub const fn mask_segment_vars_in<E: ChallengeField>(&self) -> usize {
        tree_vars(E::WORDS * self.b_bits) + 6
    }

    /// [`Self::mask_segment_vars_in`] at `GF(2^320)`.
    pub const fn mask_segment_vars(&self) -> usize {
        self.mask_segment_vars_in::<BinExt>()
    }
}

/// A residue modulo `2^bits - 1` as five little-endian words, for the field of `bits = 64 d`
/// bits (`d <= 5`; the words past `d` are zero). The value `2^bits - 1` stands for zero.
pub type Weight = [u64; 5];

/// The weight `1`.
pub const WEIGHT_ONE: Weight = [1, 0, 0, 0, 0];

/// The weight `2^k` modulo `2^bits - 1` (`2^bits = 1`).
pub const fn weight_pow2(bits: usize, k: usize) -> Weight {
    let k = k % bits;
    let mut w = [0u64; 5];
    w[k / 64] = 1 << (k % 64);
    w
}

/// The weight `-u` modulo `2^bits - 1` of a weight `u < 2^bits`: the complement of its `bits`
/// bits (Lean `SlabSum.negWeight bits u`).
pub const fn weight_neg(bits: usize, u: Weight) -> Weight {
    let mut w = [0u64; 5];
    let mut i = 0;
    while i < bits / 64 {
        w[i] = !u[i];
        i += 1;
    }
    w
}

/// `a + b` modulo `2^(64 d) - 1`, both below `2^(64 d)`.
fn add_order(d: usize, a: &Weight, b: &Weight) -> Weight {
    let mut out = [0u64; 5];
    let mut carry = 0u64;
    for i in 0..d {
        let (s, c1) = a[i].overflowing_add(b[i]);
        let (s, c2) = s.overflowing_add(carry);
        out[i] = s;
        carry = u64::from(c1 || c2);
    }
    // `2^(64 d) = 1`: the carry out comes back in at the bottom, and cannot carry out again.
    for limb in &mut out[..d] {
        let (s, c) = limb.overflowing_add(carry);
        *limb = s;
        carry = u64::from(c);
    }
    out
}

/// The little-endian words `limbs` modulo `2^(64 d) - 1`.
fn fold_order(d: usize, limbs: &[u64]) -> Weight {
    let mut acc = [0u64; 5];
    for chunk in limbs.chunks(d) {
        let mut part = [0u64; 5];
        part[..chunk.len()].copy_from_slice(chunk);
        acc = add_order(d, &acc, &part);
    }
    acc
}

/// `a * b` modulo `2^(64 d) - 1`.
fn mul_order(d: usize, a: &Weight, b: &Weight) -> Weight {
    let mut wide = [0u64; 10];
    for i in 0..5 {
        let mut carry = 0u128;
        for j in 0..5 {
            let v = u128::from(a[i]) * u128::from(b[j]) + u128::from(wide[i + j]) + carry;
            wide[i + j] = v as u64;
            carry = v >> 64;
        }
        wide[i + 5] = carry as u64;
    }
    fold_order(d, &wide)
}

/// Whether two residues modulo `2^(64 d) - 1` are equal.
fn eq_order(d: usize, a: &Weight, b: &Weight) -> bool {
    let norm = |x: &Weight| if x[..d].iter().all(|&w| w == u64::MAX) { [0u64; 5] } else { *x };
    norm(a) == norm(b)
}

/// The low `bits` bits of the little-endian `words`, modulo `2^(64 d) - 1`.
fn run_residue(d: usize, words: &[u64], bits: usize) -> Weight {
    let n = bits.div_ceil(64);
    let mut v = words[..n].to_vec();
    if !bits.is_multiple_of(64) {
        v[n - 1] &= (1u64 << (bits % 64)) - 1;
    }
    fold_order(d, &v)
}

/// Whether `w < 2^bits`: its words past `bits / 64` are zero.
fn weight_fits(bits: usize, w: &Weight) -> bool {
    w[bits / 64..].iter().all(|&x| x == 0)
}

/// One product term of a row: `weight * a * b` with `a < 2^a_bits`, `b < 2^b_bits`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProdShape {
    pub weight: Weight,
    pub a_bits: usize,
    pub b_bits: usize,
}

/// One linear term of a row: `weight * c` with `c < 2^bits`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinShape {
    pub weight: Weight,
    pub bits: usize,
}

/// The shape of a sum row (Lean `Dsig.Compiler.SlabSum.SumRow.shape`): the row enforces
///
/// `sum_k weight_k a_k b_k = sum_j weight_j c_j   (mod 2^320 - 1)`
///
/// over runs of bits read in place. A row names, in order, the words of `a_0`, `b_0`, `a_1`,
/// `b_1`, ..., then of `c_0`, `c_1`, ...: each run little-endian, `bits.div_ceil(64)` words, the
/// last word used in part when `bits` is not a multiple of 64.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SumShape {
    pub prods: Vec<ProdShape>,
    pub lins: Vec<LinShape>,
}

impl From<MulShape> for SumShape {
    /// `a * b = c`: one product and one run, both of weight one. For a valid [`MulShape`]
    /// neither side reaches the order, so the congruence is the equation.
    fn from(s: MulShape) -> Self {
        Self {
            prods: vec![ProdShape { weight: WEIGHT_ONE, a_bits: s.a_bits, b_bits: s.b_bits }],
            lins: vec![LinShape { weight: WEIGHT_ONE, bits: s.c_bits }],
        }
    }
}

impl SumShape {
    /// At least one product and one run, no empty run.
    pub fn valid(&self) -> bool {
        !self.prods.is_empty()
            && !self.lins.is_empty()
            && self.prods.iter().all(|p| p.a_bits >= 1 && p.b_bits >= 1)
            && self.lins.iter().all(|l| l.bits >= 1)
    }

    /// The bit counts of the row's runs, in the order a row names their words.
    pub fn runs(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(2 * self.prods.len() + self.lins.len());
        for p in &self.prods {
            out.push(p.a_bits);
            out.push(p.b_bits);
        }
        out.extend(self.lins.iter().map(|l| l.bits));
        out
    }

    /// Word indices a row names.
    pub fn row_words(&self) -> usize {
        self.runs().iter().map(|bits| bits.div_ceil(64)).sum()
    }

    /// Variables of the mask segment of a coprocessor at `GF(2^320)` of rows of this shape alone
    /// ([`mask_vars`]).
    pub fn mask_segment_vars(&self) -> usize {
        mask_vars([self])
    }

    /// Every weight is below `2^bits`, as Lean's `SumRow.WF bits` asks: a shape written for the
    /// field of `bits` bits. A weight of `GF(2^320)`'s [`weight_neg`] or [`weight_pow2`] past
    /// 192 bits does not fit `GF(2^192)`.
    pub fn fits(&self, bits: usize) -> bool {
        self.prods.iter().all(|p| weight_fits(bits, &p.weight)) && self.lins.iter().all(|l| weight_fits(bits, &l.weight))
    }

    /// Neither side can reach `2^bits - 1` on any witness (Lean `shapeExactAt bits`), so a row of
    /// this shape that holds modulo `2^bits - 1` holds over the integers (`SumRow.exact_of_exactAt`).
    pub fn exact_at(&self, bits: usize) -> bool {
        // `sum weight (2^x - 1)(2^y - 1)` as little-endian words, against `2^bits - 1`.
        fn add_term(acc: &mut Vec<u64>, w: &Weight, widths: &[usize]) {
            let mut t: Vec<u64> = w.to_vec();
            for &x in widths {
                // `t (2^x - 1) = (t << x) - t`.
                let mut shifted = vec![0u64; t.len() + x / 64 + 1];
                for (i, &v) in t.iter().enumerate() {
                    shifted[i + x / 64] |= v << (x % 64);
                    if x % 64 != 0 {
                        shifted[i + x / 64 + 1] |= v >> (64 - x % 64);
                    }
                }
                let mut borrow = 0u64;
                for (i, slot) in shifted.iter_mut().enumerate() {
                    let (d1, b1) = slot.overflowing_sub(t.get(i).copied().unwrap_or(0));
                    let (d2, b2) = d1.overflowing_sub(borrow);
                    *slot = d2;
                    borrow = u64::from(b1 || b2);
                }
                t = shifted;
            }
            acc.resize(acc.len().max(t.len()) + 1, 0);
            let mut carry = 0u64;
            for (i, slot) in acc.iter_mut().enumerate() {
                let (s1, c1) = slot.overflowing_add(t.get(i).copied().unwrap_or(0));
                let (s2, c2) = s1.overflowing_add(carry);
                *slot = s2;
                carry = u64::from(c1 || c2);
            }
        }
        // `x < 2^bits - 1`: below `2^bits` and not all ones there.
        let below = |x: &[u64]| {
            x.iter().skip(bits / 64).all(|&w| w == 0) && x.iter().take(bits / 64).any(|&w| w != u64::MAX)
        };
        let (mut lhs, mut rhs) = (Vec::new(), Vec::new());
        for p in &self.prods {
            add_term(&mut lhs, &p.weight, &[p.a_bits, p.b_bits]);
        }
        for l in &self.lins {
            add_term(&mut rhs, &l.weight, &[l.bits]);
        }
        below(&lhs) && below(&rhs)
    }

    /// Whether the row relation holds on `words`, the values of the [`Self::row_words`] words a
    /// row names, in the field of `bits = 64 d` bits (Lean `SumRow.Sat bits`).
    pub fn holds_at(&self, bits: usize, words: &[u64]) -> bool {
        debug_assert_eq!(words.len(), self.row_words());
        let d = bits / 64;
        let mut at = 0usize;
        let mut next = |run_bits: usize| {
            let run = run_residue(d, &words[at..], run_bits);
            at += run_bits.div_ceil(64);
            run
        };
        let mut lhs = [0u64; 5];
        for p in &self.prods {
            let (a, b) = (next(p.a_bits), next(p.b_bits));
            lhs = add_order(d, &lhs, &mul_order(d, &fold_order(d, &p.weight), &mul_order(d, &a, &b)));
        }
        let mut rhs = [0u64; 5];
        for l in &self.lins {
            let c = next(l.bits);
            rhs = add_order(d, &rhs, &mul_order(d, &fold_order(d, &l.weight), &c));
        }
        eq_order(d, &lhs, &rhs)
    }

    /// [`Self::holds_at`] in `GF(2^320)`.
    pub fn holds(&self, words: &[u64]) -> bool {
        self.holds_at(ORDER_BITS, words)
    }
}

/// Variables of the mask segment of a coprocessor at `E` over groups of these shapes: one field
/// element (`E::WORDS` words) per bit of every `b`, densely, in a segment of a power of two of
/// words.
pub fn mask_vars_in<'a, E: ChallengeField>(shapes: impl IntoIterator<Item = &'a SumShape>) -> usize {
    let lb: usize = shapes.into_iter().flat_map(|s| s.prods.iter().map(|p| p.b_bits)).sum();
    tree_vars(E::WORDS * lb) + 6
}

/// [`mask_vars_in`] at `GF(2^320)`.
pub fn mask_vars<'a>(shapes: impl IntoIterator<Item = &'a SumShape>) -> usize {
    mask_vars_in::<BinExt>(shapes)
}

/// A run of a row: its first slot among the row's word indices, its bits and its words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Run {
    off: usize,
    bits: usize,
    words: usize,
}

/// A product term of a group: its runs, its first column among the group's columns, and the
/// depth of its base tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ProdPlan {
    a: Run,
    b: Run,
    col: usize,
    ka: usize,
}

/// A linear term of a group: its run and its first leaf of the group's linear tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LinPlan {
    run: Run,
    leaf: usize,
}

/// What the argument derives from one group's shape.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Plan {
    prods: Vec<ProdPlan>,
    lins: Vec<LinPlan>,
    /// Columns of the variable-base tree (`sum_k b_bits_k`) and its depth.
    lb: usize,
    kb: usize,
    /// Depth of the linear tree.
    kc: usize,
    row_words: usize,
}

impl Plan {
    fn new(shape: &SumShape) -> Self {
        let mut off = 0usize;
        let mut run = |bits: usize| {
            let r = Run { off, bits, words: bits.div_ceil(64) };
            off += r.words;
            r
        };
        let mut prods = Vec::with_capacity(shape.prods.len());
        let mut lb = 0usize;
        for p in &shape.prods {
            let (a, b) = (run(p.a_bits), run(p.b_bits));
            prods.push(ProdPlan { a, b, col: lb, ka: tree_vars(p.a_bits) });
            lb += p.b_bits;
        }
        let mut lins = Vec::with_capacity(shape.lins.len());
        let mut leaf = 0usize;
        for l in &shape.lins {
            lins.push(LinPlan { run: run(l.bits), leaf });
            leaf += l.bits;
        }
        Self { kb: tree_vars(lb), kc: tree_vars(leaf), lb, row_words: off, prods, lins }
    }

}

/// A column of the variable-base trees, numbered over all groups: bit `bit` of the `b` of product
/// `prod` (numbered over all groups), in group `group`, and the squarings `b_bits - 1 - bit` that
/// take its leaves to the root of the product's base tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Col {
    group: usize,
    prod: usize,
    bit: usize,
    twist: usize,
}

// ------------------------------------------------------------------------------------------------
// Errors and the coprocessor
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntMulError {
    /// A segment is missing or has the wrong size, a shape is not valid, or a row names a word
    /// outside the segment.
    Segment,
    /// The receiver compiled from Lean (`Dsig.Verifier.IntMulC.receive`) did not accept the proof:
    /// a check failed, or the proof does not have this coprocessor's shape.
    Rejected,
}

/// Which words the rows of a group name.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Rows {
    /// [`SumShape::row_words`] word indices of the segment per row.
    Listed(Vec<u32>),
    /// `P` template rows over `2^inst_vars` instances: row `p 2^inst_vars + x` names word
    /// `base + x 2^stride_vars + t` for every offset `t` of template row `p` (each below
    /// `2^stride_vars`); `base` is a multiple of `2^(stride_vars + inst_vars)`.
    Strided { template: Vec<u32>, base: u64, stride_vars: usize, inst_vars: usize },
}

/// One group of rows of one shape, for [`IntMulCo::batch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulPart {
    shape: SumShape,
    rows: Rows,
    count: usize,
    max_word: u64,
    digest_input: Vec<u8>,
}

impl IntMulPart {
    /// Rows of `shape`, `shape.row_words()` word indices of the segment each, in the order of
    /// [`SumShape::runs`]. Every row is enforced modulo `2^320 - 1`; whether that is an equation
    /// over the integers is a property of the shape (Lean `SumRow.exact`).
    pub fn listed(shape: SumShape, rows: Vec<u32>) -> Result<Self, IntMulError> {
        let rw = shape.row_words();
        if !shape.valid() || rows.is_empty() || !rows.len().is_multiple_of(rw) {
            return Err(IntMulError::Segment);
        }
        let count = rows.len() / rw;
        let mut digest_input = Vec::with_capacity(4 * rows.len() + 6);
        digest_input.extend_from_slice(b"listed");
        for &w in &rows {
            digest_input.extend_from_slice(&w.to_le_bytes());
        }
        let max_word = rows.iter().map(|&w| u64::from(w)).max().unwrap_or(0);
        Ok(Self { shape, rows: Rows::Listed(rows), count, max_word, digest_input })
    }

    /// The rows of `count` instances of one program in a segment of instance slots: `template`
    /// is `P` rows of `shape.row_words()` word offsets each (in the order of
    /// [`SumShape::runs`]), and instance `x` has, for every template row `p`, the row naming the
    /// words `base + x stride + t` of the segment for the offsets `t` of row `p` (row number
    /// `p count + x`). `stride` and `count` are powers of two, every offset is below `stride`,
    /// and `base` is a multiple of `stride * count`. The verifier evaluates the gather's word
    /// weights in closed form, in time linear in the template and independent of `count`, and
    /// binds the template rather than every row.
    pub fn strided(shape: SumShape, template: Vec<u32>, base: u64, stride: u64, count: usize) -> Result<Self, IntMulError> {
        let rw = shape.row_words();
        if !shape.valid()
            || template.is_empty()
            || !template.len().is_multiple_of(rw)
            || !stride.is_power_of_two()
            || !count.is_power_of_two()
            || template.iter().any(|&t| u64::from(t) >= stride)
        {
            return Err(IntMulError::Segment);
        }
        let block = stride.checked_mul(count as u64).ok_or(IntMulError::Segment)?;
        if !base.is_multiple_of(block) {
            return Err(IntMulError::Segment);
        }
        let mut digest_input = Vec::with_capacity(4 * template.len() + 31);
        digest_input.extend_from_slice(b"strided");
        for v in [base, stride, count as u64] {
            digest_input.extend_from_slice(&v.to_le_bytes());
        }
        for &t in &template {
            digest_input.extend_from_slice(&t.to_le_bytes());
        }
        let rows = count * (template.len() / rw);
        let rows_kind =
            Rows::Strided { template, base, stride_vars: stride.trailing_zeros() as usize, inst_vars: count.trailing_zeros() as usize };
        Ok(Self { shape, rows: rows_kind, count: rows, max_word: base + block - 1, digest_input })
    }

    /// Number of rows.
    pub fn rows(&self) -> usize {
        self.count
    }

    pub fn shape(&self) -> &SumShape {
        &self.shape
    }
}

/// A group of the coprocessor: its part, the plan of its shape, and where its products, columns
/// and runs start among all of the coprocessor's.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Group {
    shape: SumShape,
    rows: Rows,
    count: usize,
    plan: Plan,
    prod0: usize,
    col0: usize,
    run0: usize,
}

impl Group {
    /// Word `k` of row `x`, or `None` past the group's last row.
    #[inline]
    fn word(&self, x: usize, k: usize) -> Option<u32> {
        if x >= self.count {
            return None;
        }
        match &self.rows {
            Rows::Listed(rows) => Some(rows[x * self.plan.row_words + k]),
            Rows::Strided { template, base, stride_vars, inst_vars } => {
                let (p, i) = (x >> inst_vars, x & ((1 << inst_vars) - 1));
                Some((*base + ((i as u64) << stride_vars) + u64::from(template[p * self.plan.row_words + k])) as u32)
            }
        }
    }

    /// The words of a run over `rows` rows, densely: `out[u][x]` is word `u` of the run in row
    /// `x`, zero for a padding row.
    fn operand(&self, seg_words: &[u64], run: Run, rows: usize) -> Vec<Vec<u64>> {
        (0..run.words)
            .map(|u| {
                par::map_range(rows, 1 << 12, |x| match self.word(x, run.off + u) {
                    Some(w) => seg_words[w as usize],
                    None => 0,
                })
            })
            .collect()
    }

    /// The base trees' constants: for product `k` and bit `s` of its `a`,
    /// `g^(weight_k 2^(s + b_bits - 1))`.
    fn base_consts<E: MulField>(&self) -> Vec<Vec<E>> {
        self.shape.prods.iter().map(|p| squarings(frobenius(pow_weight(&p.weight), p.b_bits - 1), p.a_bits)).collect()
    }

    /// The linear tree's constants: for run `j` and bit `s`, `g^(weight_j 2^s)`.
    fn lin_consts<E: MulField>(&self) -> Vec<Vec<E>> {
        self.shape.lins.iter().map(|l| squarings(pow_weight(&l.weight), l.bits)).collect()
    }

    /// The leaves `sel(b_k[x, i], g^(weight_k a_k 2^i))` of the group's variable-base tree over
    /// `2^log_n` rows, in the layout of [`build_tree`]: a product's column `i` is the column of
    /// powers `bases[k]^(2^i)`, each the square of the last.
    fn var_leaves<E: MulField>(&self, bw: &[&[Vec<u64>]], bases: Vec<Vec<E>>, log_n: usize) -> Vec<E> {
        let rows = 1usize << log_n;
        // Ones everywhere, first touched by the workers; the columns are written below.
        let mut leaves = par::fill_vec(rows * self.plan.lb, E::ONE, 1 << 14, |_, _| ());
        let mut sq = vec![E::ZERO; rows];
        for ((p, b), mut pw) in self.plan.prods.iter().zip(bw).zip(bases) {
            for i in 0..p.b.bits {
                let col = &mut leaves[(p.col + i) << log_n..][..rows];
                let word = &b[i / 64];
                par::for_each_chunk_mut(col, 1 << 10, |at, part| {
                    for (r, leaf) in part.iter_mut().enumerate() {
                        *leaf = select(bit_mask(word[at + r], i % 64), pw[at + r]);
                    }
                });
                if i + 1 < p.b.bits {
                    par::for_each_chunk_mut(&mut sq, GRAIN, |at, part| {
                        let src = &pw[at..at + part.len()];
                        mul_slice(src, src, part);
                    });
                    core::mem::swap(&mut pw, &mut sq);
                }
            }
        }
        leaves
    }
}

/// Sum rows over the words of segment `seg`, in place, in one or more groups of one shape each,
/// with the mask segment `mask` ([`mask_vars`] variables, filled by [`IntMulCo::fill_mask`]).
///
/// The coprocessor runs at the challenge field `E` ([`MulField`]): its exponent group is `E^*`, its
/// mask holds `E::WORDS` words a column, and its rows hold modulo `2^BITS - 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulCo<E: MulField = BinExt> {
    pub seg: SegId,
    pub mask: SegId,
    groups: Vec<Group>,
    log_n: usize,
    digest: [u8; 32],
    /// Every group's columns, group by group.
    cols: Vec<Col>,
    /// Every group's products, group by group: the group and the product's place in it.
    prods: Vec<(usize, usize)>,
    /// Variables of the column batching.
    kb: usize,
    field: PhantomData<E>,
}

/// All ones when bit `j` of `word` is set, zero otherwise.
#[inline(always)]
fn bit_mask(word: u64, j: usize) -> u64 {
    0u64.wrapping_sub((word >> j) & 1)
}

/// `v` under an all-ones `mask`, zero under a zero one.
#[inline(always)]
fn masked<E: MulField>(mask: u64, v: E) -> E {
    // The bits are the witness's, as good as random: a select, never a branch.
    core::hint::select_unpredictable(mask != 0, v, E::ZERO)
}

/// `sel(bit, v)`: `v` under an all-ones `mask`, one under a zero one.
#[inline(always)]
fn select<E: MulField>(mask: u64, v: E) -> E {
    core::hint::select_unpredictable(mask != 0, v, E::ONE)
}

/// `col[x] = sel(bit j of words[x], v)`.
fn select_column<E: MulField>(col: &mut [E], words: &[u64], j: usize, v: E) {
    for (leaf, &w) in col.iter_mut().zip(words) {
        *leaf = select(bit_mask(w, j), v);
    }
}

/// The field element whose 320 bits are the first five words of `words`.
fn read_ext<E: MulField>(words: &[u64]) -> E {
    let mut x = E::ZERO;
    for (w, &v) in x.words_mut().iter_mut().zip(words) {
        *w = GF2_64(v);
    }
    x
}

fn xor_into<E: MulField>(acc: &mut [E], other: &[E]) {
    for (a, &b) in acc.iter_mut().zip(other) {
        *a ^= b;
    }
}

/// `1, x, x^2, ..., x^(count - 1)`.
fn powers<E: MulField>(x: E, count: usize) -> Vec<E> {
    let mut p = E::ONE;
    (0..count)
        .map(|_| {
            let v = p;
            p *= x;
            v
        })
        .collect()
}

/// `g^w` for a weight `w`.
pub(crate) fn pow_weight<E: MulField>(w: &Weight) -> E {
    let g2 = E::g_pow2();
    let mut acc = E::ONE;
    for (s, &g) in g2.iter().enumerate() {
        if (w[s / 64] >> (s % 64)) & 1 == 1 {
            acc *= g;
        }
    }
    acc
}

/// `base^(2^j)` for `j < count`.
fn squarings<E: MulField>(mut base: E, count: usize) -> Vec<E> {
    (0..count)
        .map(|_| {
            let v = base;
            base = base.square();
            v
        })
        .collect()
}

/// `base^(v 2^(8 m))` for byte position `m < bits.div_ceil(8)` and byte `v`.
fn byte_tables<E: MulField>(base: E, bits: usize) -> Vec<[E; 256]> {
    let mut pw = base;
    (0..bits.div_ceil(8))
        .map(|_| {
            let mut gens = [E::ONE; 8];
            for g in &mut gens {
                *g = pw;
                pw = pw.square();
            }
            let mut tab = [E::ONE; 256];
            for v in 1usize..256 {
                tab[v] = tab[v & (v - 1)] * gens[v.trailing_zeros() as usize];
            }
            tab
        })
        .collect()
}

/// `base^a` for every row, `a` the low `la` bits of the words `a[u][x]`, from byte tables.
fn base_powers<E: MulField>(a: &[Vec<u64>], la: usize, base: E, rows: usize) -> Vec<E> {
    let tabs = byte_tables(base, la);
    let mut out = vec![E::ONE; rows];
    par::for_each_aligned_chunk_mut(&mut out, ROW_BLOCK, 4, |off, chunk| {
        let mut factor = [E::ONE; ROW_BLOCK];
        let mut prod = [E::ONE; ROW_BLOCK];
        for (q, block) in chunk.chunks_mut(ROW_BLOCK).enumerate() {
            let x0 = off + q * ROW_BLOCK;
            let rows = block.len();
            for (m, tab) in tabs.iter().enumerate() {
                for (r, f) in factor[..rows].iter_mut().enumerate() {
                    let mut byte = (a[m / 8][x0 + r] >> (8 * (m % 8))) & 0xFF;
                    if 8 * m + 8 > la {
                        byte &= (1u64 << (la - 8 * m)) - 1;
                    }
                    *f = tab[byte as usize];
                }
                mul_slice(block, &factor[..rows], &mut prod[..rows]);
                block.copy_from_slice(&prod[..rows]);
            }
        }
    });
    out
}

/// One leaf column of a fixed-base tree: `sel(bit `bit` of `word[x]`, constant)`.
struct FixedCol<'a, E> {
    word: &'a [u64],
    bit: usize,
    constant: E,
}

/// The stored leaves of a fixed-base tree over `rows` rows ([`build_tree`]): column `s` is
/// `cols[s]`, and the columns above them, ones, are not stored.
fn fixed_leaves<E: MulField>(rows: usize, cols: &[FixedCol<'_, E>], spare: &mut Spare<E>) -> Vec<E> {
    let mut leaves = spare.take(rows * cols.len());
    par::for_each_aligned_chunk_mut(&mut leaves, rows, 1, |at, chunk| {
        for (q, col) in chunk.chunks_mut(rows).enumerate() {
            let c = &cols[at / rows + q];
            select_column(col, c.word, c.bit, c.constant);
        }
    });
    leaves
}

/// `sum_{x < count} eq[x] bit[x, s]` for every bit `s` of the run's words `words`.
///
/// Eight rows at a time: the 256 subset sums of their `eq` weights are one table, and each bit
/// position reads the entry of its eight bits (an 8 x 8 bit transpose per byte of the words), so a
/// word costs eight table reads a row and no branch on a bit; the table, 255 sums, is shared by
/// every word of the run.
fn column_evals<E: MulField>(words: &[Vec<u64>], eq: &[E], count: usize) -> Vec<E> {
    let chunk = 64usize;
    par::fold_range(
        count.div_ceil(chunk),
        1,
        || vec![E::ZERO; 64 * words.len()],
        |mut acc, c| {
            let (lo, hi) = (c * chunk, ((c + 1) * chunk).min(count));
            let mut tab = [E::ZERO; 256];
            for x0 in (lo..hi).step_by(8) {
                let k = (hi - x0).min(8);
                for i in 0..k {
                    let (e, h) = (eq[x0 + i], 1usize << i);
                    for b in 0..h {
                        tab[h + b] = tab[b] ^ e;
                    }
                }
                tab[1 << k..].fill(E::ZERO);
                for (u, word) in words.iter().enumerate() {
                    let rows = &word[x0..x0 + k];
                    for p in 0..8 {
                        // Byte `i` is row `i`'s byte `p`; after the transpose byte `q` holds bit
                        // `8 p + q` of the eight rows.
                        let m = rows.iter().enumerate().fold(0u64, |m, (i, &w)| m | (((w >> (8 * p)) & 0xFF) << (8 * i)));
                        let t = transpose8(m);
                        let out = &mut acc[64 * u + 8 * p..64 * u + 8 * p + 8];
                        for (q, slot) in out.iter_mut().enumerate() {
                            *slot ^= tab[((t >> (8 * q)) & 0xFF) as usize];
                        }
                    }
                }
            }
            acc
        },
        |mut p, q| {
            xor_into(&mut p, &q);
            p
        },
    )
}

/// The transpose of the 8 x 8 bit matrix whose row `i` is byte `i` (bit `j` of byte `i` to bit `i`
/// of byte `j`).
#[inline(always)]
fn transpose8(mut x: u64) -> u64 {
    let t = (x ^ (x >> 7)) & 0x00AA_00AA_00AA_00AA;
    x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000_CCCC_0000_CCCC;
    x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x0000_0000_F0F0_F0F0;
    x ^ t ^ (t << 28)
}

impl<E: MulField> IntMulCo<E> {
    /// Exact product rows `a * b = c` of `shape` (`shape.row_words()` word indices of segment
    /// `seg` each: `a`, `b`, `c`, little-endian) over the segments named `seg` and `mask`. The
    /// shape must be exact in `E` ([`MulShape::valid_at`]): a row wider than the field is refused,
    /// never proved modulo the wrong order.
    pub fn new(layout: &Layout, seg: &str, mask: &str, shape: MulShape, rows: Vec<u32>) -> Result<Self, IntMulError> {
        if !shape.valid_at(E::BITS) {
            return Err(IntMulError::Segment);
        }
        Self::sum(layout, seg, mask, shape.into(), rows)
    }

    /// One group of listed rows ([`IntMulPart::listed`]).
    pub fn sum(layout: &Layout, seg: &str, mask: &str, shape: SumShape, rows: Vec<u32>) -> Result<Self, IntMulError> {
        Self::batch(layout, seg, mask, vec![IntMulPart::listed(shape, rows)?])
    }

    /// One group of strided rows ([`IntMulPart::strided`]).
    #[allow(clippy::too_many_arguments)]
    pub fn strided(
        layout: &Layout,
        seg: &str,
        mask: &str,
        shape: SumShape,
        template: Vec<u32>,
        base: u64,
        stride: u64,
        count: usize,
    ) -> Result<Self, IntMulError> {
        Self::batch(layout, seg, mask, vec![IntMulPart::strided(shape, template, base, stride, count)?])
    }

    /// The groups `parts`, in this order, over the segments named `seg` and `mask` (the mask
    /// with at least [`mask_vars_in`] of the parts' shapes at `E`, of which it takes the first words: so
    /// a table laid out for one field is one for a narrower field). Every weight must fit `E`
    /// ([`SumShape::fits`]). All groups run over `2^n` rows, `n` for the
    /// largest group; a smaller group's rows past its own are padding, paid for in its trees, so
    /// groups of very different sizes are better put in separate coprocessors.
    pub fn batch(layout: &Layout, seg: &str, mask: &str, parts: Vec<IntMulPart>) -> Result<Self, IntMulError> {
        let seg = layout.id(seg).ok_or(IntMulError::Segment)?;
        let mask = layout.id(mask).ok_or(IntMulError::Segment)?;
        let seg_vars = layout.segment(seg).vars;
        if parts.is_empty()
            || parts.iter().any(|p| !p.shape.fits(E::BITS))
            || seg_vars < 6
            || layout.segment(mask).vars < mask_vars_in::<E>(parts.iter().map(|p| &p.shape))
            || parts.iter().any(|p| p.max_word >= 1u64 << (seg_vars - 6))
        {
            return Err(IntMulError::Segment);
        }
        let log_n = parts.iter().map(|p| p.count).max().unwrap_or(1).next_power_of_two().trailing_zeros() as usize;
        let mut digest_input = Vec::new();
        let (mut groups, mut cols, mut prods) = (Vec::with_capacity(parts.len()), Vec::new(), Vec::new());
        let mut run0 = 0usize;
        for (g, part) in parts.into_iter().enumerate() {
            digest_input.extend_from_slice(&(part.digest_input.len() as u64).to_le_bytes());
            digest_input.extend_from_slice(&part.digest_input);
            let plan = Plan::new(&part.shape);
            let (prod0, col0) = (prods.len(), cols.len());
            for (p, pp) in plan.prods.iter().enumerate() {
                cols.extend((0..pp.b.bits).map(|bit| Col { group: g, prod: prod0 + p, bit, twist: pp.b.bits - 1 - bit }));
                prods.push((g, p));
            }
            let runs = 2 * plan.prods.len() + plan.lins.len();
            groups.push(Group { shape: part.shape, rows: part.rows, count: part.count, plan, prod0, col0, run0 });
            run0 += runs;
        }
        let mut digest = [0u8; 32];
        dsig_field::keccak::turboshake256(&digest_input, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        let kb = tree_vars(cols.len());
        let co = Self { seg, mask, groups, log_n, digest, cols, prods, kb, field: PhantomData };
        // A statement the receiver does not take (`IntMulC.planOk`: run widths up to
        // 320 bits, sizes far from `2^64`) could never be verified.
        if !crate::native::intmul::plan_ok(&co.statement_words(seg_vars - 6)) {
            return Err(IntMulError::Segment);
        }
        Ok(co)
    }

    /// Number of rows, over all groups.
    pub fn rows(&self) -> usize {
        self.groups.iter().map(|g| g.count).sum()
    }

    /// The groups' shapes, in order.
    pub fn shapes(&self) -> impl Iterator<Item = &SumShape> + '_ {
        self.groups.iter().map(|g| &g.shape)
    }

    /// The word indices of row `x` of group `group`.
    pub fn row(&self, group: usize, x: usize) -> Vec<u32> {
        let g = &self.groups[group];
        (0..g.plan.row_words).map(|k| g.word(x, k).expect("a row of the coprocessor")).collect()
    }

    /// Fill the mask segment with random words. Column `c`'s mask is the field element of words
    /// `5 c .. 5 c + 5`; no check reads the words past the last column, which are random too so
    /// that the segment is uniform as a whole. In the transparent mode any content is sound (the
    /// masks then hide nothing); the hiding mode needs them uniform.
    pub fn fill_mask(&self, layout: &Layout, table_words: &mut [u64], rng: &mut XofRng) {
        for word in &mut table_words[layout.word_range(self.mask)] {
            *word = rng.next_u64();
        }
    }

    /// Variables of the part of the mask segment that the coprocessor reads.
    fn mask_vars(&self) -> usize {
        mask_vars_in::<E>(self.shapes())
    }

    /// The parameters of this run of the transparent verifier as Lean's `PanZk.Zkvm.TransparentIntMul`
    /// reads them (`intmul`, its docstring), when the rows are one group of [`MulShape::WORD`] products and row `x`
    /// is the words `4 x .. 4 x + 4` of a segment they fill; `None` for any other:
    ///
    /// ```text
    /// bit_vars seg_vars seg_sel seg mask_vars mask_sel mask row_vars rows_digest[4]
    /// ```
    ///
    /// `mask_vars` are the segment's, of which the verifier's claim fixes to zero those past
    /// [`mask_vars_in`].
    pub fn transparent_shape(&self, layout: &Layout) -> Option<Vec<u64>> {
        let [g] = &self.groups[..] else { return None };
        let rows = 1usize << self.log_n;
        let (seg, mask) = (layout.segments().get(self.seg.0)?, layout.segments().get(self.mask.0)?);
        let whole = g.shape == MulShape::WORD.into() && g.count == rows && seg.vars == 6 + 2 + self.log_n;
        if !whole || !(0..rows).all(|x| (0..4).all(|k| g.word(x, k) == Some((4 * x + k) as u32))) {
            return None;
        }
        let placed = |s: &crate::layout::Segment| [s.vars as u64, s.offset_bits >> s.vars];
        let mut out = vec![layout.bit_vars() as u64];
        out.extend(placed(seg));
        out.push(self.seg.0 as u64);
        out.extend(placed(mask));
        out.extend([self.mask.0 as u64, self.log_n as u64]);
        out.extend(self.digest.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().expect("eight bytes"))));
        Some(out)
    }

    pub(crate) fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(), IntMulError> {
        let ok = |id: SegId, vars: usize| layout.segments().get(id.0).is_some_and(|s| s.vars >= vars);
        if !ok(self.seg, 6) || !ok(self.mask, self.mask_vars()) {
            return Err(IntMulError::Segment);
        }
        let mut header = vec![self.groups.len() as u64, self.seg.0 as u64, self.mask.0 as u64];
        for g in &self.groups {
            header.extend_from_slice(&[g.shape.prods.len() as u64, g.shape.lins.len() as u64, g.count as u64]);
            for p in &g.shape.prods {
                header.extend_from_slice(&p.weight);
                header.extend_from_slice(&[p.a_bits as u64, p.b_bits as u64]);
            }
            for l in &g.shape.lins {
                header.extend_from_slice(&l.weight);
                header.push(l.bits as u64);
            }
        }
        t.absorb_words(LABEL, &header);
        t.absorb_digest32(LABEL_ROWS, &self.digest);
        Ok(())
    }

    /// Every run of every group, group by group in the order a row names them, with its group
    /// and its row point: `0` for a `b` (the Frobenius sum-check's `r2`), `1 + k` for the `a` of
    /// product `k` (its base tree's), `1 + K + g` for a linear run of group `g` (its linear
    /// tree's).
    fn runs(&self) -> Vec<(usize, Run, usize)> {
        let kk = self.prods.len();
        let mut out = Vec::new();
        for (g, grp) in self.groups.iter().enumerate() {
            for (p, pp) in grp.plan.prods.iter().enumerate() {
                out.push((g, pp.a, 1 + grp.prod0 + p));
                out.push((g, pp.b, 0));
            }
            out.extend(grp.plan.lins.iter().map(|l| (g, l.run, 1 + kk + g)));
        }
        out
    }

    /// The depths of the trees reduced from the root, `[var_0, lin_0, var_1, lin_1, ...]`, and of
    /// the base trees, product by product.
    fn depths(&self) -> (Vec<usize>, Vec<usize>) {
        let roots = self.groups.iter().flat_map(|g| [g.plan.kb, g.plan.kc]).collect();
        let bases = self.prods.iter().map(|&(g, p)| self.groups[g].plan.prods[p].ka).collect();
        (roots, bases)
    }

    /// The statement words of the compiled receiver (`IntMulC`'s module doc, "The statement") for
    /// a segment of `2^m` words: the row and word variables, every group's record and its rows
    /// (listed) or template (strided, `hi = base / 2^(s + i)`).
    fn statement_words(&self, m: usize) -> Vec<u64> {
        let groups: Vec<GroupWords<'_>> = self
            .groups
            .iter()
            .map(|g| GroupWords {
                count: g.count as u64,
                prods: g.shape.prods.iter().map(|p| (p.weight, p.a_bits as u64, p.b_bits as u64)).collect(),
                lins: g.shape.lins.iter().map(|l| (l.weight, l.bits as u64)).collect(),
                rows: match &g.rows {
                    Rows::Listed(rows) => GroupRows::Listed(rows),
                    Rows::Strided { template, base, stride_vars, inst_vars } => GroupRows::Strided {
                        template,
                        s: *stride_vars as u64,
                        i: *inst_vars as u64,
                        hi: base >> (stride_vars + inst_vars),
                        p: (template.len() / g.plan.row_words) as u64,
                    },
                },
            })
            .collect();
        intmul_lean::plan_words(E::WORDS, self.log_n, m, &groups)
    }

    /// `Omega[w]`: over the runs ([`Self::runs`]) and the rows `x` of their groups, the sum of
    /// `wb[(R, u)] eq_R[x]` over the run words `(R, u)` that read word `w`, `eqs[p]` the table of
    /// row point `p`.
    fn gather_weights(&self, eqs: &[Vec<E>], wb: &[E], seg_word_count: usize) -> Vec<E> {
        // First touched by the workers (a segment's table is hundreds of megabytes).
        let mut omega = par::fill_vec(seg_word_count, E::ZERO, 1 << 14, |_, _| ());
        let mut b = 0usize;
        for (g, run, pt) in self.runs() {
            let grp = &self.groups[g];
            let eq = &eqs[pt];
            for u in 0..run.words {
                if eq.len() == 1 {
                    // The zero-variable cube has one evaluation of weight one.
                    if let Some(w) = grp.word(0, run.off + u) {
                        omega[w as usize] ^= wb[b];
                    }
                    b += 1;
                    continue;
                }
                let mut scaled = vec![E::ZERO; grp.count];
                par::for_each_chunk_mut(&mut scaled, GRAIN, |at, part| scale_slice(wb[b], &eq[at..at + part.len()], part));
                for (x, &v) in scaled.iter().enumerate() {
                    omega[grp.word(x, run.off + u).expect("a row") as usize] ^= v;
                }
                b += 1;
            }
        }
        omega
    }

    /// `W_c(r2) = eq(gamma, c) eq(r1_g^(2^twist_c), r2)` for every column `c`, `r1[g]` the row part
    /// of group `g`'s variable-base leaf point.
    fn twist_weights(&self, r1: &[&[E]], r2: &[E], eq_gamma: &[E]) -> Vec<E> {
        let at: Vec<Vec<E>> = self
            .groups
            .iter()
            .zip(r1)
            .map(|(grp, r1)| {
                let twists = grp.shape.prods.iter().map(|p| p.b_bits).max().unwrap_or(1);
                let mut twisted = r1.to_vec();
                (0..twists)
                    .map(|_| {
                        let v = eq_eval(&twisted, r2);
                        for c in &mut twisted {
                            *c = c.square();
                        }
                        v
                    })
                    .collect()
            })
            .collect();
        self.cols.iter().enumerate().map(|(c, col)| eq_gamma[c] * at[col.group][col.twist]).collect()
    }

    /// The batched coefficients of every run's bits ([`Self::runs`] order, omitting
    /// zero padding after the last active bit), with `eta_pows[t] = eta^t` for the claims `t`: bit `s` of `a_k` has
    /// `eta^k eq(rho_a_k, s) (G_{k,s} + 1)`, bit `s` of a linear run `j` of group `g` has
    /// `eta^(K + g) eq(rho_c_g, leaf_j + s) (H_{j,s} + 1)`, bit `i` of `b_k` has
    /// `eta^(K + G + k) W_(k,i)(r2)`.
    fn run_coefs(
        &self, eq_rho_a: &[Vec<E>], eq_rho_c: &[Vec<E>], w_cols: &[E], eta_pows: &[E],
        lin_cols: &[(Vec<FixedCol<'_, E>>, bool)],
    ) -> Vec<Vec<E>> {
        let (kk, gg) = (self.prods.len(), self.groups.len());
        let mut out = Vec::new();
        for (g, grp) in self.groups.iter().enumerate() {
            let base_consts = grp.base_consts::<E>();
            for (p, pp) in grp.plan.prods.iter().enumerate() {
                let k = grp.prod0 + p;
                let mut a = vec![E::ZERO; pp.a.bits];
                for (s, &gc) in base_consts[p].iter().enumerate() {
                    a[s] = eta_pows[k] * eq_rho_a[k][s] * (gc ^ E::ONE);
                }
                let mut b = vec![E::ZERO; pp.b.bits];
                for (i, slot) in b.iter_mut().enumerate() {
                    *slot = eta_pows[kk + gg + k] * w_cols[grp.col0 + pp.col + i];
                }
                out.push(a);
                out.push(b);
            }
            // These constants already went into the fixed tree.
            for l in &grp.plan.lins {
                let mut c = vec![E::ZERO; l.run.bits];
                for (s, slot) in c.iter_mut().enumerate() {
                    let h = lin_cols[g].0[l.leaf + s].constant;
                    *slot = eta_pows[kk + g] * eq_rho_c[g][l.leaf + s] * (h ^ E::ONE);
                }
                out.push(c);
            }
        }
        out
    }

    /// The scalars of each column's mask bits: `(eta^(2K + G + g) eq(rho_v_g, i), eta^(2K + 2G)
    /// eq(gamma, c))` for column `c`, place `i` in group `g`. Bit `t` of the column's mask has
    /// coefficient `A basis(t) + C basis(t)^(2^twist_c)`.
    fn mask_scalars(&self, eq_rho_v: &[Vec<E>], eq_gamma: &[E], eta_pows: &[E]) -> Vec<(E, E)> {
        let (kk, gg) = (self.prods.len(), self.groups.len());
        self.cols
            .iter()
            .enumerate()
            .map(|(c, col)| {
                let grp = &self.groups[col.group];
                (eta_pows[2 * kk + gg + col.group] * eq_rho_v[col.group][c - grp.col0], eta_pows[2 * kk + 2 * gg] * eq_gamma[c])
            })
            .collect()
    }
}

// ------------------------------------------------------------------------------------------------
// Slice kernels over the worker pool
// ------------------------------------------------------------------------------------------------

/// For a single row, each operand word is still a packed bit mask. Contract
/// the high (run, word) index before any low round. Gamma[i,j] sums the
/// coefficient of lane i for words with bit j set. Every word contributes
/// all 64 bits, even when only a prefix of its coefficients is nonzero.
///
/// Feed (unit row i, Gamma[i,.]) to the existing six rounds alongside the
/// mask. Their bilinear histogram is exactly Gamma, so every pair sent is
/// unchanged (Dsig.Spine.Char2SplitEqSvo.rounds). The gather still needs
/// each original word weight, recovered after theta in `project_runs`.
fn packed_runs<E: MulField>(coefs: &[Vec<E>], operands: &[Vec<Vec<u64>>]) -> (Vec<E>, Vec<E>) {
    // Each word with its coefficients where they lie: a copy by lanes would be as large as `coefs`.
    let mut tiles: Vec<(&[E], u64)> = Vec::with_capacity(operands.iter().map(Vec::len).sum());
    for (run, words) in coefs.iter().zip(operands) {
        debug_assert_eq!(run.len().div_ceil(64), words.len());
        tiles.extend(run.chunks(64).zip(words).map(|(chunk, word)| {
            debug_assert_eq!(word.len(), 1);
            (chunk, word[0])
        }));
    }
    let mut unit = vec![E::ZERO; 64 * 64];
    for i in 0..64 {
        unit[65 * i] = E::ONE;
    }
    let gamma = par::map_range(64, 1, |i| {
        dsig_binfield::poly::bit_column_sums(
            tiles.len(),
            |at, dst| dst.iter_mut().zip(&tiles[at..]).for_each(|(x, (chunk, _))| *x = chunk.get(i).copied().unwrap_or(E::ZERO)),
            |j| tiles[j].1,
        )
    });
    (unit, gamma.into_flattened())
}

fn project_runs<E: MulField>(coefs: &[Vec<E>], eq: &[E; 64]) -> Vec<E> {
    coefs.iter().flat_map(|run| run.chunks(64).map(|w| dot(w, &eq[..w.len()]))).collect()
}

fn dot_par<E: MulField>(a: &[E], b: &[E]) -> E {
    let n = a.len();
    par::fold_range(
        n.div_ceil(GRAIN),
        1,
        || E::ZERO,
        |acc, c| {
            let (lo, hi) = (c * GRAIN, ((c + 1) * GRAIN).min(n));
            acc ^ dot(&a[lo..hi], &b[lo..hi])
        },
        |p, q| p ^ q,
    )
}

/// `[sum a0 b0, sum (a0 + a1)(b0 + b1)]` over the pairs of `a`, `b`.
fn c02_par<E: MulField>(a: &[E], b: &[E]) -> [E; 2] {
    let n = a.len() / 2;
    par::fold_range(
        n.div_ceil(GRAIN),
        1,
        || [E::ZERO; 2],
        |acc, c| {
            let (lo, hi) = (2 * c * GRAIN, (2 * (c + 1) * GRAIN).min(2 * n));
            let p = pair_products_c02(&a[lo..hi], &b[lo..hi]);
            [acc[0] ^ p[0], acc[1] ^ p[1]]
        },
        |p, q| [p[0] ^ q[0], p[1] ^ q[1]],
    )
}

fn fold_par<E: MulField>(src: &[E], r: E) -> Vec<E> {
    par::fill_vec(src.len() / 2, E::ZERO, GRAIN, |off, chunk| fold_slice(&src[2 * off..2 * (off + chunk.len())], r, chunk))
}

/// `v` folded at `r` (as [`fold_par`]), through `scratch`: the two buffers alternate, so a run of
/// folds takes no new memory after the first.
fn fold_swap<E: MulField>(v: &mut Vec<E>, scratch: &mut Vec<E>, r: E) {
    let half = v.len() / 2;
    scratch.clear();
    scratch.resize(half, E::ZERO);
    let src = &v[..];
    par::for_each_chunk_mut(&mut scratch[..], GRAIN, |off, chunk| fold_slice(&src[2 * off..2 * (off + chunk.len())], r, chunk));
    core::mem::swap(v, scratch);
}

// ------------------------------------------------------------------------------------------------
// Product trees
// ------------------------------------------------------------------------------------------------

/// Buffers of field elements a proof has finished reading, kept for its later tables: a table
/// written over one of them reuses pages already mapped, where a new table faults in each of its
/// pages (an Ed25519 proof's trees are about 1.3 GB).
#[derive(Default)]
struct Spare<E>(Vec<Vec<E>>);

impl<E: MulField> Spare<E> {
    fn give(&mut self, bufs: impl IntoIterator<Item = Vec<E>>) {
        self.0.extend(bufs.into_iter().filter(|b| !b.is_empty()));
    }

    /// A buffer of `len` elements whose values the caller overwrites: the shortest spare one at
    /// least that long, cut to it, else a new one, first touched by the workers.
    fn take(&mut self, len: usize) -> Vec<E> {
        let best = self.0.iter().enumerate().filter(|(_, b)| b.len() >= len).min_by_key(|(_, b)| b.len()).map(|(i, _)| i);
        match best {
            Some(i) => {
                let mut b = self.0.swap_remove(i);
                b.truncate(len);
                b
            }
            None => par::fill_vec(len, E::ZERO, GRAIN, |_, _| ()),
        }
    }
}

/// The product tree with `k` levels over the leaves `leaves` of `rows` rows, and its roots.
///
/// A level's nodes are stored with the row in the low index bits and the leaf slot above it
/// (leaf `s` of row `x` at `x + 2^n s`): the node above `v[y]` and `v[y + half]` is their product
/// at `y` of the next level. So a level multiplies its two contiguous halves, the leaves pair
/// over the highest slot bit and the roots' layer over the lowest, and its sum-check binds the
/// row variables first. A leaf point is the rows' coordinates followed by the slot's, lowest bit
/// first (`Dsig.Spine.IntMulSound.lay`).
///
/// A tree with `c` real leaf columns (the columns `c..2^k` are ones) stores only them: node `s`
/// of a level is one exactly when `s >= c`, so a level of `2^j` slots stores its first
/// `min(c, 2^j)` columns, and a node whose partner in the level below is one copies its other
/// child. `leaves` holds the `c` columns.
fn build_tree<E: MulField>(leaves: Vec<E>, k: usize, rows: usize, spare: &mut Spare<E>) -> (Vec<Vec<E>>, Vec<E>) {
    let mut levels = Vec::with_capacity(k);
    let mut cur = leaves;
    for j in 0..k {
        let half = rows << (k - j - 1);
        // The nodes below `prod` have both children stored.
        let prod = cur.len().saturating_sub(half);
        let mut next = spare.take(cur.len().min(half));
        par::for_each_chunk_mut(&mut next, GRAIN, |off, chunk| {
            let end = off + chunk.len();
            let m = prod.clamp(off, end);
            if m > off {
                mul_slice(&cur[off..m], &cur[half + off..half + m], &mut chunk[..m - off]);
            }
            chunk[m - off..].copy_from_slice(&cur[m..end]);
        });
        levels.push(cur);
        cur = next;
    }
    (levels, cur)
}

/// The trees whose leaves have public constants, proved without storing their lowest levels.
mod public_tree;
use public_tree::{
    fixed_tree, pattern_rounds, prefold_public, prefold_public_level1, prefold_public_twice, public_levels, public_round0, public_round0_level1,
    public_round1,
};
#[cfg(test)]
use public_tree::STORED_LEAVES;

/// One layer of a batched tree reduction: the cubic rounds `[c0, c2, c3]` of its sum-check and
/// the two children of every tree still running, in tree order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchLayer<E = BinExt> {
    pub rounds: Vec<[E; 3]>,
    pub children: Vec<[E; 2]>,
}

/// A batched tree reduction ([`prove_batch`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BatchGkrProof<E = BinExt> {
    pub layers: Vec<BatchLayer<E>>,
}

/// A tree's result of [`prove_batch`]: its leaf point, and its leaf level at the point's first
/// `n` coordinates (the rows), one value per real leaf slot (the slots above them are ones).
struct BatchLeaf<E> {
    point: Vec<E>,
    columns: Vec<E>,
}

/// One task of a round after the first of [`prove_batch`]: pairs `p0..p1` of the round, its
/// part of the round's `eq` table, and of every running tree's two folded halves the values
/// stored in its range (a half's ones are not stored).
struct FoldTask<'a, E> {
    p0: usize,
    w: &'a mut [E],
    halves: Vec<(&'a mut [E], &'a mut [E])>,
    terms: [E; 3],
}

/// At most one range of pairs per thread, each at least [`GRAIN`] pairs.
fn pair_ranges(pairs: usize) -> Vec<(usize, usize)> {
    // Four ranges a thread, so a slow or loaded core does not hold the round.
    let tasks = (4 * par::threads()).min(pairs.div_ceil(GRAIN)).max(1);
    let per = pairs.div_ceil(tasks);
    (0..tasks).map(|i| (i * per, ((i + 1) * per).min(pairs))).filter(|(lo, hi)| lo < hi).collect()
}

/// A round's three sums over the pairs of `a`, `b` weighted by `w`: `[sum w a0 b0, sum w a1 b1,
/// sum w (a0 + a1)(b0 + b1)]`, the middle one only `with_one` (else zero).
fn round_terms<E: MulField>(w: &[E], a: &[E], b: &[E], with_one: bool) -> [E; 3] {
    if with_one {
        weighted_pair_products_01inf(w, a, b)
    } else {
        let [x0, x2] = weighted_pair_products(w, a, b);
        [x0, E::ZERO, x2]
    }
}

/// `2 GRAIN` ones: a chunk of a half past its stored values.

/// Elements `e0..e1` of a half whose stored values are `v` and whose later elements are ones:
/// `None` when all of them are ones.
fn half_view<E: MulField>(v: &[E], e0: usize, e1: usize) -> Option<Cow<'_, [E]>> {
    if e0 >= v.len() {
        None
    } else if e1 <= v.len() {
        Some(Cow::Borrowed(&v[e0..e1]))
    } else {
        let mut own = v[e0..].to_vec();
        own.resize(e1 - e0, E::ONE);
        Some(Cow::Owned(own))
    }
}

/// [`round_terms`] over pairs whose halves are `a` and `b`, `None` for ones. Where both are
/// ones a pair adds `w (1, 1, 0)`; `w_sum` keeps the sum of `w` once computed.
fn view_terms<E: MulField>(w: &[E], a: Option<&[E]>, b: Option<&[E]>, with_one: bool, w_sum: &mut Option<E>) -> [E; 3] {
    match (a, b) {
        (None, None) => {
            let s = *w_sum.get_or_insert_with(|| w.iter().fold(E::ZERO, |acc, &x| acc ^ x));
            [s, if with_one { s } else { E::ZERO }, E::ZERO]
        }
        (a, b) => {
            let ones = &E::ones()[..2 * w.len()];
            round_terms(w, a.unwrap_or(ones), b.unwrap_or(ones), with_one)
        }
    }
}

/// Value `i` of a half whose stored values are `v`: one past them.
fn half_get<E: MulField>(v: &[E], i: usize) -> E {
    v.get(i).copied().unwrap_or(E::ONE)
}

fn add3<E: MulField>(p: [E; 3], q: [E; 3]) -> [E; 3] {
    [p[0] ^ q[0], p[1] ^ q[1], p[2] ^ q[2]]
}

fn scale3<E: MulField>(s: E, p: [E; 3]) -> [E; 3] {
    [s * p[0], s * p[1], s * p[2]]
}

/// Reduce claims on the roots of several product trees at one point to a claim on each tree's
/// leaves. `trees[t]` holds tree `t`'s levels as [`build_tree`] stores them, leaves first, then
/// its roots; its depth is one less than their number. The trees run over the rows of `point`;
/// layer `l`, counted from the roots, runs over the trees deeper than `l`: a challenge `beta`, one
/// sum-check of `sum_y eq(point, y) sum_t beta^t a_t[y] b_t[y]` over the layer's two halves `a_t`,
/// `b_t`, sent as cubics `[c0, c2, c3]`, then every such tree's two child evaluations and one line
/// challenge `lambda`, which becomes the point's next coordinate. A tree that has run its levels
/// keeps its claim at the point of that layer.
///
/// The round polynomial is `eq(point_j, X)` times a quadratic `t` (Gruen), the same factor for
/// every tree: the prover computes `t(0)` and the leading coefficient, and takes `t(1)` from the
/// batched claim over the `eq` factors bound so far, `(1 + point_j) t(0) + point_j t(1)`, which
/// after the round is `t` at its challenge.
///
/// Every round is one dispatch over all running trees. A round after the first folds the halves
/// with the previous round's challenge and sums its own terms over the folded pairs in the same
/// pass. A half is stored as its values up to the first of its trailing ones (a level's padding
/// slots, then what they fold to: two ones fold to one), so a round's stored values are half
/// its predecessor's, rounded up; a pair of ones in both halves adds only its `eq` weight. The
/// folded halves take no new memory: they alternate between the layer's level and the level of
/// the layer before (the roots for the first layer), which nothing reads again. So `trees` is
/// overwritten; what a caller needs of the leaves comes back as [`BatchLeaf::columns`].
///
/// A tree with `public[t] = Some(cols)` stores none of its lowest [`public_levels`] levels (its
/// leaves `sel(bit, constant)` of the columns `cols`, and level 1 when it has three levels or more;
/// `public_tree::build_public_tree`). At the layers whose children are unstored, which need
/// `n >= 1`, the first round's sums come from buckets of the `eq` weights by the bits
/// ([`public_round0`], [`public_round0_level1`]) and the halves folded once from a table per column
/// ([`prefold_public`], [`prefold_public_level1`]); every message is the one the stored levels give.
fn prove_batch<E: MulField>(
    trees: &mut [Vec<Vec<E>>],
    public: &[Option<&[FixedCol<'_, E>]>],
    mut point: Vec<E>,
    claims: &[E],
    round_label: &[u8],
    children_label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (BatchGkrProof<E>, Vec<BatchLeaf<E>>) {
    let n = point.len();
    let depths: Vec<usize> = trees.iter().map(|t| t.len() - 1).collect();
    // Each level's stored values, before the reduction reuses its buffer; a public tree's leaves
    // count as stored.
    let mut stored: Vec<Vec<usize>> = trees.iter().map(|t| t.iter().map(Vec::len).collect()).collect();
    for (t, cols) in public.iter().enumerate() {
        if let Some(cols) = cols {
            let virt = public_levels(depths[t]);
            assert!(n >= 1 && depths[t] >= 2 && trees[t][..virt].iter().all(Vec::is_empty), "a public tree has rows, two levels and its lowest levels unstored");
            // Level `l` stores `min(c, 2^(depth - l))` columns.
            for (l, len) in stored[t][..virt].iter_mut().enumerate() {
                *len = cols.len().min(1 << (depths[t] - l)) << n;
            }
        }
    }
    let depth = depths.iter().copied().max().unwrap_or(0);
    let mut claims = claims.to_vec();
    let mut leaves: Vec<Option<BatchLeaf<E>>> = (0..trees.len()).map(|_| None).collect();
    let mut leaf_columns: Vec<Vec<E>> = vec![Vec::new(); trees.len()];
    let mut layers = Vec::with_capacity(depth);
    // The `eq` tables of the odd rounds; the even rounds use the layer's own table.
    let mut w_odd = vec![E::ZERO; if n + depth >= 3 { 1 << (n + depth - 3) } else { 0 }];
    for l in 0..depth {
        let active: Vec<usize> = (0..trees.len()).filter(|&t| depths[t] > l).collect();
        let beta = tx.draw_challenge();
        let pows = powers(beta, trees.len());
        let d = point.len();
        // Level `cur(t)` of tree `t` is this layer's; `cur(t) + 1` is the previous layer's.
        let cur = |t: usize| depths[t] - 1 - l;
        // The halves after round `j` (`j < d`) live in the level for even `j`, else in the
        // previous one: the first half's stored values, then the second's.
        let buf = |j: usize| usize::from(j % 2 == 1);
        let at_leaves = |t: usize| depths[t] == l + 1;
        // A public tree at a layer whose children are unstored: they are read from the bits.
        let virt = |t: usize| public[t].is_some() && cur(t) < public_levels(depths[t]);
        // Its rounds summed from buckets before its halves are written.
        let pattern = |t: usize| pattern_rounds(cur(t), n);
        // Per running tree, the stored values of its two halves after the current round.
        let mut reals: Vec<(usize, usize)> = active
            .iter()
            .map(|&t| {
                let s = stored[t][cur(t)];
                (s.min(1 << d), s - s.min(1 << d))
            })
            .collect();
        if n == 0 {
            for &t in &active {
                if at_leaves(t) {
                    leaf_columns[t] = trees[t][cur(t)][..stored[t][cur(t)]].to_vec();
                }
            }
        }
        let mut w_even = if d >= 1 { eq_table(&point[1..]) } else { Vec::new() };
        let mut scale = E::ONE;
        let mut reduced = active.iter().fold(E::ZERO, |acc, &t| acc ^ (pows[t] * claims[t]));
        let mut rounds = Vec::with_capacity(d);
        let mut y_star: Vec<E> = Vec::with_capacity(d);
        for j in 0..d {
            let with_one = point[j] == E::ZERO;
            let pairs = 1usize << (d - j - 1);
            let [t0, x1, t2] = if j == 0 {
                let halves: Vec<(&[E], &[E], E)> = active
                    .iter()
                    .zip(&reals)
                    .filter(|&(&t, _)| !virt(t))
                    .map(|(&t, &(ra, rb))| {
                        let (a, b) = trees[t][cur(t)][..ra + rb].split_at(ra);
                        (a, b, pows[t])
                    })
                    .collect();
                let w = &w_even;
                let stored_terms = par::fold_range(
                    pairs.div_ceil(GRAIN),
                    1,
                    || [E::ZERO; 3],
                    |acc, c| {
                        let (lo, hi) = (c * GRAIN, ((c + 1) * GRAIN).min(pairs));
                        let mut w_sum = None;
                        halves.iter().fold(acc, |acc, &(a, b, p)| {
                            let (va, vb) = (half_view(a, 2 * lo, 2 * hi), half_view(b, 2 * lo, 2 * hi));
                            add3(acc, scale3(p, view_terms(&w[lo..hi], va.as_deref(), vb.as_deref(), with_one, &mut w_sum)))
                        })
                    },
                    add3,
                );
                active.iter().filter(|&&t| virt(t)).fold(stored_terms, |acc, &t| {
                    let cols = public[t].expect("a public tree");
                    let terms = if cur(t) == 0 { public_round0(cols, 1 << n, &point) } else { public_round0_level1(cols, 1 << n, &point) };
                    add3(acc, scale3(pows[t], terms))
                })
            } else {
                let r = y_star[j - 1];
                let ranges = pair_ranges(pairs);
                let (w_src, w_dst): (&[E], &mut [E]) =
                    if j % 2 == 1 { (&w_even[..2 * pairs], &mut w_odd[..pairs]) } else { (&w_odd[..2 * pairs], &mut w_even[..pairs]) };
                let mut tasks: Vec<FoldTask<'_, E>> = Vec::with_capacity(ranges.len());
                let mut w_rest = w_dst;
                for &(p0, p1) in &ranges {
                    let (w, rest) = core::mem::take(&mut w_rest).split_at_mut(p1 - p0);
                    w_rest = rest;
                    tasks.push(FoldTask { p0, w, halves: Vec::with_capacity(active.len()), terms: [E::ZERO; 3] });
                }
                // Per running tree, the stored halves after round `j - 1` and its weight.
                let mut srcs: Vec<(&[E], &[E], E)> = Vec::with_capacity(active.len());
                let mut i = 0;
                for (t, tree) in trees.iter_mut().enumerate() {
                    if depths[t] <= l {
                        continue;
                    }
                    let (ra, rb) = reals[i];
                    let (na, nb) = (ra.div_ceil(2), rb.div_ceil(2));
                    reals[i] = (na, nb);
                    i += 1;
                    // A public tree's unstored children in a round summed from buckets: nothing is
                    // written (its sums are added below).
                    if virt(t) && j < pattern(t) {
                        continue;
                    }
                    let (lo, hi) = tree.split_at_mut(cur(t) + 1);
                    let (level, prev) = (&mut lo[cur(t)], &mut hi[0]);
                    let (src, dst) = if buf(j) == 1 { (level, prev) } else { (prev, level) };
                    if dst.len() < na + nb {
                        dst.resize(na + nb, E::ONE);
                    }
                    // A public tree's unstored children after its bucket rounds: its halves, folded
                    // as many times, are written here, and its (empty) sources fold nothing below.
                    let prefolded = virt(t) && j == pattern(t);
                    if prefolded {
                        let cols = public[t].expect("a public tree");
                        match (cur(t), j) {
                            (0, 1) => prefold_public(cols, 1 << n, y_star[0], &mut dst[..na + nb]),
                            (0, _) => prefold_public_twice(cols, 1 << n, y_star[0], y_star[1], &mut dst[..na + nb]),
                            _ => prefold_public_level1(cols, 1 << n, 1 << (depths[t] - 1), y_star[0], &mut dst[..na + nb]),
                        }
                    }
                    let (sa, sb): (&[E], &[E]) = if prefolded { (&[], &[]) } else { src[..ra + rb].split_at(ra) };
                    srcs.push((sa, sb, pows[t]));
                    let (mut da, rest) = dst[..na + nb].split_at_mut(na);
                    let mut db = rest;
                    for (task, &(p0, p1)) in tasks.iter_mut().zip(&ranges) {
                        let (a, ra_rest) = core::mem::take(&mut da).split_at_mut((2 * p1).min(na) - (2 * p0).min(na));
                        let (b, rb_rest) = core::mem::take(&mut db).split_at_mut((2 * p1).min(nb) - (2 * p0).min(nb));
                        (da, db) = (ra_rest, rb_rest);
                        task.halves.push((a, b));
                    }
                }
                // Fold the stored values of `src` at elements `e0..e1` into `dst` (which starts at
                // element `base`); a last odd value pairs with a one.
                let fold_half = |src: &[E], dst: &mut [E], base: usize, e0: usize, e1: usize| {
                    let end = e1.min(base + dst.len());
                    let full = end.min(src.len() / 2);
                    if full > e0 {
                        fold_slice(&src[2 * e0..2 * full], r, &mut dst[e0 - base..full - base]);
                    }
                    let odd = src.len() / 2;
                    if src.len() % 2 == 1 && odd >= e0 && odd < end {
                        let x = src[2 * odd];
                        dst[odd - base] = x ^ (r * (x ^ E::ONE));
                    }
                };
                par::for_each_chunk_mut(&mut tasks, 1, |_, part| {
                    for task in part {
                        let len = task.w.len();
                        let base = 2 * task.p0;
                        let mut terms = [E::ZERO; 3];
                        for s0 in (0..len).step_by(GRAIN) {
                            let s1 = (s0 + GRAIN).min(len);
                            let (g0, g1) = (task.p0 + s0, task.p0 + s1);
                            for (s, slot) in task.w[s0..s1].iter_mut().enumerate() {
                                *slot = w_src[2 * (g0 + s)] ^ w_src[2 * (g0 + s) + 1];
                            }
                            let w = &task.w[s0..s1];
                            let mut w_sum = None;
                            for ((a, b), &(sa, sb, p)) in task.halves.iter_mut().zip(&srcs) {
                                fold_half(sa, a, base, 2 * g0, 2 * g1);
                                fold_half(sb, b, base, 2 * g0, 2 * g1);
                                let (va, vb) = (half_view(a, 2 * s0, 2 * s1), half_view(b, 2 * s0, 2 * s1));
                                terms = add3(terms, scale3(p, view_terms(w, va.as_deref(), vb.as_deref(), with_one, &mut w_sum)));
                            }
                        }
                        task.terms = terms;
                    }
                });
                let stored_terms = tasks.iter().fold([E::ZERO; 3], |acc, task| add3(acc, task.terms));
                active.iter().filter(|&&t| virt(t) && j < pattern(t)).fold(stored_terms, |acc, &t| {
                    let cols = public[t].expect("a public tree");
                    add3(acc, scale3(pows[t], public_round1(cols, 1 << n, &point, y_star[0])))
                })
            };
            let one_rho = E::ONE ^ point[j];
            let t_one = if with_one { x1 } else { (reduced ^ (one_rho * t0)) * point[j].inverse() };
            let t1 = t_one ^ t0 ^ t2;
            let msg = [scale * one_rho * t0, scale * ((one_rho * t2) ^ t1), scale * t2];
            let sent = tx.send(round_label, &msg);
            let r = tx.draw_challenge();
            rounds.push([sent[0], sent[1], sent[2]]);
            y_star.push(r);
            scale *= one_rho ^ r;
            reduced = t0 ^ (r * (t1 ^ (r * t2)));
            // A tree at its leaves: its halves after the `n` row rounds, written by round `n`, are
            // its columns at the rows' point.
            if j == n && n >= 1 {
                for (&t, &(ra, rb)) in active.iter().zip(&reals) {
                    if at_leaves(t) {
                        leaf_columns[t] = trees[t][cur(t) + buf(n)][..ra + rb].to_vec();
                    }
                }
            }
        }
        // The children: the halves after the last round folded with its challenge.
        let mut children = Vec::with_capacity(2 * active.len());
        for (&t, &(ra, rb)) in active.iter().zip(&reals) {
            let (c0, c1) = if d == 0 {
                let x = &trees[t][cur(t)][..ra + rb];
                (half_get(&x[..ra], 0), half_get(&x[ra..], 0))
            } else {
                let (x, r) = (&trees[t][cur(t) + buf(d - 1)][..ra + rb], y_star[d - 1]);
                let fold = |v: &[E]| {
                    let (v0, v1) = (half_get(v, 0), half_get(v, 1));
                    v0 ^ (r * (v0 ^ v1))
                };
                (fold(&x[..ra]), fold(&x[ra..]))
            };
            children.extend([c0, c1]);
            if at_leaves(t) && n == d {
                leaf_columns[t] = vec![c0, c1];
            }
        }
        let sent = tx.send(children_label, &children);
        let lambda = tx.draw_challenge();
        point = y_star;
        point.push(lambda);
        let mut pairs = Vec::with_capacity(active.len());
        for (i, &t) in active.iter().enumerate() {
            let (c0, c1) = (children[2 * i], children[2 * i + 1]);
            claims[t] = c0 ^ (lambda * (c0 ^ c1));
            pairs.push([sent[2 * i], sent[2 * i + 1]]);
            if at_leaves(t) {
                leaves[t] = Some(BatchLeaf { point: point.clone(), columns: core::mem::take(&mut leaf_columns[t]) });
            }
        }
        layers.push(BatchLayer { rounds, children: pairs });
    }
    (BatchGkrProof { layers }, leaves.into_iter().map(|leaf| leaf.expect("every tree has a level")).collect())
}

/// A degree-2 sum-check of `sum_y w[y] m[y]`, rounds sent as `[c0, c2]`
/// ([`crate::hidden::verify_quad_rounds`]): the rounds, the point and `m~(point)`.
fn prove_quad<E: MulField>(mut w: Vec<E>, mut m: Vec<E>, label: &[u8], tx: &mut Tx<'_, E>) -> (Vec<[E; 2]>, Vec<E>, E) {
    let vars = w.len().trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    let (mut sw, mut sm) = (Vec::with_capacity(w.len() / 2), Vec::with_capacity(m.len() / 2));
    for _ in 0..vars {
        rounds.push(tx.send_pair(label, c02_par(&w, &m)));
        let r = tx.draw_challenge();
        point.push(r);
        fold_swap(&mut w, &mut sw, r);
        fold_swap(&mut m, &mut sm, r);
    }
    (rounds, point, m[0])
}

// ------------------------------------------------------------------------------------------------
// The Frobenius sum-check
// ------------------------------------------------------------------------------------------------

impl<E: MulField> IntMulCo<E> {
    /// Prove `sum_x sum_c W_c(x) (1 + b_c(x) (Abar_k(c)(x) + 1))` over every column `c`, with
    /// `W_c(x) = eq(gamma, c) eq(r1_g, x)^(2^twist_c)` for the column's group `g` and `k(c)` its
    /// product, rounds sent as cubics `[c0, c2, c3]`. `bw[k]` are the words of `b_k`, `eq_r1[g]`
    /// the table of group `g`'s `r1` and `abar[k]` the roots of product `k`'s base tree. Returns
    /// the rounds, the point `r2` and `Abar_k~(r2)` for every product.
    fn prove_twist(
        &self,
        bw: &[&[Vec<u64>]],
        eq_r1: &[Vec<E>],
        eq_gamma: &[E],
        abar: &[Vec<E>],
        spare: &mut Spare<E>,
        tx: &mut Tx<'_, E>,
    ) -> (Vec<[E; 3]>, Vec<E>, Vec<E>) {
        let cols = &self.cols;
        let lb = cols.len();
        let n = self.log_n;
        // Per group, its columns by twist.
        let mut by_twist: Vec<Vec<Vec<usize>>> =
            self.groups.iter().map(|g| vec![Vec::new(); g.shape.prods.iter().map(|p| p.b_bits).max().unwrap_or(1)]).collect();
        for (c, col) in cols.iter().enumerate() {
            by_twist[col.group][col.twist].push(c);
        }
        // Each product's first column and width.
        let spans: Vec<(usize, usize)> = self
            .prods
            .iter()
            .map(|&(g, p)| {
                let (grp, pp) = (&self.groups[g], &self.groups[g].plan.prods[p]);
                (grp.col0 + pp.col, pp.b.bits)
            })
            .collect();

        // `w[x lb + c] = W_c(x)`; its sum over `c` is the multilinear `u`.
        let mut w = spare.take(lb << n);
        par::for_each_aligned_chunk_mut(&mut w, lb * ROW_BLOCK, 1, |off, chunk| {
            let mut e = [E::ZERO; ROW_BLOCK];
            let mut tmp = [E::ZERO; ROW_BLOCK];
            for (q, block) in chunk.chunks_mut(lb * ROW_BLOCK).enumerate() {
                let x0 = off / lb + q * ROW_BLOCK;
                let rows = block.len() / lb;
                for (g, tw) in by_twist.iter().enumerate() {
                    e[..rows].copy_from_slice(&eq_r1[g][x0..x0 + rows]);
                    for (j, of_twist) in tw.iter().enumerate() {
                        for &c in of_twist {
                            scale_slice(eq_gamma[c], &e[..rows], &mut tmp[..rows]);
                            for r in 0..rows {
                                block[r * lb + c] = tmp[r];
                            }
                        }
                        if j + 1 < tw.len() {
                            mul_slice(&e[..rows], &e[..rows], &mut tmp[..rows]);
                            e[..rows].copy_from_slice(&tmp[..rows]);
                        }
                    }
                }
            }
        });
        let mut u = par::map_range(1usize << n, 64, |x| w[x * lb..(x + 1) * lb].iter().fold(E::ZERO, |acc, &v| acc ^ v));
        let mut ab: Vec<Vec<E>> = abar.to_vec();
        // The folds of `u` and of each `ab` alternate between these and their own buffers.
        let mut u_scratch: Vec<E> = Vec::with_capacity(u.len() / 2);
        let mut ab_scratch: Vec<Vec<E>> = ab.iter().map(|a| Vec::with_capacity(a.len() / 2)).collect();
        let mut rounds = Vec::with_capacity(n);
        let mut point: Vec<E> = Vec::with_capacity(n);
        let grain = (GRAIN / lb).max(4);
        // A pair's terms of one product from its `G(X) = sum_c W_c(X) b_c(X)` at 0, 1 and the leading
        // coefficient, and its `Abar_k` at the pair's two rows: `(a0 + da X)` is `Abar_k(X) + 1`.
        let product_terms = |g0: E, g_one: E, g2: E, a_lo: E, a_hi: E| {
            let g1 = g_one ^ g0 ^ g2;
            let (a0, da) = (a_lo ^ E::ONE, a_lo ^ a_hi);
            [a0 * g0, (a0 * g2) ^ (da * g1), da * g2]
        };
        // The rounds after the first write the folded weights and bit columns (`[x lb + c]`) as they
        // sum over them, alternating between two buffers each: the weights' first is `w`.
        let half = if n >= 1 { lb << (n - 1) } else { 0 };
        let (mut w_b, mut b_a, mut b_b) = (spare.take(half), spare.take(half), spare.take(half / 2));
        struct TwistTask<'a, E> {
            p0: usize,
            w: &'a mut [E],
            b: &'a mut [E],
            msg: [E; 3],
        }
        for round in 0..n {
            let pairs = 1usize << (n - 1 - round);
            let msg = if round == 0 {
                par::fold_range(
                    pairs,
                    grain,
                    || [E::ZERO; 3],
                    |acc, p| {
                        let (w0, w1) = (&w[2 * p * lb..(2 * p + 1) * lb], &w[(2 * p + 1) * lb..(2 * p + 2) * lb]);
                        let mut c = [u[2 * p], E::ZERO, E::ZERO];
                        for (k, &(lo, bits)) in spans.iter().enumerate() {
                            let (mut g0, mut g_one, mut g2) = (E::ZERO, E::ZERO, E::ZERO);
                            for i in 0..bits {
                                let (b0, b1) = (bw[k][i / 64][2 * p], bw[k][i / 64][2 * p + 1]);
                                g0 ^= masked(bit_mask(b0, i % 64), w0[lo + i]);
                                g_one ^= masked(bit_mask(b1, i % 64), w1[lo + i]);
                                g2 ^= masked(bit_mask(b0 ^ b1, i % 64), w0[lo + i] ^ w1[lo + i]);
                            }
                            c = add3(c, product_terms(g0, g_one, g2, ab[k][2 * p], ab[k][2 * p + 1]));
                        }
                        add3(acc, c)
                    },
                    add3,
                )
            } else {
                let r = point[round - 1];
                fold_swap(&mut u, &mut u_scratch, r);
                for (a, sa) in ab.iter_mut().zip(&mut ab_scratch) {
                    fold_swap(a, sa, r);
                }
                let (w_src, w_dst): (&[E], &mut [E]) = if round % 2 == 1 { (&w, &mut w_b) } else { (&w_b, &mut w) };
                let (b_src, b_dst): (&[E], &mut [E]) = if round % 2 == 1 { (&b_b, &mut b_a) } else { (&b_a, &mut b_b) };
                let tasks_n = (4 * par::threads()).min(pairs.div_ceil(grain)).max(1);
                let per = pairs.div_ceil(tasks_n);
                let (mut w_rest, mut b_rest) = (&mut w_dst[..2 * pairs * lb], &mut b_dst[..2 * pairs * lb]);
                let mut tasks: Vec<TwistTask<'_, E>> = Vec::with_capacity(tasks_n);
                for p0 in (0..pairs).step_by(per) {
                    let len = 2 * (per.min(pairs - p0)) * lb;
                    let (tw, wr) = core::mem::take(&mut w_rest).split_at_mut(len);
                    let (tb, br) = core::mem::take(&mut b_rest).split_at_mut(len);
                    (w_rest, b_rest) = (wr, br);
                    tasks.push(TwistTask { p0, w: tw, b: tb, msg: [E::ZERO; 3] });
                }
                // `b0 + r0 (b0 + b1)` for the four values of the first round's bits `(b0, b1)`.
                let sel = [E::ZERO, E::ONE ^ point[0], point[0], E::ONE];
                let (u, ab) = (&u, &ab);
                par::for_each_chunk_mut(&mut tasks, 1, |_, part| {
                    for task in part {
                        let mut acc = [E::ZERO; 3];
                        for (q, p) in (task.p0..task.p0 + task.w.len() / (2 * lb)).enumerate() {
                            // This round's rows `2p` and `2p + 1`, each folded from two rows of the last.
                            for e in 0..2 {
                                let (x, at) = (2 * p + e, (2 * q + e) * lb);
                                let src = &w_src[2 * x * lb..(2 * x + 2) * lb];
                                fold_pair_slice(&src[..lb], &src[lb..], r, &mut task.w[at..at + lb]);
                                let row = &mut task.b[at..at + lb];
                                if round == 1 {
                                    for (slot, col) in row.iter_mut().zip(cols) {
                                        let word = &bw[col.prod][col.bit / 64];
                                        let (b0, b1) = (word[2 * x] >> (col.bit % 64), word[2 * x + 1] >> (col.bit % 64));
                                        *slot = sel[((b0 & 1) | ((b1 & 1) << 1)) as usize];
                                    }
                                } else {
                                    let src = &b_src[2 * x * lb..(2 * x + 2) * lb];
                                    fold_pair_slice(&src[..lb], &src[lb..], r, row);
                                }
                            }
                            let (w0, w1) = task.w[2 * q * lb..(2 * q + 2) * lb].split_at(lb);
                            let (b0, b1) = task.b[2 * q * lb..(2 * q + 2) * lb].split_at(lb);
                            let mut c = [u[2 * p], E::ZERO, E::ZERO];
                            for (k, &(lo, bits)) in spans.iter().enumerate() {
                                let hi = lo + bits;
                                let [g0, g2] = pair_dot_diff(&w0[lo..hi], &w1[lo..hi], &b0[lo..hi], &b1[lo..hi]);
                                let g_one = dot(&w1[lo..hi], &b1[lo..hi]);
                                c = add3(c, product_terms(g0, g_one, g2, ab[k][2 * p], ab[k][2 * p + 1]));
                            }
                            acc = add3(acc, c);
                        }
                        task.msg = acc;
                    }
                });
                tasks.iter().fold([E::ZERO; 3], |acc, task| add3(acc, task.msg))
            };
            let sent = tx.send(LABEL_TWIST, &msg);
            rounds.push([sent[0], sent[1], sent[2]]);
            point.push(tx.draw_challenge());
        }
        if let Some(&r) = point.last() {
            for (a, sa) in ab.iter_mut().zip(&mut ab_scratch) {
                fold_swap(a, sa, r);
            }
        }
        (rounds, point, ab.iter().map(|a| a[0]).collect())
    }
}

// ------------------------------------------------------------------------------------------------
// The proof
// ------------------------------------------------------------------------------------------------

/// The proof of [`IntMulCo`]. Every field element is sent through the padded channel except
/// `columns`, which the prover masks itself with the mask segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulProof<E = BinExt> {
    /// Per group, `y0 = V~(r0) = C~(r0)`.
    pub roots: Vec<E>,
    /// The variable-base and linear trees of every group, batched from `r0`.
    pub trees: BatchGkrProof<E>,
    /// `sHat_c = LV~(c, r1) + q_c` for every column `c` of every group: public, masked by the
    /// mask segment.
    pub columns: Vec<E>,
    /// `sum_c eq(gamma, c) q_c^(2^twist_c)`.
    pub twist_mask: E,
    /// The Frobenius sum-check's rounds `[c0, c2, c3]`.
    pub twist: Vec<[E; 3]>,
    /// `Abar_k~(r2)` for every product `k`.
    pub base_evals: Vec<E>,
    /// `B_k = sum_i W_(k,i)(r2) b_k~(i, r2)` for every product `k`.
    pub b_sums: Vec<E>,
    /// The base trees of every product, batched from `r2`.
    pub base_trees: BatchGkrProof<E>,
    /// The bit batching's rounds `[c0, c2]` over the six bit variables.
    pub bit_rounds: Vec<[E; 2]>,
    /// The mask words' part of the bit batching's reduced claim.
    pub mask_part: E,
    /// The segment gather's rounds `[c0, c2]`.
    pub gather: Vec<[E; 2]>,
    /// The word segment's evaluation.
    pub seg_val: E,
    /// The mask gather's rounds `[c0, c2]`.
    pub mask_gather: Vec<[E; 2]>,
    /// The mask segment's evaluation.
    pub mask_val: E,
}

/// The sent fields of a batched tree reduction, if its layers' rounds grow by one each and every
/// layer has children.
fn batch_fields<E>(p: &BatchGkrProof<E>) -> Option<usize> {
    let Some(first) = p.layers.first() else { return Some(0) };
    let r0 = first.rounds.len();
    let mut total = 0usize;
    for (idx, layer) in p.layers.iter().enumerate() {
        if layer.rounds.len() != r0.checked_add(idx)? || layer.children.is_empty() {
            return None;
        }
        total = total.checked_add(layer.rounds.len().checked_mul(3)?)?.checked_add(layer.children.len().checked_mul(2)?)?;
    }
    Some(total)
}

fn batch_values<E: MulField>(p: &BatchGkrProof<E>) -> impl Iterator<Item = E> + '_ {
    p.layers.iter().flat_map(|l| l.rounds.iter().flatten().chain(l.children.iter().flatten()).copied())
}

fn write_batch<E: MulField>(w: &mut Writer, p: &BatchGkrProof<E>) {
    w.count(p.layers.len());
    for layer in &p.layers {
        write_rounds(w, &layer.rounds);
        write_rounds(w, &layer.children);
    }
}

fn read_batch<E: MulField>(r: &mut Reader<'_>) -> Option<BatchGkrProof<E>> {
    // Every layer has at least one pair of children, which bounds the count before anything is
    // allocated.
    let n_layers = r.count_within(usize::MAX, 2 * E::BYTES)?;
    let mut layers = Vec::with_capacity(n_layers);
    for _ in 0..n_layers {
        let rounds = read_rounds(r)?;
        let children = read_rounds(r)?;
        layers.push(BatchLayer { rounds, children });
    }
    Some(BatchGkrProof { layers })
}

fn write_list<E: MulField>(w: &mut Writer, v: &[E]) {
    w.count(v.len());
    w.exts(v);
}

fn read_list<E: MulField>(r: &mut Reader<'_>) -> Option<Vec<E>> {
    let n = r.count_within(usize::MAX, E::BYTES)?;
    r.fields(n)
}

fn write_rounds<const K: usize, E: MulField>(w: &mut Writer, v: &[[E; K]]) {
    w.count(v.len());
    for r in v {
        w.exts(r);
    }
}

fn read_rounds<const K: usize, E: MulField>(r: &mut Reader<'_>) -> Option<Vec<[E; K]>> {
    let n = r.count_within(usize::MAX, K * E::BYTES)?;
    let elems = r.fields::<E>(n.checked_mul(K)?)?;
    Some(elems.chunks_exact(K).map(|c| core::array::from_fn(|i| c[i])).collect())
}

impl<E: MulField> IntMulProof<E> {
    /// The number of field elements sent through the padded channel (everything but `columns`),
    /// or `None` if a batched tree reduction's layers do not grow by one round each.
    pub fn padded_fields(&self) -> Option<usize> {
        let trees = batch_fields(&self.trees)?.checked_add(batch_fields(&self.base_trees)?)?;
        let lists = self.roots.len().checked_add(self.base_evals.len())?.checked_add(self.b_sums.len())?;
        let rounds = self
            .twist
            .len()
            .checked_mul(3)?
            .checked_add(self.bit_rounds.len().checked_mul(2)?)?
            .checked_add(self.gather.len().checked_mul(2)?)?
            .checked_add(self.mask_gather.len().checked_mul(2)?)?;
        // `twist_mask`, `mask_part`, `seg_val`, `mask_val`.
        trees.checked_add(lists)?.checked_add(rounds)?.checked_add(4)
    }

    /// The field elements sent through the padded channel, in the order `prove_in` sends them.
    pub fn padded_values(&self) -> Vec<E> {
        self.values(&[])
    }

    /// Every field element of the proof in the order the receiver takes them: the padded values
    /// with the public `columns` after the trees from the root.
    fn received_values(&self) -> Vec<E> {
        self.values(&self.columns)
    }

    fn values(&self, columns: &[E]) -> Vec<E> {
        self.roots
            .iter()
            .copied()
            .chain(batch_values(&self.trees))
            .chain(columns.iter().copied())
            .chain([self.twist_mask])
            .chain(self.twist.iter().flatten().copied())
            .chain(self.base_evals.iter().chain(&self.b_sums).copied())
            .chain(batch_values(&self.base_trees))
            .chain(self.bit_rounds.iter().flatten().copied())
            .chain([self.mask_part])
            .chain(self.gather.iter().flatten().copied())
            .chain([self.seg_val])
            .chain(self.mask_gather.iter().flatten().copied())
            .chain([self.mask_val])
            .collect()
    }

    /// Products of two sent values the verifier takes: one per tree and layer and one per product
    /// term for the Frobenius step.
    pub fn products(&self) -> usize {
        let pairs = |p: &BatchGkrProof<E>| p.layers.iter().map(|l| l.children.len()).sum::<usize>();
        pairs(&self.trees) + pairs(&self.base_trees) + self.base_evals.len()
    }

    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        write_list(&mut w, &self.roots);
        write_batch(&mut w, &self.trees);
        write_list(&mut w, &self.columns);
        w.ext(self.twist_mask);
        write_rounds(&mut w, &self.twist);
        write_list(&mut w, &self.base_evals);
        write_list(&mut w, &self.b_sums);
        write_batch(&mut w, &self.base_trees);
        write_rounds(&mut w, &self.bit_rounds);
        w.ext(self.mask_part);
        write_rounds(&mut w, &self.gather);
        w.ext(self.seg_val);
        write_rounds(&mut w, &self.mask_gather);
        w.ext(self.mask_val);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let roots = read_list(&mut r)?;
        let trees = read_batch(&mut r)?;
        let columns = read_list(&mut r)?;
        let twist_mask = r.field()?;
        let twist = read_rounds(&mut r)?;
        let base_evals = read_list(&mut r)?;
        let b_sums = read_list(&mut r)?;
        let base_trees = read_batch(&mut r)?;
        let bit_rounds = read_rounds(&mut r)?;
        let mask_part = r.field()?;
        let gather = read_rounds(&mut r)?;
        let seg_val = r.field()?;
        let mask_gather = read_rounds(&mut r)?;
        let mask_val = r.field()?;
        r.finish()?;
        Some(Self {
            roots,
            trees,
            columns,
            twist_mask,
            twist,
            base_evals,
            b_sums,
            base_trees,
            bit_rounds,
            mask_part,
            gather,
            seg_val,
            mask_gather,
            mask_val,
        })
    }
}

/// Field elements a batched tree reduction over trees of `depths` levels from a point of `n`
/// coordinates sends: three per round, two children per tree and layer.
fn batch_sends(n: usize, depths: &[usize]) -> usize {
    let d = depths.iter().copied().max().unwrap_or(0);
    (0..d).map(|l| 3 * (n + l) + 2 * depths.iter().filter(|&&t| t > l).count()).sum()
}

impl<E: MulField> Coprocessor<E> for IntMulCo<E> {
    type Proof = IntMulProof<E>;
    type Error = IntMulError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        let n = self.log_n;
        let (m, mm) = (layout.segment(self.seg).vars - 6, self.mask_vars() - 6);
        let (d0, d1) = self.depths();
        let (kk, gg) = (self.prods.len(), self.groups.len());
        let sends = gg
            + batch_sends(n, &d0)
            + 1
            + 3 * n
            + 2 * kk
            + batch_sends(n, &d1)
            + 2 * BIT_VARS
            + 1
            + 2 * m
            + 1
            + 2 * mm
            + 1;
        HiddenShape { sends, products: d0.iter().sum::<usize>() + d1.iter().sum::<usize>() + kk }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(IntMulProof<E>, Vec<Claim<E>>), IntMulError> {
        tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let seg_words = table.segment(self.seg);
        let mask_words = &table.segment(self.mask)[..1 << (self.mask_vars() - 6)];
        let n = self.log_n;
        let rows = 1usize << n;
        let (kk, gg, lb) = (self.prods.len(), self.groups.len(), self.cols.len());
        let runs = self.runs();
        // Every run's words over the rows, in run order.
        let opnd: Vec<Vec<Vec<u64>>> = runs.iter().map(|&(g, run, _)| self.groups[g].operand(seg_words, run, rows)).collect();
        let b_of = |k: usize| {
            let (g, p) = self.prods[k];
            opnd[self.groups[g].run0 + 2 * p + 1].as_slice()
        };

        // The variable-base and linear trees; the base trees are built after their reduction, in
        // the buffers it frees.
        let span = crate::slab::Span::now();
        let mut spare = Spare::<E>::default();
        let mut roots_trees: Vec<Vec<Vec<E>>> = Vec::with_capacity(2 * gg);
        let mut v_roots = Vec::with_capacity(gg);
        // Each group's linear columns, kept for the reduction when its linear tree is public.
        let mut lin_cols: Vec<(Vec<FixedCol<'_, E>>, bool)> = Vec::with_capacity(gg);
        for grp in &self.groups {
            let r0 = grp.run0;
            let lin_consts = grp.lin_consts::<E>();
            let kc = grp.plan.kc;
            let lin0 = r0 + 2 * grp.plan.prods.len();
            let c_cols: Vec<FixedCol<'_, E>> = grp
                .plan
                .lins
                .iter()
                .enumerate()
                .flat_map(|(j, l)| {
                    let cw = &opnd[lin0 + j];
                    let consts = &lin_consts[j];
                    (0..l.run.bits).map(move |s| FixedCol { word: &cw[s / 64], bit: s % 64, constant: consts[s] })
                })
                .collect();
            let (mut c_levels, c_root, c_public) = fixed_tree(&c_cols, kc, rows, &mut spare);
            c_levels.push(c_root);
            lin_cols.push((c_cols, c_public));
            let bases: Vec<Vec<E>> = grp
                .plan
                .prods
                .iter()
                .zip(&grp.shape.prods)
                .enumerate()
                .map(|(p, (pp, sh))| base_powers(&opnd[r0 + 2 * p], pp.a.bits, pow_weight(&sh.weight), rows))
                .collect();
            let bw: Vec<&[Vec<u64>]> = (0..grp.plan.prods.len()).map(|p| opnd[r0 + 2 * p + 1].as_slice()).collect();
            let (v_levels, v_root) = build_tree(grp.var_leaves(&bw, bases, n), grp.plan.kb, rows, &mut spare);
            roots_trees.push(v_levels);
            roots_trees.push(c_levels);
            v_roots.push(v_root);
        }
        crate::slab::trace(
            "intmul trees",
            span,
            format_args!("{gg} groups, 2^{n} rows, {kk} products, {lb} columns"),
        );

        // 1. Root.
        let r0 = tx.draw_challenges(n);
        let eq_r0 = eq_table(&r0);
        let y0: Vec<E> = v_roots.iter().map(|v| dot_par(&eq_r0, v)).collect();
        drop(eq_r0);
        for (g, v_root) in v_roots.into_iter().enumerate() {
            roots_trees[2 * g].push(v_root);
        }
        let roots = tx.send(LABEL_ROOT, &y0);

        // 2. The variable-base and linear trees of every group, batched.
        let span = crate::slab::Span::now();
        let claims0: Vec<E> = y0.iter().flat_map(|&y| [y, y]).collect();
        let public0: Vec<Option<&[FixedCol<'_, E>]>> =
            lin_cols.iter().flat_map(|(cols, public)| [None, public.then_some(cols.as_slice())]).collect();
        let (trees, leaves0) = prove_batch(&mut roots_trees, &public0, r0, &claims0, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, tx);
        drop(public0);
        spare.give(roots_trees.into_iter().flatten());
        let eq_r1: Vec<Vec<E>> = (0..gg).map(|g| eq_table(&leaves0[2 * g].point[..n])).collect();
        let mut q = Vec::with_capacity(lb);
        let mut s_hat = Vec::with_capacity(lb);
        for (g, grp) in self.groups.iter().enumerate() {
            let cols = &leaves0[2 * g].columns;
            for i in 0..grp.plan.lb {
                let c = grp.col0 + i;
                let qc = read_ext(&mask_words[E::WORDS * c..]);
                q.push(qc);
                s_hat.push(cols[i] ^ qc);
            }
        }
        let columns = tx.send_public(LABEL_COLUMNS, &s_hat);
        crate::slab::trace("intmul trees from the root", span, format_args!(""));

        // The base trees.
        let span = crate::slab::Span::now();
        let mut base_trees: Vec<Vec<Vec<E>>> = Vec::with_capacity(kk);
        let mut abar: Vec<Vec<E>> = Vec::with_capacity(kk);
        let mut base_cols: Vec<(Vec<FixedCol<'_, E>>, bool)> = Vec::with_capacity(kk);
        for grp in &self.groups {
            let base_consts = grp.base_consts::<E>();
            for (p, pp) in grp.plan.prods.iter().enumerate() {
                let aw = &opnd[grp.run0 + 2 * p];
                let a_cols: Vec<FixedCol<'_, E>> = (0..pp.a.bits)
                    .map(|s| FixedCol { word: &aw[s / 64], bit: s % 64, constant: base_consts[p][s] })
                    .collect();
                let (levels, root, public) = fixed_tree(&a_cols, pp.ka, rows, &mut spare);
                base_trees.push(levels);
                abar.push(root);
                base_cols.push((a_cols, public));
            }
        }
        crate::slab::trace("intmul base trees built", span, format_args!(""));

        // 3. Frobenius step.
        let span = crate::slab::Span::now();
        let gamma = tx.draw_challenges(self.kb);
        let eq_gamma = eq_table(&gamma);
        let q_gamma =
            self.cols.iter().zip(&q).zip(&eq_gamma).fold(E::ZERO, |acc, ((col, &q), &e)| acc ^ (e * frobenius(q, col.twist)));
        let twist_mask = tx.send(LABEL_TWIST_MASK, &[q_gamma])[0];
        let bw_all: Vec<&[Vec<u64>]> = (0..kk).map(b_of).collect();
        let (twist, r2, abar_r2) = self.prove_twist(&bw_all, &eq_r1, &eq_gamma, &abar, &mut spare, tx);
        drop(eq_r1);
        for (tree, root) in base_trees.iter_mut().zip(abar) {
            tree.push(root);
        }
        let eq_r2 = eq_table(&r2);
        let r1: Vec<&[E]> = (0..gg).map(|g| &leaves0[2 * g].point[..n]).collect();
        let w_cols = self.twist_weights(&r1, &r2, &eq_gamma);
        let b_evals: Vec<Vec<E>> =
            self.prods.iter().enumerate().map(|(k, &(g, _))| column_evals(bw_all[k], &eq_r2, self.groups[g].count)).collect();
        let b_sums: Vec<E> = self
            .prods
            .iter()
            .zip(&b_evals)
            .map(|(&(g, p), e)| {
                let (grp, pp) = (&self.groups[g], &self.groups[g].plan.prods[p]);
                let lo = grp.col0 + pp.col;
                dot(&w_cols[lo..lo + pp.b.bits], &e[..pp.b.bits])
            })
            .collect();
        let mut finals = abar_r2.clone();
        finals.extend_from_slice(&b_sums);
        let sent = tx.send(LABEL_TWIST_FINALS, &finals);
        let (base_evals, b_sums) = (sent[..kk].to_vec(), sent[kk..].to_vec());
        crate::slab::trace("intmul frobenius step", span, format_args!(""));

        // 4. The base trees, batched.
        let span = crate::slab::Span::now();
        let public1: Vec<Option<&[FixedCol<'_, E>]>> = base_cols.iter().map(|(cols, public)| public.then_some(cols.as_slice())).collect();
        let (base_proof, leaves1) = prove_batch(&mut base_trees, &public1, r2.clone(), &abar_r2, LABEL_BASE_ROUND, LABEL_BASE_CHILDREN, tx);
        drop(public1);
        drop(base_cols);
        drop(base_trees);
        // The row points of the runs ([`Self::runs`]): `r2`, each product's `r3`, each group's `r4`.
        let points: Vec<Vec<E>> = core::iter::once(r2.clone())
            .chain(leaves1.iter().map(|leaf| leaf.point[..n].to_vec()))
            .chain((0..gg).map(|g| leaves0[2 * g + 1].point[..n].to_vec()))
            .collect();
        let eqs: Vec<Vec<E>> = core::iter::once(eq_r2).chain(points[1..].iter().map(|p| eq_table(p))).collect();
        crate::slab::trace("intmul base trees", span, format_args!(""));

        // 5. Bit batching over the six bit variables, the mask's columns as runs with no rows.
        let span = crate::slab::Span::now();
        let eta = tx.draw_challenge();
        let eta_pows = powers(eta, 2 * kk + 2 * gg + 1);
        let eq_rho_a: Vec<Vec<E>> = leaves1.iter().map(|leaf| eq_table(&leaf.point[n..])).collect();
        let eq_rho_c: Vec<Vec<E>> = (0..gg).map(|g| eq_table(&leaves0[2 * g + 1].point[n..])).collect();
        let eq_rho_v: Vec<Vec<E>> = (0..gg).map(|g| eq_table(&leaves0[2 * g].point[n..])).collect();
        let scalars = self.mask_scalars(&eq_rho_v, &eq_gamma, &eta_pows);
        let coefs = self.run_coefs(&eq_rho_a, &eq_rho_c, &w_cols, &eta_pows, &lin_cols);
        drop(lin_cols);
        // Only transpose when the contraction eliminates at least one
        // full 64-word tile. Multiple rows use the row-point evaluations.
        let (mut wv, mut ev, packed) = if n == 0 && runs.len() >= 128 {
            let (w, e) = packed_runs(&coefs, &opnd);
            (w, e, Some(coefs))
        } else {
            let len = runs.iter().map(|(_, r, _)| 64 * r.words).sum();
            let (mut w, mut e) = (Vec::with_capacity(len), Vec::with_capacity(len));
            let mut b = b_evals.into_iter();
            for ((&(g, run, pt), words), row) in runs.iter().zip(&opnd).zip(coefs) {
                w.extend(row);
                w.resize(w.len().next_multiple_of(64), E::ZERO);
                let values = if pt == 0 {
                    b.next().expect("one per product")
                } else {
                    column_evals(words, &eqs[pt], self.groups[g].count)
                };
                debug_assert_eq!(values.len(), 64 * run.words);
                e.extend(values);
            }
            (w, e, None)
        };
        drop(opnd);
        let run_words = wv.len() / 64;
        let mut bit_rounds = Vec::with_capacity(BIT_VARS);
        let mut theta = Vec::with_capacity(BIT_VARS);
        // The first round. Bit `t` of column `c`'s mask has coefficient
        // `A_c basis(t) + C_c basis(t)^(2^twist_c)` and its value is a bit, so the mask's part of
        // `sum w0 e0` is `A_c E + C_c E^(2^twist)` for `E` the mask's even bits, and of
        // `sum (w0 + w1)(e0 + e1)` the same of `D`, both bits of every pair whose bits differ.
        let [mut c0, mut c2] = c02_par(&wv, &ev);
        let even = 0x5555_5555_5555_5555u64;
        let mask_terms = par::map_range(lb, 16, |c| {
            let q = &mask_words[E::WORDS * c..][..E::WORDS];
            let (mut e, mut d) = (E::ZERO, E::ZERO);
            for ((we, wd), &x) in e.words_mut().iter_mut().zip(d.words_mut()).zip(q) {
                *we = GF2_64(x & even);
                let diff = (x ^ (x >> 1)) & even;
                *wd = GF2_64(diff | (diff << 1));
            }
            let ((a, g), tw) = (scalars[c], self.cols[c].twist);
            [(a * e) ^ (g * frobenius(e, tw)), (a * d) ^ (g * frobenius(d, tw))]
        });
        for [m0, m2] in mask_terms {
            c0 ^= m0;
            c2 ^= m2;
        }
        bit_rounds.push(tx.send_pair(LABEL_BITS, [c0, c2]));
        let r = tx.draw_challenge();
        theta.push(r);
        wv = fold_par(&wv, r);
        ev = fold_par(&ev, r);
        // The mask's coefficients after the round, `A_c B(i) + C_c B_twist(i)` from the basis and
        // its conjugates folded once each, and its bits folded to `b0 + r (b0 + b1)`.
        let frob = E::basis_frobenius();
        let bits = E::BITS;
        let half = bits / 2;
        let mut folded = vec![Vec::new(); bits];
        for col in &self.cols {
            let j = col.twist % bits;
            if folded[j].is_empty() {
                let row = &frob[bits * j..][..bits];
                folded[j] = (0..half).map(|i| row[2 * i] ^ (r * (row[2 * i] ^ row[2 * i + 1]))).collect();
            }
        }
        if folded[0].is_empty() {
            folded[0] = (0..half).map(|i| frob[2 * i] ^ (r * (frob[2 * i] ^ frob[2 * i + 1]))).collect();
        }
        let mut mask_w = vec![E::ZERO; half * lb];
        par::for_each_aligned_chunk_mut(&mut mask_w, half, 1, |off, chunk| {
            for (q, row) in chunk.chunks_exact_mut(half).enumerate() {
                let c = off / half + q;
                let (a, g) = scalars[c];
                let (base, conj) = (&folded[0], &folded[self.cols[c].twist % bits]);
                for (i, slot) in row.iter_mut().enumerate() {
                    *slot = (a * base[i]) ^ (g * conj[i]);
                }
            }
        });
        let fold_bit = [E::ZERO, E::ONE ^ r, r, E::ONE];
        let mask_e = &mask_words[..E::WORDS * lb];
        wv.extend(mask_w);
        ev.extend(mask_e.iter().flat_map(|&word| (0..32).map(move |p| fold_bit[((word >> (2 * p)) & 3) as usize])));
        debug_assert_eq!(wv.len(), ev.len());
        for _ in 1..BIT_VARS {
            bit_rounds.push(tx.send_pair(LABEL_BITS, c02_par(&wv, &ev)));
            let r = tx.draw_challenge();
            theta.push(r);
            wv = fold_par(&wv, r);
            ev = fold_par(&ev, r);
        }
        // `wv[(R, u)] = w~_(R,u)(theta)`, one weight per word of every run, then of every mask word.
        let (wb_runs, wb_mask) = wv.split_at(run_words);

        // 6. Gathers: the mask's part, then the segment's and the mask's sum-checks.
        let eq_theta: [E; 64] = eq_table(&theta).try_into().expect("64 bit weights");
        let projected = packed.map(|c| project_runs(&c, &eq_theta));
        let wb_runs = projected.as_deref().unwrap_or(wb_runs);
        let bit_map = WordBitMap::new(&eq_theta);
        let mut omega_m = vec![E::ZERO; mask_words.len()];
        omega_m[..wb_mask.len()].copy_from_slice(wb_mask);
        let mask_vals = par::map_range(mask_words.len(), 1 << 10, |w| bit_map.eval(mask_words[w]));
        let f_mask = dot_par(&omega_m, &mask_vals);
        let mask_part = tx.send(LABEL_MASK_PART, &[f_mask])[0];
        let word_vals = par::map_range(seg_words.len(), 1 << 10, |w| bit_map.eval(seg_words[w]));
        let omega = self.gather_weights(&eqs, wb_runs, seg_words.len());
        let (gather, rho_w, seg_eval) = prove_quad(omega, word_vals, LABEL_GATHER, tx);
        let seg_point: Vec<E> = theta.iter().chain(&rho_w).copied().collect();
        let seg_val = tx.send(LABEL_GATHER_VAL, &[seg_eval])[0];
        let (mask_gather, rho_m, mask_eval) = prove_quad(omega_m, mask_vals, LABEL_MASK, tx);
        let mask_point: Vec<E> = theta.iter().chain(&rho_m).copied().collect();
        let mask_val = tx.send(LABEL_MASK_VAL, &[mask_eval])[0];
        crate::slab::trace("intmul bits and gathers", span, format_args!("2^{} words, {} mask words", rho_w.len(), E::WORDS * lb));

        let claims = vec![(table.layout.lift(self.seg, &seg_point), seg_eval), (table.layout.lift_sub(self.mask, &mask_point, 0), mask_eval)];
        Ok((
            IntMulProof {
                roots,
                trees,
                columns,
                twist_mask,
                twist,
                base_evals,
                b_sums,
                base_trees: base_proof,
                bit_rounds,
                mask_part,
                gather,
                seg_val,
                mask_gather,
                mask_val,
            },
            claims,
        ))
    }

    /// [`IntMulCo::verify_by`] in Rust ([`crate::native::intmul`]).
    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &IntMulProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, IntMulError> {
        self.verify_by(Receivers::Rust, layout, proof, a, t)
    }
}

impl<E: MulField> IntMulCo<E> {
    /// The public header, then `Dsig.Verifier.IntMulC.receive` by `receivers`
    /// ([`intmul_lean::receive`]) on this coprocessor's statement words and the proof's values in
    /// the order it takes them. It accepts exactly when every check of the protocol holds and the
    /// proof has exactly the values it reads.
    pub(crate) fn verify_by<A: Algebra<E>>(
        &self,
        receivers: Receivers,
        layout: &Layout,
        proof: &IntMulProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, IntMulError> {
        self.bind(layout, &mut PublicHeader::new(t))?;
        let (m, mm) = (layout.segment(self.seg).vars - 6, self.mask_vars() - 6);
        let words = self.statement_words(m);
        let got = intmul_lean::receive(receivers, a, t, LABELS, &words, &proof.received_values(), m, mm).ok_or(IntMulError::Rejected)?;
        Ok(vec![(layout.lift(self.seg, &got.seg_point), got.seg_val), (layout.lift_sub(self.mask, &got.mask_point, 0), got.mask_val)])
    }

    /// This coprocessor's run of the flat verifier (`crate::flat_lean`): the header's words and
    /// the two claims of [`Coprocessor::verify_in`], described from the end of the receiver's
    /// draws, which are the bit batching's six (`theta`), the segment gather's `m` (`rho_w`) and
    /// the mask gather's `mm` (`rho_m`): the segment's value at `theta ‖ rho_w`, the mask's at
    /// `theta ‖ rho_m`, the values pushed before the two points.
    pub(crate) fn flat_run<'p, A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &IntMulProof<E>,
    ) -> Result<crate::flat_lean::FlatRun<'p, A, E>, IntMulError> {
        use crate::flat_lean::{ClaimAt, FlatRun, HidRun, Kind};
        let mut header = Vec::new();
        let mut h = PublicHeader::recording(&mut header);
        self.bind(layout, &mut h)?;
        if h.drew() {
            return Err(IntMulError::Rejected);
        }
        let (m, mm) = (layout.segment(self.seg).vars - 6, self.mask_vars() - 6);
        let points = 6 + m + 6 + mm;
        let theta = mm + m + 6;
        // The variables of the mask's segment past those read are zero: more constants above the point.
        let mut mask = ClaimAt::lifted(layout, self.mask, points, (theta, 6), (mm, mm));
        let past = layout.segment(self.mask).vars - self.mask_vars();
        (mask.sel, mask.m) = (mask.sel << past, mask.m + past as u64);
        Ok(FlatRun {
            kind: Kind::Multiplier,
            receive: intmul_lean::receive_raw::<A, E>,
            a: 0,
            b: 0,
            header,
            claims: vec![
                ClaimAt::lifted(layout, self.seg, points + 1, (theta, 6 + m), (0, 0)),
                mask,
            ],
            statement: crate::flat_lean::Statement::Words(self.statement_words(m)),
            labels: LABELS,
            sent: proof.received_values(),
            hid: HidRun::default(),
        })
    }
}

impl<E: MulField> CoProver<E> for IntMulCo<E> {
    type Proof = IntMulProof<E>;
    type Error = IntMulError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(IntMulProof<E>, Vec<Claim<E>>), IntMulError> {
        #[cfg(debug_assertions)]
        let mut replay = t.clone();
        let (proof, claims) = self.prove_in(table, rng, &mut Tx::plain(t))?;
        #[cfg(debug_assertions)]
        self.verify_in(table.layout, &proof, &mut Plain, &mut replay)?;
        Ok((proof, claims))
    }
}

impl<E: MulField> CoVerifier<E> for IntMulCo<E> {
    type Proof = IntMulProof<E>;
    type Error = IntMulError;

    fn verify(&self, layout: &Layout, proof: &IntMulProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, IntMulError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// Prototype of the products argued over `F_q` and the bits in the exponent with public bases only
/// (Binary Jolt's BitZ in this field), for measurement.
#[cfg(test)]
mod bitz_proto;

/// Prototype of ember's CRT multiply (two exponent checks of 64-bit order, `GF(2^64)^*` and the
/// torus of `GF(2^128)^*`), priced against this coprocessor, for measurement.
#[cfg(test)]
mod crt_proto;

/// The forest reduction that binds a tree's slot variables before the columns, for the
/// multiplier's BitZ front, for measurement by `bitz_proto`.
#[cfg(test)]
mod forest;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabProver, SlabVerifier};
    use crate::slab::{CoProver, CoVerifier};
    use dsig_binfield::BinTarget;

    #[test]
    fn generators_have_order_2_bits_minus_1() {
        assert!(verify_generator_order::<BinExt>());
        assert!(verify_generator_order::<BinExt192>());
    }

    #[test]
    fn poly1305_rfc8439_vector() {
        let key: [u8; 32] = [
            0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33, 0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
            0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd, 0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b,
        ];
        let msg = b"Cryptographic Forum Research Group";
        let (r, steps, tag) = poly1305_steps(&key, msg);
        let expect: [u8; 16] = [
            0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6, 0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9,
        ];
        assert_eq!(tag, expect);
        assert_eq!(steps.len(), 3);
        for st in &steps {
            assert!(st.check(r));
            assert!(st.to_intmul_instance(r).holds());
        }
    }

    /// Schoolbook product of little-endian words.
    fn mul_words(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &y) in b.iter().enumerate() {
                let v = u128::from(x) * u128::from(y) + u128::from(out[i + j]) + carry;
                out[i + j] = v as u64;
                carry = v >> 64;
            }
            out[i + b.len()] = carry as u64;
        }
        out
    }

    fn top_mask(bits: usize) -> u64 {
        if bits.is_multiple_of(64) { u64::MAX } else { (1u64 << (bits % 64)) - 1 }
    }

    /// A table of `rows` satisfied rows of `shape`, each with its own operand words; the first
    /// rows take extreme operands.
    fn instance(shape: MulShape, rows: usize, seed: u8) -> (Layout, IntMulCo, Vec<u64>) {
        instance_in::<BinExt>(shape, rows, seed)
    }

    /// [`instance`] for the multiplier at `E`.
    fn instance_in<E: MulField>(shape: MulShape, rows: usize, seed: u8) -> (Layout, IntMulCo<E>, Vec<u64>) {
        let rw = shape.row_words();
        let word_vars = (rows * rw).next_power_of_two().trailing_zeros() as usize;
        let layout = Layout::new(&[("w", 6 + word_vars), ("mask", shape.mask_segment_vars_in::<E>())]).unwrap();
        let co = IntMulCo::<E>::new(&layout, "w", "mask", shape, (0..(rows * rw) as u32).collect()).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut words = vec![0u64; layout.words()];
        let base = layout.word_range(co.seg).start;
        for x in 0..rows {
            let mut operand = |bits: usize, n: usize| -> Vec<u64> {
                let mut v: Vec<u64> = (0..n)
                    .map(|_| match x {
                        0 => u64::MAX,
                        1 => 0,
                        _ => rng.next_u64(),
                    })
                    .collect();
                v[n - 1] &= top_mask(bits);
                v
            };
            let a = operand(shape.a_bits, shape.a_words());
            let b = if x == 2 { vec![0; shape.b_words()] } else { operand(shape.b_bits, shape.b_words()) };
            let c = mul_words(&a, &b);
            assert!(c[shape.c_words()..].iter().all(|&w| w == 0), "the product fits the shape");
            let row = &mut words[base + x * rw..base + (x + 1) * rw];
            row[..a.len()].copy_from_slice(&a);
            row[a.len()..a.len() + b.len()].copy_from_slice(&b);
            row[a.len() + b.len()..].copy_from_slice(&c[..shape.c_words()]);
        }
        co.fill_mask(&layout, &mut words, &mut rng);
        (layout, co, words)
    }

    fn prove_plain(layout: &Layout, co: &IntMulCo, words: &[u64]) -> Result<(IntMulProof, crate::slab::SlabOpening), String> {
        let mut rng = XofRng::from_seed([7; 32]);
        let mut t = BinTranscript::new(b"test-intmul");
        let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"m", &mut t).unwrap();
        let proof = sp.run(co, &mut rng, &mut t).map_err(|e| format!("{e:?}"))?;
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        Ok((proof, opening))
    }

    fn verify_plain(layout: &Layout, co: &IntMulCo, proof: &IntMulProof, opening: &crate::slab::SlabOpening) -> Result<(), String> {
        let mut t = BinTranscript::new(b"test-intmul");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"m", &mut t).unwrap();
        sv.run(co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        sv.finish(opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    /// The table's multilinear extension at `point` (one coordinate per bit variable of the
    /// layout, lowest first): what the slab's opening proves of a claim.
    fn table_eval<E: MulField>(words: &[u64], point: &[E]) -> E {
        let eq = eq_table(point);
        assert_eq!(eq.len(), 64 * words.len());
        eq.iter().enumerate().fold(E::ZERO, |acc, (i, &e)| if (words[i / 64] >> (i % 64)) & 1 == 1 { acc ^ e } else { acc })
    }

    /// Prove at `E` on the transparent channel, without the opening: the proof and its claims.
    fn prove_direct<E: MulField>(layout: &Layout, co: &IntMulCo<E>, words: &[u64]) -> Result<(IntMulProof<E>, Vec<Claim<E>>), IntMulError> {
        let mut rng = XofRng::from_seed([7; 32]);
        let mut t = BinTranscript::new(b"test-intmul-direct");
        CoProver::<E>::prove(co, &Bits { layout, words }, &mut rng, &mut t)
    }

    /// Verify at `E` and decide the claims as the opening would, by evaluating the table: the
    /// claims, or why the proof is refused.
    fn verify_direct<E: MulField>(layout: &Layout, co: &IntMulCo<E>, proof: &IntMulProof<E>, words: &[u64]) -> Result<Vec<Claim<E>>, String> {
        let mut t = BinTranscript::new(b"test-intmul-direct");
        let claims = CoVerifier::<E>::verify(co, layout, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        for (z, v) in &claims {
            if table_eval(words, z) != *v {
                return Err("a claim on the table is false".into());
            }
        }
        Ok(claims)
    }

    /// Prove and verify at `E`; the prover's claims are true and the verifier's are the same, the
    /// proof's bytes decode to it, and its sizes are the hiding shape's.
    fn round_trip<E: MulField>(layout: &Layout, co: &IntMulCo<E>, words: &[u64], what: &str) -> IntMulProof<E> {
        let (proof, claims) = prove_direct(layout, co, words).unwrap_or_else(|e| panic!("{what}: {e:?}"));
        for (z, v) in &claims {
            assert_eq!(table_eval(words, z), *v, "{what}: the prover's claims hold");
        }
        let raw = proof.to_bytes();
        assert_eq!(IntMulProof::<E>::from_bytes(&raw).as_ref(), Some(&proof), "{what}");
        assert!(IntMulProof::<E>::from_bytes(&raw[..raw.len() - 1]).is_none(), "{what}");
        let hs = co.hidden_shape(layout);
        assert_eq!(proof.padded_fields(), Some(hs.sends), "{what}");
        assert_eq!(proof.products(), hs.products, "{what}");
        assert_eq!(verify_direct(layout, co, &proof, words).as_ref(), Ok(&claims), "{what}");
        proof
    }

    /// A row of `95 x 96 -> 191` bits, the widest single product exact at 192 bits (Lean: exact
    /// at 192 exactly when `a + b <= 191`... here `a + b = 191`).
    const ROW_191: MulShape = MulShape { a_bits: 95, b_bits: 96, c_bits: 191 };

    /// Every kind of row the multiplier takes, at `E`: single products, sums of products with
    /// shifted and negated weights, partial runs, strided rows and three groups in one
    /// coprocessor; each proved, decoded, verified with true claims, and one row made false.
    fn every_kind_of_row<E: MulField>() {
        let bits = E::BITS;
        for (shape, rows) in [(MulShape::WORD, 1), (MulShape::WORD, 5), (MulShape::WORD, 64), (ROW_191, 3)] {
            let (layout, co, words) = instance_in::<E>(shape, rows, 0x21);
            round_trip(&layout, &co, &words, &format!("{bits}: {shape:?} x {rows}"));
        }
        type Fill = fn(usize, &mut XofRng) -> Vec<u64>;
        let sums: [(SumShape, Fill, (usize, u32)); 3] = [
            (two_products_shape_at(bits), two_products_row, (8, 3)),
            (three_products_shape_at(bits), three_products_row, (7, 40)),
            (partial_runs_shape(), partial_runs_row, (3, 7)),
        ];
        for (shape, fill, inside) in sums {
            let (layout, co, words) = sum_instance_in::<E>(&shape, 4, 0x51, fill);
            round_trip(&layout, &co, &words, &format!("{bits}: {shape:?}"));
            let base = layout.word_range(co.seg).start + 2 * shape.row_words();
            let mut bad = words.clone();
            bad[base + inside.0] ^= 1u64 << inside.1;
            assert!(!shape.holds_at(bits, &bad[base..base + shape.row_words()]));
            if let Ok((p, _)) = prove_direct(&layout, &co, &bad) {
                assert!(verify_direct(&layout, &co, &p, &bad).is_err(), "{bits}: {shape:?}");
            }
        }
        let (layout, co, words) = strided_instance_in::<E>(8, 64, 0x3c);
        round_trip(&layout, &co, &words, &format!("{bits}: strided"));
        let (layout, co, words, falsifiable) = three_groups_in::<E>(0x5a);
        round_trip(&layout, &co, &words, &format!("{bits}: three groups"));
        let seg = layout.word_range(co.seg).start;
        for word in falsifiable {
            let mut bad = words.clone();
            bad[seg + word] ^= 1 << 13;
            if let Ok((p, _)) = prove_direct(&layout, &co, &bad) {
                assert!(verify_direct(&layout, &co, &p, &bad).is_err(), "{bits}: word {word}");
            }
        }
    }

    #[test]
    fn every_kind_of_row_proves_and_verifies_at_both_widths() {
        every_kind_of_row::<BinExt>();
        every_kind_of_row::<BinExt192>();
    }

    /// A false product, a changed proof byte (every message) and a changed claim are refused at
    /// `E`.
    fn changed_messages_refused<E: MulField>() {
        let bits = E::BITS;
        let (layout, co, words) = instance_in::<E>(MulShape::WORD, 3, 0x44);
        let (proof, claims) = prove_direct(&layout, &co, &words).unwrap();
        assert_eq!(verify_direct(&layout, &co, &proof, &words), Ok(claims.clone()));
        let base = layout.word_range(co.seg).start;
        for (word, bit) in [(0usize, 5u32), (1, 63), (2, 9), (3, 63), (10, 1), (11, 40)] {
            let mut bad = words.clone();
            bad[base + word] ^= 1u64 << bit;
            if let Ok((p, _)) = prove_direct(&layout, &co, &bad) {
                assert!(verify_direct(&layout, &co, &p, &bad).is_err(), "{bits}: word {word} bit {bit}");
            }
        }
        // A claim with a changed value is false of the table: the opening refuses it.
        for (z, v) in &claims {
            assert_ne!(table_eval(&words, z), *v ^ E::ONE);
        }
        let one = E::ONE;
        let changes: Vec<(&str, Box<dyn Fn(&mut IntMulProof<E>)>)> = vec![
            ("root", Box::new(move |p| p.roots[0] ^= one)),
            ("tree round", Box::new(move |p| p.trees.layers[1].rounds[0][1] ^= one)),
            ("variable-base children", Box::new(move |p| p.trees.layers[0].children[0][0] ^= one)),
            ("linear children", Box::new(move |p| p.trees.layers[6].children[0][1] ^= one)),
            ("column", Box::new(move |p| p.columns[5] ^= one)),
            ("twist mask", Box::new(move |p| p.twist_mask ^= one)),
            ("twist round", Box::new(move |p| p.twist[0][2] ^= one)),
            ("base eval", Box::new(move |p| p.base_evals[0] ^= one)),
            ("b sum", Box::new(move |p| p.b_sums[0] ^= one)),
            ("base children", Box::new(move |p| p.base_trees.layers[2].children[0][1] ^= one)),
            ("base round", Box::new(move |p| p.base_trees.layers[3].rounds[1][0] ^= one)),
            ("bit round", Box::new(move |p| p.bit_rounds[0][1] ^= one)),
            ("last bit round", Box::new(move |p| p.bit_rounds[5][0] ^= one)),
            ("mask part", Box::new(move |p| p.mask_part ^= one)),
            ("gather round", Box::new(move |p| p.gather[0][0] ^= one)),
            ("seg val", Box::new(move |p| p.seg_val ^= one)),
            ("mask round", Box::new(move |p| p.mask_gather[3][1] ^= one)),
            ("mask val", Box::new(move |p| p.mask_val ^= one)),
        ];
        for (name, f) in changes {
            let mut bad = proof.clone();
            f(&mut bad);
            assert!(verify_direct(&layout, &co, &bad, &words).is_err(), "{bits}: {name}");
        }
        // A byte of the encoding: a proof that still decodes is refused.
        let raw = proof.to_bytes();
        for at in [8usize, raw.len() / 3, raw.len() / 2, raw.len() - 1] {
            let mut bytes = raw.clone();
            bytes[at] ^= 0x10;
            if let Some(p) = IntMulProof::<E>::from_bytes(&bytes) {
                assert!(verify_direct(&layout, &co, &p, &words).is_err(), "{bits}: byte {at}");
            }
        }
    }

    #[test]
    fn changed_messages_are_refused_at_both_widths() {
        changed_messages_refused::<BinExt>();
        changed_messages_refused::<BinExt192>();
    }

    /// A proof made at one width is not a proof at the other: the statement's width word and the
    /// element size differ.
    #[test]
    fn a_proof_at_one_width_is_refused_at_the_other() {
        let (layout, co, words) = instance_in::<BinExt192>(MulShape::WORD, 4, 0x45);
        let (proof, _) = prove_direct(&layout, &co, &words).unwrap();
        assert!(IntMulProof::<BinExt>::from_bytes(&proof.to_bytes()).is_none());
        assert!(IntMulCo::<BinExt>::new(&layout, "w", "mask", MulShape::WORD, (0..8).collect()).is_err(), "the mask of 192 is not the mask of 320");
    }

    /// A table whose mask segment is that of 320 bits proves at 192, over the mask's first words: the claims are true of the
    /// table, and a proof with a changed message is refused.
    #[test]
    fn a_mask_for_the_wider_field_serves_the_narrower() {
        let (layout, _, words) = instance(MulShape::WORD, 4, 0x46);
        let co = IntMulCo::<BinExt192>::new(&layout, "w", "mask", MulShape::WORD, (0..16).collect()).unwrap();
        assert!(layout.segment(co.mask).vars > co.mask_vars());
        let mut proof = round_trip(&layout, &co, &words, "the wider mask");
        proof.mask_val ^= BinExt192::ONE;
        assert!(verify_direct(&layout, &co, &proof, &words).is_err());
    }

    /// The parameters of a transparent run: of rows that fill their segment in order, and of nothing else.
    #[test]
    fn the_transparent_shape_is_of_rows_in_order() {
        let (layout, co, _) = instance_in::<BinExt192>(MulShape::WORD, 8, 0x47);
        let shape = co.transparent_shape(&layout).unwrap();
        let (seg, mask) = (layout.segment(co.seg), layout.segment(co.mask));
        let at = [layout.bit_vars() as u64, 11, seg.offset_bits >> 11, 0, 14, mask.offset_bits >> 14, 1, 3];
        assert_eq!((&shape[..8], shape.len()), (&at[..], 12));
        let of = |shape: MulShape, rows: Vec<u32>| IntMulCo::<BinExt192>::new(&layout, "w", "mask", shape, rows).unwrap().transparent_shape(&layout);
        assert_eq!(of(MulShape::WORD, (0..32).collect()), Some(shape));
        assert_eq!(of(MulShape::WORD, (0..16).collect()), None, "a segment not filled");
        assert_eq!(of(MulShape::WORD, (0..24).collect()), None, "rows not a power of two");
        assert_eq!(of(MulShape::WORD, (0..32).map(|w| w ^ 1).collect()), None, "another order");
        assert_eq!(of(MulShape { c_bits: 127, ..MulShape::WORD }, (0..32).collect()), None, "another shape");
    }

    /// The shapes each field takes: a row is refused where it is not exact (single products) or
    /// a weight does not fit.
    #[test]
    fn shapes_are_checked_at_192() {
        assert!(MulShape::WORD.valid_at(192) && ROW_191.valid_at(192));
        for wide in [MulShape::WIDE, MulShape { a_bits: 96, b_bits: 96, c_bits: 192 }, MulShape { a_bits: 130, b_bits: 130, c_bits: 260 }] {
            assert!(!wide.valid_at(192) && wide.valid_at(320), "{wide:?}");
        }
        let layout = Layout::new(&[("w", 8), ("mask", MulShape::WIDE.mask_segment_vars_in::<BinExt192>())]).unwrap();
        assert_eq!(IntMulCo::<BinExt192>::new(&layout, "w", "mask", MulShape::WIDE, vec![0, 1, 2, 3, 4, 5, 6, 7]), Err(IntMulError::Segment));
        // A shape written for 320 bits (a weight of `weight_neg(320, ..)`) does not fit 192.
        let s320 = two_products_shape_at(320);
        assert!(s320.fits(320) && !s320.fits(192) && two_products_shape_at(192).fits(192));
        let layout = Layout::new(&[("w", 6 + 4), ("mask", mask_vars_in::<BinExt192>([&s320]))]).unwrap();
        assert_eq!(IntMulCo::<BinExt192>::sum(&layout, "w", "mask", s320, (0..9).collect()), Err(IntMulError::Segment));
        // Exactness as Lean's `shapeExactAt`.
        let one = |a, b, c| SumShape::from(MulShape { a_bits: a, b_bits: b, c_bits: c });
        assert!(one(64, 64, 128).exact_at(192) && one(95, 96, 191).exact_at(192));
        assert!(!one(96, 96, 192).exact_at(192) && !one(128, 128, 256).exact_at(192) && one(128, 128, 256).exact_at(320));
        assert!(!three_products_shape_at(192).exact_at(192) && three_products_shape_at(320).exact_at(320));
    }

    const P25519_ROW: MulShape = MulShape { a_bits: 255, b_bits: 64, c_bits: 319 };
    const POLY1305_ROW: MulShape = MulShape { a_bits: 130, b_bits: 130, c_bits: 260 };

    #[test]
    fn shapes_are_checked() {
        assert!(MulShape::WORD.valid() && MulShape::WIDE.valid() && P25519_ROW.valid() && POLY1305_ROW.valid());
        assert!(!MulShape { a_bits: 256, b_bits: 65, c_bits: 319 }.valid());
        assert!(!MulShape { a_bits: 64, b_bits: 64, c_bits: 320 }.valid());
        assert!(!MulShape { a_bits: 0, b_bits: 64, c_bits: 64 }.valid());
        let layout = Layout::new(&[("w", 8), ("mask", MulShape::WORD.mask_segment_vars())]).unwrap();
        assert_eq!(IntMulCo::<BinExt>::new(&layout, "w", "mask", MulShape::WORD, vec![0, 1, 2]), Err(IntMulError::Segment));
        assert_eq!(IntMulCo::<BinExt>::new(&layout, "w", "mask", MulShape::WORD, vec![0, 1, 2, 4]), Err(IntMulError::Segment));
        assert_eq!(IntMulCo::<BinExt>::new(&layout, "w", "mask", MulShape::WIDE, vec![0, 1, 2, 3]), Err(IntMulError::Segment));
        assert!(IntMulCo::<BinExt>::new(&layout, "w", "mask", MulShape::WORD, vec![0, 1, 2, 3]).is_ok());
    }

    /// The proof (and the opening) of a coprocessor proved with its public trees' leaves read from
    /// the bits, against the same proof with every leaf stored.
    fn same_proof_with_stored_leaves(layout: &Layout, co: &IntMulCo, words: &[u64], what: &str) {
        let (fast, fast_open) = prove_plain(layout, co, words).unwrap_or_else(|e| panic!("{what}: {e}"));
        STORED_LEAVES.with(|c| c.set(true));
        let reference = prove_plain(layout, co, words);
        STORED_LEAVES.with(|c| c.set(false));
        let (slow, slow_open) = reference.unwrap_or_else(|e| panic!("{what}: {e}"));
        assert_eq!(fast.to_bytes(), slow.to_bytes(), "{what}: the proofs");
        assert_eq!(fast_open.to_bytes(), slow_open.to_bytes(), "{what}: the openings");
        verify_plain(layout, co, &fast, &fast_open).unwrap_or_else(|e| panic!("{what}: {e}"));
    }

    #[test]
    fn public_leaves_give_the_stored_leaves_proof() {
        for (shape, rows) in [(MulShape::WORD, 1), (MulShape::WORD, 2), (MulShape::WORD, 5), (MulShape::WORD, 64), (MulShape::WIDE, 4), (POLY1305_ROW, 3), (P25519_ROW, 6)] {
            let (layout, co, words) = instance(shape, rows, 0x33);
            same_proof_with_stored_leaves(&layout, &co, &words, &format!("{shape:?} x {rows}"));
        }
        for (name, shape, fill) in [
            ("folded wide", folded_wide_shape(), folded_wide_row as fn(usize, &mut XofRng) -> Vec<u64>),
            ("two products", two_products_shape(), two_products_row),
            ("three products", three_products_shape(), three_products_row),
            ("partial runs", partial_runs_shape(), partial_runs_row),
        ] {
            let (layout, co, words) = sum_instance(&shape, 7, 0x34, fill);
            same_proof_with_stored_leaves(&layout, &co, &words, name);
        }
        let (layout, co, words) = strided_instance(16, 0, 0x35);
        same_proof_with_stored_leaves(&layout, &co, &words, "strided");
        let (layout, co, words, _) = three_groups(0x36);
        same_proof_with_stored_leaves(&layout, &co, &words, "three groups");
    }

    #[test]
    fn rows_of_every_shape_prove_and_verify_transparently() {
        for (shape, rows) in [(MulShape::WORD, 1), (MulShape::WORD, 5), (MulShape::WIDE, 4), (POLY1305_ROW, 3), (P25519_ROW, 6)] {
            let (layout, co, words) = instance(shape, rows, 0x21);
            let (proof, opening) = prove_plain(&layout, &co, &words).unwrap_or_else(|e| panic!("{shape:?} x {rows}: {e}"));
            let raw = proof.to_bytes();
            let dec = IntMulProof::<BinExt>::from_bytes(&raw).expect("decodes");
            assert_eq!(dec, proof);
            assert_eq!(proof.byte_len(), raw.len());
            assert!(IntMulProof::<BinExt>::from_bytes(&raw[..raw.len() - 1]).is_none());
            assert!(IntMulProof::<BinExt>::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());
            assert_eq!(proof.padded_fields(), Some(co.hidden_shape(&layout).sends));
            assert_eq!(proof.products(), co.hidden_shape(&layout).products);
            verify_plain(&layout, &co, &dec, &opening).unwrap_or_else(|e| panic!("{shape:?} x {rows}: {e}"));
        }
    }

    #[test]
    fn rows_may_share_words() {
        // Three rows `r * b_x = c_x` reading one `r` (the Poly1305 pattern).
        let shape = POLY1305_ROW;
        let layout = Layout::new(&[("w", 6 + 5), ("mask", shape.mask_segment_vars())]).unwrap();
        let mut rng = XofRng::from_seed([3; 32]);
        let mut words = vec![0u64; layout.words()];
        let r = [rng.next_u64(), rng.next_u64(), 3];
        let mut rows = Vec::new();
        let base = layout.word_range(layout.id("w").unwrap()).start;
        words[base..base + 3].copy_from_slice(&r);
        for x in 0..3usize {
            let b = [rng.next_u64(), rng.next_u64(), rng.next_u64() & 3];
            let c = mul_words(&r, &b);
            let at = 3 + 8 * x;
            words[base + at..base + at + 3].copy_from_slice(&b);
            words[base + at + 3..base + at + 8].copy_from_slice(&c[..5]);
            rows.extend([0u32, 1, 2]);
            rows.extend((at as u32)..(at as u32 + 8));
        }
        let co = IntMulCo::new(&layout, "w", "mask", shape, rows).unwrap();
        co.fill_mask(&layout, &mut words, &mut rng);
        let (proof, opening) = prove_plain(&layout, &co, &words).unwrap();
        verify_plain(&layout, &co, &proof, &opening).unwrap();
    }

    #[test]
    fn a_false_product_and_every_changed_message_are_rejected() {
        let (layout, co, words) = instance(MulShape::WORD, 3, 0x44);
        let (proof, opening) = prove_plain(&layout, &co, &words).unwrap();
        verify_plain(&layout, &co, &proof, &opening).unwrap();

        // One bit of an operand of row 0 (both operands nonzero there), or of a product word of
        // row 0 or of row 2 (whose product is zero): each makes its row false.
        let base = layout.word_range(co.seg).start;
        for (word, bit) in [(0usize, 5u32), (1, 63), (2, 9), (3, 63), (10, 1), (11, 40)] {
            let mut bad = words.clone();
            bad[base + word] ^= 1u64 << bit;
            match prove_plain(&layout, &co, &bad) {
                Err(_) => {}
                Ok((p, o)) => assert!(verify_plain(&layout, &co, &p, &o).is_err(), "word {word} bit {bit}"),
            }
        }

        let one = BinExt::ONE;
        let changes: Vec<(&str, Box<dyn Fn(&mut IntMulProof)>)> = vec![
            ("root", Box::new(move |p| p.roots[0] ^= one)),
            ("tree round", Box::new(move |p| p.trees.layers[1].rounds[0][1] ^= one)),
            ("variable-base children", Box::new(move |p| p.trees.layers[0].children[0][0] ^= one)),
            ("linear children", Box::new(move |p| p.trees.layers[6].children[0][1] ^= one)),
            ("column", Box::new(move |p| p.columns[5] ^= one)),
            ("twist mask", Box::new(move |p| p.twist_mask ^= one)),
            ("twist round", Box::new(move |p| p.twist[0][2] ^= one)),
            ("base eval", Box::new(move |p| p.base_evals[0] ^= one)),
            ("b sum", Box::new(move |p| p.b_sums[0] ^= one)),
            ("base children", Box::new(move |p| p.base_trees.layers[2].children[0][1] ^= one)),
            ("base round", Box::new(move |p| p.base_trees.layers[3].rounds[1][0] ^= one)),
            ("bit round", Box::new(move |p| p.bit_rounds[0][1] ^= one)),
            ("last bit round", Box::new(move |p| p.bit_rounds[5][0] ^= one)),
            ("mask part", Box::new(move |p| p.mask_part ^= one)),
            ("gather round", Box::new(move |p| p.gather[0][0] ^= one)),
            ("seg val", Box::new(move |p| p.seg_val ^= one)),
            ("mask round", Box::new(move |p| p.mask_gather[3][1] ^= one)),
            ("mask val", Box::new(move |p| p.mask_val ^= one)),
        ];
        for (name, f) in changes {
            let mut bad = proof.clone();
            f(&mut bad);
            assert!(verify_plain(&layout, &co, &bad, &opening).is_err(), "{name}");
        }
    }

    #[test]
    fn rows_run_hiding_and_changed_messages_are_rejected() {
        use crate::hidden::harness::{self, Variant};

        for (shape, rows) in [(MulShape::WORD, 3), (POLY1305_ROW, 2)] {
            let (layout, co, words) = instance(shape, rows, 0x63);
            let proof = harness::run(&layout, &words, &co, Variant::default()).unwrap_or_else(|e| panic!("{shape:?}: {e}"));
            let hs = co.hidden_shape(&layout);
            assert_eq!(proof.inner().padded_fields(), Some(hs.sends));
            assert_eq!(proof.products().len(), hs.products);

            type HP = crate::hidden::HiddenProof<IntMulProof>;
            let changes: [(&str, &dyn Fn(&mut HP)); 10] = [
                ("root", &|p| p.tamper_for_test(|i, _, _, _| i.roots[0] ^= BinExt::ONE)),
                ("tree children", &|p| p.tamper_for_test(|i, _, _, _| i.trees.layers[0].children[0][0] ^= BinExt::ONE)),
                ("mask part", &|p| p.tamper_for_test(|i, _, _, _| i.mask_part ^= BinExt::ONE)),
                ("column", &|p| p.tamper_for_test(|i, _, _, _| i.columns[0] ^= BinExt::ONE)),
                ("twist mask", &|p| p.tamper_for_test(|i, _, _, _| i.twist_mask ^= BinExt::ONE)),
                ("b sum", &|p| p.tamper_for_test(|i, _, _, _| i.b_sums[0] ^= BinExt::ONE)),
                ("bit round", &|p| p.tamper_for_test(|i, _, _, _| i.bit_rounds[2][0] ^= BinExt::ONE)),
                ("seg val", &|p| p.tamper_for_test(|i, _, _, _| i.seg_val ^= BinExt::ONE)),
                ("mask val", &|p| p.tamper_for_test(|i, _, _, _| i.mask_val ^= BinExt::ONE)),
                ("opened product", &|p| p.tamper_for_test(|_, _, _, o| o[0] ^= BinExt::ONE)),
            ];
            for (name, f) in changes {
                let err = harness::run_changed(&layout, &words, &co, Variant::default(), f).unwrap_err();
                assert!(err.starts_with("finish: "), "{shape:?} {name}: {err}");
            }

            // A false product fails the first layer of the trees from the root, where the linear
            // tree starts from the variable-base tree's root value: no check comes before it.
            let mut bad = words.clone();
            let c_word = layout.word_range(co.seg).start + shape.a_words() + shape.b_words();
            bad[c_word] ^= 1 << 7;
            harness::false_table_outcomes(&layout, &bad, &co, 0);
        }
    }

    /// Residues modulo `2^bits - 1` at `E` and the generator's powers of them.
    fn residues_at<E: MulField>() {
        let (bits, d) = (E::BITS, E::WORDS);
        let mut rng = XofRng::from_seed([9; 32]);
        let mut w: Weight = core::array::from_fn(|_| rng.next_u64());
        w[d..].fill(0);
        assert!(eq_order(d, &add_order(d, &w, &weight_neg(bits, w)), &[0; 5]));
        assert!(eq_order(d, &mul_order(d, &weight_pow2(bits, bits - 1), &weight_pow2(bits, 1)), &WEIGHT_ONE));
        assert!(eq_order(d, &mul_order(d, &weight_pow2(bits, 100), &weight_pow2(bits, bits - 50)), &weight_pow2(bits, 50)));
        let ones: Weight = core::array::from_fn(|i| if i < d { u64::MAX } else { 0 });
        assert!(eq_order(d, &fold_order(d, &ones), &[0; 5]));
        let mut past = [0u64; 6];
        past[d] = 7;
        assert!(eq_order(d, &fold_order(d, &past), &[7, 0, 0, 0, 0]));
        assert_eq!(pow_weight::<E>(&ones), E::ONE);
        assert_eq!(pow_weight::<E>(&weight_pow2(bits, bits + 1)), E::g_pow2()[1]);
        // `g^(u v) = (g^u)^v` for a small `v`.
        let v = 0xB5u64;
        let mut by_squaring = E::ONE;
        let gu = pow_weight::<E>(&w);
        for bit in (0..8).rev() {
            by_squaring = by_squaring.square();
            if (v >> bit) & 1 == 1 {
                by_squaring *= gu;
            }
        }
        assert_eq!(pow_weight::<E>(&mul_order(d, &w, &[v, 0, 0, 0, 0])), by_squaring);
    }

    /// [`column_evals`] against the sum over rows and bits, at counts that end inside a group of
    /// eight rows and inside a task of 64.
    fn column_evals_at<E: MulField>() {
        let mut rng = XofRng::from_seed([0xce; 32]);
        for count in [1usize, 7, 8, 13, 64, 77, 200] {
            let words: Vec<Vec<u64>> = (0..2).map(|_| (0..count + 3).map(|_| rng.next_u64()).collect()).collect();
            let eq: Vec<E> = (0..count + 3).map(|_| E::from_channel(&mut BinTranscript::new(&rng.next_u64().to_le_bytes()))).collect();
            let got = column_evals(&words, &eq, count);
            for (u, word) in words.iter().enumerate() {
                for j in 0..64 {
                    let want = (0..count).fold(E::ZERO, |acc, x| if (word[x] >> j) & 1 == 1 { acc ^ eq[x] } else { acc });
                    assert_eq!(got[64 * u + j], want, "{} bits: count {count} word {u} bit {j}", E::BITS);
                }
            }
        }
    }

    #[test]
    fn packed_single_row_preserves_six_messages_and_each_gather_weight() {
        fn check<E: MulField>() {
            let mut coins = BinTranscript::new(b"packed-one-row");
            let mut coefs = Vec::new();
            let mut operands = Vec::new();
            let (mut dense_w, mut dense_e) = (Vec::new(), Vec::new());
            for (i, &width) in [1usize, 5, 63, 64, 65, 127, 192, 257].iter().cycle().take(129).enumerate() {
                let row = coins.challenge_fields::<E>(width);
                let mut words = Vec::new();
                for chunk in row.chunks(64) {
                    // High bits above the active width still enter the fold.
                    let word = (u64::MAX / 3).rotate_left(i as u32) | (1 << 63);
                    words.push(vec![word]);
                    dense_w.extend_from_slice(chunk);
                    dense_w.resize(dense_w.len().next_multiple_of(64), E::ZERO);
                    dense_e.extend((0..64).map(|j| if (word >> j) & 1 != 0 { E::ONE } else { E::ZERO }));
                }
                operands.push(words);
                coefs.push(row);
            }
            let (mut w, mut e) = packed_runs(&coefs, &operands);
            let theta = coins.challenge_fields::<E>(6);
            for &r in &theta {
                assert_eq!(c02_par(&w, &e), c02_par(&dense_w, &dense_e));
                w = fold_par(&w, r);
                e = fold_par(&e, r);
                dense_w = fold_par(&dense_w, r);
                dense_e = fold_par(&dense_e, r);
            }
            assert_eq!(dot(&w, &e), dot(&dense_w, &dense_e));
            assert_eq!(project_runs(&coefs, &eq_table(&theta).try_into().unwrap()), dense_w);
        }
        check::<BinExt192>();
        check::<BinExt>();
    }

    #[test]
    fn column_evals_are_the_sums_of_the_rows_bits() {
        column_evals_at::<BinExt>();
        column_evals_at::<BinExt192>();
    }

    #[test]
    fn residues_modulo_the_order() {
        residues_at::<BinExt>();
        residues_at::<BinExt192>();
    }

    /// `a + b` of little-endian words, `a` at least as long as `b`, with the carry out as a last word.
    fn add_words(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = Vec::with_capacity(a.len() + 1);
        let mut carry = 0u128;
        for (i, &x) in a.iter().enumerate() {
            let v = u128::from(x) + u128::from(b.get(i).copied().unwrap_or(0)) + carry;
            out.push(v as u64);
            carry = v >> 64;
        }
        out.push(carry as u64);
        out
    }

    /// `rows` rows of `shape` over consecutive words, row `x` holding `fill(x, rng)`.
    fn sum_instance(shape: &SumShape, rows: usize, seed: u8, fill: impl Fn(usize, &mut XofRng) -> Vec<u64>) -> (Layout, IntMulCo, Vec<u64>) {
        sum_instance_in::<BinExt>(shape, rows, seed, fill)
    }

    /// [`sum_instance`] at `E`.
    fn sum_instance_in<E: MulField>(shape: &SumShape, rows: usize, seed: u8, fill: impl Fn(usize, &mut XofRng) -> Vec<u64>) -> (Layout, IntMulCo<E>, Vec<u64>) {
        let rw = shape.row_words();
        let word_vars = (rows * rw).next_power_of_two().trailing_zeros() as usize;
        let layout = Layout::new(&[("w", 6 + word_vars), ("mask", mask_vars_in::<E>([shape]))]).unwrap();
        let co = IntMulCo::<E>::sum(&layout, "w", "mask", shape.clone(), (0..(rows * rw) as u32).collect()).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut words = vec![0u64; layout.words()];
        let base = layout.word_range(co.seg).start;
        for x in 0..rows {
            let row = fill(x, &mut rng);
            assert!(shape.holds_at(E::BITS, &row), "row {x} holds");
            words[base + x * rw..base + (x + 1) * rw].copy_from_slice(&row);
        }
        co.fill_mask(&layout, &mut words, &mut rng);
        (layout, co, words)
    }

    /// `a * b` of two 256-bit runs against its eight product words folded modulo the order
    /// (`2^320 = 1`): a row wider than the order.
    fn folded_wide_shape() -> SumShape {
        SumShape {
            prods: vec![ProdShape { weight: WEIGHT_ONE, a_bits: 256, b_bits: 256 }],
            lins: vec![LinShape { weight: WEIGHT_ONE, bits: 320 }, LinShape { weight: WEIGHT_ONE, bits: 192 }],
        }
    }

    fn folded_wide_row(x: usize, rng: &mut XofRng) -> Vec<u64> {
        let operand = |rng: &mut XofRng| -> Vec<u64> {
            (0..4).map(|_| if x == 0 { u64::MAX } else { rng.next_u64() }).collect()
        };
        let (a, b) = (operand(rng), operand(rng));
        let p = mul_words(&a, &b);
        [a, b, p].concat()
    }

    /// `a b + 2^64 c d + 19 e = f` with `19 e` written on the right: two products and a moved
    /// term, exact.
    fn two_products_shape() -> SumShape {
        two_products_shape_at(ORDER_BITS)
    }

    /// [`two_products_shape`] in the field of `bits` bits (its weights `2^64` and `-19` there).
    fn two_products_shape_at(bits: usize) -> SumShape {
        SumShape {
            prods: vec![
                ProdShape { weight: WEIGHT_ONE, a_bits: 64, b_bits: 64 },
                ProdShape { weight: weight_pow2(bits, 64), a_bits: 64, b_bits: 64 },
            ],
            lins: vec![LinShape { weight: WEIGHT_ONE, bits: 194 }, LinShape { weight: weight_neg(bits, [19, 0, 0, 0, 0]), bits: 64 }],
        }
    }

    fn two_products_row(x: usize, rng: &mut XofRng) -> Vec<u64> {
        let word = |rng: &mut XofRng| match x {
            0 => u64::MAX,
            1 => 0,
            _ => rng.next_u64(),
        };
        let (a, b, c, d, e) = (word(rng), word(rng), word(rng), word(rng), word(rng));
        let ab = mul_words(&[a], &[b]);
        let cd = mul_words(&[c], &[d]);
        let e19 = mul_words(&[e], &[19]);
        let sum = add_words(&add_words(&[ab[0], ab[1], 0], &[0, cd[0], cd[1]]), &e19);
        assert_eq!(sum[4], 0);
        vec![a, b, c, d, sum[0], sum[1], sum[2], sum[3], e]
    }

    /// `a b + 2^64 c d + 2^128 e f = g`: three products, so a forest of four base trees, one of
    /// them all ones.
    fn three_products_shape() -> SumShape {
        three_products_shape_at(ORDER_BITS)
    }

    fn three_products_shape_at(bits: usize) -> SumShape {
        let prod = |k| ProdShape { weight: weight_pow2(bits, k), a_bits: 64, b_bits: 64 };
        SumShape { prods: vec![prod(0), prod(64), prod(128)], lins: vec![LinShape { weight: WEIGHT_ONE, bits: 257 }] }
    }

    fn three_products_row(_: usize, rng: &mut XofRng) -> Vec<u64> {
        let v: Vec<u64> = (0..6).map(|_| rng.next_u64()).collect();
        let (ab, cd, ef) = (mul_words(&[v[0]], &[v[1]]), mul_words(&[v[2]], &[v[3]]), mul_words(&[v[4]], &[v[5]]));
        let mut sum = add_words(&add_words(&[ab[0], ab[1], 0, 0], &[0, cd[0], cd[1], 0]), &[0, 0, ef[0], ef[1]]);
        // Five words hold the 257-bit sum: the carry word of the second addition is zero.
        assert_eq!(sum.pop(), Some(0));
        [v, sum].concat()
    }

    /// `a b = c` for 72-bit runs of two words each and a 144-bit run of three: the bits above a
    /// run's width are not read.
    fn partial_runs_shape() -> SumShape {
        SumShape {
            prods: vec![ProdShape { weight: WEIGHT_ONE, a_bits: 72, b_bits: 72 }],
            lins: vec![LinShape { weight: WEIGHT_ONE, bits: 144 }],
        }
    }

    fn partial_runs_row(_: usize, rng: &mut XofRng) -> Vec<u64> {
        let (a, b) = ([rng.next_u64(), rng.next_u64()], [rng.next_u64(), rng.next_u64()]);
        let p = mul_words(&[a[0], a[1] & 0xFF], &[b[0], b[1] & 0xFF]);
        vec![a[0], a[1], b[0], b[1], p[0], p[1], p[2] | (rng.next_u64() << 16)]
    }

    #[test]
    fn sum_rows_prove_and_verify_and_a_false_row_is_refused() {
        type Fill = fn(usize, &mut XofRng) -> Vec<u64>;
        // Per shape: a word and bit of row 2 inside a run (the row becomes false) and one above a
        // run's width, if the shape has one (the row stays true).
        let cases: [(SumShape, usize, Fill, (usize, u32), Option<(usize, u32)>); 4] = [
            (folded_wide_shape(), 3, folded_wide_row, (9, 17), None),
            (two_products_shape(), 5, two_products_row, (8, 3), None),
            (three_products_shape(), 3, three_products_row, (7, 40), None),
            (partial_runs_shape(), 4, partial_runs_row, (3, 7), Some((1, 8))),
        ];
        for (shape, rows, fill, inside, above) in cases {
            let (layout, co, words) = sum_instance(&shape, rows, 0x51, fill);
            let (proof, opening) = prove_plain(&layout, &co, &words).unwrap_or_else(|e| panic!("{shape:?}: {e}"));
            let dec = IntMulProof::<BinExt>::from_bytes(&proof.to_bytes()).expect("decodes");
            assert_eq!(dec, proof);
            assert_eq!(proof.padded_fields(), Some(co.hidden_shape(&layout).sends));
            assert_eq!(proof.products(), co.hidden_shape(&layout).products);
            verify_plain(&layout, &co, &dec, &opening).unwrap_or_else(|e| panic!("{shape:?}: {e}"));

            let base = layout.word_range(co.seg).start + 2 * shape.row_words();
            let mut bad = words.clone();
            bad[base + inside.0] ^= 1u64 << inside.1;
            assert!(!shape.holds(&bad[base..base + shape.row_words()]));
            match prove_plain(&layout, &co, &bad) {
                Err(_) => {}
                Ok((p, o)) => assert!(verify_plain(&layout, &co, &p, &o).is_err(), "{shape:?}"),
            }
            if let Some((word, bit)) = above {
                let mut same = words.clone();
                same[base + word] ^= 1u64 << bit;
                let (p, o) = prove_plain(&layout, &co, &same).unwrap();
                verify_plain(&layout, &co, &p, &o).unwrap();
            }
        }
    }

    #[test]
    fn sum_rows_run_hiding() {
        use crate::hidden::harness::{self, Variant};

        let (shape3, rows3) = (three_products_shape(), 3);
        let (layout3, co3, words3) = sum_instance(&shape3, rows3, 0x73, three_products_row);
        harness::run(&layout3, &words3, &co3, Variant::default()).unwrap();
        let shape = two_products_shape();
        let (layout, co, words) = sum_instance(&shape, 3, 0x72, two_products_row);
        let proof = harness::run(&layout, &words, &co, Variant::default()).unwrap();
        let hs = co.hidden_shape(&layout);
        assert_eq!(proof.inner().padded_fields(), Some(hs.sends));
        assert_eq!(proof.products().len(), hs.products);
        type HP = crate::hidden::HiddenProof<IntMulProof>;
        let changes: [(&str, &dyn Fn(&mut HP)); 3] = [
            ("second base root", &|p| p.tamper_for_test(|i, _, _, _| i.base_evals[1] ^= BinExt::ONE)),
            ("column of the second product", &|p| p.tamper_for_test(|i, _, _, _| i.columns[100] ^= BinExt::ONE)),
            ("opened product", &|p| p.tamper_for_test(|_, _, _, o| o[0] ^= BinExt::ONE)),
        ];
        for (name, f) in changes {
            let err = harness::run_changed(&layout, &words, &co, Variant::default(), f).unwrap_err();
            assert!(err.starts_with("finish: "), "{name}: {err}");
        }
    }

    /// `count` instances of 8-word slots at a base: slot words `[a, b, lo, hi]` at offsets 1, 4,
    /// 6, 7, the rest of each slot random.
    fn strided_instance(count: usize, base: u64, seed: u8) -> (Layout, IntMulCo, Vec<u64>) {
        strided_instance_in::<BinExt>(count, base, seed)
    }

    fn strided_instance_in<E: MulField>(count: usize, base: u64, seed: u8) -> (Layout, IntMulCo<E>, Vec<u64>) {
        // Two products per instance: `[a, b, lo, hi]` at offsets 1, 4, 6, 7 and at 0, 2, 3, 5,
        // the second of the low words.
        let template = vec![1u32, 4, 6, 7, 0, 2, 3, 5];
        let word_vars = (base as usize + 8 * count).next_power_of_two().trailing_zeros() as usize;
        let layout = Layout::new(&[("w", 6 + word_vars), ("mask", MulShape::WORD.mask_segment_vars_in::<E>())]).unwrap();
        let co = IntMulCo::<E>::strided(&layout, "w", "mask", MulShape::WORD.into(), template.clone(), base, 8, count).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut words = vec![0u64; layout.words()];
        let seg = layout.word_range(co.seg).start;
        for w in &mut words[seg..seg + (1 << word_vars)] {
            *w = rng.next_u64();
        }
        for x in 0..count {
            let at = seg + base as usize + 8 * x;
            let p = mul_words(&[words[at + 1]], &[words[at + 4]]);
            words[at + 6] = p[0];
            words[at + 7] = p[1];
            let q = mul_words(&[words[at]], &[words[at + 2]]);
            words[at + 3] = q[0];
            words[at + 5] = q[1];
            for (k, row) in template.chunks_exact(4).enumerate() {
                assert_eq!(co.row(0, k * count + x), row.iter().map(|&t| (base + 8 * x as u64) as u32 + t).collect::<Vec<_>>());
            }
        }
        co.fill_mask(&layout, &mut words, &mut rng);
        (layout, co, words)
    }

    #[test]
    fn strided_rows_prove_and_verify_and_a_false_row_is_refused() {
        for (count, base) in [(4usize, 0u64), (8, 64), (2, 48)] {
            let (layout, co, words) = strided_instance(count, base, 0x3c);
            let (proof, opening) = prove_plain(&layout, &co, &words).unwrap();
            verify_plain(&layout, &co, &proof, &opening).unwrap();
            // In the hiding mode, and a changed gather round refused there.
            {
                use crate::hidden::harness::{self, Variant};
                let hp = harness::run(&layout, &words, &co, Variant::default()).unwrap_or_else(|e| panic!("{count} at {base}: {e}"));
                assert_eq!(hp.inner().padded_fields(), Some(co.hidden_shape(&layout).sends));
                let err = harness::run_changed(&layout, &words, &co, Variant::default(), &|p: &mut crate::hidden::HiddenProof<IntMulProof>| {
                    p.tamper_for_test(|i, _, _, _| i.gather[0][0] ^= BinExt::ONE)
                })
                .unwrap_err();
                assert!(err.starts_with("finish: "), "{count} at {base}: {err}");
            }

            let mut bad = words.clone();
            bad[layout.word_range(co.seg).start + base as usize + 8 * (count - 1) + 6] ^= 1 << 33;
            match prove_plain(&layout, &co, &bad) {
                Err(_) => {}
                Ok((p, o)) => assert!(verify_plain(&layout, &co, &p, &o).is_err()),
            }
        }
        let layout = Layout::new(&[("w", 6 + 6), ("mask", MulShape::WORD.mask_segment_vars())]).unwrap();
        let shape: SumShape = MulShape::WORD.into();
        // An offset past the stride, a count or stride not a power of two, a base inside a block.
        for (t, base, stride, count) in [(8u32, 0u64, 8u64, 4usize), (1, 0, 8, 3), (1, 0, 6, 4), (1, 16, 8, 4)] {
            let r = IntMulCo::<BinExt>::strided(&layout, "w", "mask", shape.clone(), vec![t, 2, 3, 4], base, stride, count);
            assert_eq!(r, Err(IntMulError::Segment));
        }
    }

    /// Three groups in one coprocessor: two products of 64-bit words (5 rows), 72-bit runs (4
    /// rows) and strided 64-bit rows (2 template rows over 8 instances, 16 rows) in one segment,
    /// and a word inside a run of a row of each group.
    fn three_groups(seed: u8) -> (Layout, IntMulCo, Vec<u64>, [usize; 3]) {
        three_groups_in::<BinExt>(seed)
    }

    fn three_groups_in<E: MulField>(seed: u8) -> (Layout, IntMulCo<E>, Vec<u64>, [usize; 3]) {
        let (s1, s2, s3) = (two_products_shape_at(E::BITS), partial_runs_shape(), SumShape::from(MulShape::WORD));
        let (r1, r2) = (5usize, 4usize);
        let (w1, w2) = (r1 * s1.row_words(), r2 * s2.row_words());
        // The strided block: 8 instances of 8-word slots at 128.
        let (base, stride, count) = (128u64, 8u64, 8usize);
        assert!(w1 + w2 <= base as usize);
        let layout = Layout::new(&[("w", 6 + 8), ("mask", mask_vars_in::<E>([&s1, &s2, &s3]))]).unwrap();
        let template = vec![1u32, 4, 6, 7, 0, 2, 3, 5];
        let parts = vec![
            IntMulPart::listed(s1.clone(), (0..w1 as u32).collect()).unwrap(),
            IntMulPart::listed(s2.clone(), (w1 as u32..(w1 + w2) as u32).collect()).unwrap(),
            IntMulPart::strided(s3, template, base, stride, count).unwrap(),
        ];
        let co = IntMulCo::<E>::batch(&layout, "w", "mask", parts).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut words = vec![0u64; layout.words()];
        let seg = layout.word_range(co.seg).start;
        for w in &mut words[seg..seg + (1 << 8)] {
            *w = rng.next_u64();
        }
        for x in 0..r1 {
            let row = two_products_row(x, &mut rng);
            words[seg + x * s1.row_words()..][..s1.row_words()].copy_from_slice(&row);
        }
        for x in 0..r2 {
            let row = partial_runs_row(x, &mut rng);
            words[seg + w1 + x * s2.row_words()..][..s2.row_words()].copy_from_slice(&row);
        }
        for x in 0..count {
            let at = seg + base as usize + 8 * x;
            let p = mul_words(&[words[at + 1]], &[words[at + 4]]);
            (words[at + 6], words[at + 7]) = (p[0], p[1]);
            let q = mul_words(&[words[at]], &[words[at + 2]]);
            (words[at + 3], words[at + 5]) = (q[0], q[1]);
        }
        co.fill_mask(&layout, &mut words, &mut rng);
        (layout, co, words, [0, w1 + 2 * s2.row_words(), base as usize + 8 * 5 + 6])
    }

    #[test]
    fn groups_of_different_shapes_and_counts_prove_in_one_coprocessor() {
        let (layout, co, words, falsifiable) = three_groups(0x5a);
        assert_eq!(co.log_n, 4);
        assert_eq!(co.rows(), 5 + 4 + 16);
        let (proof, opening) = prove_plain(&layout, &co, &words).unwrap();
        assert_eq!(IntMulProof::<BinExt>::from_bytes(&proof.to_bytes()).as_ref(), Some(&proof));
        let hs = co.hidden_shape(&layout);
        assert_eq!(proof.padded_fields(), Some(hs.sends));
        assert_eq!(proof.padded_values().len(), hs.sends);
        assert_eq!(proof.products(), hs.products);
        verify_plain(&layout, &co, &proof, &opening).unwrap();
        let hp = crate::hidden::harness::run(&layout, &words, &co, crate::hidden::harness::Variant::default()).unwrap();
        assert_eq!(hp.inner().padded_fields(), Some(hs.sends));

        // A word of a row of each group, inside a run: that row becomes false.
        let seg = layout.word_range(co.seg).start;
        for word in falsifiable {
            let mut bad = words.clone();
            bad[seg + word] ^= 1 << 13;
            match prove_plain(&layout, &co, &bad) {
                Err(_) => {}
                Ok((p, o)) => assert!(verify_plain(&layout, &co, &p, &o).is_err(), "word {word}"),
            }
        }
    }
}

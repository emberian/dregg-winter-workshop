//! Sums of products of committed bit runs, argued in the exponent of `GF(2^320)^*`
//! ([`IntMulCo`]), and the RFC 8439 Poly1305 step helpers ([`Poly1305Step`]).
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
//! segment holds one field element (five words) per bit of every `b`, densely
//! ([`mask_vars`]).
//!
//! # Argument
//!
//! With `g` of order `2^320 - 1` ([`verify_generator_order`]) and `sel(z, v) = 1 + z (v + 1)`,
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
//! (`Dsig.Spine.IntMulSound.Compose`, `Plan.chain`): `Dsig.Spine.IntMulSound.chain_count_generator`
//! (in `Dsig.Spine.IntMulSound.Sound`) says that for every prover strategy, if some row of some
//! group of the committed segment does not hold, the challenge tuples on which the receiver
//! accepts with true evaluation claims on the segment and the mask are at most
//! `errorNumerator / |S|` of them; its link to `verify_in` is by reading. The generator's order is
//! `Dsig.Spine.IntMulOrder.generator_hasOrder`. The rows' maps to words are bound into the
//! transcript by their digest before the first challenge, and the shapes by their widths and
//! weights.

use std::sync::OnceLock;

use dsig_binfield::ext::{
    dot, fold_pair_slice, fold_slice, mul_slice, pair_dot_diff, pair_products_c02, scale_slice, weighted_pair_products,
    weighted_pair_products_01inf,
};
use dsig_binfield::poly::{WordBitMap, eq_eval, eq_table, mle_eval_bits};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_ring_switch::bitz_bridge::{GENERATOR, ORDER_FACTORS};

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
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

/// Bits of the exponent group's order `2^320 - 1`, and of a field element.
const ORDER_BITS: usize = 320;
/// Variables of a bit within its 64-bit word.
const BIT_VARS: usize = 6;
/// Words of the mask segment per column: one field element.
const MASK_COL_WORDS: usize = 5;
/// Smallest piece of a slice kernel handed to a worker.
const GRAIN: usize = 1 << 9;
/// Rows a per-row chain (a squaring chain, a table product) advances together, one slice kernel
/// per step.
const ROW_BLOCK: usize = 32;

// ------------------------------------------------------------------------------------------------
// The generator and its tables
// ------------------------------------------------------------------------------------------------

fn pow_u128(mut base: BinExt, mut exp: u128) -> BinExt {
    let mut acc = BinExt::ONE;
    while exp > 0 {
        if exp & 1 == 1 {
            acc *= base;
        }
        base = base.square();
        exp >>= 1;
    }
    acc
}

/// Certify that [`GENERATOR`] has exact multiplicative order `2^320 - 1` using [`ORDER_FACTORS`].
pub fn verify_generator_order() -> bool {
    let cofactor = |skip: usize| -> BinExt {
        let mut y = GENERATOR;
        for (idx, &(q, e)) in ORDER_FACTORS.iter().enumerate() {
            let reps = if idx == skip { e - 1 } else { e };
            for _ in 0..reps {
                y = pow_u128(y, q);
            }
        }
        y
    };
    if cofactor(ORDER_FACTORS.len()) != BinExt::ONE {
        return false;
    }
    (0..ORDER_FACTORS.len()).all(|skip| cofactor(skip) != BinExt::ONE)
}

/// `g^(2^s)` for `s < 320` (`g^(2^320) = g`).
fn g_pow2() -> &'static [BinExt; ORDER_BITS] {
    static TAB: OnceLock<[BinExt; ORDER_BITS]> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut out = [BinExt::ONE; ORDER_BITS];
        let mut cur = GENERATOR;
        for slot in &mut out {
            *slot = cur;
            cur = cur.square();
        }
        out
    })
}

/// `basis(t)^(2^j)` for `j, t < 320`, row `j` at `[320 j ..]`.
fn basis_frobenius() -> &'static Vec<BinExt> {
    static TAB: OnceLock<Vec<BinExt>> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut out = Vec::with_capacity(ORDER_BITS * ORDER_BITS);
        let mut cur: Vec<BinExt> = (0..ORDER_BITS).map(BinExt::basis).collect();
        for _ in 0..ORDER_BITS {
            out.extend_from_slice(&cur);
            for x in &mut cur {
                *x = x.square();
            }
        }
        out
    })
}

/// `x^(2^j)`.
fn frobenius(mut x: BinExt, j: usize) -> BinExt {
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

    /// Neither side of `g^(a b) = g^c` reaches the order `2^320 - 1`, so the row is the equation
    /// over the integers (Lean `Dsig.Spine.IntMulExponent.row_exact`).
    pub const fn valid(&self) -> bool {
        self.a_bits >= 1 && self.b_bits >= 1 && self.c_bits >= 1 && self.a_bits + self.b_bits <= ORDER_BITS && self.c_bits < ORDER_BITS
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

    /// Variables of the mask segment of a coprocessor of rows of this shape alone ([`mask_vars`]).
    pub const fn mask_segment_vars(&self) -> usize {
        tree_vars(MASK_COL_WORDS * self.b_bits) + 6
    }
}

/// A residue modulo `2^320 - 1` as five little-endian words. The all-ones value stands for zero.
pub type Weight = [u64; 5];

/// The weight `1`.
pub const WEIGHT_ONE: Weight = [1, 0, 0, 0, 0];

/// The weight `2^k` modulo `2^320 - 1` (`2^320 = 1`).
pub const fn weight_pow2(k: usize) -> Weight {
    let k = k % ORDER_BITS;
    let mut w = [0u64; 5];
    w[k / 64] = 1 << (k % 64);
    w
}

/// The weight `-u` modulo `2^320 - 1`: the complement of `u` (Lean `SlabSum.negWeight`).
pub const fn weight_neg(u: Weight) -> Weight {
    [!u[0], !u[1], !u[2], !u[3], !u[4]]
}

/// `a + b` modulo `2^320 - 1`.
fn add_order(a: &Weight, b: &Weight) -> Weight {
    let mut out = [0u64; 5];
    let mut carry = 0u64;
    for i in 0..5 {
        let (s, c1) = a[i].overflowing_add(b[i]);
        let (s, c2) = s.overflowing_add(carry);
        out[i] = s;
        carry = u64::from(c1 || c2);
    }
    // `2^320 = 1`: the carry out comes back in at the bottom, and cannot carry out again.
    for limb in &mut out {
        let (s, c) = limb.overflowing_add(carry);
        *limb = s;
        carry = u64::from(c);
    }
    out
}

/// The little-endian words `limbs` modulo `2^320 - 1`.
fn fold_order(limbs: &[u64]) -> Weight {
    let mut acc = [0u64; 5];
    for chunk in limbs.chunks(5) {
        let mut part = [0u64; 5];
        part[..chunk.len()].copy_from_slice(chunk);
        acc = add_order(&acc, &part);
    }
    acc
}

/// `a * b` modulo `2^320 - 1`.
fn mul_order(a: &Weight, b: &Weight) -> Weight {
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
    fold_order(&wide)
}

/// Whether two residues modulo `2^320 - 1` are equal.
fn eq_order(a: &Weight, b: &Weight) -> bool {
    let norm = |x: &Weight| if *x == [u64::MAX; 5] { [0u64; 5] } else { *x };
    norm(a) == norm(b)
}

/// The low `bits` bits of the little-endian `words`, modulo `2^320 - 1`.
fn run_residue(words: &[u64], bits: usize) -> Weight {
    let n = bits.div_ceil(64);
    let mut v = words[..n].to_vec();
    if !bits.is_multiple_of(64) {
        v[n - 1] &= (1u64 << (bits % 64)) - 1;
    }
    fold_order(&v)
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

    /// Variables of the mask segment of a coprocessor of rows of this shape alone ([`mask_vars`]).
    pub fn mask_segment_vars(&self) -> usize {
        mask_vars([self])
    }

    /// Whether the row relation holds on `words`, the values of the [`Self::row_words`] words a
    /// row names (Lean `SumRow.Sat`).
    pub fn holds(&self, words: &[u64]) -> bool {
        debug_assert_eq!(words.len(), self.row_words());
        let mut at = 0usize;
        let mut next = |bits: usize| {
            let run = run_residue(&words[at..], bits);
            at += bits.div_ceil(64);
            run
        };
        let mut lhs = [0u64; 5];
        for p in &self.prods {
            let (a, b) = (next(p.a_bits), next(p.b_bits));
            lhs = add_order(&lhs, &mul_order(&p.weight, &mul_order(&a, &b)));
        }
        let mut rhs = [0u64; 5];
        for l in &self.lins {
            let c = next(l.bits);
            rhs = add_order(&rhs, &mul_order(&l.weight, &c));
        }
        eq_order(&lhs, &rhs)
    }
}

/// Variables of the mask segment of a coprocessor over groups of these shapes: one field element
/// (five words) per bit of every `b`, densely, in a segment of a power of two of words.
pub fn mask_vars<'a>(shapes: impl IntoIterator<Item = &'a SumShape>) -> usize {
    let lb: usize = shapes.into_iter().flat_map(|s| s.prods.iter().map(|p| p.b_bits)).sum();
    tree_vars(MASK_COL_WORDS * lb) + 6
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
    /// The proof does not have this coprocessor's shape.
    ProofShape,
    /// The batched variable-base and linear trees rejected.
    RootTrees,
    /// The Frobenius sum-check's final equation failed.
    Twist,
    /// The batched base trees rejected.
    BaseTrees,
    /// The gather onto the word segment failed.
    Gather,
    /// The gather onto the mask segment failed.
    Mask,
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
    fn base_consts(&self) -> Vec<Vec<BinExt>> {
        self.shape.prods.iter().map(|p| squarings(frobenius(pow_weight(&p.weight), p.b_bits - 1), p.a_bits)).collect()
    }

    /// The linear tree's constants: for run `j` and bit `s`, `g^(weight_j 2^s)`.
    fn lin_consts(&self) -> Vec<Vec<BinExt>> {
        self.shape.lins.iter().map(|l| squarings(pow_weight(&l.weight), l.bits)).collect()
    }

    /// The leaves `sel(b_k[x, i], g^(weight_k a_k 2^i))` of the group's variable-base tree over
    /// `2^log_n` rows, in the layout of [`build_tree`]: a product's column `i` is the column of
    /// powers `bases[k]^(2^i)`, each the square of the last.
    fn var_leaves(&self, bw: &[&[Vec<u64>]], bases: Vec<Vec<BinExt>>, log_n: usize) -> Vec<BinExt> {
        let kb = self.plan.kb;
        let rows = 1usize << log_n;
        // Ones everywhere, first touched by the workers; the columns are written below.
        let mut leaves = par::fill_vec(rows << kb, BinExt::ONE, 1 << 14, |_, _| ());
        let mut sq = vec![BinExt::ZERO; rows];
        for ((p, b), mut pw) in self.plan.prods.iter().zip(bw).zip(bases) {
            for i in 0..p.b.bits {
                let col = &mut leaves[leaf_slot(p.col + i, kb) << log_n..][..rows];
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulCo {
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
}

/// All ones when bit `j` of `word` is set, zero otherwise.
#[inline(always)]
fn bit_mask(word: u64, j: usize) -> u64 {
    0u64.wrapping_sub((word >> j) & 1)
}

/// `v` under an all-ones `mask`, zero under a zero one.
#[inline(always)]
fn masked(mask: u64, v: BinExt) -> BinExt {
    BinExt(core::array::from_fn(|l| GF2_64(v.0[l].0 & mask)))
}

/// `sel(bit, v)`: `v` under an all-ones `mask`, one under a zero one.
#[inline(always)]
fn select(mask: u64, v: BinExt) -> BinExt {
    BinExt::ONE ^ masked(mask, v ^ BinExt::ONE)
}

/// `col[x] = sel(bit j of words[x], v)`.
fn select_column(col: &mut [BinExt], words: &[u64], j: usize, v: BinExt) {
    for (leaf, &w) in col.iter_mut().zip(words) {
        *leaf = select(bit_mask(w, j), v);
    }
}

/// The field element whose 320 bits are the first five words of `words`.
fn read_ext(words: &[u64]) -> BinExt {
    BinExt(core::array::from_fn(|l| GF2_64(words[l])))
}

fn xor_into(acc: &mut [BinExt], other: &[BinExt]) {
    for (a, &b) in acc.iter_mut().zip(other) {
        *a ^= b;
    }
}

/// `1, x, x^2, ..., x^(count - 1)`.
fn powers(x: BinExt, count: usize) -> Vec<BinExt> {
    let mut p = BinExt::ONE;
    (0..count)
        .map(|_| {
            let v = p;
            p *= x;
            v
        })
        .collect()
}

/// `g^w` for a weight `w`.
fn pow_weight(w: &Weight) -> BinExt {
    let g2 = g_pow2();
    let mut acc = BinExt::ONE;
    for (s, &g) in g2.iter().enumerate() {
        if (w[s / 64] >> (s % 64)) & 1 == 1 {
            acc *= g;
        }
    }
    acc
}

/// `base^(2^j)` for `j < count`.
fn squarings(mut base: BinExt, count: usize) -> Vec<BinExt> {
    (0..count)
        .map(|_| {
            let v = base;
            base = base.square();
            v
        })
        .collect()
}

/// `base^(v 2^(8 m))` for byte position `m < bits.div_ceil(8)` and byte `v`.
fn byte_tables(base: BinExt, bits: usize) -> Vec<[BinExt; 256]> {
    let mut pw = base;
    (0..bits.div_ceil(8))
        .map(|_| {
            let mut gens = [BinExt::ONE; 8];
            for g in &mut gens {
                *g = pw;
                pw = pw.square();
            }
            let mut tab = [BinExt::ONE; 256];
            for v in 1usize..256 {
                tab[v] = tab[v & (v - 1)] * gens[v.trailing_zeros() as usize];
            }
            tab
        })
        .collect()
}

/// `base^a` for every row, `a` the low `la` bits of the words `a[u][x]`, from byte tables.
fn base_powers(a: &[Vec<u64>], la: usize, base: BinExt, rows: usize) -> Vec<BinExt> {
    let tabs = byte_tables(base, la);
    let mut out = vec![BinExt::ONE; rows];
    par::for_each_aligned_chunk_mut(&mut out, ROW_BLOCK, 4, |off, chunk| {
        let mut factor = [BinExt::ONE; ROW_BLOCK];
        let mut prod = [BinExt::ONE; ROW_BLOCK];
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

/// One column of a fixed-base tree: leaf column `col` (in the layout of [`build_tree`]) is
/// `sel(bit `bit` of `word[x]`, constant)`.
struct FixedCol<'a> {
    col: usize,
    word: &'a [u64],
    bit: usize,
    constant: BinExt,
}

/// The leaves of a fixed-base tree of `2^k` columns over `rows` rows: the columns `cols`, ones
/// elsewhere.
fn fixed_leaves(rows: usize, k: usize, cols: &[FixedCol<'_>]) -> Vec<BinExt> {
    let mut by_col = vec![usize::MAX; 1 << k];
    for (i, c) in cols.iter().enumerate() {
        by_col[c.col] = i;
    }
    par::fill_vec_aligned(rows << k, BinExt::ONE, rows, 1, |at, chunk| {
        for (q, col) in chunk.chunks_mut(rows).enumerate() {
            if let Some(c) = cols.get(by_col[at / rows + q]) {
                select_column(col, c.word, c.bit, c.constant);
            }
        }
    })
}

/// `sum_{x < count} eq[x] bit[x, s]` for every bit `s` of the run's words `words`.
fn column_evals(words: &[Vec<u64>], eq: &[BinExt], count: usize) -> Vec<BinExt> {
    let chunk = 64usize;
    par::fold_range(
        count.div_ceil(chunk),
        1,
        || vec![BinExt::ZERO; 64 * words.len()],
        |mut acc, c| {
            for x in c * chunk..((c + 1) * chunk).min(count) {
                for (u, word) in words.iter().enumerate() {
                    for (j, slot) in acc[64 * u..64 * u + 64].iter_mut().enumerate() {
                        *slot ^= masked(bit_mask(word[x], j), eq[x]);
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

impl IntMulCo {
    /// Exact product rows `a * b = c` of `shape` (`shape.row_words()` word indices of segment
    /// `seg` each: `a`, `b`, `c`, little-endian) over the segments named `seg` and `mask`.
    pub fn new(layout: &Layout, seg: &str, mask: &str, shape: MulShape, rows: Vec<u32>) -> Result<Self, IntMulError> {
        if !shape.valid() {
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
    /// with [`mask_vars`] of the parts' shapes). All groups run over `2^n` rows, `n` for the
    /// largest group; a smaller group's rows past its own are padding, paid for in its trees, so
    /// groups of very different sizes are better put in separate coprocessors.
    pub fn batch(layout: &Layout, seg: &str, mask: &str, parts: Vec<IntMulPart>) -> Result<Self, IntMulError> {
        let seg = layout.id(seg).ok_or(IntMulError::Segment)?;
        let mask = layout.id(mask).ok_or(IntMulError::Segment)?;
        let seg_vars = layout.segment(seg).vars;
        if parts.is_empty()
            || seg_vars < 6
            || layout.segment(mask).vars != mask_vars(parts.iter().map(|p| &p.shape))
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
        Ok(Self { seg, mask, groups, log_n, digest, cols, prods, kb })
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

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(), IntMulError> {
        let ok = |id: SegId, vars: Option<usize>| layout.segments().get(id.0).is_some_and(|s| vars.is_none_or(|v| s.vars == v));
        if !ok(self.seg, None) || !ok(self.mask, Some(mask_vars(self.shapes()))) {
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

    /// `Omega[w]`: over the runs ([`Self::runs`]) and the rows `x` of their groups, the sum of
    /// `wb[(R, u)] eq_R[x]` over the run words `(R, u)` that read word `w`, `eqs[p]` the table of
    /// row point `p`.
    fn gather_weights(&self, eqs: &[Vec<BinExt>], wb: &[BinExt], seg_word_count: usize) -> Vec<BinExt> {
        let mut omega = vec![BinExt::ZERO; seg_word_count];
        let mut b = 0usize;
        for (g, run, pt) in self.runs() {
            let grp = &self.groups[g];
            let eq = &eqs[pt];
            for u in 0..run.words {
                let mut scaled = vec![BinExt::ZERO; grp.count];
                par::for_each_chunk_mut(&mut scaled, GRAIN, |at, part| scale_slice(wb[b], &eq[at..at + part.len()], part));
                for (x, &v) in scaled.iter().enumerate() {
                    omega[grp.word(x, run.off + u).expect("a row") as usize] ^= v;
                }
                b += 1;
            }
        }
        omega
    }

    /// `Omega~(rho_w)` from the same data, for the verifier, `points[p]` the row point `p`. For a
    /// strided group, row `p 2^i + x` names `w = base + x 2^s + t`, so `eq(rho_w, w) =
    /// eq(rho_lo, t) eq(rho_mid, x) eq(rho_hi, base >> (s + i))`, and with a row point split
    /// `(r_lo, r_hi)` as the row, `sum_x eq(r_lo, x) eq(rho_mid, x) = eq(r_lo, rho_mid)`: a sum over
    /// the template only. Listed groups are summed row by row.
    fn gather_weight_at(&self, points: &[Vec<BinExt>], wb: &[BinExt], rho_w: &[BinExt]) -> BinExt {
        let runs = self.runs();
        let mut acc = BinExt::ZERO;
        let mut listed: Option<(Vec<BinExt>, Vec<Vec<BinExt>>)> = None;
        let mut b = 0usize;
        for (g, grp) in self.groups.iter().enumerate() {
            let mine: Vec<(Run, usize)> = runs.iter().filter(|r| r.0 == g).map(|r| (r.1, r.2)).collect();
            let words: usize = mine.iter().map(|r| r.0.words).sum();
            let wg = &wb[b..b + words];
            b += words;
            match &grp.rows {
                Rows::Strided { template, base, stride_vars, inst_vars } => {
                    let (s, i, rw) = (*stride_vars, *inst_vars, grp.plan.row_words);
                    let (lo, rest) = rho_w.split_at(s);
                    let (mid, hi) = rest.split_at(i);
                    let high = base >> (s + i);
                    let at_hi = hi
                        .iter()
                        .enumerate()
                        .fold(BinExt::ONE, |acc, (bit, &r)| acc * if (high >> bit) & 1 == 1 { r } else { BinExt::ONE ^ r });
                    let eq_lo = eq_table(lo);
                    let mut sum = BinExt::ZERO;
                    let mut at = 0usize;
                    for &(run, pt) in &mine {
                        let p = &points[pt];
                        let (side, tmpl) = (eq_eval(&p[..i], mid), eq_table(&p[i..]));
                        let wr = &wg[at..at + run.words];
                        at += run.words;
                        let mut by_row = BinExt::ZERO;
                        for (q, row) in template.chunks_exact(rw).enumerate() {
                            let mut part = BinExt::ZERO;
                            for (u, &wu) in wr.iter().enumerate() {
                                part ^= wu * eq_lo[row[run.off + u] as usize];
                            }
                            by_row ^= tmpl[q] * part;
                        }
                        sum ^= side * by_row;
                    }
                    acc ^= sum * at_hi;
                }
                Rows::Listed(_) => {
                    let (omega, eqs) = listed.get_or_insert_with(|| {
                        (vec![BinExt::ZERO; 1usize << rho_w.len()], points.iter().map(|p| eq_table(p)).collect())
                    });
                    let mut at = 0usize;
                    for &(run, pt) in &mine {
                        for u in 0..run.words {
                            for (x, &e) in eqs[pt][..grp.count].iter().enumerate() {
                                omega[grp.word(x, run.off + u).expect("a row") as usize] ^= wg[at] * e;
                            }
                            at += 1;
                        }
                    }
                }
            }
        }
        if let Some((omega, _)) = listed {
            acc ^= dot_par(&omega, &eq_table(rho_w));
        }
        acc
    }

    /// `W_c(r2) = eq(gamma, c) eq(r1_g^(2^twist_c), r2)` for every column `c`, `r1[g]` the row part
    /// of group `g`'s variable-base leaf point.
    fn twist_weights(&self, r1: &[&[BinExt]], r2: &[BinExt], eq_gamma: &[BinExt]) -> Vec<BinExt> {
        let at: Vec<Vec<BinExt>> = self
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

    /// The batched coefficients of every run's bits ([`Self::runs`] order, `64 words` each, zero
    /// past a run's width), with `eta_pows[t] = eta^t` for the claims `t`: bit `s` of `a_k` has
    /// `eta^k eq(rho_a_k, s) (G_{k,s} + 1)`, bit `s` of a linear run `j` of group `g` has
    /// `eta^(K + g) eq(rho_c_g, leaf_j + s) (H_{j,s} + 1)`, bit `i` of `b_k` has
    /// `eta^(K + G + k) W_(k,i)(r2)`.
    fn run_coefs(&self, eq_rho_a: &[Vec<BinExt>], eq_rho_c: &[Vec<BinExt>], w_cols: &[BinExt], eta_pows: &[BinExt]) -> Vec<Vec<BinExt>> {
        let (kk, gg) = (self.prods.len(), self.groups.len());
        let mut out = Vec::new();
        for (g, grp) in self.groups.iter().enumerate() {
            let (base_consts, lin_consts) = (grp.base_consts(), grp.lin_consts());
            for (p, pp) in grp.plan.prods.iter().enumerate() {
                let k = grp.prod0 + p;
                let mut a = vec![BinExt::ZERO; 64 * pp.a.words];
                for (s, &gc) in base_consts[p].iter().enumerate() {
                    a[s] = eta_pows[k] * eq_rho_a[k][s] * (gc ^ BinExt::ONE);
                }
                let mut b = vec![BinExt::ZERO; 64 * pp.b.words];
                for (i, slot) in b.iter_mut().enumerate().take(pp.b.bits) {
                    *slot = eta_pows[kk + gg + k] * w_cols[grp.col0 + pp.col + i];
                }
                out.push(a);
                out.push(b);
            }
            for (l, consts) in grp.plan.lins.iter().zip(&lin_consts) {
                let mut c = vec![BinExt::ZERO; 64 * l.run.words];
                for (s, &h) in consts.iter().enumerate() {
                    c[s] = eta_pows[kk + g] * eq_rho_c[g][l.leaf + s] * (h ^ BinExt::ONE);
                }
                out.push(c);
            }
        }
        out
    }

    /// The scalars of each column's mask bits: `(eta^(2K + G + g) eq(rho_v_g, i), eta^(2K + 2G)
    /// eq(gamma, c))` for column `c`, place `i` in group `g`. Bit `t` of the column's mask has
    /// coefficient `A basis(t) + C basis(t)^(2^twist_c)`.
    fn mask_scalars(&self, eq_rho_v: &[Vec<BinExt>], eq_gamma: &[BinExt], eta_pows: &[BinExt]) -> Vec<(BinExt, BinExt)> {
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

    /// Each mask word's weight at `theta` (`eq_theta` its table), word `u` of column `c` at
    /// `5 c + u`: `sum_j eq(theta, j) coef(c, 64 u + j)` for the coefficients of
    /// [`Self::mask_scalars`], from the sums `at[j][u] = sum_j' eq(theta, j') basis(64 u + j')^(2^j)`
    /// over the columns' twists.
    fn mask_word_weights(&self, eq_theta: &[BinExt], scalars: &[(BinExt, BinExt)]) -> Vec<BinExt> {
        let frob = basis_frobenius();
        let mut used = vec![false; ORDER_BITS];
        used[0] = true;
        for col in &self.cols {
            used[col.twist % ORDER_BITS] = true;
        }
        let at: Vec<[BinExt; MASK_COL_WORDS]> = par::map_range(ORDER_BITS, 4, |j| {
            if used[j] {
                core::array::from_fn(|u| dot(&eq_theta[..64], &frob[ORDER_BITS * j + 64 * u..][..64]))
            } else {
                [BinExt::ZERO; MASK_COL_WORDS]
            }
        });
        let mut out = Vec::with_capacity(MASK_COL_WORDS * self.cols.len());
        for (col, &(a, g)) in self.cols.iter().zip(scalars) {
            let conj = &at[col.twist % ORDER_BITS];
            out.extend((0..MASK_COL_WORDS).map(|u| (a * at[0][u]) ^ (g * conj[u])));
        }
        out
    }
}

// ------------------------------------------------------------------------------------------------
// Slice kernels over the worker pool
// ------------------------------------------------------------------------------------------------

fn dot_par(a: &[BinExt], b: &[BinExt]) -> BinExt {
    let n = a.len();
    par::fold_range(
        n.div_ceil(GRAIN),
        1,
        || BinExt::ZERO,
        |acc, c| {
            let (lo, hi) = (c * GRAIN, ((c + 1) * GRAIN).min(n));
            acc ^ dot(&a[lo..hi], &b[lo..hi])
        },
        |p, q| p ^ q,
    )
}

/// Where leaf `s` of a row sits among the `2^k` leaf columns of a tree, and back: the bits of `s`
/// reversed, so that the lowest bit of `s`, the one the first level multiplies over, is the
/// highest.
fn leaf_slot(s: usize, k: usize) -> usize {
    s.reverse_bits() >> (usize::BITS as usize - k)
}

/// `a[y] * b[y]`.
fn mul_par(a: &[BinExt], b: &[BinExt]) -> Vec<BinExt> {
    par::fill_vec(a.len(), BinExt::ZERO, GRAIN, |off, chunk| mul_slice(&a[off..off + chunk.len()], &b[off..off + chunk.len()], chunk))
}

/// `[sum a0 b0, sum (a0 + a1)(b0 + b1)]` over the pairs of `a`, `b`.
fn c02_par(a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
    let n = a.len() / 2;
    par::fold_range(
        n.div_ceil(GRAIN),
        1,
        || [BinExt::ZERO; 2],
        |acc, c| {
            let (lo, hi) = (2 * c * GRAIN, (2 * (c + 1) * GRAIN).min(2 * n));
            let p = pair_products_c02(&a[lo..hi], &b[lo..hi]);
            [acc[0] ^ p[0], acc[1] ^ p[1]]
        },
        |p, q| [p[0] ^ q[0], p[1] ^ q[1]],
    )
}

fn fold_par(src: &[BinExt], r: BinExt) -> Vec<BinExt> {
    par::fill_vec(src.len() / 2, BinExt::ZERO, GRAIN, |off, chunk| fold_slice(&src[2 * off..2 * (off + chunk.len())], r, chunk))
}

// ------------------------------------------------------------------------------------------------
// Product trees
// ------------------------------------------------------------------------------------------------

/// The product tree with `k` levels over `leaves`, and its roots, one per row.
///
/// A level's nodes are stored with the row in the low index bits and the leaf-slot bits above
/// it, reversed ([`leaf_slot`]): the node above `v[y]` and `v[y + half]` is their product at `y`
/// of the next level. So a level multiplies its two contiguous halves, and its sum-check binds
/// the row variables first.
fn build_tree(leaves: Vec<BinExt>, k: usize) -> (Vec<Vec<BinExt>>, Vec<BinExt>) {
    let mut levels = Vec::with_capacity(k);
    let mut cur = leaves;
    loop {
        let (a, b) = cur.split_at(cur.len() / 2);
        let next = mul_par(a, b);
        levels.push(cur);
        if levels.len() == k {
            return (levels, next);
        }
        cur = next;
    }
}

/// One layer of a batched tree reduction: the cubic rounds `[c0, c2, c3]` of its sum-check and
/// the two children of every tree still running, in tree order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchLayer {
    pub rounds: Vec<[BinExt; 3]>,
    pub children: Vec<[BinExt; 2]>,
}

/// A batched tree reduction ([`prove_batch`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BatchGkrProof {
    pub layers: Vec<BatchLayer>,
}

/// A tree's result of [`prove_batch`]: its leaf point, and its leaf level at the point's first
/// `n` coordinates (the rows), one value per leaf column in the layout of [`build_tree`] (column
/// `s` of a row at [`leaf_slot`]`(s, k)`).
struct BatchLeaf {
    point: Vec<BinExt>,
    columns: Vec<BinExt>,
}

/// One task of a round after the first of [`prove_batch`]: pairs `p0..p1` of the round, its
/// part of the round's `eq` table and of every running tree's two folded halves.
struct FoldTask<'a> {
    p0: usize,
    w: &'a mut [BinExt],
    halves: Vec<(&'a mut [BinExt], &'a mut [BinExt])>,
    terms: [BinExt; 3],
}

/// At most one range of pairs per thread, each at least [`GRAIN`] pairs.
fn pair_ranges(pairs: usize) -> Vec<(usize, usize)> {
    let tasks = par::threads().min(pairs.div_ceil(GRAIN)).max(1);
    let per = pairs.div_ceil(tasks);
    (0..tasks).map(|i| (i * per, ((i + 1) * per).min(pairs))).filter(|(lo, hi)| lo < hi).collect()
}

/// A round's three sums over the pairs of `a`, `b` weighted by `w`: `[sum w a0 b0, sum w a1 b1,
/// sum w (a0 + a1)(b0 + b1)]`, the middle one only `with_one` (else zero).
fn round_terms(w: &[BinExt], a: &[BinExt], b: &[BinExt], with_one: bool) -> [BinExt; 3] {
    if with_one {
        weighted_pair_products_01inf(w, a, b)
    } else {
        let [x0, x2] = weighted_pair_products(w, a, b);
        [x0, BinExt::ZERO, x2]
    }
}

fn add3(p: [BinExt; 3], q: [BinExt; 3]) -> [BinExt; 3] {
    [p[0] ^ q[0], p[1] ^ q[1], p[2] ^ q[2]]
}

fn scale3(s: BinExt, p: [BinExt; 3]) -> [BinExt; 3] {
    [s * p[0], s * p[1], s * p[2]]
}

/// Reduce claims on the roots of several product trees at one point to a claim on each tree's
/// leaves. `trees[t]` holds tree `t`'s levels, leaves first, then one buffer the length of its
/// roots; its depth is one less than their number. The trees run over the rows of `point`;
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
/// pass. The folded halves take no new memory: they alternate between the layer's level and the
/// level of the layer before (the roots' buffer for the first layer), which nothing reads again.
/// So `trees` is overwritten; what a caller needs of the leaves comes back as
/// [`BatchLeaf::columns`].
fn prove_batch(
    trees: &mut [Vec<Vec<BinExt>>],
    mut point: Vec<BinExt>,
    claims: &[BinExt],
    round_label: &[u8],
    children_label: &[u8],
    tx: &mut Tx<'_>,
) -> (BatchGkrProof, Vec<BatchLeaf>) {
    let n = point.len();
    let depths: Vec<usize> = trees.iter().map(|t| t.len() - 1).collect();
    let depth = depths.iter().copied().max().unwrap_or(0);
    let mut claims = claims.to_vec();
    let mut leaves: Vec<Option<BatchLeaf>> = (0..trees.len()).map(|_| None).collect();
    let mut leaf_columns: Vec<Vec<BinExt>> = vec![Vec::new(); trees.len()];
    let mut layers = Vec::with_capacity(depth);
    // The `eq` tables of the odd rounds; the even rounds use the layer's own table.
    let mut w_odd = vec![BinExt::ZERO; if n + depth >= 3 { 1 << (n + depth - 3) } else { 0 }];
    for l in 0..depth {
        let active: Vec<usize> = (0..trees.len()).filter(|&t| depths[t] > l).collect();
        let beta = tx.draw_challenge();
        let pows = powers(beta, trees.len());
        let d = point.len();
        // Level `cur(t)` of tree `t` is this layer's; `cur(t) + 1` is the previous layer's.
        let cur = |t: usize| depths[t] - 1 - l;
        // The arrays after round `j` (`j < d`) live in the level for even `j`, else in the
        // previous one: two halves of `2^(d - j)` values each.
        let buf = |j: usize| usize::from(j % 2 == 1);
        debug_assert!(active.iter().all(|&t| trees[t][cur(t)].len() == 2 << d && trees[t][cur(t) + 1].len() == 1 << d));
        let at_leaves = |t: usize| depths[t] == l + 1;
        if n == 0 {
            for &t in &active {
                if at_leaves(t) {
                    leaf_columns[t] = trees[t][cur(t)].clone();
                }
            }
        }
        let mut w_even = if d >= 1 { eq_table(&point[1..]) } else { Vec::new() };
        let mut scale = BinExt::ONE;
        let mut reduced = active.iter().fold(BinExt::ZERO, |acc, &t| acc ^ (pows[t] * claims[t]));
        let mut rounds = Vec::with_capacity(d);
        let mut y_star: Vec<BinExt> = Vec::with_capacity(d);
        for j in 0..d {
            let with_one = point[j] == BinExt::ZERO;
            let pairs = 1usize << (d - j - 1);
            let [t0, x1, t2] = if j == 0 {
                let halves: Vec<(&[BinExt], &[BinExt], BinExt)> = active
                    .iter()
                    .map(|&t| {
                        let (a, b) = trees[t][cur(t)].split_at(1 << d);
                        (a, b, pows[t])
                    })
                    .collect();
                let w = &w_even;
                par::fold_range(
                    pairs.div_ceil(GRAIN),
                    1,
                    || [BinExt::ZERO; 3],
                    |acc, c| {
                        let (lo, hi) = (c * GRAIN, ((c + 1) * GRAIN).min(pairs));
                        halves.iter().fold(acc, |acc, &(a, b, p)| {
                            add3(acc, scale3(p, round_terms(&w[lo..hi], &a[2 * lo..2 * hi], &b[2 * lo..2 * hi], with_one)))
                        })
                    },
                    add3,
                )
            } else {
                let r = y_star[j - 1];
                let ranges = pair_ranges(pairs);
                let (w_src, w_dst): (&[BinExt], &mut [BinExt]) =
                    if j % 2 == 1 { (&w_even[..2 * pairs], &mut w_odd[..pairs]) } else { (&w_odd[..2 * pairs], &mut w_even[..pairs]) };
                let mut tasks: Vec<FoldTask<'_>> = Vec::with_capacity(ranges.len());
                let mut w_rest = w_dst;
                for &(p0, p1) in &ranges {
                    let (w, rest) = core::mem::take(&mut w_rest).split_at_mut(p1 - p0);
                    w_rest = rest;
                    tasks.push(FoldTask { p0, w, halves: Vec::with_capacity(active.len()), terms: [BinExt::ZERO; 3] });
                }
                // Per running tree, the halves after round `j - 1` and their weight.
                let mut srcs: Vec<(&[BinExt], &[BinExt], BinExt)> = Vec::with_capacity(active.len());
                for (t, tree) in trees.iter_mut().enumerate() {
                    if depths[t] <= l {
                        continue;
                    }
                    let (lo, hi) = tree.split_at_mut(cur(t) + 1);
                    let (level, prev) = (&mut lo[cur(t)], &mut hi[0]);
                    let (src, dst): (&[BinExt], &mut [BinExt]) = if buf(j) == 1 { (level, prev) } else { (prev, level) };
                    let (sa, rest) = src.split_at(2 << (d - j));
                    srcs.push((sa, &rest[..2 << (d - j)], pows[t]));
                    let (da, rest) = dst.split_at_mut(1 << (d - j));
                    let (mut da, mut db) = (da, &mut rest[..1 << (d - j)]);
                    for (task, &(p0, p1)) in tasks.iter_mut().zip(&ranges) {
                        let (a, ra) = core::mem::take(&mut da).split_at_mut(2 * (p1 - p0));
                        let (b, rb) = core::mem::take(&mut db).split_at_mut(2 * (p1 - p0));
                        (da, db) = (ra, rb);
                        task.halves.push((a, b));
                    }
                }
                par::for_each_chunk_mut(&mut tasks, 1, |_, part| {
                    for task in part {
                        let len = task.w.len();
                        let mut terms = [BinExt::ZERO; 3];
                        for s0 in (0..len).step_by(GRAIN) {
                            let s1 = (s0 + GRAIN).min(len);
                            let (g0, g1) = (task.p0 + s0, task.p0 + s1);
                            for (s, slot) in task.w[s0..s1].iter_mut().enumerate() {
                                *slot = w_src[2 * (g0 + s)] ^ w_src[2 * (g0 + s) + 1];
                            }
                            let w = &task.w[s0..s1];
                            for ((a, b), &(sa, sb, p)) in task.halves.iter_mut().zip(&srcs) {
                                let (a, b) = (&mut a[2 * s0..2 * s1], &mut b[2 * s0..2 * s1]);
                                fold_slice(&sa[4 * g0..4 * g1], r, a);
                                fold_slice(&sb[4 * g0..4 * g1], r, b);
                                terms = add3(terms, scale3(p, round_terms(w, a, b, with_one)));
                            }
                        }
                        task.terms = terms;
                    }
                });
                tasks.iter().fold([BinExt::ZERO; 3], |acc, task| add3(acc, task.terms))
            };
            let one_rho = BinExt::ONE ^ point[j];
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
                for &t in &active {
                    if at_leaves(t) {
                        let len = 2 << (d - n);
                        leaf_columns[t] = trees[t][cur(t) + buf(n)][..len].to_vec();
                    }
                }
            }
        }
        // The children: the halves after the last round folded with its challenge.
        let mut children = Vec::with_capacity(2 * active.len());
        for &t in &active {
            let (c0, c1) = if d == 0 {
                (trees[t][cur(t)][0], trees[t][cur(t)][1])
            } else {
                let (x, r) = (&trees[t][cur(t) + buf(d - 1)], y_star[d - 1]);
                (x[0] ^ (r * (x[0] ^ x[1])), x[2] ^ (r * (x[2] ^ x[3])))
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

/// The leaf-slot coordinates of a tree's leaf point, from the lowest bit of the slot: what
/// follows the `n` coordinates of the roots' point.
fn slot_point(leaf_point: &[BinExt], n: usize) -> Vec<BinExt> {
    leaf_point[n..].iter().rev().copied().collect()
}

/// The verifier of [`prove_batch`] in the mode of `a`, for trees of `depths` levels: one product
/// of two sent values per tree and layer. Each tree's leaf point and claim.
#[allow(clippy::too_many_arguments)]
fn verify_batch<A: Algebra>(
    a: &mut A,
    depths: &[usize],
    mut point: Vec<BinExt>,
    mut claims: Vec<A::V>,
    proof: &BatchGkrProof,
    round_label: &[u8],
    children_label: &[u8],
    t: &mut BinTranscript,
) -> Option<Vec<(Vec<BinExt>, A::V)>> {
    let depth = depths.iter().copied().max().unwrap_or(0);
    if proof.layers.len() != depth || claims.len() != depths.len() || depths.contains(&0) {
        return None;
    }
    let mut leaves: Vec<Option<(Vec<BinExt>, A::V)>> = vec![None; depths.len()];
    for (l, layer) in proof.layers.iter().enumerate() {
        let active: Vec<usize> = (0..depths.len()).filter(|&i| depths[i] > l).collect();
        if layer.rounds.len() != point.len() || layer.children.len() != active.len() {
            return None;
        }
        let beta = t.challenge_ext();
        let pows = powers(beta, depths.len());
        let mut claim = active.iter().fold(A::V::from(BinExt::ZERO), |acc, &i| acc + claims[i].clone() * pows[i]);
        let mut y_star = Vec::with_capacity(point.len());
        for msg in &layer.rounds {
            let m = a.recv(t, round_label, msg);
            let r = t.challenge_ext();
            claim = cubic_step(claim, &m, r);
            y_star.push(r);
        }
        let flat: Vec<BinExt> = layer.children.iter().flatten().copied().collect();
        let ch = a.recv(t, children_label, &flat);
        let e = eq_eval(&point, &y_star);
        let mut check = claim;
        for (i, &tr) in active.iter().enumerate() {
            check = check + a.mul(ch[2 * i].clone(), ch[2 * i + 1].clone()) * (pows[tr] * e);
        }
        if !a.zero(check) {
            return None;
        }
        let lambda = t.challenge_ext();
        point = y_star;
        point.push(lambda);
        for (i, &tr) in active.iter().enumerate() {
            claims[tr] = ch[2 * i].clone() + (ch[2 * i].clone() + ch[2 * i + 1].clone()) * lambda;
            if depths[tr] == l + 1 {
                leaves[tr] = Some((point.clone(), claims[tr].clone()));
            }
        }
    }
    leaves.into_iter().collect()
}

/// The next claim of a cubic round sent as `[c0, c2, c3]`: `c1 = claim + c2 + c3`.
fn cubic_step<V: hidden::Val>(claim: V, m: &[V], r: BinExt) -> V {
    let (r2, r3) = (r * r, r * r * r);
    m[0].clone() + claim * r + m[1].clone() * (r ^ r2) + m[2].clone() * (r ^ r3)
}

/// A degree-2 sum-check of `sum_y w[y] m[y]`, rounds sent as `[c0, c2]`
/// ([`hidden::verify_quad_rounds`]): the rounds, the point and `m~(point)`.
fn prove_quad(mut w: Vec<BinExt>, mut m: Vec<BinExt>, label: &[u8], tx: &mut Tx<'_>) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let vars = w.len().trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        rounds.push(tx.send_pair(label, c02_par(&w, &m)));
        let r = tx.draw_challenge();
        point.push(r);
        w = fold_par(&w, r);
        m = fold_par(&m, r);
    }
    (rounds, point, m[0])
}

// ------------------------------------------------------------------------------------------------
// The Frobenius sum-check
// ------------------------------------------------------------------------------------------------

impl IntMulCo {
    /// Prove `sum_x sum_c W_c(x) (1 + b_c(x) (Abar_k(c)(x) + 1))` over every column `c`, with
    /// `W_c(x) = eq(gamma, c) eq(r1_g, x)^(2^twist_c)` for the column's group `g` and `k(c)` its
    /// product, rounds sent as cubics `[c0, c2, c3]`. `bw[k]` are the words of `b_k`, `eq_r1[g]`
    /// the table of group `g`'s `r1` and `abar[k]` the roots of product `k`'s base tree. Returns
    /// the rounds, the point `r2` and `Abar_k~(r2)` for every product.
    fn prove_twist(
        &self,
        bw: &[&[Vec<u64>]],
        eq_r1: &[Vec<BinExt>],
        eq_gamma: &[BinExt],
        abar: &[Vec<BinExt>],
        tx: &mut Tx<'_>,
    ) -> (Vec<[BinExt; 3]>, Vec<BinExt>, Vec<BinExt>) {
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
        let w = par::fill_vec_aligned(lb << n, BinExt::ZERO, lb * ROW_BLOCK, 1, |off, chunk| {
            let mut e = [BinExt::ZERO; ROW_BLOCK];
            let mut tmp = [BinExt::ZERO; ROW_BLOCK];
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
        let mut w = w;
        let mut u = par::map_range(1usize << n, 64, |x| w[x * lb..(x + 1) * lb].iter().fold(BinExt::ZERO, |acc, &v| acc ^ v));
        let mut ab: Vec<Vec<BinExt>> = abar.to_vec();
        // The bit columns after the first round, `bf[x lb + c]`.
        let mut bf: Vec<BinExt> = Vec::new();
        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);
        let grain = (GRAIN / lb).max(4);
        for round in 0..n {
            let pairs = u.len() / 2;
            let msg = par::fold_range(
                pairs,
                grain,
                || [BinExt::ZERO; 3],
                |acc, p| {
                    let (w0, w1) = (&w[2 * p * lb..(2 * p + 1) * lb], &w[(2 * p + 1) * lb..(2 * p + 2) * lb]);
                    let (mut c0, mut c2, mut c3) = (u[2 * p], BinExt::ZERO, BinExt::ZERO);
                    for (k, &(lo, bits)) in spans.iter().enumerate() {
                        let hi = lo + bits;
                        // `G(X) = sum_c W_c(X) b_c(X) = g0 + g1 X + g2 X^2` over the product's
                        // columns on this pair of rows.
                        let (g0, g_one, g2) = if round == 0 {
                            let (mut g0, mut g_one, mut g2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                            for i in 0..bits {
                                let (b0, b1) = (bw[k][i / 64][2 * p], bw[k][i / 64][2 * p + 1]);
                                g0 ^= masked(bit_mask(b0, i % 64), w0[lo + i]);
                                g_one ^= masked(bit_mask(b1, i % 64), w1[lo + i]);
                                g2 ^= masked(bit_mask(b0 ^ b1, i % 64), w0[lo + i] ^ w1[lo + i]);
                            }
                            (g0, g_one, g2)
                        } else {
                            let (b0, b1) = (&bf[2 * p * lb + lo..2 * p * lb + hi], &bf[(2 * p + 1) * lb + lo..(2 * p + 1) * lb + hi]);
                            let [g0, g2] = pair_dot_diff(&w0[lo..hi], &w1[lo..hi], b0, b1);
                            (g0, dot(&w1[lo..hi], b1), g2)
                        };
                        let g1 = g_one ^ g0 ^ g2;
                        // `(a0 + da X)` is `Abar_k(X) + 1`.
                        let (a0, da) = (ab[k][2 * p] ^ BinExt::ONE, ab[k][2 * p] ^ ab[k][2 * p + 1]);
                        c0 ^= a0 * g0;
                        c2 ^= (a0 * g2) ^ (da * g1);
                        c3 ^= da * g2;
                    }
                    [acc[0] ^ c0, acc[1] ^ c2, acc[2] ^ c3]
                },
                |p, q| [p[0] ^ q[0], p[1] ^ q[1], p[2] ^ q[2]],
            );
            let sent = tx.send(LABEL_TWIST, &msg);
            let r = tx.draw_challenge();
            rounds.push([sent[0], sent[1], sent[2]]);
            point.push(r);

            let fold_rows = |src: &[BinExt]| {
                par::fill_vec_aligned(pairs * lb, BinExt::ZERO, lb, 8, |off, chunk| {
                    for (q, row) in chunk.chunks_exact_mut(lb).enumerate() {
                        let p = off / lb + q;
                        fold_pair_slice(&src[2 * p * lb..(2 * p + 1) * lb], &src[(2 * p + 1) * lb..(2 * p + 2) * lb], r, row);
                    }
                })
            };
            bf = if round == 0 {
                // `b0 + r (b0 + b1)` for the four values of `(b0, b1)`.
                let sel = [BinExt::ZERO, BinExt::ONE ^ r, r, BinExt::ONE];
                par::fill_vec_aligned(pairs * lb, BinExt::ZERO, lb, 8, |off, chunk| {
                    for (q, row) in chunk.chunks_exact_mut(lb).enumerate() {
                        let p = off / lb + q;
                        for (slot, col) in row.iter_mut().zip(cols) {
                            let word = &bw[col.prod][col.bit / 64];
                            let (b0, b1) = (word[2 * p] >> (col.bit % 64), word[2 * p + 1] >> (col.bit % 64));
                            *slot = sel[((b0 & 1) | ((b1 & 1) << 1)) as usize];
                        }
                    }
                })
            } else {
                fold_rows(&bf)
            };
            w = fold_rows(&w);
            u = fold_par(&u, r);
            for a in &mut ab {
                *a = fold_par(a, r);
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
pub struct IntMulProof {
    /// Per group, `y0 = V~(r0) = C~(r0)`.
    pub roots: Vec<BinExt>,
    /// The variable-base and linear trees of every group, batched from `r0`.
    pub trees: BatchGkrProof,
    /// `sHat_c = LV~(c, r1) + q_c` for every column `c` of every group: public, masked by the
    /// mask segment.
    pub columns: Vec<BinExt>,
    /// `sum_c eq(gamma, c) q_c^(2^twist_c)`.
    pub twist_mask: BinExt,
    /// The Frobenius sum-check's rounds `[c0, c2, c3]`.
    pub twist: Vec<[BinExt; 3]>,
    /// `Abar_k~(r2)` for every product `k`.
    pub base_evals: Vec<BinExt>,
    /// `B_k = sum_i W_(k,i)(r2) b_k~(i, r2)` for every product `k`.
    pub b_sums: Vec<BinExt>,
    /// The base trees of every product, batched from `r2`.
    pub base_trees: BatchGkrProof,
    /// The bit batching's rounds `[c0, c2]` over the six bit variables.
    pub bit_rounds: Vec<[BinExt; 2]>,
    /// The mask words' part of the bit batching's reduced claim.
    pub mask_part: BinExt,
    /// The segment gather's rounds `[c0, c2]`.
    pub gather: Vec<[BinExt; 2]>,
    /// The word segment's evaluation.
    pub seg_val: BinExt,
    /// The mask gather's rounds `[c0, c2]`.
    pub mask_gather: Vec<[BinExt; 2]>,
    /// The mask segment's evaluation.
    pub mask_val: BinExt,
}

/// The sent fields of a batched tree reduction, if its layers' rounds grow by one each and every
/// layer has children.
fn batch_fields(p: &BatchGkrProof) -> Option<usize> {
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

fn batch_values(p: &BatchGkrProof) -> impl Iterator<Item = BinExt> + '_ {
    p.layers.iter().flat_map(|l| l.rounds.iter().flatten().chain(l.children.iter().flatten()).copied())
}

fn write_batch(w: &mut Writer, p: &BatchGkrProof) {
    w.count(p.layers.len());
    for layer in &p.layers {
        write_rounds(w, &layer.rounds);
        write_rounds(w, &layer.children);
    }
}

fn read_batch(r: &mut Reader<'_>) -> Option<BatchGkrProof> {
    // Every layer has at least one pair of children, which bounds the count before anything is
    // allocated.
    let n_layers = r.count_within(usize::MAX, 2 * BIN_EXT_BYTES)?;
    let mut layers = Vec::with_capacity(n_layers);
    for _ in 0..n_layers {
        let rounds = read_rounds(r)?;
        let children = read_rounds(r)?;
        layers.push(BatchLayer { rounds, children });
    }
    Some(BatchGkrProof { layers })
}

fn write_list(w: &mut Writer, v: &[BinExt]) {
    w.count(v.len());
    w.exts(v);
}

fn read_list(r: &mut Reader<'_>) -> Option<Vec<BinExt>> {
    let n = r.count_within(usize::MAX, BIN_EXT_BYTES)?;
    r.exts(n)
}

fn write_rounds<const K: usize>(w: &mut Writer, v: &[[BinExt; K]]) {
    w.count(v.len());
    for r in v {
        w.exts(r);
    }
}

fn read_rounds<const K: usize>(r: &mut Reader<'_>) -> Option<Vec<[BinExt; K]>> {
    let n = r.count_within(usize::MAX, K * BIN_EXT_BYTES)?;
    let elems = r.exts(n.checked_mul(K)?)?;
    Some(elems.chunks_exact(K).map(|c| core::array::from_fn(|i| c[i])).collect())
}

impl IntMulProof {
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
    pub fn padded_values(&self) -> Vec<BinExt> {
        self.roots
            .iter()
            .copied()
            .chain(batch_values(&self.trees))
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
        let pairs = |p: &BatchGkrProof| p.layers.iter().map(|l| l.children.len()).sum::<usize>();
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
        let twist_mask = r.ext()?;
        let twist = read_rounds(&mut r)?;
        let base_evals = read_list(&mut r)?;
        let b_sums = read_list(&mut r)?;
        let base_trees = read_batch(&mut r)?;
        let bit_rounds = read_rounds(&mut r)?;
        let mask_part = r.ext()?;
        let gather = read_rounds(&mut r)?;
        let seg_val = r.ext()?;
        let mask_gather = read_rounds(&mut r)?;
        let mask_val = r.ext()?;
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

impl Coprocessor for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        let n = self.log_n;
        let (m, mm) = (layout.segment(self.seg).vars - 6, layout.segment(self.mask).vars - 6);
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

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(IntMulProof, Vec<Claim>), IntMulError> {
        tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let seg_words = table.segment(self.seg);
        let mask_words = table.segment(self.mask);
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

        // The trees.
        let span = crate::slab::Span::now();
        let mut roots_trees: Vec<Vec<Vec<BinExt>>> = Vec::with_capacity(2 * gg);
        let mut v_roots = Vec::with_capacity(gg);
        let mut base_trees: Vec<Vec<Vec<BinExt>>> = Vec::with_capacity(kk);
        let mut abar: Vec<Vec<BinExt>> = Vec::with_capacity(kk);
        for grp in &self.groups {
            let r0 = grp.run0;
            let base_consts = grp.base_consts();
            for (p, pp) in grp.plan.prods.iter().enumerate() {
                let aw = &opnd[r0 + 2 * p];
                let a_cols: Vec<FixedCol<'_>> = (0..pp.a.bits)
                    .map(|s| FixedCol { col: leaf_slot(s, pp.ka), word: &aw[s / 64], bit: s % 64, constant: base_consts[p][s] })
                    .collect();
                let (levels, root) = build_tree(fixed_leaves(rows, pp.ka, &a_cols), pp.ka);
                base_trees.push(levels);
                abar.push(root);
            }
            let lin_consts = grp.lin_consts();
            let kc = grp.plan.kc;
            let lin0 = r0 + 2 * grp.plan.prods.len();
            let c_cols: Vec<FixedCol<'_>> = grp
                .plan
                .lins
                .iter()
                .enumerate()
                .flat_map(|(j, l)| {
                    let cw = &opnd[lin0 + j];
                    let consts = &lin_consts[j];
                    (0..l.run.bits).map(move |s| FixedCol { col: leaf_slot(l.leaf + s, kc), word: &cw[s / 64], bit: s % 64, constant: consts[s] })
                })
                .collect();
            let (mut c_levels, c_root) = build_tree(fixed_leaves(rows, kc, &c_cols), kc);
            c_levels.push(c_root);
            let bases: Vec<Vec<BinExt>> = grp
                .plan
                .prods
                .iter()
                .zip(&grp.shape.prods)
                .enumerate()
                .map(|(p, (pp, sh))| base_powers(&opnd[r0 + 2 * p], pp.a.bits, pow_weight(&sh.weight), rows))
                .collect();
            let bw: Vec<&[Vec<u64>]> = (0..grp.plan.prods.len()).map(|p| opnd[r0 + 2 * p + 1].as_slice()).collect();
            let (v_levels, v_root) = build_tree(grp.var_leaves(&bw, bases, n), grp.plan.kb);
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
        let y0: Vec<BinExt> = v_roots.iter().map(|v| dot_par(&eq_r0, v)).collect();
        drop(eq_r0);
        for (g, v_root) in v_roots.into_iter().enumerate() {
            roots_trees[2 * g].push(v_root);
        }
        let roots = tx.send(LABEL_ROOT, &y0);

        // 2. The variable-base and linear trees of every group, batched.
        let span = crate::slab::Span::now();
        let claims0: Vec<BinExt> = y0.iter().flat_map(|&y| [y, y]).collect();
        let (trees, leaves0) = prove_batch(&mut roots_trees, r0, &claims0, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, tx);
        drop(roots_trees);
        let eq_r1: Vec<Vec<BinExt>> = (0..gg).map(|g| eq_table(&leaves0[2 * g].point[..n])).collect();
        let mut q = Vec::with_capacity(lb);
        let mut s_hat = Vec::with_capacity(lb);
        for (g, grp) in self.groups.iter().enumerate() {
            let cols = &leaves0[2 * g].columns;
            for i in 0..grp.plan.lb {
                let c = grp.col0 + i;
                let qc = read_ext(&mask_words[MASK_COL_WORDS * c..]);
                q.push(qc);
                s_hat.push(cols[leaf_slot(i, grp.plan.kb)] ^ qc);
            }
        }
        let columns = tx.send_public(LABEL_COLUMNS, &s_hat);
        crate::slab::trace("intmul trees from the root", span, format_args!(""));

        // 3. Frobenius step.
        let span = crate::slab::Span::now();
        let gamma = tx.draw_challenges(self.kb);
        let eq_gamma = eq_table(&gamma);
        let q_gamma =
            self.cols.iter().zip(&q).zip(&eq_gamma).fold(BinExt::ZERO, |acc, ((col, &q), &e)| acc ^ (e * frobenius(q, col.twist)));
        let twist_mask = tx.send(LABEL_TWIST_MASK, &[q_gamma])[0];
        let bw_all: Vec<&[Vec<u64>]> = (0..kk).map(b_of).collect();
        let (twist, r2, abar_r2) = self.prove_twist(&bw_all, &eq_r1, &eq_gamma, &abar, tx);
        drop(eq_r1);
        for (tree, root) in base_trees.iter_mut().zip(abar) {
            tree.push(root);
        }
        let eq_r2 = eq_table(&r2);
        let r1: Vec<&[BinExt]> = (0..gg).map(|g| &leaves0[2 * g].point[..n]).collect();
        let w_cols = self.twist_weights(&r1, &r2, &eq_gamma);
        let b_evals: Vec<Vec<BinExt>> =
            self.prods.iter().enumerate().map(|(k, &(g, _))| column_evals(bw_all[k], &eq_r2, self.groups[g].count)).collect();
        let b_sums: Vec<BinExt> = self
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
        let (base_proof, leaves1) = prove_batch(&mut base_trees, r2.clone(), &abar_r2, LABEL_BASE_ROUND, LABEL_BASE_CHILDREN, tx);
        drop(base_trees);
        // The row points of the runs ([`Self::runs`]): `r2`, each product's `r3`, each group's `r4`.
        let points: Vec<Vec<BinExt>> = core::iter::once(r2.clone())
            .chain(leaves1.iter().map(|leaf| leaf.point[..n].to_vec()))
            .chain((0..gg).map(|g| leaves0[2 * g + 1].point[..n].to_vec()))
            .collect();
        let eqs: Vec<Vec<BinExt>> = core::iter::once(eq_r2).chain(points[1..].iter().map(|p| eq_table(p))).collect();
        // Every run's per-bit evaluations at its row point; the `b` runs' are those of step 3.
        let mut b_evals = b_evals.into_iter();
        let evals: Vec<Vec<BinExt>> = runs
            .iter()
            .zip(&opnd)
            .map(|(&(g, _, pt), words)| {
                if pt == 0 { b_evals.next().expect("one per product") } else { column_evals(words, &eqs[pt], self.groups[g].count) }
            })
            .collect();
        drop(opnd);
        crate::slab::trace("intmul base trees", span, format_args!(""));

        // 5. Bit batching over the six bit variables, the mask's columns as runs with no rows.
        let span = crate::slab::Span::now();
        let eta = tx.draw_challenge();
        let eta_pows = powers(eta, 2 * kk + 2 * gg + 1);
        let eq_rho_a: Vec<Vec<BinExt>> = leaves1.iter().map(|leaf| eq_table(&slot_point(&leaf.point, n))).collect();
        let eq_rho_c: Vec<Vec<BinExt>> = (0..gg).map(|g| eq_table(&slot_point(&leaves0[2 * g + 1].point, n))).collect();
        let eq_rho_v: Vec<Vec<BinExt>> = (0..gg).map(|g| eq_table(&slot_point(&leaves0[2 * g].point, n))).collect();
        let scalars = self.mask_scalars(&eq_rho_v, &eq_gamma, &eta_pows);
        let mut wv: Vec<BinExt> = self.run_coefs(&eq_rho_a, &eq_rho_c, &w_cols, &eta_pows).concat();
        let run_words = wv.len() / 64;
        let mut ev: Vec<BinExt> = evals.concat();
        drop(evals);
        let mut bit_rounds = Vec::with_capacity(BIT_VARS);
        let mut theta = Vec::with_capacity(BIT_VARS);
        // The first round. Bit `t` of column `c`'s mask has coefficient
        // `A_c basis(t) + C_c basis(t)^(2^twist_c)` and its value is a bit, so the mask's part of
        // `sum w0 e0` is `A_c E + C_c E^(2^twist)` for `E` the mask's even bits, and of
        // `sum (w0 + w1)(e0 + e1)` the same of `D`, both bits of every pair whose bits differ.
        let [mut c0, mut c2] = c02_par(&wv, &ev);
        let even = 0x5555_5555_5555_5555u64;
        let mask_terms = par::map_range(lb, 16, |c| {
            let q = &mask_words[MASK_COL_WORDS * c..][..MASK_COL_WORDS];
            let e = BinExt(core::array::from_fn(|l| GF2_64(q[l] & even)));
            let d = BinExt(core::array::from_fn(|l| {
                let x = (q[l] ^ (q[l] >> 1)) & even;
                GF2_64(x | (x << 1))
            }));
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
        let frob = basis_frobenius();
        let half = ORDER_BITS / 2;
        let mut folded = vec![Vec::new(); ORDER_BITS];
        for col in &self.cols {
            let j = col.twist % ORDER_BITS;
            if folded[j].is_empty() {
                let row = &frob[ORDER_BITS * j..][..ORDER_BITS];
                folded[j] = (0..half).map(|i| row[2 * i] ^ (r * (row[2 * i] ^ row[2 * i + 1]))).collect();
            }
        }
        if folded[0].is_empty() {
            folded[0] = (0..half).map(|i| frob[2 * i] ^ (r * (frob[2 * i] ^ frob[2 * i + 1]))).collect();
        }
        let mut mask_w = vec![BinExt::ZERO; half * lb];
        par::for_each_aligned_chunk_mut(&mut mask_w, half, 1, |off, chunk| {
            for (q, row) in chunk.chunks_exact_mut(half).enumerate() {
                let c = off / half + q;
                let (a, g) = scalars[c];
                let (base, conj) = (&folded[0], &folded[self.cols[c].twist % ORDER_BITS]);
                for (i, slot) in row.iter_mut().enumerate() {
                    *slot = (a * base[i]) ^ (g * conj[i]);
                }
            }
        });
        let fold_bit = [BinExt::ZERO, BinExt::ONE ^ r, r, BinExt::ONE];
        let mask_e = &mask_words[..MASK_COL_WORDS * lb];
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
        let eq_theta: [BinExt; 64] = eq_table(&theta).try_into().expect("64 bit weights");
        let bit_map = WordBitMap::new(&eq_theta);
        let mut omega_m = vec![BinExt::ZERO; mask_words.len()];
        omega_m[..wb_mask.len()].copy_from_slice(wb_mask);
        let mask_vals = par::map_range(mask_words.len(), 1 << 10, |w| bit_map.eval(mask_words[w]));
        let f_mask = dot_par(&omega_m, &mask_vals);
        let mask_part = tx.send(LABEL_MASK_PART, &[f_mask])[0];
        let word_vals = par::map_range(seg_words.len(), 1 << 10, |w| bit_map.eval(seg_words[w]));
        let omega = self.gather_weights(&eqs, wb_runs, seg_words.len());
        let (gather, rho_w, seg_eval) = prove_quad(omega, word_vals, LABEL_GATHER, tx);
        let seg_point: Vec<BinExt> = theta.iter().chain(&rho_w).copied().collect();
        debug_assert_eq!(seg_eval, mle_eval_bits(seg_words, &seg_point));
        let seg_val = tx.send(LABEL_GATHER_VAL, &[seg_eval])[0];
        let (mask_gather, rho_m, mask_eval) = prove_quad(omega_m, mask_vals, LABEL_MASK, tx);
        let mask_point: Vec<BinExt> = theta.iter().chain(&rho_m).copied().collect();
        debug_assert_eq!(mask_eval, mle_eval_bits(mask_words, &mask_point));
        let mask_val = tx.send(LABEL_MASK_VAL, &[mask_eval])[0];
        crate::slab::trace("intmul bits and gathers", span, format_args!("2^{} words, {} mask words", rho_w.len(), MASK_COL_WORDS * lb));

        let claims = vec![(table.layout.lift(self.seg, &seg_point), seg_eval), (table.layout.lift(self.mask, &mask_point), mask_eval)];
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

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &IntMulProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, IntMulError> {
        self.bind(layout, &mut PublicHeader::new(t))?;
        let n = self.log_n;
        let (m, mm) = (layout.segment(self.seg).vars - 6, layout.segment(self.mask).vars - 6);
        let (kk, gg, lb) = (self.prods.len(), self.groups.len(), self.cols.len());
        let (d0, d1) = self.depths();
        if proof.roots.len() != gg
            || proof.columns.len() != lb
            || proof.twist.len() != n
            || proof.base_evals.len() != kk
            || proof.b_sums.len() != kk
            || proof.bit_rounds.len() != BIT_VARS
            || proof.gather.len() != m
            || proof.mask_gather.len() != mm
        {
            return Err(IntMulError::ProofShape);
        }
        let one = || A::V::from(BinExt::ONE);

        // 1. Root.
        let r0 = t.challenge_exts(n);
        let y0 = a.recv(t, LABEL_ROOT, &proof.roots);

        // 2. The variable-base and linear trees, batched; every group's columns interpolate to its
        // variable-base leaf claim up to the masks:
        // `s_v + 1 + sum_i eq(rho_v, i) (sHat_c + 1) = sum_i eq(rho_v, i) q_c` (claim `A_g`).
        let claims0: Vec<A::V> = y0.iter().flat_map(|y| [y.clone(), y.clone()]).collect();
        let leaves0 = verify_batch(a, &d0, r0, claims0, &proof.trees, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, t)
            .ok_or(IntMulError::RootTrees)?;
        t.absorb_ext(LABEL_COLUMNS, &proof.columns);
        let eq_rho_v: Vec<Vec<BinExt>> = (0..gg).map(|g| eq_table(&slot_point(&leaves0[2 * g].0, n))).collect();
        let interp: Vec<A::V> = self
            .groups
            .iter()
            .enumerate()
            .map(|(g, grp)| {
                let public = (0..grp.plan.lb)
                    .fold(BinExt::ONE, |acc, i| acc ^ (eq_rho_v[g][i] * (proof.columns[grp.col0 + i] ^ BinExt::ONE)));
                leaves0[2 * g].1.clone() + A::V::from(public)
            })
            .collect();

        // 3. Frobenius step.
        let gamma = t.challenge_exts(self.kb);
        let eq_gamma = eq_table(&gamma);
        let q_gamma = a.recv(t, LABEL_TWIST_MASK, &[proof.twist_mask]).pop().expect("one value");
        let twist_public = self
            .cols
            .iter()
            .enumerate()
            .fold(BinExt::ZERO, |acc, (c, col)| acc ^ (eq_gamma[c] * frobenius(proof.columns[c], col.twist)));
        let mut claim = q_gamma.clone() + A::V::from(twist_public);
        let mut r2 = Vec::with_capacity(n);
        for msg in &proof.twist {
            let msg = a.recv(t, LABEL_TWIST, msg);
            let r = t.challenge_ext();
            claim = cubic_step(claim, &msg, r);
            r2.push(r);
        }
        let mut finals = proof.base_evals.clone();
        finals.extend_from_slice(&proof.b_sums);
        let finals = a.recv(t, LABEL_TWIST_FINALS, &finals);
        let (base_evals, b_sums) = finals.split_at(kk);
        // `claim = sum_c W_c(r2) + sum_k (Abar_k~(r2) + 1) B_k`.
        let r1: Vec<&[BinExt]> = (0..gg).map(|g| &leaves0[2 * g].0[..n]).collect();
        let w_cols = self.twist_weights(&r1, &r2, &eq_gamma);
        let weight_sum = w_cols.iter().fold(BinExt::ZERO, |acc, &w| acc ^ w);
        let mut twist_check = claim + A::V::from(weight_sum);
        for (b_sum, base) in b_sums.iter().zip(base_evals) {
            twist_check = twist_check + a.mul(b_sum.clone(), base.clone() + one());
        }
        if !a.zero(twist_check) {
            return Err(IntMulError::Twist);
        }

        // 4. The base trees, batched. Every leaf claim plus one is linear in its run's bits.
        let leaves1 = verify_batch(a, &d1, r2.clone(), base_evals.to_vec(), &proof.base_trees, LABEL_BASE_ROUND, LABEL_BASE_CHILDREN, t)
            .ok_or(IntMulError::BaseTrees)?;

        // 5. Bit batching: the claims `L_A_k`, `L_C_g`, `B_k`, `A_g`, `C` by the powers of `eta`,
        // reduced over the six bit variables to the words of the runs and of the mask at `theta`.
        let eta = t.challenge_ext();
        let eta_pows = powers(eta, 2 * kk + 2 * gg + 1);
        let mut target = A::V::from(BinExt::ZERO);
        for (k, (_, s_a)) in leaves1.iter().enumerate() {
            target = target + (s_a.clone() + one()) * eta_pows[k];
        }
        for g in 0..gg {
            target = target + (leaves0[2 * g + 1].1.clone() + one()) * eta_pows[kk + g];
        }
        for (k, b_sum) in b_sums.iter().enumerate() {
            target = target + b_sum.clone() * eta_pows[kk + gg + k];
        }
        for (g, v) in interp.iter().enumerate() {
            target = target + v.clone() * eta_pows[2 * kk + gg + g];
        }
        target = target + q_gamma * eta_pows[2 * kk + 2 * gg];
        let (theta, f_bits) =
            hidden::verify_quad_rounds(a, t, LABEL_BITS, target, &proof.bit_rounds, BIT_VARS).ok_or(IntMulError::ProofShape)?;
        let eq_rho_a: Vec<Vec<BinExt>> = leaves1.iter().map(|(p, _)| eq_table(&slot_point(p, n))).collect();
        let eq_rho_c: Vec<Vec<BinExt>> = (0..gg).map(|g| eq_table(&slot_point(&leaves0[2 * g + 1].0, n))).collect();
        let eq_theta = eq_table(&theta);
        let wb: Vec<BinExt> = self
            .run_coefs(&eq_rho_a, &eq_rho_c, &w_cols, &eta_pows)
            .iter()
            .flat_map(|c| c.chunks_exact(64).map(|w| dot(w, &eq_theta)))
            .collect();
        let scalars = self.mask_scalars(&eq_rho_v, &eq_gamma, &eta_pows);
        let wb_mask = self.mask_word_weights(&eq_theta, &scalars);

        // 6. Gathers.
        let f_mask = a.recv(t, LABEL_MASK_PART, &[proof.mask_part]).pop().expect("one value");
        let (rho_w, f_gather) = hidden::verify_quad_rounds(a, t, LABEL_GATHER, f_bits + f_mask.clone(), &proof.gather, m)
            .ok_or(IntMulError::ProofShape)?;
        let seg_val = a.recv(t, LABEL_GATHER_VAL, &[proof.seg_val]).pop().expect("one value");
        let points: Vec<Vec<BinExt>> = core::iter::once(r2)
            .chain(leaves1.iter().map(|(p, _)| p[..n].to_vec()))
            .chain((0..gg).map(|g| leaves0[2 * g + 1].0[..n].to_vec()))
            .collect();
        let omega_at = self.gather_weight_at(&points, &wb, &rho_w);
        if !a.zero(f_gather + seg_val.clone() * omega_at) {
            return Err(IntMulError::Gather);
        }
        let (rho_m, f_mask_end) =
            hidden::verify_quad_rounds(a, t, LABEL_MASK, f_mask, &proof.mask_gather, mm).ok_or(IntMulError::ProofShape)?;
        let mask_val = a.recv(t, LABEL_MASK_VAL, &[proof.mask_val]).pop().expect("one value");
        let omega_m_at = dot(&wb_mask, &eq_table(&rho_m)[..wb_mask.len()]);
        if !a.zero(f_mask_end + mask_val.clone() * omega_m_at) {
            return Err(IntMulError::Mask);
        }

        let seg_point: Vec<BinExt> = theta.iter().chain(&rho_w).copied().collect();
        let mask_point: Vec<BinExt> = theta.iter().chain(&rho_m).copied().collect();
        Ok(vec![(layout.lift(self.seg, &seg_point), seg_val), (layout.lift(self.mask, &mask_point), mask_val)])
    }
}

impl CoProver for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(IntMulProof, Vec<Claim>), IntMulError> {
        #[cfg(debug_assertions)]
        let mut replay = t.clone();
        let (proof, claims) = self.prove_in(table, rng, &mut Tx::plain(t))?;
        #[cfg(debug_assertions)]
        self.verify_in(table.layout, &proof, &mut Plain, &mut replay)?;
        Ok((proof, claims))
    }
}

impl CoVerifier for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn verify(&self, layout: &Layout, proof: &IntMulProof, t: &mut BinTranscript) -> Result<Vec<Claim>, IntMulError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    #[test]
    fn generator_has_order_2_320_minus_1() {
        assert!(verify_generator_order());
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
        let rw = shape.row_words();
        let word_vars = (rows * rw).next_power_of_two().trailing_zeros() as usize;
        let layout = Layout::new(&[("w", 6 + word_vars), ("mask", shape.mask_segment_vars())]).unwrap();
        let co = IntMulCo::new(&layout, "w", "mask", shape, (0..(rows * rw) as u32).collect()).unwrap();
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
        let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), BinTarget::Classical128, b"m", &mut t).unwrap();
        let proof = sp.run(co, &mut rng, &mut t).map_err(|e| format!("{e:?}"))?;
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        Ok((proof, opening))
    }

    fn verify_plain(layout: &Layout, co: &IntMulCo, proof: &IntMulProof, opening: &crate::slab::SlabOpening) -> Result<(), String> {
        let mut t = BinTranscript::new(b"test-intmul");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"m", &mut t).unwrap();
        sv.run(co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        sv.finish(opening, &mut t).map_err(|e| format!("{e:?}"))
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
        assert_eq!(IntMulCo::new(&layout, "w", "mask", MulShape::WORD, vec![0, 1, 2]), Err(IntMulError::Segment));
        assert_eq!(IntMulCo::new(&layout, "w", "mask", MulShape::WORD, vec![0, 1, 2, 4]), Err(IntMulError::Segment));
        assert_eq!(IntMulCo::new(&layout, "w", "mask", MulShape::WIDE, vec![0, 1, 2, 3]), Err(IntMulError::Segment));
        assert!(IntMulCo::new(&layout, "w", "mask", MulShape::WORD, vec![0, 1, 2, 3]).is_ok());
    }

    #[test]
    fn rows_of_every_shape_prove_and_verify_transparently() {
        for (shape, rows) in [(MulShape::WORD, 1), (MulShape::WORD, 5), (MulShape::WIDE, 4), (POLY1305_ROW, 3), (P25519_ROW, 6)] {
            let (layout, co, words) = instance(shape, rows, 0x21);
            let (proof, opening) = prove_plain(&layout, &co, &words).unwrap_or_else(|e| panic!("{shape:?} x {rows}: {e}"));
            let raw = proof.to_bytes();
            let dec = IntMulProof::from_bytes(&raw).expect("decodes");
            assert_eq!(dec, proof);
            assert_eq!(proof.byte_len(), raw.len());
            assert!(IntMulProof::from_bytes(&raw[..raw.len() - 1]).is_none());
            assert!(IntMulProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());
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

    #[test]
    fn residues_modulo_the_order() {
        let mut rng = XofRng::from_seed([9; 32]);
        let w: Weight = core::array::from_fn(|_| rng.next_u64());
        assert!(eq_order(&add_order(&w, &weight_neg(w)), &[0; 5]));
        assert!(eq_order(&mul_order(&weight_pow2(319), &weight_pow2(1)), &WEIGHT_ONE));
        assert!(eq_order(&mul_order(&weight_pow2(200), &weight_pow2(250)), &weight_pow2(130)));
        assert!(eq_order(&fold_order(&[u64::MAX; 5]), &[0; 5]));
        assert!(eq_order(&fold_order(&[0, 0, 0, 0, 0, 7]), &[7, 0, 0, 0, 0]));
        assert_eq!(pow_weight(&[u64::MAX; 5]), BinExt::ONE);
        assert_eq!(pow_weight(&weight_pow2(321)), g_pow2()[1]);
        // `g^(u v) = (g^u)^v` for a small `v`.
        let v = 0xB5u64;
        let mut by_squaring = BinExt::ONE;
        let gu = pow_weight(&w);
        for bit in (0..8).rev() {
            by_squaring = by_squaring.square();
            if (v >> bit) & 1 == 1 {
                by_squaring *= gu;
            }
        }
        assert_eq!(pow_weight(&mul_order(&w, &[v, 0, 0, 0, 0])), by_squaring);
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
        let rw = shape.row_words();
        let word_vars = (rows * rw).next_power_of_two().trailing_zeros() as usize;
        let layout = Layout::new(&[("w", 6 + word_vars), ("mask", shape.mask_segment_vars())]).unwrap();
        let co = IntMulCo::sum(&layout, "w", "mask", shape.clone(), (0..(rows * rw) as u32).collect()).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut words = vec![0u64; layout.words()];
        let base = layout.word_range(co.seg).start;
        for x in 0..rows {
            let row = fill(x, &mut rng);
            assert!(shape.holds(&row), "row {x} holds");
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
        SumShape {
            prods: vec![
                ProdShape { weight: WEIGHT_ONE, a_bits: 64, b_bits: 64 },
                ProdShape { weight: weight_pow2(64), a_bits: 64, b_bits: 64 },
            ],
            lins: vec![LinShape { weight: WEIGHT_ONE, bits: 194 }, LinShape { weight: weight_neg([19, 0, 0, 0, 0]), bits: 64 }],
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
        let prod = |k| ProdShape { weight: weight_pow2(k), a_bits: 64, b_bits: 64 };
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
            let dec = IntMulProof::from_bytes(&proof.to_bytes()).expect("decodes");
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
        // Two products per instance: `[a, b, lo, hi]` at offsets 1, 4, 6, 7 and at 0, 2, 3, 5,
        // the second of the low words.
        let template = vec![1u32, 4, 6, 7, 0, 2, 3, 5];
        let word_vars = (base as usize + 8 * count).next_power_of_two().trailing_zeros() as usize;
        let layout = Layout::new(&[("w", 6 + word_vars), ("mask", MulShape::WORD.mask_segment_vars())]).unwrap();
        let co = IntMulCo::strided(&layout, "w", "mask", MulShape::WORD.into(), template.clone(), base, 8, count).unwrap();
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
    fn strided_rows_prove_and_the_closed_form_gather_weight_is_the_sum_over_rows() {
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

            // The closed form against the explicit sum over rows, at random points.
            let mut rng = XofRng::from_seed([count as u8; 32]);
            let mut ext = || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
            let n = co.log_n;
            // The row points `r2`, the product's `r3` and the group's `r4`.
            let points: Vec<Vec<BinExt>> = (0..3).map(|_| (0..n).map(|_| ext()).collect()).collect();
            let wb: Vec<BinExt> = (0..co.groups[0].plan.row_words).map(|_| ext()).collect();
            let m = layout.segment(co.seg).vars - 6;
            let rho: Vec<BinExt> = (0..m).map(|_| ext()).collect();
            let eqs: Vec<Vec<BinExt>> = points.iter().map(|p| eq_table(p)).collect();
            let omega = co.gather_weights(&eqs, &wb, 1 << m);
            let explicit = dot_par(&omega, &eq_table(&rho));
            assert_eq!(co.gather_weight_at(&points, &wb, &rho), explicit, "{count} at {base}");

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
            let r = IntMulCo::strided(&layout, "w", "mask", shape.clone(), vec![t, 2, 3, 4], base, stride, count);
            assert_eq!(r, Err(IntMulError::Segment));
        }
    }

    /// Three groups in one coprocessor: two products of 64-bit words (5 rows), 72-bit runs (4
    /// rows) and strided 64-bit rows (2 template rows over 8 instances, 16 rows) in one segment,
    /// and a word inside a run of a row of each group.
    fn three_groups(seed: u8) -> (Layout, IntMulCo, Vec<u64>, [usize; 3]) {
        let (s1, s2, s3) = (two_products_shape(), partial_runs_shape(), SumShape::from(MulShape::WORD));
        let (r1, r2) = (5usize, 4usize);
        let (w1, w2) = (r1 * s1.row_words(), r2 * s2.row_words());
        // The strided block: 8 instances of 8-word slots at 128.
        let (base, stride, count) = (128u64, 8u64, 8usize);
        assert!(w1 + w2 <= base as usize);
        let layout = Layout::new(&[("w", 6 + 8), ("mask", mask_vars([&s1, &s2, &s3]))]).unwrap();
        let template = vec![1u32, 4, 6, 7, 0, 2, 3, 5];
        let parts = vec![
            IntMulPart::listed(s1.clone(), (0..w1 as u32).collect()).unwrap(),
            IntMulPart::listed(s2.clone(), (w1 as u32..(w1 + w2) as u32).collect()).unwrap(),
            IntMulPart::strided(s3, template, base, stride, count).unwrap(),
        ];
        let co = IntMulCo::batch(&layout, "w", "mask", parts).unwrap();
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
        assert_eq!(IntMulProof::from_bytes(&proof.to_bytes()).as_ref(), Some(&proof));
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

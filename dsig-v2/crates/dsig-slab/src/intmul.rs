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
//! generator. Per run it uses one mask segment with a 512-bit slot per bit of every `b`
//! ([`SumShape::mask_segment_vars`]).
//!
//! # Argument
//!
//! With `g` of order `2^320 - 1` ([`verify_generator_order`]) and `sel(z, v) = 1 + z (v + 1)`,
//! product trees over `2^n` rows `x`:
//!
//! * base forest, one tree per product `k`:
//!   `Abar_k[x] = prod_s sel(a_k[x, s], g^(weight_k 2^(s + b_bits_k - 1))) = g^(weight_k a_k 2^(b_bits_k - 1))`;
//! * variable base, its leaf columns `c = (k, i)` in the order of the products:
//!   `V[x] = prod_c sel(b_k[x, i], g^(weight_k a_k 2^i)) = g^(sum_k weight_k a_k b_k)`;
//! * linear, its leaves in the order of the runs:
//!   `C[x] = prod_j prod_s sel(c_j[x, s], g^(weight_j 2^s)) = g^(sum_j weight_j c_j)`.
//!
//! `V = C` on every row is the relation (Lean `Dsig.Spine.IntMulExponent.sumRow_sat_iff_roots`).
//! The reduction, after Binius64's (blueprint section 4.5), with the Frobenius step turned so
//! that it never squares a hidden value:
//!
//! 1. **Root.** At a random row point `r0` the prover sends `y0`, claimed to be both `V~(r0)` and
//!    `C~(r0)`.
//! 2. **Trees.** A binary-tree grand-product GKR ([`prove_tree`]) reduces a root claim to one
//!    claim on the tree's leaves: for the variable-base tree from `(r0, y0)` to `LV~(rho, r1)`.
//! 3. **Leaf columns.** The prover sends `sHat_c = LV~(c, r1) + q_c` for every column `c`, in the
//!    clear: `q_c` is slot `c` of the mask segment, committed with the table and used nowhere
//!    else in the clear, so `sHat_c` is uniform. That the columns interpolate to the tree's leaf
//!    claim is a linear claim on the mask.
//! 4. **Frobenius step.** `j = b_bits_k - 1 - i` squarings of column `(k, i)` are a sum over rows
//!    of `1 + b_k[x, i] (Abar_k[x] + 1)` with the row weights squared `j` times (Lean
//!    `twisted_leaf_column`). The verifier squares the public `sHat_c`; the squarings of `q_c`
//!    are a linear form in the mask bits (`masked_twist`), whose batched value the prover sends.
//!    One degree-3 sum-check over rows, batched over the columns by `eq(gamma, c)`, ends at
//!    `r2`; the prover sends `Abar_k~(r2)` and `B_k = sum_i W_(k,i)(r2) b_k~(i, r2)` for every
//!    product, and the check is `sum_c W_c(r2) + sum_k (Abar_k~(r2) + 1) B_k`.
//! 5. **Base forest and linear tree.** The roots `Abar_k~(r2)` (and one for the forest's
//!    padding trees), combined at a random tree point `mu`, are one claim on a forest of
//!    `2^kappa` trees, reduced by one tree GKR from `(r2, mu)`; the linear tree from
//!    `(r0, y0)`. Each leaf claim plus one is a public linear form in the bits of the runs at the
//!    tree's row point (`L_A` for the `a`, `L_C` for the linear runs), as `B_k` is in `b_k`.
//! 6. **Bits.** `L_A + eta L_C + sum_k eta^(2 + k) B_k` is a sum over the six variables `j` of a
//!    bit within its word of `sum_(R, u) w_(R,u)(j) S_(R,u)(j)`, `w` the batched public
//!    coefficients of bit `64 u + j` of run `R` and `S` that bit's evaluation at the run's row
//!    point. A degree-2 sum-check over `j` ends at `theta` with one weight `w~_(R,u)(theta)` per
//!    word of every run: nothing is sent per bit.
//! 7. **Gather.** That claim is one sum over the segment's words of
//!    `Omega[w] * bits~(theta, w)`, with `Omega[w]` the sum over the rows and run words that read
//!    word `w` of `w~_(R,u)(theta)` times the row weight. One degree-2 sum-check gives the claim
//!    on the segment. A second one gives the mask's claim.
//!
//! The verifier takes one product of two sent values per tree layer and one per product term for
//! the Frobenius step, and is otherwise linear in what the prover sent, so the coprocessor runs
//! unchanged in the hiding mode ([`crate::hidden`]).
//!
//! # Soundness
//!
//! A false relation makes `V != C` as vectors, so `y0` differs from `V~(r0)` or `C~(r0)` except on
//! `n / 2^320` of the `r0`. A false claim survives a tree layer of `d` variables with
//! probability at most `(3 d + 1) / 2^320`, the column batching `kb / 2^320` for a variable-base
//! tree of depth `kb`, the Frobenius sum-check `3 n / 2^320`, the forest's batching
//! `kappa / 2^320`, the batching of the bit claims `(K + 1) / 2^320` for `K` products, the bit
//! sum-check `12 / 2^320`, the gather `2 m / 2^320` for `2^m` words, the mask reduction
//! `(1 + 2 (kb + 9)) / 2^320`. Lean proves the sum of these, `errorNumerator`, for the receiver
//! of this file composed step by step: `Dsig.Spine.IntMulSound.chain_count_generator` (in
//! `Dsig.Spine.IntMulSound.Compose`) says that for every prover strategy, if some row of the
//! committed segment does not hold, the challenge tuples on which the receiver accepts with true
//! evaluation claims on the segment and the mask are at most `errorNumerator / |S|` of them; its
//! link to `verify_in` is by reading. The generator's order is
//! `Dsig.Spine.IntMulOrder.generator_hasOrder`. The row's map to words is bound into the
//! transcript by its digest before the first challenge, and the shape by its widths and weights.

use std::sync::OnceLock;

use dsig_binfield::ext::{
    dot, fold_pair_slice, fold_slice, mul_slice, pair_dot_diff, pair_products_c02, scale_slice, weighted_pair_products,
    weighted_pair_products_01inf,
};
use dsig_binfield::poly::{WordBitMap, eq_eval, eq_table, fold, mle_eval_bits};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_ring_switch::bitz_bridge::{GENERATOR, ORDER_FACTORS};
use dsig_ring_switch::bitz_gkr::{GpLayer, GrandProductProof};

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/intmul";
const LABEL_ROWS: &[u8] = b"dsig-spine/intmul/rows";
const LABEL_ROOT: &[u8] = b"dsig-spine/intmul/root";
const LABEL_VAR_ROUND: &[u8] = b"dsig-spine/intmul/var/round";
const LABEL_VAR_CHILDREN: &[u8] = b"dsig-spine/intmul/var/children";
const LABEL_COLUMNS: &[u8] = b"dsig-spine/intmul/columns";
const LABEL_TWIST_MASK: &[u8] = b"dsig-spine/intmul/twist/mask";
const LABEL_TWIST: &[u8] = b"dsig-spine/intmul/twist";
const LABEL_TWIST_FINALS: &[u8] = b"dsig-spine/intmul/twist/finals";
const LABEL_BASE_ROUND: &[u8] = b"dsig-spine/intmul/base/round";
const LABEL_BASE_CHILDREN: &[u8] = b"dsig-spine/intmul/base/children";
const LABEL_PROD_ROUND: &[u8] = b"dsig-spine/intmul/prod/round";
const LABEL_PROD_CHILDREN: &[u8] = b"dsig-spine/intmul/prod/children";
const LABEL_BITS: &[u8] = b"dsig-spine/intmul/bits";
const LABEL_GATHER: &[u8] = b"dsig-spine/intmul/gather";
const LABEL_GATHER_VAL: &[u8] = b"dsig-spine/intmul/gather/val";
const LABEL_MASK: &[u8] = b"dsig-spine/intmul/mask";
const LABEL_MASK_VAL: &[u8] = b"dsig-spine/intmul/mask/val";

/// Bits of the exponent group's order `2^320 - 1`, and of a field element.
const ORDER_BITS: usize = 320;
/// Variables of a bit within its 64-bit word.
const BIT_VARS: usize = 6;
/// A mask slot holds one field element in `2^9` bits.
const MASK_SLOT_VARS: usize = 9;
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

    /// Variables of the mask segment: one 512-bit slot per bit of `b`.
    pub const fn mask_segment_vars(&self) -> usize {
        tree_vars(self.b_bits) + MASK_SLOT_VARS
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

    /// Variables of the mask segment: one 512-bit slot per bit of every `b`.
    pub fn mask_segment_vars(&self) -> usize {
        tree_vars(self.prods.iter().map(|p| p.b_bits).sum()) + MASK_SLOT_VARS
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

/// A run of a row: its first slot among the row's word indices, its bits and its words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Run {
    off: usize,
    bits: usize,
    words: usize,
}

/// A product term in the trees: its runs and its first column of the variable-base tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ProdPlan {
    a: Run,
    b: Run,
    col: usize,
}

/// A linear term in the trees: its run and its first leaf of the linear tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LinPlan {
    run: Run,
    leaf: usize,
}

/// A column of the variable-base tree: bit `bit` of the `b` of product `prod`, and the squarings
/// `b_bits - 1 - bit` that take its leaves to the root of the product's base tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Col {
    prod: usize,
    bit: usize,
    twist: usize,
}

/// Which row point a run's bits are evaluated at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    /// An `a`: the base forest's row point.
    A = 0,
    /// A `b`: the Frobenius sum-check's point.
    B = 1,
    /// A linear run: the linear tree's row point.
    C = 2,
}

/// What the argument derives from a shape.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Plan {
    prods: Vec<ProdPlan>,
    lins: Vec<LinPlan>,
    cols: Vec<Col>,
    /// Depth of the variable-base tree.
    kb: usize,
    /// The base forest has `2^kappa` trees of depth `ka`.
    kappa: usize,
    ka: usize,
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
        let mut cols = Vec::new();
        for (k, p) in shape.prods.iter().enumerate() {
            let (a, b) = (run(p.a_bits), run(p.b_bits));
            prods.push(ProdPlan { a, b, col: cols.len() });
            cols.extend((0..p.b_bits).map(|bit| Col { prod: k, bit, twist: p.b_bits - 1 - bit }));
        }
        let mut lins = Vec::with_capacity(shape.lins.len());
        let mut leaf = 0usize;
        for l in &shape.lins {
            lins.push(LinPlan { run: run(l.bits), leaf });
            leaf += l.bits;
        }
        Self {
            kb: tree_vars(cols.len()),
            kappa: prods.len().next_power_of_two().trailing_zeros() as usize,
            ka: prods.iter().map(|p| tree_vars(p.a.bits)).max().unwrap_or(1),
            kc: tree_vars(leaf),
            row_words: off,
            prods,
            lins,
            cols,
        }
    }

    /// The runs in the order a row names them, each with the row point of its bits.
    fn runs(&self) -> impl Iterator<Item = (Run, Side)> + '_ {
        self.prods.iter().flat_map(|p| [(p.a, Side::A), (p.b, Side::B)]).chain(self.lins.iter().map(|l| (l.run, Side::C)))
    }

    /// One more than the largest number of squarings of a column.
    fn twists(&self) -> usize {
        self.cols.iter().map(|c| c.twist + 1).max().unwrap_or(1)
    }
}

// ------------------------------------------------------------------------------------------------
// Errors and the coprocessor
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntMulError {
    /// A segment is missing or has the wrong size, the shape is not valid, or a row names a word
    /// outside the segment.
    Segment,
    /// The proof does not have this coprocessor's shape.
    ProofShape,
    /// The variable-base tree rejected.
    VarGkr,
    /// The Frobenius sum-check's final equation failed.
    Twist,
    /// The base forest or its leaf claim rejected.
    BaseGkr,
    /// The linear tree or its leaf claim rejected.
    ProdGkr,
    /// The gather onto the word segment failed.
    Gather,
    /// The mask reduction failed.
    Mask,
}

/// Which words the rows name.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Rows {
    /// [`SumShape::row_words`] word indices of the segment per row.
    Listed(Vec<u32>),
    /// `P` template rows over `2^inst_vars` instances: row `p 2^inst_vars + x` names word
    /// `base + x 2^stride_vars + t` for every offset `t` of template row `p` (each below
    /// `2^stride_vars`); `base` is a multiple of `2^(stride_vars + inst_vars)`.
    Strided { template: Vec<u32>, base: u64, stride_vars: usize, inst_vars: usize },
}

/// Sum rows over the words of segment `seg`, in place, with the mask segment `mask`
/// ([`SumShape::mask_segment_vars`] variables, filled by [`IntMulCo::fill_mask`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulCo {
    pub shape: SumShape,
    pub seg: SegId,
    pub mask: SegId,
    rows: Rows,
    count: usize,
    log_n: usize,
    digest: [u8; 32],
    plan: Plan,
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
    let mut leaves = vec![BinExt::ONE; rows << k];
    let mut by_col = vec![usize::MAX; 1 << k];
    for (i, c) in cols.iter().enumerate() {
        by_col[c.col] = i;
    }
    par::for_each_aligned_chunk_mut(&mut leaves, rows, 1, |at, chunk| {
        for (q, col) in chunk.chunks_mut(rows).enumerate() {
            if let Some(c) = cols.get(by_col[at / rows + q]) {
                select_column(col, c.word, c.bit, c.constant);
            }
        }
    });
    leaves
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

    /// Sum rows of `shape` (`shape.row_words()` word indices of segment `seg` each, in the order
    /// of [`SumShape::runs`]) over the segments named `seg` and `mask`. Every row is enforced
    /// modulo `2^320 - 1`; whether that is an equation over the integers is a property of the
    /// shape (Lean `SumRow.exact`).
    pub fn sum(layout: &Layout, seg: &str, mask: &str, shape: SumShape, rows: Vec<u32>) -> Result<Self, IntMulError> {
        let plan = Plan::new(&shape);
        let rw = plan.row_words;
        if rows.is_empty() || !rows.len().is_multiple_of(rw) {
            return Err(IntMulError::Segment);
        }
        let count = rows.len() / rw;
        let mut buf = Vec::with_capacity(4 * rows.len());
        for &w in &rows {
            buf.extend_from_slice(&w.to_le_bytes());
        }
        let max = rows.iter().map(|&w| u64::from(w)).max().unwrap_or(0);
        Self::build(layout, seg, mask, shape, plan, Rows::Listed(rows), count, max, &buf)
    }

    /// The rows of `count` instances of one program in a segment of instance slots: `template`
    /// is `P` rows of `shape.row_words()` word offsets each (in the order of
    /// [`SumShape::runs`]), and instance `x` has, for every template row `p`, the row naming the
    /// words `base + x stride + t` of segment `seg` for the offsets `t` of row `p` (row number
    /// `p count + x`). `stride` and `count` are powers of two, every offset is below `stride`,
    /// and `base` is a multiple of `stride * count`. The verifier evaluates the gather's word
    /// weights in closed form, in time linear in the template and independent of `count`, and
    /// binds the template rather than every row.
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
        let plan = Plan::new(&shape);
        if template.is_empty()
            || !template.len().is_multiple_of(plan.row_words)
            || !stride.is_power_of_two()
            || !count.is_power_of_two()
            || template.iter().any(|&t| u64::from(t) >= stride)
        {
            return Err(IntMulError::Segment);
        }
        let stride_vars = stride.trailing_zeros() as usize;
        let block = stride.checked_mul(count as u64).ok_or(IntMulError::Segment)?;
        if !base.is_multiple_of(block) {
            return Err(IntMulError::Segment);
        }
        let mut buf = Vec::with_capacity(4 * template.len() + 24);
        buf.extend_from_slice(b"strided");
        for v in [base, stride, count as u64] {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        for &t in &template {
            buf.extend_from_slice(&t.to_le_bytes());
        }
        let max = base + block - 1;
        let inst_vars = count.trailing_zeros() as usize;
        let rows = count * (template.len() / plan.row_words);
        Self::build(layout, seg, mask, shape, plan, Rows::Strided { template, base, stride_vars, inst_vars }, rows, max, &buf)
    }

    #[allow(clippy::too_many_arguments)]
    fn build(
        layout: &Layout,
        seg: &str,
        mask: &str,
        shape: SumShape,
        plan: Plan,
        rows: Rows,
        count: usize,
        max_word: u64,
        digest_input: &[u8],
    ) -> Result<Self, IntMulError> {
        let seg = layout.id(seg).ok_or(IntMulError::Segment)?;
        let mask = layout.id(mask).ok_or(IntMulError::Segment)?;
        if !shape.valid() {
            return Err(IntMulError::Segment);
        }
        let seg_vars = layout.segment(seg).vars;
        if seg_vars < 6 || layout.segment(mask).vars != shape.mask_segment_vars() || max_word >= 1u64 << (seg_vars - 6) {
            return Err(IntMulError::Segment);
        }
        let log_n = count.next_power_of_two().trailing_zeros() as usize;
        let mut digest = [0u8; 32];
        dsig_field::keccak::turboshake256(digest_input, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        Ok(Self { shape, seg, mask, rows, count, log_n, digest, plan })
    }

    /// Number of rows.
    pub fn rows(&self) -> usize {
        self.count
    }

    /// Word `k` of row `x`, or `None` past the last row.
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

    /// The word indices of row `x`.
    pub fn row(&self, x: usize) -> Vec<u32> {
        (0..self.plan.row_words).map(|k| self.word(x, k).expect("a row of the coprocessor")).collect()
    }

    /// Fill the mask segment with random words. The run's masks are the first 320 bits of its
    /// first 512-bit slots, one per column of the variable-base tree; no check reads the other
    /// bits, which are random too so that the segment is uniform as a whole. In the transparent
    /// mode any content is sound (the masks then hide nothing); the hiding mode needs them
    /// uniform.
    pub fn fill_mask(&self, layout: &Layout, table_words: &mut [u64], rng: &mut XofRng) {
        for word in &mut table_words[layout.word_range(self.mask)] {
            *word = rng.next_u64();
        }
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(), IntMulError> {
        let ok = |id: SegId, vars: Option<usize>| layout.segments().get(id.0).is_some_and(|s| vars.is_none_or(|v| s.vars == v));
        if !ok(self.seg, None) || !ok(self.mask, Some(self.shape.mask_segment_vars())) {
            return Err(IntMulError::Segment);
        }
        let mut header =
            vec![self.shape.prods.len() as u64, self.shape.lins.len() as u64, self.rows() as u64, self.seg.0 as u64, self.mask.0 as u64];
        for p in &self.shape.prods {
            header.extend_from_slice(&p.weight);
            header.extend_from_slice(&[p.a_bits as u64, p.b_bits as u64]);
        }
        for l in &self.shape.lins {
            header.extend_from_slice(&l.weight);
            header.push(l.bits as u64);
        }
        t.absorb_words(LABEL, &header);
        t.absorb_digest32(LABEL_ROWS, &self.digest);
        Ok(())
    }

    /// The words of a run, densely: `out[u][x]` is word `u` of the run in row `x`, zero for a
    /// padding row.
    fn operand(&self, seg_words: &[u64], run: Run) -> Vec<Vec<u64>> {
        (0..run.words)
            .map(|u| {
                par::map_range(1usize << self.log_n, 1 << 12, |x| match self.word(x, run.off + u) {
                    Some(w) => seg_words[w as usize],
                    None => 0,
                })
            })
            .collect()
    }

    /// The base forest's constants: for product `k` and bit `s` of its `a`,
    /// `g^(weight_k 2^(s + b_bits - 1))`.
    fn base_consts(&self) -> Vec<Vec<BinExt>> {
        self.shape.prods.iter().map(|p| squarings(frobenius(pow_weight(&p.weight), p.b_bits - 1), p.a_bits)).collect()
    }

    /// The linear tree's constants: for run `j` and bit `s`, `g^(weight_j 2^s)`.
    fn lin_consts(&self) -> Vec<Vec<BinExt>> {
        self.shape.lins.iter().map(|l| squarings(pow_weight(&l.weight), l.bits)).collect()
    }

    /// The leaves `sel(b_k[x, i], g^(weight_k a_k 2^i))` of the variable-base tree, in the layout
    /// of [`build_tree`]: a product's column `i` is the column of powers `bases[k]^(2^i)`, each the
    /// square of the last.
    fn var_leaves(&self, bw: &[Vec<Vec<u64>>], bases: Vec<Vec<BinExt>>) -> Vec<BinExt> {
        let kb = self.plan.kb;
        let rows = 1usize << self.log_n;
        let mut leaves = vec![BinExt::ONE; rows << kb];
        let mut sq = vec![BinExt::ZERO; rows];
        for ((p, b), mut pw) in self.plan.prods.iter().zip(bw).zip(bases) {
            for i in 0..p.b.bits {
                let col = &mut leaves[leaf_slot(p.col + i, kb) << self.log_n..][..rows];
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

    /// `sum_x eq[x] bit[x, s]` for every bit `s` of the run's words `words`.
    fn column_evals(&self, words: &[Vec<u64>], eq: &[BinExt]) -> Vec<BinExt> {
        let rows = self.rows();
        let chunk = 64usize;
        par::fold_range(
            rows.div_ceil(chunk),
            1,
            || vec![BinExt::ZERO; 64 * words.len()],
            |mut acc, c| {
                for x in c * chunk..((c + 1) * chunk).min(rows) {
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

    /// `Omega[w]`: the sum over the rows `x` and the run words `(R, u)` that read word `w` of
    /// `wb[(R, u)] eq_side(R)[x]`, for the row tables `eqs` of the three sides and the weights
    /// `wb` of the runs' words in row order.
    fn gather_weights(&self, eqs: [&[BinExt]; 3], wb: &[BinExt], seg_word_count: usize) -> Vec<BinExt> {
        let mut omega = vec![BinExt::ZERO; seg_word_count];
        let mut b = 0usize;
        for (run, side) in self.plan.runs() {
            let eq = eqs[side as usize];
            for u in 0..run.words {
                let mut scaled = vec![BinExt::ZERO; self.rows()];
                par::for_each_chunk_mut(&mut scaled, GRAIN, |at, part| scale_slice(wb[b], &eq[at..at + part.len()], part));
                for (x, &v) in scaled.iter().enumerate() {
                    omega[self.word(x, run.off + u).expect("a row") as usize] ^= v;
                }
                b += 1;
            }
        }
        omega
    }

    /// `Omega~(rho_w)` from the same data, for the verifier. For strided rows, row `p 2^n + x`
    /// names `w = base + x 2^s + t`, so `eq(rho_w, w) = eq(rho_lo, t) eq(rho_mid, x)
    /// eq(rho_hi, base >> (s + n))`, and with the row point split `(r_lo, r_hi)` as the row,
    /// `sum_x eq(r_lo, x) eq(rho_mid, x) = eq(r_lo, rho_mid)`: a sum over the template only.
    fn gather_weight_at(&self, points: [&[BinExt]; 3], wb: &[BinExt], rho_w: &[BinExt]) -> BinExt {
        if let Rows::Strided { template, base, stride_vars, inst_vars } = &self.rows {
            let (s, n, rw) = (*stride_vars, *inst_vars, self.plan.row_words);
            let (lo, rest) = rho_w.split_at(s);
            let (mid, hi) = rest.split_at(n);
            let high = base >> (s + n);
            let at_hi = hi.iter().enumerate().fold(BinExt::ONE, |acc, (i, &r)| acc * if (high >> i) & 1 == 1 { r } else { BinExt::ONE ^ r });
            let eq_lo = eq_table(lo);
            // Per side, `eq(r_lo, rho_mid)` and the weights `eq(r_hi, p)` of the template rows.
            let side = points.map(|p| eq_eval(&p[..n], mid));
            let tmpl = points.map(|p| eq_table(&p[n..]));
            let mut acc = BinExt::ZERO;
            let mut b = 0usize;
            for (run, sd) in self.plan.runs() {
                let wr = &wb[b..b + run.words];
                b += run.words;
                let mut sum = BinExt::ZERO;
                for (p, row) in template.chunks_exact(rw).enumerate() {
                    let mut part = BinExt::ZERO;
                    for (u, &wu) in wr.iter().enumerate() {
                        part ^= wu * eq_lo[row[run.off + u] as usize];
                    }
                    sum ^= tmpl[sd as usize][p] * part;
                }
                acc ^= side[sd as usize] * sum;
            }
            return acc * at_hi;
        }
        let eq_w = eq_table(rho_w);
        let eqs = points.map(eq_table);
        let omega = self.gather_weights([&eqs[0], &eqs[1], &eqs[2]], wb, eq_w.len());
        dot_par(&omega, &eq_w)
    }

    /// `W_c(r2) = eq(gamma, c) eq(r1^(2^twist_c), r2)` for every column `c` of the variable-base
    /// tree.
    fn twist_weights(&self, r1: &[BinExt], r2: &[BinExt], eq_gamma: &[BinExt]) -> Vec<BinExt> {
        let mut twisted = r1.to_vec();
        let mut at_twist = Vec::with_capacity(self.plan.twists());
        for _ in 0..self.plan.twists() {
            at_twist.push(eq_eval(&twisted, r2));
            for c in &mut twisted {
                *c = c.square();
            }
        }
        self.plan.cols.iter().enumerate().map(|(c, col)| eq_gamma[c] * at_twist[col.twist]).collect()
    }

    /// The batched coefficients of the runs' bits, run by run in row order, `64 words` each
    /// (zero past a run's width): an `a_k` bit `s` has `eq(nu, k) eq(rho_a, s) (G_{k,s} + 1)`, a
    /// linear run's bit `s` has `eta eq(rho_c, leaf_j + s) (H_{j,s} + 1)`, and bit `i` of `b_k`
    /// has `eta^(2 + k) W_(k,i)(r2)`. Their sum against the runs' per-bit evaluations is
    /// `L_A + eta L_C + sum_k eta^(2 + k) B_k`.
    fn bit_coefs(&self, eq_nu: &[BinExt], eq_rho_a: &[BinExt], w_cols: &[BinExt], eq_rho_c: &[BinExt], eta: BinExt) -> Vec<Vec<BinExt>> {
        let pl = &self.plan;
        let (base_consts, lin_consts) = (self.base_consts(), self.lin_consts());
        let mut out = Vec::with_capacity(2 * pl.prods.len() + pl.lins.len());
        let mut eta_b = eta * eta;
        for (k, p) in pl.prods.iter().enumerate() {
            let mut a = vec![BinExt::ZERO; 64 * p.a.words];
            for (s, &g) in base_consts[k].iter().enumerate() {
                a[s] = eq_nu[k] * eq_rho_a[s] * (g ^ BinExt::ONE);
            }
            let mut b = vec![BinExt::ZERO; 64 * p.b.words];
            for (i, slot) in b.iter_mut().enumerate().take(p.b.bits) {
                *slot = eta_b * w_cols[p.col + i];
            }
            eta_b *= eta;
            out.push(a);
            out.push(b);
        }
        for (l, consts) in pl.lins.iter().zip(&lin_consts) {
            let mut c = vec![BinExt::ZERO; 64 * l.run.words];
            for (s, &h) in consts.iter().enumerate() {
                c[s] = eta * eq_rho_c[l.leaf + s] * (h ^ BinExt::ONE);
            }
            out.push(c);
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
    let mut dst = vec![BinExt::ZERO; a.len()];
    par::for_each_chunk_mut(&mut dst, GRAIN, |off, chunk| mul_slice(&a[off..off + chunk.len()], &b[off..off + chunk.len()], chunk));
    dst
}

/// `[sum w a0 b0, sum w (a0 + a1)(b0 + b1)]` over the pairs of `a`, `b`.
fn weighted_0inf_par(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
    let n = w.len();
    par::fold_range(
        n.div_ceil(GRAIN),
        1,
        || [BinExt::ZERO; 2],
        |acc, c| {
            let (lo, hi) = (c * GRAIN, ((c + 1) * GRAIN).min(n));
            let p = weighted_pair_products(&w[lo..hi], &a[2 * lo..2 * hi], &b[2 * lo..2 * hi]);
            [acc[0] ^ p[0], acc[1] ^ p[1]]
        },
        |p, q| [p[0] ^ q[0], p[1] ^ q[1]],
    )
}

/// `[sum w a0 b0, sum w a1 b1, sum w (a0 + a1)(b0 + b1)]` over the pairs of `a`, `b`.
fn weighted_01inf_par(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
    let n = w.len();
    par::fold_range(
        n.div_ceil(GRAIN),
        1,
        || [BinExt::ZERO; 3],
        |acc, c| {
            let (lo, hi) = (c * GRAIN, ((c + 1) * GRAIN).min(n));
            let p = weighted_pair_products_01inf(&w[lo..hi], &a[2 * lo..2 * hi], &b[2 * lo..2 * hi]);
            [acc[0] ^ p[0], acc[1] ^ p[1], acc[2] ^ p[2]]
        },
        |p, q| [p[0] ^ q[0], p[1] ^ q[1], p[2] ^ q[2]],
    )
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
    let mut dst = vec![BinExt::ZERO; src.len() / 2];
    par::for_each_chunk_mut(&mut dst, GRAIN, |off, chunk| fold_slice(&src[2 * off..2 * (off + chunk.len())], r, chunk));
    dst
}

/// `w[k] = v[2k] + v[2k + 1]`: the `eq` table of a point without its first coordinate.
fn pair_sums(v: &[BinExt]) -> Vec<BinExt> {
    par::map_range(v.len() / 2, 1 << 12, |k| v[2 * k] ^ v[2 * k + 1])
}

// ------------------------------------------------------------------------------------------------
// Product trees
// ------------------------------------------------------------------------------------------------

/// The product tree with `k` levels over `leaves`, and its roots: one per row, or for a forest
/// one per row and tree (`roots[(tree << n) | row]`).
///
/// A level's nodes are stored with the row in the low index bits, a forest's tree index above
/// it, and the leaf-slot bits above that, reversed ([`leaf_slot`]): the node above `v[y]` and
/// `v[y + half]` is their product at `y` of the next level. So a level multiplies its two
/// contiguous halves, and its sum-check binds the row variables first.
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

/// Reduce `claim`, the roots' extension at `point`, to a claim on the leaves: per level, a
/// sum-check of `sum_y eq(point, y) a[y] b[y]` over the level's halves `a`, `b`, sent as the
/// cubic `[c0, c2, c3]`, then the two child evaluations and a line challenge, which becomes the
/// point's next coordinate. Returns the leaf point (the roots' point, then the leaf-slot
/// coordinates from the highest bit of the slot to the lowest) and the leaf claim.
///
/// The round polynomial is `eq(point_j, X)` times a quadratic `t` (Gruen): the prover computes
/// `t(0)` and the leading coefficient, and takes `t(1)` from the claim over the `eq` factors
/// bound so far, `(1 + point_j) t(0) + point_j t(1)`, which after the round is `t` at its
/// challenge.
fn prove_tree(
    levels: &[Vec<BinExt>],
    mut point: Vec<BinExt>,
    mut claim: BinExt,
    round_label: &[u8],
    children_label: &[u8],
    tx: &mut Tx<'_>,
) -> (GrandProductProof, Vec<BinExt>, BinExt) {
    let mut out = Vec::with_capacity(levels.len());
    for v in levels.iter().rev() {
        let d = point.len();
        debug_assert_eq!(v.len(), 2 << d);
        let (mut a_fold, mut b_fold) = (Vec::new(), Vec::new());
        let mut w = if d >= 1 { eq_table(&point[1..]) } else { Vec::new() };
        let mut scale = BinExt::ONE;
        let mut reduced = claim;
        let mut rounds = Vec::with_capacity(d);
        let mut y_star = Vec::with_capacity(d);
        for j in 0..d {
            let (a, b): (&[BinExt], &[BinExt]) = if j == 0 { v.split_at(v.len() / 2) } else { (&a_fold, &b_fold) };
            let one_rho = BinExt::ONE ^ point[j];
            let (t0, t_one, t2) = if point[j] == BinExt::ZERO {
                let [t0, t_one, t2] = weighted_01inf_par(&w, a, b);
                (t0, t_one, t2)
            } else {
                let [t0, t2] = weighted_0inf_par(&w, a, b);
                (t0, (reduced ^ (one_rho * t0)) * point[j].inverse(), t2)
            };
            let t1 = t_one ^ t0 ^ t2;
            let msg = [scale * one_rho * t0, scale * ((one_rho * t2) ^ t1), scale * t2];
            let sent = tx.send(round_label, &msg);
            let r = tx.draw_challenge();
            rounds.push([sent[0], sent[1], sent[2]]);
            y_star.push(r);
            let (fa, fb) = (fold_par(a, r), fold_par(b, r));
            (a_fold, b_fold) = (fa, fb);
            scale *= one_rho ^ r;
            reduced = t0 ^ (r * (t1 ^ (r * t2)));
            if j + 1 < d {
                w = pair_sums(&w);
            }
        }
        let children = if d == 0 { [v[0], v[1]] } else { [a_fold[0], b_fold[0]] };
        let sent = tx.send(children_label, &children);
        let lambda = tx.draw_challenge();
        claim = children[0] ^ (lambda * (children[0] ^ children[1]));
        point = y_star;
        point.push(lambda);
        out.push(GpLayer { rounds, children: [sent[0], sent[1]] });
    }
    (GrandProductProof { layers: out }, point, claim)
}

/// The leaf-slot coordinates of a tree's leaf point, from the lowest bit of the slot: what
/// follows the `n` coordinates of the roots' point.
fn slot_point(leaf_point: &[BinExt], n: usize) -> Vec<BinExt> {
    leaf_point[n..].iter().rev().copied().collect()
}

/// The verifier of [`prove_tree`] in the mode of `a`: one product of two sent values per layer.
#[allow(clippy::too_many_arguments)]
fn verify_tree<A: Algebra>(
    a: &mut A,
    k: usize,
    mut point: Vec<BinExt>,
    mut claim: A::V,
    proof: &GrandProductProof,
    round_label: &[u8],
    children_label: &[u8],
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, A::V)> {
    if proof.layers.len() != k {
        return None;
    }
    for layer in &proof.layers {
        if layer.rounds.len() != point.len() {
            return None;
        }
        let mut y_star = Vec::with_capacity(point.len());
        for msg in &layer.rounds {
            let m = a.recv(t, round_label, msg);
            let r = t.challenge_ext();
            claim = cubic_step(claim, &m, r);
            y_star.push(r);
        }
        let ch = a.recv(t, children_label, &layer.children);
        let prod = a.mul(ch[0].clone(), ch[1].clone());
        if !a.zero(claim + prod * eq_eval(&point, &y_star)) {
            return None;
        }
        let lambda = t.challenge_ext();
        claim = ch[0].clone() + (ch[0].clone() + ch[1].clone()) * lambda;
        point = y_star;
        point.push(lambda);
    }
    Some((point, claim))
}

/// The next claim of a cubic round sent as `[c0, c2, c3]`: `c1 = claim + c2 + c3`.
fn cubic_step<V: hidden::Val>(claim: V, m: &[V], r: BinExt) -> V {
    let (r2, r3) = (r * r, r * r * r);
    m[0].clone() + claim * r + m[1].clone() * (r ^ r2) + m[2].clone() * (r ^ r3)
}

/// `sum_x eq[x] leaf(x, i)` for `i < cols`, the leaves of a tree with `k` levels.
fn column_mle(leaves: &[BinExt], k: usize, cols: usize, eq: &[BinExt]) -> Vec<BinExt> {
    let rows = eq.len();
    (0..cols).map(|i| dot_par(eq, &leaves[leaf_slot(i, k) * rows..][..rows])).collect()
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

/// The same sum-check against a packed bit table `seg_words` (`w.len()` bits).
fn prove_quad_bits(mut w: Vec<BinExt>, seg_words: &[u64], label: &[u8], tx: &mut Tx<'_>) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let size = w.len();
    assert!(size >= 64 && size.is_power_of_two() && seg_words.len() == (size >> 6));
    let vars = size.trailing_zeros() as usize;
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
    rounds.push(tx.send_pair(label, [c0, c2]));
    let r0 = tx.draw_challenge();
    point.push(r0);

    let fold_bit = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
    let mut m = Vec::with_capacity(size / 2);
    for &word in seg_words {
        for p in 0..32usize {
            m.push(fold_bit[((word >> (p << 1)) & 3) as usize]);
        }
    }
    w = fold(&w, r0);

    for _ in 1..vars {
        rounds.push(tx.send_pair(label, pair_products_c02(&w, &m)));
        let r = tx.draw_challenge();
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

// ------------------------------------------------------------------------------------------------
// The Frobenius sum-check and the mask reduction
// ------------------------------------------------------------------------------------------------

impl IntMulCo {
    /// Prove `sum_x sum_c W_c(x) (1 + b_c(x) (Abar_k(c)(x) + 1))` over the columns `c` of the
    /// variable-base tree, with `W_c(x) = eq(gamma, c) eq(r1, x)^(2^twist_c)` and `k(c)` the
    /// column's product, rounds sent as cubics `[c0, c2, c3]`. `bw[k]` are the words of `b_k` and
    /// `abar[(k << n) | x]` the roots of the base forest. Returns the rounds, the point `r2` and
    /// `Abar_k~(r2)` for every product.
    fn prove_twist(
        &self,
        bw: &[Vec<Vec<u64>>],
        eq_r1: &[BinExt],
        eq_gamma: &[BinExt],
        abar: &[BinExt],
        tx: &mut Tx<'_>,
    ) -> (Vec<[BinExt; 3]>, Vec<BinExt>, Vec<BinExt>) {
        let pl = &self.plan;
        let cols = &pl.cols;
        let lb = cols.len();
        let n = self.log_n;
        let mut by_twist: Vec<Vec<usize>> = vec![Vec::new(); pl.twists()];
        for (c, col) in cols.iter().enumerate() {
            by_twist[col.twist].push(c);
        }

        // `w[x lb + c] = W_c(x)`; its sum over `c` is the multilinear `u`.
        let mut w = vec![BinExt::ZERO; lb << n];
        par::for_each_aligned_chunk_mut(&mut w, lb * ROW_BLOCK, 1, |off, chunk| {
            let mut e = [BinExt::ZERO; ROW_BLOCK];
            let mut tmp = [BinExt::ZERO; ROW_BLOCK];
            for (q, block) in chunk.chunks_mut(lb * ROW_BLOCK).enumerate() {
                let x0 = off / lb + q * ROW_BLOCK;
                let rows = block.len() / lb;
                e[..rows].copy_from_slice(&eq_r1[x0..x0 + rows]);
                for (j, of_twist) in by_twist.iter().enumerate() {
                    for &c in of_twist {
                        scale_slice(eq_gamma[c], &e[..rows], &mut tmp[..rows]);
                        for r in 0..rows {
                            block[r * lb + c] = tmp[r];
                        }
                    }
                    if j + 1 < by_twist.len() {
                        mul_slice(&e[..rows], &e[..rows], &mut tmp[..rows]);
                        e[..rows].copy_from_slice(&tmp[..rows]);
                    }
                }
            }
        });
        let mut u = par::map_range(1usize << n, 64, |x| w[x * lb..(x + 1) * lb].iter().fold(BinExt::ZERO, |acc, &v| acc ^ v));
        let mut ab: Vec<Vec<BinExt>> = (0..pl.prods.len()).map(|k| abar[k << n..(k + 1) << n].to_vec()).collect();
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
                    for (k, pr) in pl.prods.iter().enumerate() {
                        let (lo, hi) = (pr.col, pr.col + pr.b.bits);
                        // `G(X) = sum_c W_c(X) b_c(X) = g0 + g1 X + g2 X^2` over the product's
                        // columns on this pair of rows.
                        let (g0, g_one, g2) = if round == 0 {
                            let (mut g0, mut g_one, mut g2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                            for i in 0..pr.b.bits {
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
                let mut dst = vec![BinExt::ZERO; pairs * lb];
                par::for_each_aligned_chunk_mut(&mut dst, lb, 8, |off, chunk| {
                    for (q, row) in chunk.chunks_exact_mut(lb).enumerate() {
                        let p = off / lb + q;
                        fold_pair_slice(&src[2 * p * lb..(2 * p + 1) * lb], &src[(2 * p + 1) * lb..(2 * p + 2) * lb], r, row);
                    }
                });
                dst
            };
            bf = if round == 0 {
                // `b0 + r (b0 + b1)` for the four values of `(b0, b1)`.
                let sel = [BinExt::ZERO, BinExt::ONE ^ r, r, BinExt::ONE];
                let mut dst = vec![BinExt::ZERO; pairs * lb];
                par::for_each_aligned_chunk_mut(&mut dst, lb, 8, |off, chunk| {
                    for (q, row) in chunk.chunks_exact_mut(lb).enumerate() {
                        let p = off / lb + q;
                        for (slot, col) in row.iter_mut().zip(cols) {
                            let word = &bw[col.prod][col.bit / 64];
                            let (b0, b1) = (word[2 * p] >> (col.bit % 64), word[2 * p + 1] >> (col.bit % 64));
                            *slot = sel[((b0 & 1) | ((b1 & 1) << 1)) as usize];
                        }
                    }
                });
                dst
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

/// The weights of the mask reduction over `(c, t)` at index `(c << 9) | t`:
/// `eq_rho[c] basis(t) + eta eq_gamma[c] basis(t)^(2^twist_c)` for the columns `c`, `t < 320`.
fn mask_weights(cols: &[Col], kb: usize, eq_rho: &[BinExt], eq_gamma: &[BinExt], eta: BinExt) -> Vec<BinExt> {
    let frob = basis_frobenius();
    let slot = 1usize << MASK_SLOT_VARS;
    let mut w = vec![BinExt::ZERO; slot << kb];
    par::for_each_aligned_chunk_mut(&mut w, slot, 1, |off, chunk| {
        for (q, row) in chunk.chunks_exact_mut(slot).enumerate() {
            let c = off / slot + q;
            let Some(col) = cols.get(c) else { continue };
            let conj = &frob[ORDER_BITS * (col.twist % ORDER_BITS)..][..ORDER_BITS];
            let g = eta * eq_gamma[c];
            for t in 0..ORDER_BITS {
                row[t] = (eq_rho[c] * BinExt::basis(t)) ^ (g * conj[t]);
            }
        }
    });
    w
}

/// The extension of [`mask_weights`] at `point = (tau, iota)`.
fn mask_weight_at(cols: &[Col], twists: usize, eq_rho: &[BinExt], eq_gamma: &[BinExt], eta: BinExt, point: &[BinExt]) -> BinExt {
    let (tau, iota) = point.split_at(MASK_SLOT_VARS);
    let eq_tau = eq_table(tau);
    let eq_iota = eq_table(iota);
    let frob = basis_frobenius();
    // `at[j] = sum_t eq(tau, t) basis(t)^(2^j)`.
    let at = par::map_range(twists.min(ORDER_BITS), 4, |j| dot(&eq_tau[..ORDER_BITS], &frob[ORDER_BITS * j..][..ORDER_BITS]));
    let terms = par::map_range(cols.len(), 64, |c| {
        eq_iota[c] * ((eq_rho[c] * at[0]) ^ (eta * eq_gamma[c] * at[cols[c].twist % ORDER_BITS]))
    });
    terms.into_iter().fold(BinExt::ZERO, |acc, v| acc ^ v)
}

// ------------------------------------------------------------------------------------------------
// The proof
// ------------------------------------------------------------------------------------------------

/// The proof of [`IntMulCo`]. Every field element is sent through the padded channel except
/// `columns`, which the prover masks itself with the mask segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulProof {
    /// `y0 = V~(r0) = C~(r0)`.
    pub root: BinExt,
    pub var_gkr: GrandProductProof,
    /// `sHat_c = LV~(c, r1) + q_c` for every column `c` of the variable-base tree: public,
    /// masked by the mask segment.
    pub columns: Vec<BinExt>,
    /// `sum_c eq(gamma, c) q_c^(2^twist_c)`.
    pub twist_mask: BinExt,
    /// The Frobenius sum-check's rounds `[c0, c2, c3]`.
    pub twist: Vec<[BinExt; 3]>,
    /// `Abar_k~(r2)` for every product `k`.
    pub base_evals: Vec<BinExt>,
    /// `B_k = sum_i W_(k,i)(r2) b_k~(i, r2)` for every product `k`.
    pub b_sums: Vec<BinExt>,
    pub base_gkr: GrandProductProof,
    pub prod_gkr: GrandProductProof,
    /// The bit batching's rounds `[c0, c2]` over the six bit variables.
    pub bit_rounds: Vec<[BinExt; 2]>,
    /// The gather's rounds `[c0, c2]`.
    pub gather: Vec<[BinExt; 2]>,
    /// The word segment's evaluation.
    pub seg_val: BinExt,
    /// The mask reduction's rounds `[c0, c2]`.
    pub mask_rounds: Vec<[BinExt; 2]>,
    /// The mask segment's evaluation.
    pub mask_val: BinExt,
}

fn gp_fields(g: &GrandProductProof) -> Option<usize> {
    let r0 = g.layers.first()?.rounds.len();
    let mut total = 0usize;
    for (idx, layer) in g.layers.iter().enumerate() {
        if layer.rounds.len() != r0.checked_add(idx)? {
            return None;
        }
        total = total.checked_add(layer.rounds.len().checked_mul(3)?)?.checked_add(2)?;
    }
    Some(total)
}

fn write_gp(w: &mut Writer, p: &GrandProductProof) {
    w.count(p.layers.len());
    for layer in &p.layers {
        w.count(layer.rounds.len());
        for r in &layer.rounds {
            w.exts(r);
        }
        w.exts(&layer.children);
    }
}

fn read_gp(r: &mut Reader<'_>) -> Option<GrandProductProof> {
    // Every layer has two children, which bounds the count before anything is allocated.
    let n_layers = r.count_within(usize::MAX, 2 * BIN_EXT_BYTES)?;
    let mut layers = Vec::with_capacity(n_layers);
    for _ in 0..n_layers {
        let n_rounds = r.count()?;
        let round_elems = r.exts(n_rounds.checked_mul(3)?)?;
        let rounds = round_elems.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let children: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
        layers.push(GpLayer { rounds, children });
    }
    Some(GrandProductProof { layers })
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
    /// The field elements sent through the padded channel (everything but `columns`), or `None`
    /// if a tree's layers do not grow by one round each.
    pub fn padded_fields(&self) -> Option<usize> {
        let trees = gp_fields(&self.var_gkr)?.checked_add(gp_fields(&self.base_gkr)?)?.checked_add(gp_fields(&self.prod_gkr)?)?;
        let lists = self.base_evals.len().checked_add(self.b_sums.len())?;
        let rounds = self
            .twist
            .len()
            .checked_mul(3)?
            .checked_add(self.bit_rounds.len().checked_mul(2)?)?
            .checked_add(self.gather.len().checked_mul(2)?)?
            .checked_add(self.mask_rounds.len().checked_mul(2)?)?;
        // `root`, `twist_mask`, `seg_val`, `mask_val`.
        trees.checked_add(lists)?.checked_add(rounds)?.checked_add(4)
    }

    /// Products of two sent values the verifier takes: one per tree layer and one per product
    /// term for the Frobenius step.
    pub fn products(&self) -> usize {
        self.var_gkr.layers.len() + self.base_gkr.layers.len() + self.prod_gkr.layers.len() + self.base_evals.len()
    }

    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.root);
        write_gp(&mut w, &self.var_gkr);
        write_list(&mut w, &self.columns);
        w.ext(self.twist_mask);
        write_rounds(&mut w, &self.twist);
        write_list(&mut w, &self.base_evals);
        write_list(&mut w, &self.b_sums);
        write_gp(&mut w, &self.base_gkr);
        write_gp(&mut w, &self.prod_gkr);
        write_rounds(&mut w, &self.bit_rounds);
        write_rounds(&mut w, &self.gather);
        w.ext(self.seg_val);
        write_rounds(&mut w, &self.mask_rounds);
        w.ext(self.mask_val);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let root = r.ext()?;
        let var_gkr = read_gp(&mut r)?;
        let columns = read_list(&mut r)?;
        let twist_mask = r.ext()?;
        let twist = read_rounds(&mut r)?;
        let base_evals = read_list(&mut r)?;
        let b_sums = read_list(&mut r)?;
        let base_gkr = read_gp(&mut r)?;
        let prod_gkr = read_gp(&mut r)?;
        let bit_rounds = read_rounds(&mut r)?;
        let gather = read_rounds(&mut r)?;
        let seg_val = r.ext()?;
        let mask_rounds = read_rounds(&mut r)?;
        let mask_val = r.ext()?;
        r.finish()?;
        Some(Self {
            root,
            var_gkr,
            columns,
            twist_mask,
            twist,
            base_evals,
            b_sums,
            base_gkr,
            prod_gkr,
            bit_rounds,
            gather,
            seg_val,
            mask_rounds,
            mask_val,
        })
    }
}

/// Field elements a tree GKR of depth `k` over roots of `n` variables sends: three per round and
/// two children per layer.
const fn tree_sends(n: usize, k: usize) -> usize {
    3 * (k * n + k * (k - 1) / 2) + 2 * k
}

impl Coprocessor for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        let pl = &self.plan;
        let (n, m) = (self.log_n, layout.segment(self.seg).vars - 6);
        let sends = 1
            + tree_sends(n, pl.kb)
            + 1
            + 3 * n
            + 2 * pl.prods.len()
            + tree_sends(n + pl.kappa, pl.ka)
            + tree_sends(n, pl.kc)
            + 2 * BIT_VARS
            + 2 * m
            + 1
            + 2 * (pl.kb + MASK_SLOT_VARS)
            + 1;
        HiddenShape { sends, products: pl.ka + pl.kb + pl.kc + pl.prods.len() }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(IntMulProof, Vec<Claim>), IntMulError> {
        tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let seg_words = table.segment(self.seg);
        let mask_words = table.segment(self.mask);
        let pl = &self.plan;
        let n = self.log_n;
        let rows = 1usize << n;
        let (ka, kb, kc, kappa) = (pl.ka, pl.kb, pl.kc, pl.kappa);
        let aw: Vec<Vec<Vec<u64>>> = pl.prods.iter().map(|p| self.operand(seg_words, p.a)).collect();
        let bw: Vec<Vec<Vec<u64>>> = pl.prods.iter().map(|p| self.operand(seg_words, p.b)).collect();
        let cw: Vec<Vec<Vec<u64>>> = pl.lins.iter().map(|l| self.operand(seg_words, l.run)).collect();

        // The trees.
        let span = crate::slab::Span::now();
        let base_consts = self.base_consts();
        let mut a_cols = Vec::new();
        for (k, p) in pl.prods.iter().enumerate() {
            a_cols.extend((0..p.a.bits).map(|s| FixedCol {
                col: (leaf_slot(s, ka) << kappa) | k,
                word: &aw[k][s / 64],
                bit: s % 64,
                constant: base_consts[k][s],
            }));
        }
        let (a_levels, a_root) = build_tree(fixed_leaves(rows, kappa + ka, &a_cols), ka);
        let lin_consts = self.lin_consts();
        let mut c_cols = Vec::new();
        for (j, l) in pl.lins.iter().enumerate() {
            c_cols.extend((0..l.run.bits).map(|s| FixedCol {
                col: leaf_slot(l.leaf + s, kc),
                word: &cw[j][s / 64],
                bit: s % 64,
                constant: lin_consts[j][s],
            }));
        }
        let (c_levels, c_root) = build_tree(fixed_leaves(rows, kc, &c_cols), kc);
        let bases: Vec<Vec<BinExt>> = pl
            .prods
            .iter()
            .zip(&self.shape.prods)
            .zip(&aw)
            .map(|((p, sh), a)| base_powers(a, p.a.bits, pow_weight(&sh.weight), rows))
            .collect();
        let (v_levels, v_root) = build_tree(self.var_leaves(&bw, bases), kb);
        crate::slab::trace(
            "intmul trees",
            span,
            format_args!("2^{n} rows, {} products, {} + {} + {} leaves", pl.prods.len(), pl.cols.len(), a_cols.len(), c_cols.len()),
        );

        // 1. Root.
        let r0 = tx.draw_challenges(n);
        let eq_r0 = eq_table(&r0);
        let y0 = dot_par(&eq_r0, &v_root);
        // The linear tree's own root value: `y0` exactly when every row holds.
        let c_r0 = dot_par(&eq_r0, &c_root);
        drop((eq_r0, v_root, c_root));
        let root = tx.send(LABEL_ROOT, &[y0])[0];

        // 2. Variable-base tree and its leaf columns.
        let span = crate::slab::Span::now();
        let (var_gkr, pv, _) = prove_tree(&v_levels, r0.clone(), y0, LABEL_VAR_ROUND, LABEL_VAR_CHILDREN, tx);
        let rho_v = slot_point(&pv, n);
        let eq_r1 = eq_table(&pv[..n]);
        let cols = column_mle(&v_levels[0], kb, pl.cols.len(), &eq_r1);
        drop(v_levels);
        let q: Vec<BinExt> = (0..pl.cols.len()).map(|c| read_ext(&mask_words[8 * c..])).collect();
        let s_hat: Vec<BinExt> = cols.iter().zip(&q).map(|(&s, &q)| s ^ q).collect();
        let columns = tx.send_public(LABEL_COLUMNS, &s_hat);
        crate::slab::trace("intmul variable-base tree", span, format_args!(""));

        // 3. Frobenius step.
        let span = crate::slab::Span::now();
        let gamma = tx.draw_challenges(kb);
        let eq_gamma = eq_table(&gamma);
        let q_gamma = pl.cols.iter().zip(&q).zip(&eq_gamma).fold(BinExt::ZERO, |acc, ((col, &q), &e)| acc ^ (e * frobenius(q, col.twist)));
        let twist_mask = tx.send(LABEL_TWIST_MASK, &[q_gamma])[0];
        let (twist, r2, abar_r2) = self.prove_twist(&bw, &eq_r1, &eq_gamma, &a_root, tx);
        drop(eq_r1);
        let eq_r2 = eq_table(&r2);
        let w_cols = self.twist_weights(&pv[..n], &r2, &eq_gamma);
        let b_evals: Vec<Vec<BinExt>> = bw.iter().map(|b| self.column_evals(b, &eq_r2)).collect();
        // `B_k = sum_i W_(k,i)(r2) b_k~(i, r2)`.
        let b_sums: Vec<BinExt> =
            pl.prods.iter().zip(&b_evals).map(|(p, e)| dot(&w_cols[p.col..p.col + p.b.bits], &e[..p.b.bits])).collect();
        let mut finals = abar_r2.clone();
        finals.extend_from_slice(&b_sums);
        let sent = tx.send(LABEL_TWIST_FINALS, &finals);
        let (base_evals, b_sums) = (sent[..abar_r2.len()].to_vec(), sent[abar_r2.len()..].to_vec());
        crate::slab::trace("intmul frobenius step", span, format_args!(""));

        // 4. Base forest and linear tree.
        let span = crate::slab::Span::now();
        let mu = tx.draw_challenges(kappa);
        // The forest's trees past the last product have only ones as leaves: root one.
        let eq_mu = eq_table(&mu);
        let base_claim = eq_mu
            .iter()
            .enumerate()
            .fold(BinExt::ZERO, |acc, (k, &e)| acc ^ (e * abar_r2.get(k).copied().unwrap_or(BinExt::ONE)));
        let forest_point: Vec<BinExt> = r2.iter().chain(&mu).copied().collect();
        let (base_gkr, pa, _) = prove_tree(&a_levels, forest_point, base_claim, LABEL_BASE_ROUND, LABEL_BASE_CHILDREN, tx);
        drop((a_levels, a_root));
        let (prod_gkr, pc, _) = prove_tree(&c_levels, r0, c_r0, LABEL_PROD_ROUND, LABEL_PROD_CHILDREN, tx);
        drop(c_levels);
        let eq_r3 = eq_table(&pa[..n]);
        let eq_r4 = eq_table(&pc[..n]);
        let a_evals: Vec<Vec<BinExt>> = aw.iter().map(|a| self.column_evals(a, &eq_r3)).collect();
        let c_evals: Vec<Vec<BinExt>> = cw.iter().map(|c| self.column_evals(c, &eq_r4)).collect();
        crate::slab::trace("intmul fixed-base trees", span, format_args!(""));

        // 5. Bit batching: `L_A + eta L_C + sum_k eta^(2 + k) B_k` is a sum over the six bit
        // variables of the batched coefficients against the runs' per-bit evaluations.
        let span = crate::slab::Span::now();
        let eta = tx.draw_challenge();
        let coefs = self.bit_coefs(
            &eq_table(&pa[n..n + kappa]),
            &eq_table(&slot_point(&pa, n + kappa)),
            &w_cols,
            &eq_table(&slot_point(&pc, n)),
            eta,
        );
        let mut evals_by_run = Vec::with_capacity(coefs.len());
        for (a, b) in a_evals.iter().zip(&b_evals) {
            evals_by_run.push(a);
            evals_by_run.push(b);
        }
        evals_by_run.extend(&c_evals);
        let mut wv: Vec<BinExt> = coefs.concat();
        let mut ev: Vec<BinExt> = evals_by_run.iter().flat_map(|e| e.iter().copied()).collect();
        debug_assert_eq!(wv.len(), ev.len());
        let mut bit_rounds = Vec::with_capacity(BIT_VARS);
        let mut theta = Vec::with_capacity(BIT_VARS);
        for _ in 0..BIT_VARS {
            bit_rounds.push(tx.send_pair(LABEL_BITS, c02_par(&wv, &ev)));
            let r = tx.draw_challenge();
            theta.push(r);
            wv = fold_par(&wv, r);
            ev = fold_par(&ev, r);
        }
        // `wv[(R, u)] = w~_(R,u)(theta)`, one weight per word of every run.

        // 6. Gather onto the word segment.
        let eq_theta: [BinExt; 64] = eq_table(&theta).try_into().expect("64 bit weights");
        let bit_map = WordBitMap::new(&eq_theta);
        let word_vals = par::map_range(seg_words.len(), 1 << 10, |w| bit_map.eval(seg_words[w]));
        let omega = self.gather_weights([&eq_r3, &eq_r2, &eq_r4], &wv, seg_words.len());
        let (gather, rho_w, seg_eval) = prove_quad(omega, word_vals, LABEL_GATHER, tx);
        let seg_point: Vec<BinExt> = theta.iter().chain(&rho_w).copied().collect();
        debug_assert_eq!(seg_eval, mle_eval_bits(seg_words, &seg_point));
        let seg_val = tx.send(LABEL_GATHER_VAL, &[seg_eval])[0];

        // 7. Mask reduction.
        let eta_m = tx.draw_challenge();
        let w_mask = mask_weights(&pl.cols, kb, &eq_table(&rho_v), &eq_gamma, eta_m);
        let (mask_rounds, tau, mask_eval) = prove_quad_bits(w_mask, mask_words, LABEL_MASK, tx);
        debug_assert_eq!(mask_eval, mle_eval_bits(mask_words, &tau));
        let mask_val = tx.send(LABEL_MASK_VAL, &[mask_eval])[0];
        crate::slab::trace("intmul gather and mask", span, format_args!("2^{} words", rho_w.len()));

        let claims = vec![
            (table.layout.lift(self.seg, &seg_point), seg_eval),
            (table.layout.lift(self.mask, &tau), mask_eval),
        ];
        Ok((
            IntMulProof {
                root,
                var_gkr,
                columns,
                twist_mask,
                twist,
                base_evals,
                b_sums,
                base_gkr,
                prod_gkr,
                bit_rounds,
                gather,
                seg_val,
                mask_rounds,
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
        let pl = &self.plan;
        let (n, m) = (self.log_n, layout.segment(self.seg).vars - 6);
        let (ka, kb, kc, kappa) = (pl.ka, pl.kb, pl.kc, pl.kappa);
        let lb = pl.cols.len();
        if proof.columns.len() != lb
            || proof.twist.len() != n
            || proof.base_evals.len() != pl.prods.len()
            || proof.b_sums.len() != pl.prods.len()
            || proof.bit_rounds.len() != BIT_VARS
            || proof.gather.len() != m
            || proof.mask_rounds.len() != kb + MASK_SLOT_VARS
        {
            return Err(IntMulError::ProofShape);
        }
        let one = || A::V::from(BinExt::ONE);

        // 1. Root.
        let r0 = t.challenge_exts(n);
        let y0 = a.recv(t, LABEL_ROOT, &[proof.root]).pop().expect("one value");

        // 2. Variable-base tree; the columns interpolate to its leaf claim up to the masks:
        // `sv + 1 + sum_c eq(rho, c) (sHat_c + 1) = sum_c eq(rho, c) q_c`.
        let (pv, sv) = verify_tree(a, kb, r0.clone(), y0.clone(), &proof.var_gkr, LABEL_VAR_ROUND, LABEL_VAR_CHILDREN, t)
            .ok_or(IntMulError::VarGkr)?;
        let r1 = &pv[..n];
        t.absorb_ext(LABEL_COLUMNS, &proof.columns);
        let eq_rho_v = eq_table(&slot_point(&pv, n));
        let interp_public = (0..lb).fold(BinExt::ONE, |acc, c| acc ^ (eq_rho_v[c] * (proof.columns[c] ^ BinExt::ONE)));
        let interp = sv + A::V::from(interp_public);

        // 3. Frobenius step.
        let gamma = t.challenge_exts(kb);
        let eq_gamma = eq_table(&gamma);
        let q_gamma = a.recv(t, LABEL_TWIST_MASK, &[proof.twist_mask]).pop().expect("one value");
        let twist_public =
            pl.cols.iter().enumerate().fold(BinExt::ZERO, |acc, (c, col)| acc ^ (eq_gamma[c] * frobenius(proof.columns[c], col.twist)));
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
        let (base_evals, b_sums) = finals.split_at(pl.prods.len());
        // `claim = sum_c W_c(r2) + sum_k (Abar_k~(r2) + 1) B_k`.
        let w_cols = self.twist_weights(r1, &r2, &eq_gamma);
        let weight_sum = w_cols.iter().fold(BinExt::ZERO, |acc, &w| acc ^ w);
        let mut twist_check = claim + A::V::from(weight_sum);
        for (b_sum, base) in b_sums.iter().zip(base_evals) {
            twist_check = twist_check + a.mul(b_sum.clone(), base.clone() + one());
        }
        if !a.zero(twist_check) {
            return Err(IntMulError::Twist);
        }

        // 4. Base forest and linear tree. Their leaf claims are
        // `L + 1 = sum over the leaves of eq(leaf point, leaf) (const + 1) bit~`, linear in bits.
        let mu = t.challenge_exts(kappa);
        // The forest's trees past the last product have only ones as leaves: root one.
        let eq_mu = eq_table(&mu);
        let padding = eq_mu[base_evals.len()..].iter().fold(BinExt::ZERO, |acc, &e| acc ^ e);
        let base_claim =
            eq_mu.iter().zip(base_evals).fold(A::V::from(padding), |acc, (&e, v)| acc + v.clone() * e);
        let forest_point: Vec<BinExt> = r2.iter().chain(&mu).copied().collect();
        let (pa, sa) = verify_tree(a, ka, forest_point, base_claim, &proof.base_gkr, LABEL_BASE_ROUND, LABEL_BASE_CHILDREN, t)
            .ok_or(IntMulError::BaseGkr)?;
        let (pc, sc) = verify_tree(a, kc, r0, y0, &proof.prod_gkr, LABEL_PROD_ROUND, LABEL_PROD_CHILDREN, t)
            .ok_or(IntMulError::ProdGkr)?;

        // 5. Bit batching: `T = L_A + eta L_C + sum_k eta^(2 + k) B_k`, reduced over the six bit
        // variables to the runs' words at `theta`.
        let eta = t.challenge_ext();
        let mut target = sa + one() + (sc + one()) * eta;
        let mut eta_b = eta * eta;
        for b_sum in b_sums {
            target = target + b_sum.clone() * eta_b;
            eta_b *= eta;
        }
        let (theta, f_bits) =
            hidden::verify_quad_rounds(a, t, LABEL_BITS, target, &proof.bit_rounds, BIT_VARS).ok_or(IntMulError::ProofShape)?;
        let coefs = self.bit_coefs(
            &eq_table(&pa[n..n + kappa]),
            &eq_table(&slot_point(&pa, n + kappa)),
            &w_cols,
            &eq_table(&slot_point(&pc, n)),
            eta,
        );
        let eq_theta = eq_table(&theta);
        let wb: Vec<BinExt> = coefs.iter().flat_map(|c| c.chunks_exact(64).map(|w| dot(w, &eq_theta))).collect();

        // 6. Gather.
        let (rho_w, f_gather) =
            hidden::verify_quad_rounds(a, t, LABEL_GATHER, f_bits, &proof.gather, m).ok_or(IntMulError::ProofShape)?;
        let seg_val = a.recv(t, LABEL_GATHER_VAL, &[proof.seg_val]).pop().expect("one value");
        let omega_at = self.gather_weight_at([&pa[..n], &r2, &pc[..n]], &wb, &rho_w);
        if !a.zero(f_gather + seg_val.clone() * omega_at) {
            return Err(IntMulError::Gather);
        }

        // 7. Mask reduction: `interp + eta q_gamma` is the mask bits against `mask_weights`.
        let eta_m = t.challenge_ext();
        let (tau, f_mask) =
            hidden::verify_quad_rounds(a, t, LABEL_MASK, interp + q_gamma * eta_m, &proof.mask_rounds, kb + MASK_SLOT_VARS)
                .ok_or(IntMulError::ProofShape)?;
        let mask_val = a.recv(t, LABEL_MASK_VAL, &[proof.mask_val]).pop().expect("one value");
        if !a.zero(f_mask + mask_val.clone() * mask_weight_at(&pl.cols, pl.twists(), &eq_rho_v, &eq_gamma, eta_m, &tau)) {
            return Err(IntMulError::Mask);
        }

        let seg_point: Vec<BinExt> = theta.iter().chain(&rho_w).copied().collect();
        Ok(vec![(layout.lift(self.seg, &seg_point), seg_val), (layout.lift(self.mask, &tau), mask_val)])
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
    fn a_false_product_and_every_changed_message_are_refused() {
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
        let tampers: Vec<(&str, Box<dyn Fn(&mut IntMulProof)>)> = vec![
            ("root", Box::new(move |p| p.root ^= one)),
            ("var round", Box::new(move |p| p.var_gkr.layers[1].rounds[0][1] ^= one)),
            ("var children", Box::new(move |p| p.var_gkr.layers[0].children[0] ^= one)),
            ("column", Box::new(move |p| p.columns[5] ^= one)),
            ("twist mask", Box::new(move |p| p.twist_mask ^= one)),
            ("twist round", Box::new(move |p| p.twist[0][2] ^= one)),
            ("base eval", Box::new(move |p| p.base_evals[0] ^= one)),
            ("b sum", Box::new(move |p| p.b_sums[0] ^= one)),
            ("base children", Box::new(move |p| p.base_gkr.layers[2].children[1] ^= one)),
            ("prod round", Box::new(move |p| p.prod_gkr.layers[3].rounds[1][0] ^= one)),
            ("bit round", Box::new(move |p| p.bit_rounds[0][1] ^= one)),
            ("last bit round", Box::new(move |p| p.bit_rounds[5][0] ^= one)),
            ("gather round", Box::new(move |p| p.gather[0][0] ^= one)),
            ("seg val", Box::new(move |p| p.seg_val ^= one)),
            ("mask round", Box::new(move |p| p.mask_rounds[3][1] ^= one)),
            ("mask val", Box::new(move |p| p.mask_val ^= one)),
        ];
        for (name, f) in tampers {
            let mut bad = proof.clone();
            f(&mut bad);
            assert!(verify_plain(&layout, &co, &bad, &opening).is_err(), "{name}");
        }
    }

    #[test]
    fn rows_run_hiding_with_refusals_and_tampering() {
        use crate::hidden::harness::{self, Variant};

        for (shape, rows) in [(MulShape::WORD, 3), (POLY1305_ROW, 2)] {
            let (layout, co, words) = instance(shape, rows, 0x63);
            let proof = harness::run(&layout, &words, &co, Variant::default()).unwrap_or_else(|e| panic!("{shape:?}: {e}"));
            let hs = co.hidden_shape(&layout);
            assert_eq!(proof.inner().padded_fields(), Some(hs.sends));
            assert_eq!(proof.products().len(), hs.products);

            type HP = crate::hidden::HiddenProof<IntMulProof>;
            let tampers: [(&str, &dyn Fn(&mut HP)); 9] = [
                ("root", &|p| p.tamper_for_test(|i, _, _, _| i.root ^= BinExt::ONE)),
                ("var children", &|p| p.tamper_for_test(|i, _, _, _| i.var_gkr.layers[0].children[0] ^= BinExt::ONE)),
                ("column", &|p| p.tamper_for_test(|i, _, _, _| i.columns[0] ^= BinExt::ONE)),
                ("twist mask", &|p| p.tamper_for_test(|i, _, _, _| i.twist_mask ^= BinExt::ONE)),
                ("b sum", &|p| p.tamper_for_test(|i, _, _, _| i.b_sums[0] ^= BinExt::ONE)),
                ("bit round", &|p| p.tamper_for_test(|i, _, _, _| i.bit_rounds[2][0] ^= BinExt::ONE)),
                ("seg val", &|p| p.tamper_for_test(|i, _, _, _| i.seg_val ^= BinExt::ONE)),
                ("mask val", &|p| p.tamper_for_test(|i, _, _, _| i.mask_val ^= BinExt::ONE)),
                ("opened product", &|p| p.tamper_for_test(|_, _, _, o| o[0] ^= BinExt::ONE)),
            ];
            for (name, f) in tampers {
                let err = harness::run_changed(&layout, &words, &co, Variant::default(), f).unwrap_err();
                assert!(err.starts_with("finish: "), "{shape:?} {name}: {err}");
            }

            // A false product fails the first layer of the product tree: the checks before it are
            // the variable-base tree's layers, the Frobenius step and the base tree's layers.
            let mut bad = words.clone();
            let c_word = layout.word_range(co.seg).start + shape.a_words() + shape.b_words();
            bad[c_word] ^= 1 << 7;
            harness::false_table_outcomes(&layout, &bad, &co, tree_vars(shape.b_bits) + 1 + tree_vars(shape.a_bits));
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
        let tampers: [(&str, &dyn Fn(&mut HP)); 3] = [
            ("second base root", &|p| p.tamper_for_test(|i, _, _, _| i.base_evals[1] ^= BinExt::ONE)),
            ("column of the second product", &|p| p.tamper_for_test(|i, _, _, _| i.columns[100] ^= BinExt::ONE)),
            ("opened product", &|p| p.tamper_for_test(|_, _, _, o| o[0] ^= BinExt::ONE)),
        ];
        for (name, f) in tampers {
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
                assert_eq!(co.row(k * count + x), row.iter().map(|&t| (base + 8 * x as u64) as u32 + t).collect::<Vec<_>>());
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
            let points: Vec<Vec<BinExt>> = (0..3).map(|_| (0..n).map(|_| ext()).collect()).collect();
            let wb: Vec<BinExt> = (0..co.plan.row_words).map(|_| ext()).collect();
            let m = layout.segment(co.seg).vars - 6;
            let rho: Vec<BinExt> = (0..m).map(|_| ext()).collect();
            let eqs: Vec<Vec<BinExt>> = points.iter().map(|p| eq_table(p)).collect();
            let omega = co.gather_weights([&eqs[0], &eqs[1], &eqs[2]], &wb, 1 << m);
            let explicit = dot_par(&omega, &eq_table(&rho));
            assert_eq!(co.gather_weight_at([&points[0], &points[1], &points[2]], &wb, &rho), explicit, "{count} at {base}");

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
}

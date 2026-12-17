//! Integer multiplication of committed words, argued in the exponent of `GF(2^320)^*`
//! ([`IntMulCo`]), and the RFC 8439 Poly1305 step helpers ([`Poly1305Step`]).
//!
//! # Relation
//!
//! A row names three runs of bits of one segment of 64-bit words: `a` (`a_bits` bits), `b`
//! (`b_bits`) and `c` (`c_bits`), each a little-endian run of whole words read in place (the last
//! word of a run may be used in part). The coprocessor enforces, for every row,
//!
//! `a * b = c` over the integers,
//!
//! for any [`MulShape`] with `a_bits + b_bits <= 320` and `c_bits <= 319`. Nothing is committed
//! for the argument per row: no copy of the operands, no power of the generator. Per run it uses
//! one mask segment of `b_bits` 512-bit slots ([`MulShape::mask_segment_vars`]).
//!
//! # Argument
//!
//! With `g` of order `2^320 - 1` ([`verify_generator_order`]) and `sel(z, v) = 1 + z (v + 1)`,
//! three product trees over `2^n` rows `x`:
//!
//! * base: `Abar[x] = prod_s sel(a[x, s], g^(2^(s + b_bits - 1))) = g^(a 2^(b_bits - 1))`;
//! * variable base: `V[x] = prod_i sel(b[x, i], g^(a 2^i)) = g^(a b)`;
//! * product: `C[x] = prod_s sel(c[x, s], g^(2^s)) = g^c`.
//!
//! `V = C` on every row is the relation modulo the order, and the shape bounds make it exact
//! (Lean `Dsig.Spine.IntMulExponent.row_exact`). The reduction, after Binius64's (blueprint
//! section 4.5), with the Frobenius step turned so that it never squares a hidden value:
//!
//! 1. **Root.** At a random row point `r0` the prover sends `y0`, claimed to be both `V~(r0)` and
//!    `C~(r0)`.
//! 2. **Trees.** A binary-tree grand-product GKR ([`prove_tree`]) reduces a root claim to one
//!    claim on the tree's leaves: for the variable-base tree from `(r0, y0)` to `LV~(rho, r1)`.
//! 3. **Leaf columns.** The prover sends `sHat_i = LV~(i, r1) + q_i` for every bit `i`, in the
//!    clear: `q_i` is slot `i` of the mask segment, committed with the table and used nowhere
//!    else in the clear, so `sHat_i` is uniform. That the columns interpolate to the tree's leaf
//!    claim is a linear claim on the mask.
//! 4. **Frobenius step.** `j = b_bits - 1 - i` squarings of column `i` are a sum over rows of
//!    `1 + b[x, i] (Abar[x] + 1)` with the row weights squared `j` times (Lean
//!    `twisted_leaf_column`). The verifier squares the public `sHat_i`; the squarings of `q_i`
//!    are a linear form in the mask bits (`masked_twist`), whose batched value the prover sends.
//!    One degree-3 sum-check over rows, batched over `i` by `eq(gamma, i)`, ends in `Abar~(r2)`
//!    and the per-bit `b~(i, r2)`.
//! 5. **Base and product trees**, from `(r2, Abar~(r2))` and `(r0, y0)`. The prover sends the
//!    per-bit evaluations of `a` and `c` at the trees' row points; the verifier rebuilds the leaf
//!    claims from them and the public constants.
//! 6. **Gather.** The per-bit evaluations of the three operands, combined at one random bit and
//!    word-slot point, are one sum over the segment's words of `Omega[w] * bits~(theta, w)`,
//!    with `Omega[w]` the sum over the rows and slots that read word `w` of the row weight. One
//!    degree-2 sum-check gives the claim on the segment. A second one gives the mask's claim.
//!
//! The verifier takes one product of two sent values per tree layer and one for the Frobenius
//! step, and is otherwise linear in what the prover sent, so the coprocessor runs unchanged in
//! the hiding mode ([`crate::hidden`]).
//!
//! # Soundness
//!
//! A false relation makes `V != C` as vectors, so `y0` differs from `V~(r0)` or `C~(r0)` except on
//! `n / 2^320` of the `r0`. A false claim survives a tree layer of `d` variables with
//! probability at most `(3 d + 1) / 2^320`, the column batching `ceil(log2 b_bits) / 2^320`, the
//! Frobenius sum-check `3 n / 2^320`, the bit point and the gather's batching
//! `(max tree depth + 2) / 2^320`, the gather `2 m / 2^320` for `2^m` words, the mask reduction
//! `(1 + 2 (ceil(log2 b_bits) + 9)) / 2^320`. The sum is Lean `errorNumerator` over `2^320`.
//! The row's map to words is bound into the transcript by its digest before the first challenge.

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

/// `g^(v 2^(8 m))` for byte position `m < 40` and byte `v`.
fn g_bytes() -> &'static Vec<[BinExt; 256]> {
    static TAB: OnceLock<Vec<[BinExt; 256]>> = OnceLock::new();
    TAB.get_or_init(|| {
        let g2 = g_pow2();
        (0..ORDER_BITS / 8)
            .map(|m| {
                let mut tab = [BinExt::ONE; 256];
                for v in 1usize..256 {
                    tab[v] = tab[v & (v - 1)] * g2[8 * m + v.trailing_zeros() as usize];
                }
                tab
            })
            .collect()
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
// Shape, errors and the coprocessor
// ------------------------------------------------------------------------------------------------

/// Bit widths of the three operands of a row: `a * b = c` with `a < 2^a_bits`, `b < 2^b_bits`,
/// `c < 2^c_bits`.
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

/// Variables of the word-slot index of an operand of `words` words.
const fn slot_vars(words: usize) -> usize {
    words.next_power_of_two().trailing_zeros() as usize
}

impl MulShape {
    /// `64 x 64 -> 128`: one word times one word is two words.
    pub const WORD: Self = Self { a_bits: 64, b_bits: 64, c_bits: 128 };
    /// `128 x 128 -> 256`: two words times two words is four words.
    pub const WIDE: Self = Self { a_bits: 128, b_bits: 128, c_bits: 256 };

    /// Neither side of `g^(a b) = g^c` reaches the order `2^320 - 1`
    /// (Lean `Dsig.Spine.IntMulExponent.row_exact`).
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

    const fn ka(&self) -> usize {
        tree_vars(self.a_bits)
    }

    const fn kb(&self) -> usize {
        tree_vars(self.b_bits)
    }

    const fn kc(&self) -> usize {
        tree_vars(self.c_bits)
    }

    /// Variables of the mask segment: one 512-bit slot per bit of `b`.
    pub const fn mask_segment_vars(&self) -> usize {
        self.kb() + MASK_SLOT_VARS
    }

    /// `[(first slot in a row, bits, words)]` of `a`, `b`, `c`.
    const fn operands(&self) -> [(usize, usize, usize); 3] {
        [
            (0, self.a_bits, self.a_words()),
            (self.a_words(), self.b_bits, self.b_words()),
            (self.a_words() + self.b_words(), self.c_bits, self.c_words()),
        ]
    }

    /// Challenges of the word-slot point shared by the three operands.
    const fn zeta_vars(&self) -> usize {
        let (a, b, c) = (slot_vars(self.a_words()), slot_vars(self.b_words()), slot_vars(self.c_words()));
        let ab = if a > b { a } else { b };
        if ab > c { ab } else { c }
    }
}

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
    /// The base tree or its leaf claim rejected.
    BaseGkr,
    /// The product tree or its leaf claim rejected.
    ProdGkr,
    /// The gather onto the word segment failed.
    Gather,
    /// The mask reduction failed.
    Mask,
}

/// Integer multiplication rows over the words of segment `seg`, in place, with the mask segment
/// `mask` ([`MulShape::mask_segment_vars`] variables, filled by [`IntMulCo::fill_mask`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulCo {
    pub shape: MulShape,
    pub seg: SegId,
    pub mask: SegId,
    /// [`MulShape::row_words`] word indices of `seg` per row.
    rows: Vec<u32>,
    log_n: usize,
    digest: [u8; 32],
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

impl IntMulCo {
    /// Rows `rows` (`shape.row_words()` word indices of segment `seg` each: `a`, `b`, `c`,
    /// little-endian) over the segments named `seg` and `mask`.
    pub fn new(layout: &Layout, seg: &str, mask: &str, shape: MulShape, rows: Vec<u32>) -> Result<Self, IntMulError> {
        let seg = layout.id(seg).ok_or(IntMulError::Segment)?;
        let mask = layout.id(mask).ok_or(IntMulError::Segment)?;
        let rw = shape.row_words();
        if !shape.valid() || rows.is_empty() || !rows.len().is_multiple_of(rw) {
            return Err(IntMulError::Segment);
        }
        let seg_vars = layout.segment(seg).vars;
        if seg_vars < 6 || layout.segment(mask).vars != shape.mask_segment_vars() {
            return Err(IntMulError::Segment);
        }
        let words = 1u64 << (seg_vars - 6);
        if rows.iter().any(|&w| u64::from(w) >= words) {
            return Err(IntMulError::Segment);
        }
        let log_n = (rows.len() / rw).next_power_of_two().trailing_zeros() as usize;
        let mut buf = Vec::with_capacity(4 * rows.len());
        for &w in &rows {
            buf.extend_from_slice(&w.to_le_bytes());
        }
        let mut digest = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        Ok(Self { shape, seg, mask, rows, log_n, digest })
    }

    /// Number of rows.
    pub fn rows(&self) -> usize {
        self.rows.len() / self.shape.row_words()
    }

    /// The word indices of row `x`.
    pub fn row(&self, x: usize) -> &[u32] {
        let rw = self.shape.row_words();
        &self.rows[x * rw..(x + 1) * rw]
    }

    /// Fill the mask segment with random words. The run's `b_bits` masks are the first 320 bits
    /// of its first `b_bits` 512-bit slots; no check reads the other bits, which are random too so
    /// that the segment is uniform as a whole. In the transparent mode any content is sound (the
    /// masks then hide nothing); the hiding mode needs them uniform.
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
        t.absorb_words(
            LABEL,
            &[
                self.shape.a_bits as u64,
                self.shape.b_bits as u64,
                self.shape.c_bits as u64,
                self.rows() as u64,
                self.seg.0 as u64,
                self.mask.0 as u64,
            ],
        );
        t.absorb_digest32(LABEL_ROWS, &self.digest);
        Ok(())
    }

    /// The words of an operand, densely: `out[u][x]` is word `off + u` of row `x`, zero for a
    /// padding row.
    fn operand(&self, seg_words: &[u64], off: usize, words: usize) -> Vec<Vec<u64>> {
        let rw = self.shape.row_words();
        (0..words)
            .map(|u| {
                par::map_range(1usize << self.log_n, 1 << 12, |x| match self.rows.get(x * rw + off + u) {
                    Some(&w) => seg_words[w as usize],
                    None => 0,
                })
            })
            .collect()
    }

    /// `g^a` for every row, from the byte tables.
    fn base_powers(&self, a: &[Vec<u64>]) -> Vec<BinExt> {
        let tabs = g_bytes();
        let la = self.shape.a_bits;
        let mut out = vec![BinExt::ONE; 1 << self.log_n];
        par::for_each_aligned_chunk_mut(&mut out, ROW_BLOCK, 4, |off, chunk| {
            let mut factor = [BinExt::ONE; ROW_BLOCK];
            let mut prod = [BinExt::ONE; ROW_BLOCK];
            for (q, block) in chunk.chunks_mut(ROW_BLOCK).enumerate() {
                let x0 = off + q * ROW_BLOCK;
                let rows = block.len();
                for m in 0..la.div_ceil(8) {
                    for (r, f) in factor[..rows].iter_mut().enumerate() {
                        let mut byte = (a[m / 8][x0 + r] >> (8 * (m % 8))) & 0xFF;
                        if 8 * m + 8 > la {
                            byte &= (1u64 << (la - 8 * m)) - 1;
                        }
                        *f = tabs[m][byte as usize];
                    }
                    mul_slice(block, &factor[..rows], &mut prod[..rows]);
                    block.copy_from_slice(&prod[..rows]);
                }
            }
        });
        out
    }

    /// The leaves `sel(bit, consts[s])` of a fixed-base tree over the operand `words` of `bits`
    /// bits, in the layout of [`build_tree`].
    fn fixed_leaves(&self, words: &[Vec<u64>], bits: usize, k: usize, consts: &[BinExt]) -> Vec<BinExt> {
        let rows = 1usize << self.log_n;
        let mut leaves = vec![BinExt::ONE; rows << k];
        par::for_each_aligned_chunk_mut(&mut leaves, rows, 1, |at, chunk| {
            for (q, col) in chunk.chunks_mut(rows).enumerate() {
                let s = leaf_slot(at / rows + q, k);
                if s < bits {
                    select_column(col, &words[s / 64], s % 64, consts[s]);
                }
            }
        });
        leaves
    }

    /// The leaves `sel(b[x, i], g^(a 2^i))` of the variable-base tree, in the layout of
    /// [`build_tree`]: column `i` is the column of powers `g^(a 2^i)`, each the square of the last.
    fn var_leaves(&self, b: &[Vec<u64>], base: Vec<BinExt>) -> Vec<BinExt> {
        let (kb, lb) = (self.shape.kb(), self.shape.b_bits);
        let rows = 1usize << self.log_n;
        let mut leaves = vec![BinExt::ONE; rows << kb];
        let mut pw = base;
        let mut sq = vec![BinExt::ZERO; rows];
        for i in 0..lb {
            let col = &mut leaves[leaf_slot(i, kb) << self.log_n..][..rows];
            let word = &b[i / 64];
            par::for_each_chunk_mut(col, 1 << 10, |at, part| {
                for (r, leaf) in part.iter_mut().enumerate() {
                    *leaf = select(bit_mask(word[at + r], i % 64), pw[at + r]);
                }
            });
            if i + 1 < lb {
                par::for_each_chunk_mut(&mut sq, GRAIN, |at, part| {
                    let src = &pw[at..at + part.len()];
                    mul_slice(src, src, part);
                });
                core::mem::swap(&mut pw, &mut sq);
            }
        }
        leaves
    }

    /// `sum_x eq[x] bit[x, s]` for every bit `s` of the operand `words`.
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

    /// `Omega[w]`: the sum over the rows and slots that read word `w` of
    /// `coef_op * eq_op[x] * eq(zeta, slot)`, for the three operands' row tables `eqs`.
    fn gather_weights(&self, eqs: [&[BinExt]; 3], zeta: &[BinExt], eta: BinExt, seg_word_count: usize) -> Vec<BinExt> {
        let rw = self.shape.row_words();
        let mut omega = vec![BinExt::ZERO; seg_word_count];
        let mut coef = BinExt::ONE;
        for ((off, _, words), eq) in self.shape.operands().into_iter().zip(eqs) {
            let z: Vec<BinExt> = eq_table(&zeta[..slot_vars(words)]).into_iter().map(|e| e * coef).collect();
            for (u, &zu) in z.iter().enumerate().take(words) {
                let mut scaled = vec![BinExt::ZERO; self.rows()];
                par::for_each_chunk_mut(&mut scaled, GRAIN, |at, part| scale_slice(zu, &eq[at..at + part.len()], part));
                for (row, &v) in self.rows.chunks_exact(rw).zip(&scaled) {
                    omega[row[off + u] as usize] ^= v;
                }
            }
            coef *= eta;
        }
        omega
    }

    /// `Omega~(rho_w)` from the same data, for the verifier.
    fn gather_weight_at(&self, points: [&[BinExt]; 3], zeta: &[BinExt], eta: BinExt, rho_w: &[BinExt]) -> BinExt {
        let eq_w = eq_table(rho_w);
        let eqs = points.map(eq_table);
        let omega = self.gather_weights([&eqs[0], &eqs[1], &eqs[2]], zeta, eta, eq_w.len());
        dot_par(&omega, &eq_w)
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

/// Reduce `claim`, the roots' extension at `point`, to a claim on the leaves: per level, a
/// sum-check of `sum_y eq(point, y) a[y] b[y]` over the level's halves `a`, `b`, sent as the
/// cubic `[c0, c2, c3]`, then the two child evaluations and a line challenge, which becomes the
/// point's next coordinate. Returns the leaf point (the row point, then the leaf-slot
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

/// The leaf-slot coordinates of a tree's leaf point, from the lowest bit of the slot.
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
    /// Prove `sum_x sum_i W_i(x) (1 + b_i(x) (Abar(x) + 1))` with
    /// `W_i(x) = eq(gamma, i) eq(r1, x)^(2^(b_bits - 1 - i))`, rounds sent as cubics `[c0, c2, c3]`.
    /// Returns the rounds, the point `r2` and `Abar~(r2)`.
    fn prove_twist(
        &self,
        bw: &[Vec<u64>],
        eq_r1: &[BinExt],
        eq_gamma: &[BinExt],
        abar: &[BinExt],
        tx: &mut Tx<'_>,
    ) -> (Vec<[BinExt; 3]>, Vec<BinExt>, BinExt) {
        let lb = self.shape.b_bits;
        let n = self.log_n;

        // `w[x lb + i] = W_i(x)`; its sum over `i` is the multilinear `u`.
        let mut w = vec![BinExt::ZERO; lb << n];
        par::for_each_aligned_chunk_mut(&mut w, lb * ROW_BLOCK, 1, |off, chunk| {
            let mut e = [BinExt::ZERO; ROW_BLOCK];
            let mut tmp = [BinExt::ZERO; ROW_BLOCK];
            for (q, block) in chunk.chunks_mut(lb * ROW_BLOCK).enumerate() {
                let x0 = off / lb + q * ROW_BLOCK;
                let rows = block.len() / lb;
                e[..rows].copy_from_slice(&eq_r1[x0..x0 + rows]);
                for i in (0..lb).rev() {
                    scale_slice(eq_gamma[i], &e[..rows], &mut tmp[..rows]);
                    for r in 0..rows {
                        block[r * lb + i] = tmp[r];
                    }
                    if i > 0 {
                        mul_slice(&e[..rows], &e[..rows], &mut tmp[..rows]);
                        e[..rows].copy_from_slice(&tmp[..rows]);
                    }
                }
            }
        });
        let mut u = par::map_range(1usize << n, 64, |x| w[x * lb..(x + 1) * lb].iter().fold(BinExt::ZERO, |acc, &v| acc ^ v));
        let mut ab = abar.to_vec();
        // The bit columns after the first round, `bf[x lb + i]`.
        let mut bf: Vec<BinExt> = Vec::new();
        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);
        let grain = (GRAIN / lb).max(4);
        for round in 0..n {
            let pairs = ab.len() / 2;
            let msg = par::fold_range(
                pairs,
                grain,
                || [BinExt::ZERO; 3],
                |acc, p| {
                    let (w0, w1) = (&w[2 * p * lb..(2 * p + 1) * lb], &w[(2 * p + 1) * lb..(2 * p + 2) * lb]);
                    // `G(X) = sum_i W_i(X) b_i(X) = g0 + g1 X + g2 X^2` on this pair of rows.
                    let (g0, g_one, g2) = if round == 0 {
                        let (mut g0, mut g_one, mut g2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                        for i in 0..lb {
                            let (b0, b1) = (bw[i / 64][2 * p], bw[i / 64][2 * p + 1]);
                            g0 ^= masked(bit_mask(b0, i % 64), w0[i]);
                            g_one ^= masked(bit_mask(b1, i % 64), w1[i]);
                            g2 ^= masked(bit_mask(b0 ^ b1, i % 64), w0[i] ^ w1[i]);
                        }
                        (g0, g_one, g2)
                    } else {
                        let (b0, b1) = (&bf[2 * p * lb..(2 * p + 1) * lb], &bf[(2 * p + 1) * lb..(2 * p + 2) * lb]);
                        let [g0, g2] = pair_dot_diff(w0, w1, b0, b1);
                        (g0, dot(w1, b1), g2)
                    };
                    let g1 = g_one ^ g0 ^ g2;
                    // `(a0 + da X)` is `Abar(X) + 1`.
                    let (a0, da) = (ab[2 * p] ^ BinExt::ONE, ab[2 * p] ^ ab[2 * p + 1]);
                    let c0 = u[2 * p] ^ (a0 * g0);
                    let c2 = (a0 * g2) ^ (da * g1);
                    let c3 = da * g2;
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
                        for (i, slot) in row.iter_mut().enumerate() {
                            let (b0, b1) = (bw[i / 64][2 * p] >> (i % 64), bw[i / 64][2 * p + 1] >> (i % 64));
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
            ab = fold_par(&ab, r);
        }
        (rounds, point, ab[0])
    }
}

/// The weights of the mask reduction over `(i, t)` at index `(i << 9) | t`:
/// `eq_rho[i] basis(t) + eta eq_gamma[i] basis(t)^(2^(lb - 1 - i))` for `i < lb`, `t < 320`.
fn mask_weights(lb: usize, kb: usize, eq_rho: &[BinExt], eq_gamma: &[BinExt], eta: BinExt) -> Vec<BinExt> {
    let frob = basis_frobenius();
    let slot = 1usize << MASK_SLOT_VARS;
    let mut w = vec![BinExt::ZERO; slot << kb];
    par::for_each_aligned_chunk_mut(&mut w, slot, 1, |off, chunk| {
        for (q, row) in chunk.chunks_exact_mut(slot).enumerate() {
            let i = off / slot + q;
            if i >= lb {
                continue;
            }
            let conj = &frob[ORDER_BITS * (lb - 1 - i)..][..ORDER_BITS];
            let g = eta * eq_gamma[i];
            for t in 0..ORDER_BITS {
                row[t] = (eq_rho[i] * BinExt::basis(t)) ^ (g * conj[t]);
            }
        }
    });
    w
}

/// The extension of [`mask_weights`] at `point = (tau, iota)`.
fn mask_weight_at(lb: usize, eq_rho: &[BinExt], eq_gamma: &[BinExt], eta: BinExt, point: &[BinExt]) -> BinExt {
    let (tau, iota) = point.split_at(MASK_SLOT_VARS);
    let eq_tau = eq_table(tau);
    let eq_iota = eq_table(iota);
    let frob = basis_frobenius();
    let at = |j: usize| dot(&eq_tau[..ORDER_BITS], &frob[ORDER_BITS * j..][..ORDER_BITS]);
    let b0 = at(0);
    let terms = par::map_range(lb, 4, |i| eq_iota[i] * ((eq_rho[i] * b0) ^ (eta * eq_gamma[i] * at(lb - 1 - i))));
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
    /// `sHat_i = LV~(i, r1) + q_i` for `i < b_bits`: public, masked by the mask segment.
    pub columns: Vec<BinExt>,
    /// `sum_i eq(gamma, i) q_i^(2^(b_bits - 1 - i))`.
    pub twist_mask: BinExt,
    /// The Frobenius sum-check's rounds `[c0, c2, c3]`.
    pub twist: Vec<[BinExt; 3]>,
    /// `Abar~(r2)`.
    pub base_eval: BinExt,
    /// `b~(s, r2)` for every bit `s` of the words of `b`.
    pub b_bits: Vec<BinExt>,
    pub base_gkr: GrandProductProof,
    pub prod_gkr: GrandProductProof,
    /// `a~(s, r3)` for every bit `s` of the words of `a`.
    pub a_bits: Vec<BinExt>,
    /// `c~(s, r4)` for every bit `s` of the words of `c`.
    pub c_bits: Vec<BinExt>,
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
        let lists = self.b_bits.len().checked_add(self.a_bits.len())?.checked_add(self.c_bits.len())?;
        let rounds = self
            .twist
            .len()
            .checked_mul(3)?
            .checked_add(self.gather.len().checked_mul(2)?)?
            .checked_add(self.mask_rounds.len().checked_mul(2)?)?;
        // `root`, `twist_mask`, `base_eval`, `seg_val`, `mask_val`.
        trees.checked_add(lists)?.checked_add(rounds)?.checked_add(5)
    }

    /// Products of two sent values the verifier takes: one per tree layer and one for the
    /// Frobenius step.
    pub fn products(&self) -> usize {
        self.var_gkr.layers.len() + self.base_gkr.layers.len() + self.prod_gkr.layers.len() + 1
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
        w.ext(self.base_eval);
        write_list(&mut w, &self.b_bits);
        write_gp(&mut w, &self.base_gkr);
        write_gp(&mut w, &self.prod_gkr);
        write_list(&mut w, &self.a_bits);
        write_list(&mut w, &self.c_bits);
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
        let base_eval = r.ext()?;
        let b_bits = read_list(&mut r)?;
        let base_gkr = read_gp(&mut r)?;
        let prod_gkr = read_gp(&mut r)?;
        let a_bits = read_list(&mut r)?;
        let c_bits = read_list(&mut r)?;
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
            base_eval,
            b_bits,
            base_gkr,
            prod_gkr,
            a_bits,
            c_bits,
            gather,
            seg_val,
            mask_rounds,
            mask_val,
        })
    }
}

/// Field elements a tree GKR of depth `k` over `n` row variables sends: three per round and two
/// children per layer.
const fn tree_sends(n: usize, k: usize) -> usize {
    3 * (k * n + k * (k - 1) / 2) + 2 * k
}

impl Coprocessor for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        let sh = self.shape;
        let (n, m) = (self.log_n, layout.segment(self.seg).vars - 6);
        let (ka, kb, kc) = (sh.ka(), sh.kb(), sh.kc());
        let sends = 1
            + tree_sends(n, kb)
            + 1
            + 3 * n
            + 1
            + 64 * sh.b_words()
            + tree_sends(n, ka)
            + tree_sends(n, kc)
            + 64 * (sh.a_words() + sh.c_words())
            + 2 * m
            + 1
            + 2 * (kb + MASK_SLOT_VARS)
            + 1;
        HiddenShape { sends, products: ka + kb + kc + 1 }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(IntMulProof, Vec<Claim>), IntMulError> {
        tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let seg_words = table.segment(self.seg);
        let mask_words = table.segment(self.mask);
        let sh = self.shape;
        let n = self.log_n;
        let (ka, kb, kc) = (sh.ka(), sh.kb(), sh.kc());
        let (la, lb, lc) = (sh.a_bits, sh.b_bits, sh.c_bits);
        let [(oa, _, wa), (ob, _, wb), (oc, _, wc)] = sh.operands();
        let g2 = g_pow2();
        let (aw, bw, cw) =
            (self.operand(seg_words, oa, wa), self.operand(seg_words, ob, wb), self.operand(seg_words, oc, wc));

        // The three trees.
        let span = crate::slab::Span::now();
        let base_consts: Vec<BinExt> = (0..la).map(|s| g2[(s + lb - 1) % ORDER_BITS]).collect();
        let (a_levels, a_root) = build_tree(self.fixed_leaves(&aw, la, ka, &base_consts), ka);
        let (c_levels, c_root) = build_tree(self.fixed_leaves(&cw, lc, kc, &g2[..lc]), kc);
        let (v_levels, v_root) = build_tree(self.var_leaves(&bw, self.base_powers(&aw)), kb);
        crate::slab::trace("intmul trees", span, format_args!("2^{n} rows, {la} x {lb} -> {lc} bits"));

        // 1. Root.
        let r0 = tx.draw_challenges(n);
        let eq_r0 = eq_table(&r0);
        let y0 = dot_par(&eq_r0, &v_root);
        // The product tree's own root value: `y0` exactly when every row holds.
        let c_r0 = dot_par(&eq_r0, &c_root);
        drop((eq_r0, v_root, c_root));
        let root = tx.send(LABEL_ROOT, &[y0])[0];

        // 2. Variable-base tree and its leaf columns.
        let span = crate::slab::Span::now();
        let (var_gkr, pv, _) = prove_tree(&v_levels, r0.clone(), y0, LABEL_VAR_ROUND, LABEL_VAR_CHILDREN, tx);
        let rho_v = slot_point(&pv, n);
        let eq_r1 = eq_table(&pv[..n]);
        let cols = column_mle(&v_levels[0], kb, lb, &eq_r1);
        drop(v_levels);
        let q: Vec<BinExt> = (0..lb).map(|i| read_ext(&mask_words[8 * i..])).collect();
        let s_hat: Vec<BinExt> = cols.iter().zip(&q).map(|(&s, &q)| s ^ q).collect();
        let columns = tx.send_public(LABEL_COLUMNS, &s_hat);
        crate::slab::trace("intmul variable-base tree", span, format_args!(""));

        // 3. Frobenius step.
        let span = crate::slab::Span::now();
        let gamma = tx.draw_challenges(kb);
        let eq_gamma = eq_table(&gamma);
        let q_gamma = (0..lb).fold(BinExt::ZERO, |acc, i| acc ^ (eq_gamma[i] * frobenius(q[i], lb - 1 - i)));
        let twist_mask = tx.send(LABEL_TWIST_MASK, &[q_gamma])[0];
        let (twist, r2, abar_r2) = self.prove_twist(&bw, &eq_r1, &eq_gamma, &a_root, tx);
        drop(eq_r1);
        let eq_r2 = eq_table(&r2);
        let b_evals = self.column_evals(&bw, &eq_r2);
        let mut finals = vec![abar_r2];
        finals.extend_from_slice(&b_evals);
        let sent = tx.send(LABEL_TWIST_FINALS, &finals);
        let (base_eval, b_bits) = (sent[0], sent[1..].to_vec());
        crate::slab::trace("intmul frobenius step", span, format_args!(""));

        // 4. Base and product trees.
        let span = crate::slab::Span::now();
        let (base_gkr, pa, _) = prove_tree(&a_levels, r2, abar_r2, LABEL_BASE_ROUND, LABEL_BASE_CHILDREN, tx);
        drop((a_levels, a_root));
        let (prod_gkr, pc, _) = prove_tree(&c_levels, r0, c_r0, LABEL_PROD_ROUND, LABEL_PROD_CHILDREN, tx);
        drop(c_levels);
        let eq_r3 = eq_table(&pa[..n]);
        let eq_r4 = eq_table(&pc[..n]);
        let mut evals = self.column_evals(&aw, &eq_r3);
        evals.extend(self.column_evals(&cw, &eq_r4));
        let sent = tx.send(LABEL_BITS, &evals);
        let (a_bits, c_bits) = (sent[..64 * wa].to_vec(), sent[64 * wa..].to_vec());
        crate::slab::trace("intmul fixed-base trees", span, format_args!(""));

        // 5. Gather onto the word segment.
        let span = crate::slab::Span::now();
        let theta = tx.draw_challenges(6);
        let zeta = tx.draw_challenges(sh.zeta_vars());
        let eta = tx.draw_challenge();
        let eq_theta: [BinExt; 64] = eq_table(&theta).try_into().expect("64 bit weights");
        let bit_map = WordBitMap::new(&eq_theta);
        let word_vals = par::map_range(seg_words.len(), 1 << 10, |w| bit_map.eval(seg_words[w]));
        let omega = self.gather_weights([&eq_r3, &eq_r2, &eq_r4], &zeta, eta, seg_words.len());
        let (gather, rho_w, seg_eval) = prove_quad(omega, word_vals, LABEL_GATHER, tx);
        let seg_point: Vec<BinExt> = theta.iter().chain(&rho_w).copied().collect();
        debug_assert_eq!(seg_eval, mle_eval_bits(seg_words, &seg_point));
        let seg_val = tx.send(LABEL_GATHER_VAL, &[seg_eval])[0];

        // 6. Mask reduction.
        let eta_m = tx.draw_challenge();
        let w_mask = mask_weights(lb, kb, &eq_table(&rho_v), &eq_gamma, eta_m);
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
                base_eval,
                b_bits,
                base_gkr,
                prod_gkr,
                a_bits,
                c_bits,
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
        let sh = self.shape;
        let (n, m) = (self.log_n, layout.segment(self.seg).vars - 6);
        let (ka, kb, kc) = (sh.ka(), sh.kb(), sh.kc());
        let (la, lb, lc) = (sh.a_bits, sh.b_bits, sh.c_bits);
        let [(_, _, wa), (_, _, wb), (_, _, wc)] = sh.operands();
        if proof.columns.len() != lb
            || proof.twist.len() != n
            || proof.b_bits.len() != 64 * wb
            || proof.a_bits.len() != 64 * wa
            || proof.c_bits.len() != 64 * wc
            || proof.gather.len() != m
            || proof.mask_rounds.len() != kb + MASK_SLOT_VARS
        {
            return Err(IntMulError::ProofShape);
        }
        let g2 = g_pow2();
        let one = || A::V::from(BinExt::ONE);

        // 1. Root.
        let r0 = t.challenge_exts(n);
        let y0 = a.recv(t, LABEL_ROOT, &[proof.root]).pop().expect("one value");

        // 2. Variable-base tree; the columns interpolate to its leaf claim up to the masks:
        // `sv + 1 + sum_i eq(rho, i) (sHat_i + 1) = sum_i eq(rho, i) q_i`.
        let (pv, sv) = verify_tree(a, kb, r0.clone(), y0.clone(), &proof.var_gkr, LABEL_VAR_ROUND, LABEL_VAR_CHILDREN, t)
            .ok_or(IntMulError::VarGkr)?;
        let r1 = &pv[..n];
        t.absorb_ext(LABEL_COLUMNS, &proof.columns);
        let eq_rho_v = eq_table(&slot_point(&pv, n));
        let interp_public =
            (0..lb).fold(BinExt::ONE, |acc, i| acc ^ (eq_rho_v[i] * (proof.columns[i] ^ BinExt::ONE)));
        let interp = sv + A::V::from(interp_public);

        // 3. Frobenius step.
        let gamma = t.challenge_exts(kb);
        let eq_gamma = eq_table(&gamma);
        let q_gamma = a.recv(t, LABEL_TWIST_MASK, &[proof.twist_mask]).pop().expect("one value");
        let twist_public =
            (0..lb).fold(BinExt::ZERO, |acc, i| acc ^ (eq_gamma[i] * frobenius(proof.columns[i], lb - 1 - i)));
        let mut claim = q_gamma.clone() + A::V::from(twist_public);
        let mut r2 = Vec::with_capacity(n);
        for msg in &proof.twist {
            let msg = a.recv(t, LABEL_TWIST, msg);
            let r = t.challenge_ext();
            claim = cubic_step(claim, &msg, r);
            r2.push(r);
        }
        let mut finals = vec![proof.base_eval];
        finals.extend_from_slice(&proof.b_bits);
        let finals = a.recv(t, LABEL_TWIST_FINALS, &finals);
        let (base_eval, b_evals) = (finals[0].clone(), &finals[1..]);
        // `W_i(r2) = eq(gamma, i) eq(r1^(2^(lb - 1 - i)), r2)`.
        let mut twisted = r1.to_vec();
        let mut weight_sum = BinExt::ZERO;
        let mut weighted_bits = A::V::from(BinExt::ZERO);
        for i in (0..lb).rev() {
            let w_i = eq_gamma[i] * eq_eval(&twisted, &r2);
            weight_sum ^= w_i;
            weighted_bits = weighted_bits + b_evals[i].clone() * w_i;
            for c in &mut twisted {
                *c = c.square();
            }
        }
        let prod = a.mul(weighted_bits, base_eval.clone() + one());
        if !a.zero(claim + A::V::from(weight_sum) + prod) {
            return Err(IntMulError::Twist);
        }

        // 4. Base and product trees and their leaf claims:
        // `leaf + 1 = sum_{s < bits} eq(rho, s) (const_s + 1) bit~(s)`.
        let (pa, sa) = verify_tree(a, ka, r2.clone(), base_eval, &proof.base_gkr, LABEL_BASE_ROUND, LABEL_BASE_CHILDREN, t)
            .ok_or(IntMulError::BaseGkr)?;
        let (pc, sc) = verify_tree(a, kc, r0, y0, &proof.prod_gkr, LABEL_PROD_ROUND, LABEL_PROD_CHILDREN, t)
            .ok_or(IntMulError::ProdGkr)?;
        let mut bits = proof.a_bits.clone();
        bits.extend_from_slice(&proof.c_bits);
        let bits = a.recv(t, LABEL_BITS, &bits);
        let (a_evals, c_evals) = bits.split_at(64 * wa);
        let eq_rho_a = eq_table(&slot_point(&pa, n));
        let mut acc = sa + one();
        for s in 0..la {
            acc = acc + a_evals[s].clone() * (eq_rho_a[s] * (g2[(s + lb - 1) % ORDER_BITS] ^ BinExt::ONE));
        }
        if !a.zero(acc) {
            return Err(IntMulError::BaseGkr);
        }
        let eq_rho_c = eq_table(&slot_point(&pc, n));
        let mut acc = sc + one();
        for s in 0..lc {
            acc = acc + c_evals[s].clone() * (eq_rho_c[s] * (g2[s] ^ BinExt::ONE));
        }
        if !a.zero(acc) {
            return Err(IntMulError::ProdGkr);
        }

        // 5. Gather.
        let theta = t.challenge_exts(6);
        let zeta = t.challenge_exts(sh.zeta_vars());
        let eta = t.challenge_ext();
        let eq_theta = eq_table(&theta);
        let mut target = A::V::from(BinExt::ZERO);
        let mut coef = BinExt::ONE;
        for (evals, words) in [(a_evals, wa), (b_evals, wb), (c_evals, wc)] {
            let eq_slot = eq_table(&zeta[..slot_vars(words)]);
            for (s, e) in evals.iter().enumerate() {
                target = target + e.clone() * (coef * eq_slot[s / 64] * eq_theta[s % 64]);
            }
            coef *= eta;
        }
        let (rho_w, f_gather) =
            hidden::verify_quad_rounds(a, t, LABEL_GATHER, target, &proof.gather, m).ok_or(IntMulError::ProofShape)?;
        let seg_val = a.recv(t, LABEL_GATHER_VAL, &[proof.seg_val]).pop().expect("one value");
        let omega_at = self.gather_weight_at([&pa[..n], &r2, &pc[..n]], &zeta, eta, &rho_w);
        if !a.zero(f_gather + seg_val.clone() * omega_at) {
            return Err(IntMulError::Gather);
        }

        // 6. Mask reduction: `interp + eta q_gamma` is the mask bits against `mask_weights`.
        let eta_m = t.challenge_ext();
        let (tau, f_mask) =
            hidden::verify_quad_rounds(a, t, LABEL_MASK, interp + q_gamma * eta_m, &proof.mask_rounds, kb + MASK_SLOT_VARS)
                .ok_or(IntMulError::ProofShape)?;
        let mask_val = a.recv(t, LABEL_MASK_VAL, &[proof.mask_val]).pop().expect("one value");
        if !a.zero(f_mask + mask_val.clone() * mask_weight_at(lb, &eq_rho_v, &eq_gamma, eta_m, &tau)) {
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
            ("base eval", Box::new(move |p| p.base_eval ^= one)),
            ("b bit", Box::new(move |p| p.b_bits[63] ^= one)),
            ("base children", Box::new(move |p| p.base_gkr.layers[2].children[1] ^= one)),
            ("prod round", Box::new(move |p| p.prod_gkr.layers[3].rounds[1][0] ^= one)),
            ("a bit", Box::new(move |p| p.a_bits[0] ^= one)),
            ("c bit", Box::new(move |p| p.c_bits[127] ^= one)),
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
            let tampers: [(&str, &dyn Fn(&mut HP)); 8] = [
                ("root", &|p| p.tamper_for_test(|i, _, _, _| i.root ^= BinExt::ONE)),
                ("var children", &|p| p.tamper_for_test(|i, _, _, _| i.var_gkr.layers[0].children[0] ^= BinExt::ONE)),
                ("column", &|p| p.tamper_for_test(|i, _, _, _| i.columns[0] ^= BinExt::ONE)),
                ("twist mask", &|p| p.tamper_for_test(|i, _, _, _| i.twist_mask ^= BinExt::ONE)),
                ("b bit", &|p| p.tamper_for_test(|i, _, _, _| i.b_bits[1] ^= BinExt::ONE)),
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
            harness::false_table_outcomes(&layout, &bad, &co, shape.kb() + 1 + shape.ka());
        }
    }
}

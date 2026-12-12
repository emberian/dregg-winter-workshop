//! `GF(2^320)^*` 130×130-bit unsigned integer multiplication coprocessors ([`IntMulCo`] and
//! [`IntMulZkCo`]) and RFC 8439 Poly1305 step helper ([`Poly1305Step`] / [`Poly1305Block`]).
//!
//! Proves a batch of `N = 2^log_n` unsigned 130×130-bit integer multiplications `a_i * b_i = c_i`
//! with `a_i, b_i in [0, 2^130)` and `c_i in [0, 2^260)` over `GF(2^320)^*` (order
//! `2^320 - 1 > 2 * 2^260`, so zero wraparound checks are required). Also embeds 64×64→128
//! unsigned multiplication directly via [`IntMulInstance::from_u64`].
//!
//! # Algebraic reduction (shared by [`IntMulCo`] and [`IntMulZkCo`])
//!
//! With `g = GENERATOR` of order `2^320 - 1` (certified against `ORDER_FACTORS`):
//!
//! 1. **Base exponent GKR (`BaseGKR`, `prod_vars = 8`, output = `1`):**
//!    `S_{i, 0} * prod_{j=0..129} ((g^{-2^j} - 1) a_{i, j} + 1) = 1`, which uniquely pins
//!    `S_{i, 0} = g^{a_i}` because `g^{-a_i} != 0`. In [`IntMulMode::FixedBase`], `a` and `S_0`
//!    are committed ONCE (`320` bits total for all `N` multiplications).
//! 2. **Frobenius squaring linearity (0 extra committed words):**
//!    Since `x -> x^2` is `GF(2)`-linear in `GF(2^320)`, every squaring-chain power
//!    `S_{i, k} = S_{i, 0}^{2^k} = sum_{t=0}^{319} s_{i, t} * basis(t)^{2^k}` is a public linear
//!    function of the 320 committed bits of `S_{i, 0}`.
//! 3. **Product GKR (`MulGKR`, `prod_vars = 9`, output = `1`):**
//!    `prod_{k=0..129} ((S_{i, k} - 1) b_{i, k} + 1) * prod_{l=0..259} ((g^{-2^l} - 1) c_{i, l} + 1) = 1`
//!    holds iff `g^{a_i b_i - c_i} = 1` iff `a_i b_i = c_i` exactly over the integers.
//! 4. **Leaf & bilinear reduction:**
//!    * [`IntMulCo`] (transparent): runs on a `SLOT_VARS + log_n`-bit segment (no blinding half,
//!      2x smaller than [`IntMulZkCo`]) with plain `bitz_gkr`, a degree-3 bilinear sumcheck, and
//!      a degree-2 linear sumcheck reducing to one [`Claim`].
//!    * [`IntMulZkCo`] (hiding): adds a `b = 1` blinding half whose quarters 0–2 hide `Q`, `v_S`,
//!      `v_b` while quarter 3 hides the final [`Blinding::Segment`] claim.

use std::sync::OnceLock;

use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold, mle_eval_bits};
use dsig_binfield::zk_bitpcs::{eq_spans_gf320, spans_gf320};
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};
use dsig_ring_switch::bitz_bridge::{GENERATOR, ORDER_FACTORS, U256, g_pow};
use dsig_ring_switch::bitz_gkr::{
    self, GpLayer, GrandProductProof, ZkGkrLayout, ZkGkrMasks, ZkGkrQueries, ZkGrandProductProof,
    lde_mask_eval, zk_gkr_layout, zk_gkr_queries, zk_layer_degrees,
};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};
use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};

const LABEL: &[u8] = b"dsig-spine/intmul";
const LABEL_BASE_GKR: &[u8] = b"dsig-spine/intmul/base-gkr";
const LABEL_MUL_GKR: &[u8] = b"dsig-spine/intmul/mul-gkr";
const LABEL_QHAT: &[u8] = b"dsig-spine/intmul/qhat";
const LABEL_BILIN: &[u8] = b"dsig-spine/intmul/bilin";
const LABEL_BILIN_FINALS: &[u8] = b"dsig-spine/intmul/bilin-finals";
const LABEL_LINEAR: &[u8] = b"dsig-spine/intmul/linear";
const LABEL_FINAL: &[u8] = b"dsig-spine/intmul/final";

const LABEL_PLAIN: &[u8] = b"dsig-spine/intmul/plain";
const LABEL_PLAIN_BASE_GKR: &[u8] = b"dsig-spine/intmul/plain/base-gkr";
const LABEL_PLAIN_MUL_GKR: &[u8] = b"dsig-spine/intmul/plain/mul-gkr";
const LABEL_PLAIN_Q: &[u8] = b"dsig-spine/intmul/plain/q";
const LABEL_PLAIN_BILIN: &[u8] = b"dsig-spine/intmul/plain/bilin";
const LABEL_PLAIN_BILIN_FINALS: &[u8] = b"dsig-spine/intmul/plain/bilin-finals";
const LABEL_PLAIN_LINEAR: &[u8] = b"dsig-spine/intmul/plain/linear";
const LABEL_PLAIN_FINAL: &[u8] = b"dsig-spine/intmul/plain/final";

const A_BITS: usize = 130;
const B_BITS: usize = 130;
const C_BITS: usize = 260;
const S_BITS: usize = 320;

const OFF_A: usize = 0;
const OFF_B: usize = 130;
const OFF_C: usize = 260;
const OFF_S: usize = 520;

const SLOT_VARS: usize = 10; // 1024 bits per instance slot
const BASE_PROD_VARS: usize = 8; // 256 leaves: 130 for a_i + 1 for S_{i,0} + padding
const MUL_PROD_VARS: usize = 9; // 512 leaves: 130 for b_i + 260 for c_i + padding
const BILIN_K_VARS: usize = 8; // 256 entries for k in 0..130 + blinding k in 1..256

// ------------------------------------------------------------------------------------------------
// Generator helpers & precomputed tables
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

/// Compute `GENERATOR^e` for a 260-bit little-endian integer `e = [u64; 5]` (`e < 2^260`), reusing
/// [`dsig_ring_switch::bitz_bridge::g_pow`] for the low 256 bits and squarings for bits 256..260.
pub fn g_pow_u260(e: &[u64; 5]) -> BinExt {
    let mut acc = g_pow(&U256([e[0], e[1], e[2], e[3]]));
    let hi = e[4] & 0xF;
    if hi != 0 {
        let g256 = g_pow_256();
        let mut cur = g256;
        for bit in 0..4 {
            if (hi >> bit) & 1 == 1 {
                acc *= cur;
            }
            cur = cur.square();
        }
    }
    acc
}

fn g_pow_256() -> BinExt {
    static VAL: OnceLock<BinExt> = OnceLock::new();
    *VAL.get_or_init(|| {
        let mut x = GENERATOR;
        for _ in 0..256 {
            x = x.square();
        }
        x
    })
}

/// Precomputed `g^{-2^l}` for `l in 0..260`.
fn g_inv_pow2() -> &'static [BinExt; C_BITS] {
    static TAB: OnceLock<[BinExt; C_BITS]> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut out = [BinExt::ONE; C_BITS];
        let mut cur = GENERATOR.inverse();
        for slot in &mut out {
            *slot = cur;
            cur = cur.square();
        }
        out
    })
}

/// Precomputed `basis(t)^{2^k}` for `k in 0..130`, `t in 0..320`.
fn basis_frobenius() -> &'static Vec<[BinExt; S_BITS]> {
    static TAB: OnceLock<Vec<[BinExt; S_BITS]>> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut rows = Vec::with_capacity(A_BITS);
        let mut cur: [BinExt; S_BITS] = core::array::from_fn(BinExt::basis);
        for _ in 0..A_BITS {
            rows.push(cur);
            for x in &mut cur {
                *x = x.square();
            }
        }
        rows
    })
}

/// Compute `psi[t] = sum_{k=0}^{129} eq_zk[k] * basis(t)^{2^k}` for `t in 0..320`.
fn frobenius_weights(eq_zk: &[BinExt]) -> [BinExt; S_BITS] {
    let frob = basis_frobenius();
    let mut psi = [BinExt::ZERO; S_BITS];
    for (k, row) in frob.iter().enumerate() {
        let ek = eq_zk[k];
        if ek == BinExt::ZERO {
            continue;
        }
        for (dst, &f) in psi.iter_mut().zip(row) {
            *dst ^= ek * f;
        }
    }
    psi
}

// ------------------------------------------------------------------------------------------------
// 130-bit / 260-bit / 64x64->128 unsigned integer arithmetic & Poly1305 step helper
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

/// One 130×130-bit multiplication witness `a * b = c` (also embeds 64×64→128 cleanly in `[0, 2^130)`).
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

    /// Construct a 64×64→128 unsigned multiplication witness embedded cleanly in `[0, 2^130)`.
    #[inline]
    pub const fn from_u64(a: u64, b: u64) -> Self {
        let prod = mul_u64_to_u128(a, b);
        Self { a: [a, 0, 0], b: [b, 0, 0], c: [prod as u64, (prod >> 64) as u64, 0, 0, 0] }
    }

    /// Construct a 64×64→128 witness with caller-supplied product (useful for negative/tamper tests).
    #[inline]
    pub const fn from_u64_parts(a: u64, b: u64, prod: u128) -> Self {
        Self { a: [a, 0, 0], b: [b, 0, 0], c: [prod as u64, (prod >> 64) as u64, 0, 0, 0] }
    }

    /// Extract `(a, b, c)` as `(u64, u64, u128)` if all upper limbs are zero.
    #[inline]
    pub const fn as_u64_mul(&self) -> Option<(u64, u64, u128)> {
        if self.a[1] == 0 && self.a[2] == 0 && self.b[1] == 0 && self.b[2] == 0 && self.c[2] == 0 && self.c[3] == 0 && self.c[4] == 0 {
            Some((self.a[0], self.b[0], (self.c[0] as u128) | ((self.c[1] as u128) << 64)))
        } else {
            None
        }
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
/// reducing each Poly1305 step to a single `IntMul130` multiplication!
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

    /// Convert this Poly1305 step into its single `IntMul130` witness (`r_clamped * sum_mod_p = product`).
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
// Shared mode, errors, and witness/leaf helpers
// ------------------------------------------------------------------------------------------------

/// Batch mode for [`IntMulCo`] and [`IntMulZkCo`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntMulMode {
    /// General batch of `2^log_n` (`log_n >= 2` for ZK, `log_n >= 0` for transparent)
    /// independent `a_i * b_i = c_i` multiplications.
    General { log_n: usize },
    /// Shared-base batch of `2^log_n` multiplications `a * b_i = c_i` sharing one base `a`
    /// (e.g., Poly1305 with a fixed key `r_clamped`).
    FixedBase { log_n: usize },
}

impl IntMulMode {
    pub const fn log_n(self) -> usize {
        match self {
            IntMulMode::General { log_n } | IntMulMode::FixedBase { log_n } => log_n,
        }
    }

    pub const fn count(self) -> usize {
        1usize << self.log_n()
    }

    pub const fn base_batch_vars(self) -> usize {
        match self {
            IntMulMode::General { log_n } => log_n,
            IntMulMode::FixedBase { .. } => 2,
        }
    }

    pub const fn transparent_base_batch_vars(self) -> usize {
        match self {
            IntMulMode::General { log_n } => log_n,
            IntMulMode::FixedBase { .. } => 0,
        }
    }

    pub const fn active_base_count(self) -> usize {
        match self {
            IntMulMode::General { log_n } => 1usize << log_n,
            IntMulMode::FixedBase { .. } => 1,
        }
    }

    /// Segment bit variables for hiding [`IntMulZkCo`] (`SLOT_VARS + log_n + 1`).
    pub const fn segment_vars(self) -> usize {
        SLOT_VARS + self.log_n() + 1
    }

    /// Segment bit variables for transparent [`IntMulCo`] (`SLOT_VARS + log_n`, no blinding half).
    pub const fn transparent_segment_vars(self) -> usize {
        SLOT_VARS + self.log_n()
    }

    /// Mask-bank layouts for the two underlying `bitz_gkr` runs if integrated into a standalone
    /// [`dsig_binfield::zk_masks::MaskBank`] via [`zk_gkr_layout`].
    pub fn gkr_mask_layouts(self, start: usize) -> (ZkGkrLayout, ZkGkrLayout, usize) {
        let (base, mid) = zk_gkr_layout(start, self.base_batch_vars(), BASE_PROD_VARS);
        let (mul, end) = zk_gkr_layout(mid, self.log_n(), MUL_PROD_VARS);
        (base, mul, end)
    }
}

/// Convert a [`ZkGkrQueries`] from [`bitz_gkr::verify_zk`] into [`SparseQuery`] entries using
/// [`zk_gkr_queries`].
pub fn collect_gkr_queries(layout: &ZkGkrLayout, q: &ZkGkrQueries) -> Vec<SparseQuery> {
    zk_gkr_queries(layout, q)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntMulError {
    /// Invalid mode or segment missing / wrong size.
    Segment,
    /// Proof or mask count/shape mismatch.
    ProofShape,
    /// Base exponent GKR rejected.
    BaseGkr,
    /// Product GKR rejected.
    MulGkr,
    /// Blinding span or LDE-coordinate non-coincidence check failed.
    Blinding,
    /// Bilinear sumcheck final equation failed.
    BilinearFinal,
    /// Final linear leaf-reduction sumcheck failed.
    LinearFinal,
}

#[inline]
fn read_bit(words: &[u64], idx: usize) -> bool {
    ((words[idx >> 6] >> (idx & 63)) & 1) == 1
}

#[inline]
fn write_bit(words: &mut [u64], idx: usize, val: bool) {
    let mask = 1u64 << (idx & 63);
    if val {
        words[idx >> 6] |= mask;
    } else {
        words[idx >> 6] &= !mask;
    }
}

fn read_binext_bits(words: &[u64], base_bit: usize) -> BinExt {
    let mut limbs = [GF2_64::ZERO; 5];
    for t in 0..S_BITS {
        if read_bit(words, base_bit + t) {
            limbs[t / 64].0 |= 1u64 << (t % 64);
        }
    }
    BinExt(limbs)
}

fn fill_data_half(mode: IntMulMode, instances: &[IntMulInstance], data_words: &mut [u64]) {
    let n = mode.count();
    assert_eq!(instances.len(), n);
    data_words.fill(0);
    for (i, inst) in instances.iter().enumerate() {
        let slot_base = i << SLOT_VARS;
        let write_a = matches!(mode, IntMulMode::General { .. }) || i == 0;
        if write_a {
            for j in 0..A_BITS {
                write_bit(data_words, slot_base + OFF_A + j, ((inst.a[j / 64] >> (j % 64)) & 1) == 1);
            }
            let s0 = g_pow_u260(&[inst.a[0], inst.a[1], inst.a[2], 0, 0]);
            for t in 0..S_BITS {
                write_bit(data_words, slot_base + OFF_S + t, s0.bit(t) == 1);
            }
        }
        for k in 0..B_BITS {
            write_bit(data_words, slot_base + OFF_B + k, ((inst.b[k / 64] >> (k % 64)) & 1) == 1);
        }
        for l in 0..C_BITS {
            write_bit(data_words, slot_base + OFF_C + l, ((inst.c[l / 64] >> (l % 64)) & 1) == 1);
        }
    }
}

/// Build the `BaseGKR` leaf vector (`base_batch << BASE_PROD_VARS`) and `s0_list` from `data_words`.
fn build_base_leaves(mode: IntMulMode, base_batch: usize, data_words: &[u64]) -> (Vec<BinExt>, Vec<BinExt>) {
    let g_inv = g_inv_pow2();
    let active_base = mode.active_base_count();
    let s0_list: Vec<BinExt> = (0..active_base)
        .map(|i| read_binext_bits(data_words, (i << SLOT_VARS) + OFF_S))
        .collect();
    let mut base_leaves = vec![BinExt::ONE; base_batch << BASE_PROD_VARS];
    for i in 0..active_base {
        let slot_base = i << SLOT_VARS;
        let leaf_base = i << BASE_PROD_VARS;
        for j in 0..A_BITS {
            if read_bit(data_words, slot_base + OFF_A + j) {
                base_leaves[leaf_base + j] = g_inv[j];
            }
        }
        base_leaves[leaf_base + A_BITS] = s0_list[i];
    }
    (s0_list, base_leaves)
}

/// Build Frobenius squaring chains `S_{i, k} = S_{i, 0}^{2^k}` and `MulGKR` leaves (`n << MUL_PROD_VARS`).
fn build_mul_leaves(mode: IntMulMode, s0_list: &[BinExt], data_words: &[u64]) -> (Vec<[BinExt; A_BITS]>, Vec<BinExt>) {
    let g_inv = g_inv_pow2();
    let n = mode.count();
    let mut s_chains: Vec<[BinExt; A_BITS]> = Vec::with_capacity(s0_list.len());
    for &s0 in s0_list {
        let mut chain = [BinExt::ONE; A_BITS];
        let mut cur = s0;
        for slot in &mut chain {
            *slot = cur;
            cur = cur.square();
        }
        s_chains.push(chain);
    }
    let mut mul_leaves = vec![BinExt::ONE; n << MUL_PROD_VARS];
    for i in 0..n {
        let slot_base = i << SLOT_VARS;
        let leaf_base = i << MUL_PROD_VARS;
        let chain = if matches!(mode, IntMulMode::FixedBase { .. }) { &s_chains[0] } else { &s_chains[i] };
        for k in 0..B_BITS {
            if read_bit(data_words, slot_base + OFF_B + k) {
                mul_leaves[leaf_base + k] = chain[k];
            }
        }
        for l in 0..C_BITS {
            if read_bit(data_words, slot_base + OFF_C + l) {
                mul_leaves[leaf_base + B_BITS + l] = g_inv[l];
            }
        }
    }
    (s_chains, mul_leaves)
}

/// Populate the `b = 0` data half of the final linear weight table (`n << SLOT_VARS` entries),
/// shared identically between transparent [`IntMulCo`] (`scale_z = ONE`) and hiding [`IntMulZkCo`]
/// (`scale_z = 1 ^ z_rb`).
#[allow(clippy::too_many_arguments)]
fn populate_data_linear_weights(
    mode: IntMulMode,
    eq_r_bj: &[BinExt],
    eq_r_bi: &[BinExt],
    eq_r_ml: &[BinExt],
    eq_r_mi: &[BinExt],
    eq_z_k: &[BinExt],
    eq_z_i: &[BinExt],
    psi: &[BinExt; S_BITS],
    gamma: BinExt,
    scale_z: BinExt,
    w_data: &mut [BinExt],
) {
    let g_inv = g_inv_pow2();
    let n = mode.count();
    let active_base = mode.active_base_count();
    let g2 = gamma * gamma;
    let g3 = g2 * gamma;

    for i in 0..active_base {
        let slot_base = i << SLOT_VARS;
        let ebi = eq_r_bi[i];
        for j in 0..A_BITS {
            w_data[slot_base + OFF_A + j] ^= ebi * eq_r_bj[j] * (g_inv[j] ^ BinExt::ONE);
        }
        let es = ebi * eq_r_bj[A_BITS];
        for t_idx in 0..S_BITS {
            w_data[slot_base + OFF_S + t_idx] ^= es * BinExt::basis(t_idx);
        }
    }
    for i in 0..n {
        let slot_base = i << SLOT_VARS;
        let emi = eq_r_mi[i];
        let g_emi = gamma * emi;
        for k in 0..B_BITS {
            w_data[slot_base + OFF_B + k] ^= g_emi * eq_r_ml[k];
        }
        for l in 0..C_BITS {
            w_data[slot_base + OFF_C + l] ^= g_emi * eq_r_ml[B_BITS + l] * (g_inv[l] ^ BinExt::ONE);
        }
        let g3_ezi = g3 * scale_z * eq_z_i[i];
        for k in 0..B_BITS {
            w_data[slot_base + OFF_B + k] ^= g3_ezi * eq_z_k[k];
        }
    }
    match mode {
        IntMulMode::General { .. } => {
            for i in 0..n {
                let slot_base = i << SLOT_VARS;
                let c_i = g2 * scale_z * eq_z_i[i];
                for t_idx in 0..S_BITS {
                    w_data[slot_base + OFF_S + t_idx] ^= c_i * psi[t_idx];
                }
            }
        }
        IntMulMode::FixedBase { .. } => {
            let c0 = g2 * scale_z;
            for t_idx in 0..S_BITS {
                w_data[OFF_S + t_idx] ^= c0 * psi[t_idx];
            }
        }
    }
}

/// Evaluate the `b = 0` data half weight `W_0~(rho_off, rho_i)` analytically in `O(1024 + log N)`.
#[allow(clippy::too_many_arguments)]
fn eval_data_linear_weight(
    mode: IntMulMode,
    eq_r_bj: &[BinExt],
    r_bi: &[BinExt],
    eq_r_ml: &[BinExt],
    r_mi: &[BinExt],
    eq_z_k: &[BinExt],
    z_i: &[BinExt],
    psi: &[BinExt; S_BITS],
    eq_off: &[BinExt],
    rho_i: &[BinExt],
    gamma: BinExt,
    scale_z: BinExt,
) -> BinExt {
    let g_inv = g_inv_pow2();
    let g2 = gamma * gamma;
    let g3 = g2 * gamma;

    let a_off = (0..A_BITS).fold(BinExt::ZERO, |acc, j| acc ^ (eq_r_bj[j] * (g_inv[j] ^ BinExt::ONE) * eq_off[OFF_A + j]));
    let s_off = eq_r_bj[A_BITS]
        * (0..S_BITS).fold(BinExt::ZERO, |acc, t_idx| acc ^ (BinExt::basis(t_idx) * eq_off[OFF_S + t_idx]));
    let i_base = match mode {
        IntMulMode::FixedBase { .. } => eq_at_index(r_bi, 0) * eq_at_index(rho_i, 0),
        IntMulMode::General { .. } => eq_eval(r_bi, rho_i),
    };
    let w_base = i_base * (a_off ^ s_off);

    let b_off = (0..B_BITS).fold(BinExt::ZERO, |acc, k| acc ^ (eq_r_ml[k] * eq_off[OFF_B + k]));
    let c_off = (0..C_BITS)
        .fold(BinExt::ZERO, |acc, l| acc ^ (eq_r_ml[B_BITS + l] * (g_inv[l] ^ BinExt::ONE) * eq_off[OFF_C + l]));
    let i_mul = eq_eval(r_mi, rho_i);
    let w_mul = gamma * i_mul * (b_off ^ c_off);

    let i_z = eq_eval(z_i, rho_i);
    let s_psi_off = (0..S_BITS).fold(BinExt::ZERO, |acc, t_idx| acc ^ (psi[t_idx] * eq_off[OFF_S + t_idx]));
    let i_s = match mode {
        IntMulMode::FixedBase { .. } => eq_at_index(rho_i, 0),
        IntMulMode::General { .. } => i_z,
    };
    let w_vs = g2 * scale_z * i_s * s_psi_off;

    let b_z_off = (0..B_BITS).fold(BinExt::ZERO, |acc, k| acc ^ (eq_z_k[k] * eq_off[OFF_B + k]));
    let w_vb = g3 * scale_z * i_z * b_z_off;
    w_base ^ w_mul ^ w_vs ^ w_vb
}

/// Degree-3 sumcheck oracle for `sum_x e(x) * s(x) * b(x)`.
struct BilinearOracle {
    e: Vec<BinExt>,
    s: Vec<BinExt>,
    b: Vec<BinExt>,
}

impl RoundOracle for BilinearOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 3);
        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);
        let half = self.e.len() / 2;
        let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for k in 0..half {
            let (e0, e1) = (self.e[2 * k], self.e[2 * k + 1]);
            let (a0, a1) = (self.s[2 * k], self.s[2 * k + 1]);
            let (b0, b1) = (self.b[2 * k], self.b[2 * k + 1]);
            s0 ^= e0 * a0 * b0;
            s1 ^= e1 * a1 * b1;
            let (de, da, db) = (e0 ^ e1, a0 ^ a1, b0 ^ b1);
            s2 ^= (e0 ^ (x2 * de)) * (a0 ^ (x2 * da)) * (b0 ^ (x2 * db));
            s3 ^= (e0 ^ (x3 * de)) * (a0 ^ (x3 * da)) * (b0 ^ (x3 * db));
        }
        vec![s0, s1, s2, s3]
    }

    fn bind(&mut self, r: BinExt) {
        self.e = fold(&self.e, r);
        self.s = fold(&self.s, r);
        self.b = fold(&self.b, r);
    }
}

// ------------------------------------------------------------------------------------------------
// Transparent coprocessor (`IntMulCo`)
// ------------------------------------------------------------------------------------------------

fn write_gp_proof(w: &mut Writer, p: &GrandProductProof) {
    w.u32(p.layers.len());
    for layer in &p.layers {
        w.u32(layer.rounds.len());
        for r in &layer.rounds {
            w.exts(r);
        }
        w.exts(&layer.children);
    }
}

fn read_gp_proof(r: &mut Reader<'_>) -> Option<GrandProductProof> {
    let n_layers = r.u32()?;
    // Guard against huge allocation headers before reading: every layer has at least 2 children.
    if r.0.len() < n_layers.checked_mul(2 * BIN_EXT_BYTES)? {
        return None;
    }
    let mut layers = Vec::with_capacity(n_layers);
    for _ in 0..n_layers {
        let n_rounds = r.u32()?;
        let round_elems = r.exts(n_rounds.checked_mul(3)?)?;
        let rounds = round_elems.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let children: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
        layers.push(GpLayer { rounds, children });
    }
    Some(GrandProductProof { layers })
}

/// Transparent proof emitted by [`IntMulCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulProof {
    pub base_gkr: GrandProductProof,
    pub mul_gkr: GrandProductProof,
    /// Bilinear leaf sum `Q = sum_{i, k} eq(r_mi, i) eq(r_ml, k) S_{i, k} b_{i, k}`.
    pub q_val: BinExt,
    /// `BILIN_K_VARS + log_n` degree-3 bilinear sumcheck rounds (`3` elements per round).
    pub bilin: Vec<Vec<BinExt>>,
    /// Final evaluations `[v_S, v_b]` of the bilinear sumcheck.
    pub bilin_finals: [BinExt; 2],
    /// `SLOT_VARS + log_n` degree-2 linear leaf-reduction rounds (`[c0, c2]` per round).
    pub linear: Vec<[BinExt; 2]>,
    /// Final committed segment evaluation `m_seg~(rho)`.
    pub seg_val: BinExt,
}

impl IntMulProof {
    pub fn byte_len(&self) -> usize {
        let bilin_elems: usize = self.bilin.iter().map(Vec::len).sum();
        self.base_gkr.byte_len()
            + self.mul_gkr.byte_len()
            + BIN_EXT_BYTES * (1 + bilin_elems + 2 + 2 * self.linear.len() + 1)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        write_gp_proof(&mut w, &self.base_gkr);
        write_gp_proof(&mut w, &self.mul_gkr);
        w.ext(self.q_val);
        w.rounds(&self.bilin);
        w.exts(&self.bilin_finals);
        w.u32(self.linear.len());
        for pair in &self.linear {
            w.exts(pair);
        }
        w.ext(self.seg_val);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let base_gkr = read_gp_proof(&mut r)?;
        let mul_gkr = read_gp_proof(&mut r)?;
        let q_val = r.ext()?;
        let bilin = r.rounds()?;
        let bilin_finals: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
        let lin_len = r.u32()?;
        let lin_elems = r.exts(lin_len.checked_mul(2)?)?;
        let linear = lin_elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        let seg_val = r.ext()?;
        r.finish()?;
        Some(Self { base_gkr, mul_gkr, q_val, bilin, bilin_finals, linear, seg_val })
    }
}

/// Transparent `GF(2^320)^*` 130×130-bit (and 64×64→128) integer multiplication coprocessor on a
/// `SLOT_VARS + log_n`-bit segment (zero blinding half, 2x smaller than [`IntMulZkCo`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntMulCo {
    pub mode: IntMulMode,
    pub seg: SegId,
}

impl IntMulCo {
    pub const fn segment_vars(mode: IntMulMode) -> usize {
        mode.transparent_segment_vars()
    }

    pub fn new(layout: &Layout, name: &str, mode: IntMulMode) -> Result<Self, IntMulError> {
        let seg = layout.id(name).ok_or(IntMulError::Segment)?;
        if layout.segment(seg).vars != mode.transparent_segment_vars() {
            return Err(IntMulError::Segment);
        }
        Ok(Self { mode, seg })
    }

    /// Global bit position in the spine table of bit `bit_idx` of `a` (`0..130`), `b` (`0..130`),
    /// or `c` (`0..260`) of instance `inst_idx`.
    pub fn bit_position(&self, layout: &Layout, inst_idx: usize, field_off: usize, bit_idx: usize) -> usize {
        assert!(inst_idx < self.mode.count());
        layout.position(self.seg, (inst_idx << SLOT_VARS) + field_off + bit_idx)
    }

    /// Write `instances` (length `2^log_n`) plus their `S_{i, 0} = g^{a_i}` exponents into `self.seg`.
    pub fn fill(&self, layout: &Layout, instances: &[IntMulInstance], table_words: &mut [u64]) {
        let range = layout.word_range(self.seg);
        let seg_words = &mut table_words[range];
        assert_eq!(seg_words.len(), self.mode.count() * (1 << (SLOT_VARS - 6)));
        fill_data_half(self.mode, instances, seg_words);
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(), IntMulError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.mode.transparent_segment_vars()) {
            return Err(IntMulError::Segment);
        }
        let mode_tag = match self.mode {
            IntMulMode::General { .. } => 0u8,
            IntMulMode::FixedBase { .. } => 1u8,
        };
        t.absorb(LABEL_PLAIN, &[mode_tag, self.mode.log_n() as u8]);
        t.absorb(LABEL_PLAIN, &(self.seg.0 as u64).to_le_bytes());
        Ok(())
    }
}

#[inline]
fn quad_next_claim(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

fn prove_quad_bits(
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

impl CoProver for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(IntMulProof, Vec<Claim>), IntMulError> {
        self.bind(table.layout, t)?;
        let data_words = table.segment(self.seg);
        let n = self.mode.count();
        let log_n = self.mode.log_n();
        let base_batch_vars = self.mode.transparent_base_batch_vars();
        let base_batch = 1usize << base_batch_vars;

        // Step 1: BaseGKR (plain, output = 1).
        let (s0_list, base_leaves) = build_base_leaves(self.mode, base_batch, data_words);
        let base_ones = vec![BinExt::ONE; base_batch];
        let mut tv_base = t.clone();
        let (_, base_gkr, (base_pt, _base_val)) =
            bitz_gkr::prove(base_leaves, Some(base_ones.clone()), base_batch_vars, BASE_PROD_VARS, LABEL_PLAIN_BASE_GKR, t);
        bitz_gkr::verify(&base_ones, base_batch_vars, BASE_PROD_VARS, LABEL_PLAIN_BASE_GKR, &base_gkr, &mut tv_base)
            .ok_or(IntMulError::BaseGkr)?;

        // Step 2: MulGKR (plain, output = 1).
        let (s_chains, mul_leaves) = build_mul_leaves(self.mode, &s0_list, data_words);
        let mul_ones = vec![BinExt::ONE; n];
        let mut tv_mul = t.clone();
        let (_, mul_gkr, (mul_pt, _mul_val)) =
            bitz_gkr::prove(mul_leaves, Some(mul_ones.clone()), log_n, MUL_PROD_VARS, LABEL_PLAIN_MUL_GKR, t);
        bitz_gkr::verify(&mul_ones, log_n, MUL_PROD_VARS, LABEL_PLAIN_MUL_GKR, &mul_gkr, &mut tv_mul)
            .ok_or(IntMulError::MulGkr)?;

        // Step 3: Transparent degree-3 bilinear sumcheck over `(k: 8, i: log_n)`.
        let r_ml = &mul_pt[..MUL_PROD_VARS];
        let r_mi = &mul_pt[MUL_PROD_VARS..];
        let eq_r_ml = eq_table(r_ml);
        let eq_r_mi = eq_table(r_mi);

        let bilin_vars = BILIN_K_VARS + log_n;
        let bilin_size = 1usize << bilin_vars;
        let mut e_bi = vec![BinExt::ZERO; bilin_size];
        let mut s_bi = vec![BinExt::ZERO; bilin_size];
        let mut b_bi = vec![BinExt::ZERO; bilin_size];
        let mut q_val = BinExt::ZERO;

        for i in 0..n {
            let slot_base = i << SLOT_VARS;
            let chain = if matches!(self.mode, IntMulMode::FixedBase { .. }) { &s_chains[0] } else { &s_chains[i] };
            let emi = eq_r_mi[i];
            let row_off = i << BILIN_K_VARS;
            for k in 0..B_BITS {
                let e_ik = emi * eq_r_ml[k];
                let bk = read_bit(data_words, slot_base + OFF_B + k);
                e_bi[row_off + k] = e_ik;
                s_bi[row_off + k] = chain[k];
                b_bi[row_off + k] = BinExt::from_bit(bk);
                if bk {
                    q_val ^= e_ik * chain[k];
                }
            }
        }
        t.absorb_ext(LABEL_PLAIN_Q, &[q_val]);

        let mut bilin_oracle = BilinearOracle { e: e_bi, s: s_bi, b: b_bi };
        let mut bilin = Vec::with_capacity(bilin_vars);
        let mut z_bilin = Vec::with_capacity(bilin_vars);
        for _ in 0..bilin_vars {
            let evals = bilin_oracle.round_evals(3);
            let msg = encode_round_evals(&evals);
            t.absorb_ext(LABEL_PLAIN_BILIN, &msg);
            let r = t.challenge_ext();
            bilin.push(msg);
            z_bilin.push(r);
            bilin_oracle.bind(r);
        }
        let bilin_finals = [bilin_oracle.s[0], bilin_oracle.b[0]];
        t.absorb_ext(LABEL_PLAIN_BILIN_FINALS, &bilin_finals);
        let gamma = t.challenge_ext();

        // Step 4: Final degree-2 linear reduction over `SLOT_VARS + log_n`.
        let r_bj = &base_pt[..BASE_PROD_VARS];
        let r_bi = &base_pt[BASE_PROD_VARS..];
        let eq_r_bj = eq_table(r_bj);
        let eq_r_bi = eq_table(r_bi);
        let z_k = &z_bilin[..BILIN_K_VARS];
        let z_i = &z_bilin[BILIN_K_VARS..];
        let eq_z_k = eq_table(z_k);
        let eq_z_i = eq_table(z_i);
        let psi = frobenius_weights(&eq_z_k);

        let mut w_tbl = vec![BinExt::ZERO; 1usize << self.mode.transparent_segment_vars()];
        populate_data_linear_weights(
            self.mode,
            &eq_r_bj,
            &eq_r_bi,
            &eq_r_ml,
            &eq_r_mi,
            &eq_z_k,
            &eq_z_i,
            &psi,
            gamma,
            BinExt::ONE,
            &mut w_tbl,
        );

        let (linear, rho, seg_val) = prove_quad_bits(w_tbl, data_words, LABEL_PLAIN_LINEAR, t);
        debug_assert_eq!(seg_val, mle_eval_bits(data_words, &rho));
        t.absorb_ext(LABEL_PLAIN_FINAL, &[seg_val]);

        let claim = (table.layout.lift(self.seg, &rho), seg_val);
        Ok((IntMulProof { base_gkr, mul_gkr, q_val, bilin, bilin_finals, linear, seg_val }, vec![claim]))
    }
}

impl CoVerifier for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn verify(&self, layout: &Layout, proof: &IntMulProof, t: &mut BinTranscript) -> Result<Vec<Claim>, IntMulError> {
        self.bind(layout, t)?;
        let n = self.mode.count();
        let log_n = self.mode.log_n();
        let base_batch_vars = self.mode.transparent_base_batch_vars();
        let base_ones = vec![BinExt::ONE; 1usize << base_batch_vars];
        let (base_pt, base_val) =
            bitz_gkr::verify(&base_ones, base_batch_vars, BASE_PROD_VARS, LABEL_PLAIN_BASE_GKR, &proof.base_gkr, t)
                .ok_or(IntMulError::BaseGkr)?;

        let mul_ones = vec![BinExt::ONE; n];
        let (mul_pt, mul_val) =
            bitz_gkr::verify(&mul_ones, log_n, MUL_PROD_VARS, LABEL_PLAIN_MUL_GKR, &proof.mul_gkr, t)
                .ok_or(IntMulError::MulGkr)?;

        t.absorb_ext(LABEL_PLAIN_Q, &[proof.q_val]);
        let bilin_vars = BILIN_K_VARS + log_n;
        let (z_bilin, f_bilin) =
            verify_rounds(t.inner_mut(), LABEL_PLAIN_BILIN, proof.q_val, &proof.bilin, bilin_vars, 3)
                .ok_or(IntMulError::ProofShape)?;
        t.absorb_ext(LABEL_PLAIN_BILIN_FINALS, &proof.bilin_finals);
        let gamma = t.challenge_ext();

        let r_ml = &mul_pt[..MUL_PROD_VARS];
        let r_mi = &mul_pt[MUL_PROD_VARS..];
        let eq_r_ml = eq_table(r_ml);
        let z_k = &z_bilin[..BILIN_K_VARS];
        let z_i = &z_bilin[BILIN_K_VARS..];
        let eq_z_k = eq_table(z_k);

        let k_dot = (0..B_BITS).fold(BinExt::ZERO, |acc, k| acc ^ (eq_r_ml[k] * eq_z_k[k]));
        let i_dot = eq_eval(r_mi, z_i);
        if f_bilin != (k_dot * i_dot) * proof.bilin_finals[0] * proof.bilin_finals[1] {
            return Err(IntMulError::BilinearFinal);
        }

        let r_bj = &base_pt[..BASE_PROD_VARS];
        let r_bi = &base_pt[BASE_PROD_VARS..];
        let eq_r_bj = eq_table(r_bj);
        let base_const = eq_r_bj[A_BITS];
        let g2 = gamma * gamma;
        let g3 = g2 * gamma;
        let linear_target = (base_val ^ BinExt::ONE ^ base_const)
            ^ (gamma * (mul_val ^ BinExt::ONE ^ proof.q_val))
            ^ (g2 * proof.bilin_finals[0])
            ^ (g3 * proof.bilin_finals[1]);

        let seg_vars = self.mode.transparent_segment_vars();
        if proof.linear.len() != seg_vars {
            return Err(IntMulError::ProofShape);
        }
        let mut f_linear = linear_target;
        let mut rho = Vec::with_capacity(seg_vars);
        for &msg in &proof.linear {
            t.absorb_ext(LABEL_PLAIN_LINEAR, &msg);
            let r = t.challenge_ext();
            f_linear = quad_next_claim(f_linear, msg, r);
            rho.push(r);
        }
        t.absorb_ext(LABEL_PLAIN_FINAL, &[proof.seg_val]);

        let psi = frobenius_weights(&eq_z_k);
        let eq_off = eq_table(&rho[..SLOT_VARS]);
        let rho_i = &rho[SLOT_VARS..];
        let w_rho = eval_data_linear_weight(
            self.mode,
            &eq_r_bj,
            r_bi,
            &eq_r_ml,
            r_mi,
            &eq_z_k,
            z_i,
            &psi,
            &eq_off,
            rho_i,
            gamma,
            BinExt::ONE,
        );
        if f_linear != w_rho * proof.seg_val {
            return Err(IntMulError::LinearFinal);
        }

        Ok(vec![(layout.lift(self.seg, &rho), proof.seg_val)])
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge coprocessor (`IntMulZkCo`)
// ------------------------------------------------------------------------------------------------

/// Proof emitted by [`IntMulZkCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMulZkProof {
    pub base_gkr: ZkGrandProductProof,
    /// One-time-pad splits `e0 = a0 ^ (b0 * u)` for opening each `BaseGKR` LDE mask `[1, 1]`.
    pub base_lde_splits: [BinExt; BASE_PROD_VARS],
    pub mul_gkr: ZkGrandProductProof,
    /// One-time-pad splits `e0 = a0 ^ (b0 * u)` for opening each `MulGKR` LDE mask `[1, 1]`.
    pub mul_lde_splits: [BinExt; MUL_PROD_VARS],
    /// Blinded bilinear leaf sum `q_hat = Q ^ R_Q`.
    pub q_hat: BinExt,
    pub bilin: ZkSumcheckProof,
    /// Blinded final evaluations `[v_S, v_b]` of the bilinear sumcheck.
    pub bilin_finals: [BinExt; 2],
    pub linear: ZkSumcheckProof,
    /// Final committed segment evaluation `m_seg~(rho)`.
    pub seg_val: BinExt,
    /// Last-layer LDE mask evaluations `[R_base(rho_0, rho_1), R_mul(rho_0, rho_1)]`.
    pub last_ldes: [BinExt; 2],
}

impl IntMulZkProof {
    pub fn byte_len(&self) -> usize {
        self.base_gkr.byte_len()
            + self.mul_gkr.byte_len()
            + self.bilin.byte_len()
            + self.linear.byte_len()
            + BIN_EXT_BYTES * (BASE_PROD_VARS + MUL_PROD_VARS + 6)
    }
}

/// Zero-knowledge `GF(2^320)^*` `IntMul130` coprocessor on one spine segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntMulZkCo {
    pub mode: IntMulMode,
    pub seg: SegId,
}

/// Pack a `[1, 1]` `Char2Mask` (`polys = [[a0, b0], [a1, c1]]`) into a `bitz_gkr` LDE triple
/// `[a0 ^ a1, b0, c1]`.
fn lde_from_mask(mask: &Char2Mask) -> [BinExt; 3] {
    debug_assert_eq!(mask.polys.len(), 2);
    debug_assert_eq!(mask.polys[0].len(), 2);
    debug_assert_eq!(mask.polys[1].len(), 2);
    [mask.polys[0][0] ^ mask.polys[1][0], mask.polys[0][1], mask.polys[1][1]]
}

fn lde_split_from_mask(mask: &Char2Mask, u: BinExt) -> BinExt {
    mask.polys[0][0] ^ (mask.polys[0][1] * u)
}

fn lde_mask_query(u: BinExt, v: BinExt, val: BinExt, split_e0: BinExt) -> MaskQueries {
    MaskQueries { point: vec![u, v], evals: vec![split_e0, val ^ split_e0] }
}

fn read_rq_from_blind(blind_words: &[u64]) -> BinExt {
    // R_Q lives in quarter 0 of `b = 1`: bits `0..256` of slot `i = 0`, plus bits `0..64` of slot `i = 1`.
    let mut limbs = [GF2_64::ZERO; 5];
    for w in 0..4 {
        limbs[w] = GF2_64(blind_words[w]);
    }
    limbs[4] = GF2_64(blind_words[16]); // slot 1 starts at word 16 (`1024 / 64`)
    BinExt(limbs)
}

impl IntMulZkCo {
    pub fn new(layout: &Layout, name: &str, mode: IntMulMode) -> Result<Self, IntMulError> {
        if mode.log_n() < 2 {
            return Err(IntMulError::Segment);
        }
        let seg = layout.id(name).ok_or(IntMulError::Segment)?;
        if layout.segment(seg).vars != mode.segment_vars() {
            return Err(IntMulError::Segment);
        }
        Ok(Self { mode, seg })
    }

    /// Global bit position in the spine table of bit `bit_idx` of `a` (`0..130`), `b` (`0..130`),
    /// or `c` (`0..260`) of instance `inst_idx`.
    pub fn bit_position(&self, layout: &Layout, inst_idx: usize, field_off: usize, bit_idx: usize) -> usize {
        assert!(inst_idx < self.mode.count());
        layout.position(self.seg, (inst_idx << SLOT_VARS) + field_off + bit_idx)
    }

    /// Write `instances` (length `2^log_n`; in `FixedBase` all `a` must match `instances[0].a`)
    /// plus their `S_{i, 0} = g^{a_i}` exponents into `b = 0`, and uniform blinding bits into `b = 1`.
    pub fn fill(&self, layout: &Layout, instances: &[IntMulInstance], table_words: &mut [u64], rng: &mut XofRng) {
        let n = self.mode.count();
        assert_eq!(instances.len(), n);
        let range = layout.word_range(self.seg);
        let half_words = n * (1 << (SLOT_VARS - 6));
        assert_eq!(range.len(), 2 * half_words);
        let seg_words = &mut table_words[range];
        fill_data_half(self.mode, instances, &mut seg_words[..half_words]);
        for slot in &mut seg_words[half_words..] {
            *slot = rng.next_u64();
        }
    }

    fn bilin_vars(&self) -> usize {
        BILIN_K_VARS + self.mode.log_n() + 1
    }

    fn linear_vars(&self) -> usize {
        self.mode.segment_vars()
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(), IntMulError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.mode.segment_vars()) {
            return Err(IntMulError::Segment);
        }
        let mode_tag = match self.mode {
            IntMulMode::General { .. } => 0u8,
            IntMulMode::FixedBase { .. } => 1u8,
        };
        t.absorb(LABEL, &[mode_tag, self.mode.log_n() as u8]);
        t.absorb(LABEL, &(self.seg.0 as u64).to_le_bytes());
        Ok(())
    }

    fn build_claim(&self, layout: &Layout, rho: &[BinExt], val: BinExt) -> ZkClaim {
        let mut point = layout.lift(self.seg, rho);
        point.push(BinExt::ZERO);
        ZkClaim {
            point,
            value: val,
            blind: Blinding::Segment {
                coord: SLOT_VARS + self.mode.log_n(),
                span: 0..(SLOT_VARS + self.mode.log_n()),
            },
        }
    }
}

/// Compact 2-variable LDE mask summand `scale * eq(point[0..2], x[0..2]) * R(x_0, x_1) * P_2(x)`.
struct LdeTerm {
    wr: Vec<BinExt>,
    rt: Vec<BinExt>,
}

impl LdeTerm {
    fn new(point01: &[BinExt], scale: BinExt, abc: [BinExt; 3]) -> Self {
        let e = eq_table(point01);
        let wr = e.into_iter().map(|v| scale * v).collect();
        let rt = (0..4)
            .map(|x| lde_mask_eval(abc, BinExt::from_bit(x & 1 == 1), BinExt::from_bit(x & 2 == 2)))
            .collect();
        Self { wr, rt }
    }

    fn evals(&self) -> [BinExt; 3] {
        let x2 = BinExt::domain_node(2);
        if self.wr.len() > 1 {
            let mut out = [BinExt::ZERO; 3];
            for j in 0..self.wr.len() / 2 {
                let (w0, w1) = (self.wr[2 * j], self.wr[2 * j + 1]);
                let (r0, r1) = (self.rt[2 * j], self.rt[2 * j + 1]);
                out[0] ^= w0 * r0;
                out[1] ^= w1 * r1;
                out[2] ^= (w0 ^ (x2 * (w0 ^ w1))) * (r0 ^ (x2 * (r0 ^ r1)));
            }
            out
        } else {
            let p0 = self.wr[0] * self.rt[0];
            [p0, BinExt::ZERO, p0 * (BinExt::ONE ^ x2)]
        }
    }

    fn bind(&mut self, r: BinExt) {
        if self.wr.len() > 1 {
            self.wr = fold(&self.wr, r);
            self.rt = fold(&self.rt, r);
        } else {
            self.wr[0] *= BinExt::ONE ^ r;
        }
    }
}

/// Degree-2 sumcheck oracle for `sum_x W(x) m_seg(x) + LdeTerm_base(x) + LdeTerm_mul(x)`.
struct LeafLinearOracle {
    w: Vec<BinExt>,
    m: Vec<BinExt>,
    ldes: [LdeTerm; 2],
}

impl RoundOracle for LeafLinearOracle {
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
            s2 ^= (w0 ^ (x2 * (w0 ^ w1))) * (m0 ^ (x2 * (m0 ^ m1)));
        }
        for lde in &self.ldes {
            let e = lde.evals();
            s0 ^= e[0];
            s1 ^= e[1];
            s2 ^= e[2];
        }
        vec![s0, s1, s2]
    }

    fn bind(&mut self, r: BinExt) {
        self.w = fold(&self.w, r);
        self.m = fold(&self.m, r);
        for lde in &mut self.ldes {
            lde.bind(r);
        }
    }
}

fn check_intmul_blinding(
    mode: IntMulMode,
    base_pt: &[BinExt],
    mul_pt: &[BinExt],
    z_bilin: &[BinExt],
    rho: &[BinExt],
) -> Result<(), IntMulError> {
    let log_n = mode.log_n();
    let z_rb = z_bilin[BILIN_K_VARS + log_n];
    if z_rb == BinExt::ZERO || z_rb == BinExt::ONE {
        return Err(IntMulError::Blinding);
    }
    // The blinding bits of the bilinear half are the entries `(k, i)` with `k in 1..256` (`k = 0`
    // carries `R_Q` at `i = 0` and nothing elsewhere), weighted by `eq(z_k, k) eq(z_i, i)`: their
    // span, not the whole table's, must be all of `GF(2^320)`.
    let (z_k, z_i) = z_bilin[..BILIN_K_VARS + log_n].split_at(BILIN_K_VARS);
    let (eq_k, eq_i) = (eq_table(z_k), eq_table(z_i));
    if !spans_gf320(eq_i.iter().flat_map(|&ei| eq_k[1..].iter().map(move |&ek| ek * ei))) {
        return Err(IntMulError::Blinding);
    }
    if rho[1] == base_pt[1] || rho[1] == mul_pt[1] {
        return Err(IntMulError::Blinding);
    }
    let rho_b = rho[SLOT_VARS + log_n];
    if rho_b == BinExt::ZERO || rho[8] == BinExt::ZERO || rho[9] == BinExt::ZERO {
        return Err(IntMulError::Blinding);
    }
    let mut q3_span = Vec::with_capacity(8 + log_n);
    q3_span.extend_from_slice(&rho[..8]);
    q3_span.extend_from_slice(&rho[SLOT_VARS..SLOT_VARS + log_n]);
    if !eq_spans_gf320(&q3_span) {
        return Err(IntMulError::Blinding);
    }
    Ok(())
}

fn intmul_mask_degrees(mode: IntMulMode) -> Vec<Vec<usize>> {
    let mut out = Vec::with_capacity(2 * BASE_PROD_VARS + 2 * MUL_PROD_VARS + 2);
    for m in 1..=BASE_PROD_VARS {
        out.push(zk_layer_degrees(mode.base_batch_vars(), m));
    }
    for _ in 0..BASE_PROD_VARS {
        out.push(vec![1, 1]);
    }
    for m in 1..=MUL_PROD_VARS {
        out.push(zk_layer_degrees(mode.log_n(), m));
    }
    for _ in 0..MUL_PROD_VARS {
        out.push(vec![1, 1]);
    }
    out.push(vec![3; BILIN_K_VARS + mode.log_n() + 1]);
    out.push(vec![2; mode.segment_vars()]);
    out
}

impl ZkCoProver for IntMulZkCo {
    type Proof = IntMulZkProof;
    type Error = IntMulError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        intmul_mask_degrees(self.mode)
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<IntMulZkProof>, IntMulError> {
        let want_masks = 2 * BASE_PROD_VARS + 2 * MUL_PROD_VARS + 2;
        if masks.len() != want_masks {
            return Err(IntMulError::ProofShape);
        }
        self.bind(table.layout, t)?;

        let (base_sc_masks, rest) = masks.split_at(BASE_PROD_VARS);
        let (base_lde_masks, rest) = rest.split_at(BASE_PROD_VARS);
        let (mul_sc_masks, rest) = rest.split_at(MUL_PROD_VARS);
        let (mul_lde_masks, rest) = rest.split_at(MUL_PROD_VARS);
        let bilin_mask = &rest[0];
        let linear_mask = &rest[1];

        let base_gkr_masks = ZkGkrMasks {
            sumcheck: base_sc_masks.to_vec(),
            lde: base_lde_masks.iter().map(lde_from_mask).collect(),
        };
        let mul_gkr_masks = ZkGkrMasks {
            sumcheck: mul_sc_masks.to_vec(),
            lde: mul_lde_masks.iter().map(lde_from_mask).collect(),
        };

        let seg_words = &table.data_words[table.layout.word_range(self.seg)];
        let n = self.mode.count();
        let half_words = n * (1 << (SLOT_VARS - 6));
        let data_words = &seg_words[..half_words];
        let blind_words = &seg_words[half_words..2 * half_words];

        let active_base = self.mode.active_base_count();
        let base_batch_vars = self.mode.base_batch_vars();
        let base_batch = 1usize << base_batch_vars;

        // Step 1: BaseGKR (`prod_vars = 8`, published outputs = `1`).
        let (s0_list, base_leaves) = build_base_leaves(self.mode, base_batch, data_words);
        let base_ones = vec![BinExt::ONE; base_batch];
        let mut tv_base = t.clone();
        let (_, base_gkr_proof, base_leaf) = bitz_gkr::prove_zk(
            base_leaves,
            Some(base_ones.clone()),
            base_batch_vars,
            BASE_PROD_VARS,
            &base_gkr_masks,
            LABEL_BASE_GKR,
            t,
        );
        let (_, base_q) = bitz_gkr::verify_zk(
            &base_ones,
            base_batch_vars,
            BASE_PROD_VARS,
            LABEL_BASE_GKR,
            &base_gkr_proof,
            &mut tv_base,
        )
        .ok_or(IntMulError::BaseGkr)?;

        // Step 2: MulGKR (`prod_vars = 9`, published outputs = `1`).
        let log_n = self.mode.log_n();
        let (s_chains, mul_leaves) = build_mul_leaves(self.mode, &s0_list, data_words);
        let mul_ones = vec![BinExt::ONE; n];
        let mut tv_mul = t.clone();
        let (_, mul_gkr_proof, mul_leaf) = bitz_gkr::prove_zk(
            mul_leaves,
            Some(mul_ones.clone()),
            log_n,
            MUL_PROD_VARS,
            &mul_gkr_masks,
            LABEL_MUL_GKR,
            t,
        );
        let (_, mul_q) = bitz_gkr::verify_zk(
            &mul_ones,
            log_n,
            MUL_PROD_VARS,
            LABEL_MUL_GKR,
            &mul_gkr_proof,
            &mut tv_mul,
        )
        .ok_or(IntMulError::MulGkr)?;

        // Step 3: Blinded bilinear sumcheck (`Q_hat = Q ^ R_Q`).
        let r_ml = &mul_leaf.point[..MUL_PROD_VARS];
        let r_mi = &mul_leaf.point[MUL_PROD_VARS..];
        let eq_r_ml = eq_table(r_ml);
        let eq_r_mi = eq_table(r_mi);
        let r_q = read_rq_from_blind(blind_words);

        let bilin_size = 1usize << self.bilin_vars();
        let bilin_half = bilin_size / 2;
        let mut e_bi = vec![BinExt::ZERO; bilin_size];
        let mut s_bi = vec![BinExt::ZERO; bilin_size];
        let mut b_bi = vec![BinExt::ZERO; bilin_size];

        let mut q_val = BinExt::ZERO;
        for i in 0..n {
            let slot_base = i << SLOT_VARS;
            let chain = if matches!(self.mode, IntMulMode::FixedBase { .. }) { &s_chains[0] } else { &s_chains[i] };
            let emi = eq_r_mi[i];
            let row_off = i << BILIN_K_VARS;
            for k in 0..B_BITS {
                let e_ik = emi * eq_r_ml[k];
                let bk = read_bit(data_words, slot_base + OFF_B + k);
                e_bi[row_off + k] = e_ik;
                s_bi[row_off + k] = chain[k];
                b_bi[row_off + k] = BinExt::from_bit(bk);
                if bk {
                    q_val ^= e_ik * chain[k];
                }
            }
        }

        // `rb = 1`: `(k = 0, i = 0)` carries `R_Q * 1`, and `k in 1..256` blinds `v_S` and `v_b`.
        e_bi[bilin_half] = BinExt::ONE;
        s_bi[bilin_half] = r_q;
        b_bi[bilin_half] = BinExt::ONE;
        for i in 0..n {
            let slot_base = i << SLOT_VARS;
            let row_off = bilin_half + (i << BILIN_K_VARS);
            for k in 1..(1usize << BILIN_K_VARS) {
                s_bi[row_off + k] = BinExt::from_bit(read_bit(blind_words, slot_base + 256 + k));
                b_bi[row_off + k] = BinExt::from_bit(read_bit(blind_words, slot_base + 512 + k));
            }
        }

        let q_hat = q_val ^ r_q;
        t.absorb_ext(LABEL_QHAT, &[q_hat]);

        let mut bilin_oracle = BilinearOracle { e: e_bi, s: s_bi, b: b_bi };
        let bilin_deg = vec![3; self.bilin_vars()];
        let (bilin_proof, z_bilin) =
            zk_sumcheck::prove(q_hat, &mut bilin_oracle, &bilin_deg, bilin_mask, LABEL_BILIN, t);
        let bilin_finals = [bilin_oracle.s[0], bilin_oracle.b[0]];
        t.absorb_ext(LABEL_BILIN_FINALS, &bilin_finals);
        let gamma = t.challenge_ext();

        // Step 4: Final linear sumcheck folding all 4 linear claims + both last-layer LDEs.
        let r_bj = &base_leaf.point[..BASE_PROD_VARS];
        let r_bi = &base_leaf.point[BASE_PROD_VARS..];
        let eq_r_bj = eq_table(r_bj);
        let eq_r_bi = eq_table(r_bi);
        let z_k = &z_bilin[..BILIN_K_VARS];
        let z_i = &z_bilin[BILIN_K_VARS..BILIN_K_VARS + log_n];
        let z_rb = z_bilin[BILIN_K_VARS + log_n];
        let eq_z_k = eq_table(z_k);
        let eq_z_i = eq_table(z_i);
        let psi = frobenius_weights(&eq_z_k);

        let base_i_sum = (0..active_base).fold(BinExt::ZERO, |acc, i| acc ^ eq_r_bi[i]);
        let base_const = eq_r_bj[A_BITS] * base_i_sum;
        let vb_const = z_rb * eq_z_k[0] * eq_z_i[0];
        let g2 = gamma * gamma;
        let g3 = g2 * gamma;
        let linear_target = (base_leaf.value ^ BinExt::ONE ^ base_const)
            ^ (gamma * (mul_leaf.value ^ BinExt::ONE ^ q_hat))
            ^ (g2 * bilin_finals[0])
            ^ (g3 * (bilin_finals[1] ^ vb_const));

        let seg_size = 1usize << self.linear_vars();
        let seg_half = seg_size / 2;
        let mut w_tbl = vec![BinExt::ZERO; seg_size];

        populate_data_linear_weights(
            self.mode,
            &eq_r_bj,
            &eq_r_bi,
            &eq_r_ml,
            &eq_r_mi,
            &eq_z_k,
            &eq_z_i,
            &psi,
            gamma,
            BinExt::ONE ^ z_rb,
            &mut w_tbl[..seg_half],
        );

        // Blinding half (`b = 1`): Quarter 0 (`R_Q`), Quarter 1 (`v_S`), Quarter 2 (`v_b`); Quarter 3 = 0.
        let rq_coeff = gamma ^ (g2 * z_rb * eq_z_k[0] * eq_z_i[0]);
        for t_idx in 0..256 {
            w_tbl[seg_half + t_idx] ^= rq_coeff * BinExt::basis(t_idx);
        }
        for t_idx in 0..64 {
            w_tbl[seg_half + (1 << SLOT_VARS) + t_idx] ^= rq_coeff * BinExt::basis(256 + t_idx);
        }
        for i in 0..n {
            let slot_base = seg_half + (i << SLOT_VARS);
            let s_scale = g2 * z_rb * eq_z_i[i];
            let b_scale = g3 * z_rb * eq_z_i[i];
            for k in 1..(1usize << BILIN_K_VARS) {
                let ek = eq_z_k[k];
                w_tbl[slot_base + 256 + k] ^= s_scale * ek;
                w_tbl[slot_base + 512 + k] ^= b_scale * ek;
            }
        }

        let m_tbl: Vec<BinExt> = (0..seg_size).map(|idx| BinExt::from_bit(read_bit(seg_words, idx))).collect();
        let lde_base_last = base_gkr_masks.lde[BASE_PROD_VARS - 1];
        let lde_mul_last = mul_gkr_masks.lde[MUL_PROD_VARS - 1];
        let mut linear_oracle = LeafLinearOracle {
            w: w_tbl,
            m: m_tbl,
            ldes: [
                LdeTerm::new(&base_leaf.point[..2], base_leaf.kappa, lde_base_last),
                LdeTerm::new(&mul_leaf.point[..2], gamma * mul_leaf.kappa, lde_mul_last),
            ],
        };
        let linear_deg = vec![2; self.linear_vars()];
        let (linear_proof, rho) =
            zk_sumcheck::prove(linear_target, &mut linear_oracle, &linear_deg, linear_mask, LABEL_LINEAR, t);
        let seg_val = linear_oracle.m[0];
        debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho));
        let last_ldes = [
            lde_mask_eval(lde_base_last, rho[0], rho[1]),
            lde_mask_eval(lde_mul_last, rho[0], rho[1]),
        ];

        let mut base_lde_splits = [BinExt::ZERO; BASE_PROD_VARS];
        let mut base_lde_queries = Vec::with_capacity(BASE_PROD_VARS);
        for &(m, u, v, val) in &base_q.lde {
            let e0 = lde_split_from_mask(&base_lde_masks[m], u);
            base_lde_splits[m] = e0;
            base_lde_queries.push(lde_mask_query(u, v, val, e0));
        }
        let base_last_e0 = lde_split_from_mask(&base_lde_masks[BASE_PROD_VARS - 1], rho[0]);
        base_lde_splits[BASE_PROD_VARS - 1] = base_last_e0;
        base_lde_queries.push(lde_mask_query(rho[0], rho[1], last_ldes[0], base_last_e0));

        let mut mul_lde_splits = [BinExt::ZERO; MUL_PROD_VARS];
        let mut mul_lde_queries = Vec::with_capacity(MUL_PROD_VARS);
        for &(m, u, v, val) in &mul_q.lde {
            let e0 = lde_split_from_mask(&mul_lde_masks[m], u);
            mul_lde_splits[m] = e0;
            mul_lde_queries.push(lde_mask_query(u, v, val, e0));
        }
        let mul_last_e0 = lde_split_from_mask(&mul_lde_masks[MUL_PROD_VARS - 1], rho[0]);
        mul_lde_splits[MUL_PROD_VARS - 1] = mul_last_e0;
        mul_lde_queries.push(lde_mask_query(rho[0], rho[1], last_ldes[1], mul_last_e0));

        t.absorb_ext(LABEL_FINAL, &[seg_val, last_ldes[0], last_ldes[1]]);
        t.absorb_ext(LABEL_FINAL, &base_lde_splits);
        t.absorb_ext(LABEL_FINAL, &mul_lde_splits);

        check_intmul_blinding(self.mode, &base_leaf.point, &mul_leaf.point, &z_bilin, &rho)?;

        let mut all_queries = Vec::with_capacity(want_masks);
        all_queries.extend(base_q.sumcheck);
        all_queries.extend(base_lde_queries);
        all_queries.extend(mul_q.sumcheck);
        all_queries.extend(mul_lde_queries);
        all_queries.push(MaskQueries { point: z_bilin, evals: bilin_proof.mask_evals.clone() });
        all_queries.push(MaskQueries { point: rho.clone(), evals: linear_proof.mask_evals.clone() });

        let claim = self.build_claim(table.layout, &rho, seg_val);
        Ok((
            IntMulZkProof {
                base_gkr: base_gkr_proof,
                base_lde_splits,
                mul_gkr: mul_gkr_proof,
                mul_lde_splits,
                q_hat,
                bilin: bilin_proof,
                bilin_finals,
                linear: linear_proof,
                seg_val,
                last_ldes,
            },
            vec![claim],
            all_queries,
        ))
    }
}

impl ZkCoVerifier for IntMulZkCo {
    type Proof = IntMulZkProof;
    type Error = IntMulError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        intmul_mask_degrees(self.mode)
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &IntMulZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), IntMulError> {
        self.bind(layout, t)?;
        let n = self.mode.count();
        let log_n = self.mode.log_n();
        let active_base = self.mode.active_base_count();
        let base_batch_vars = self.mode.base_batch_vars();
        let base_ones = vec![BinExt::ONE; 1usize << base_batch_vars];
        let (base_leaf, base_q) = bitz_gkr::verify_zk(
            &base_ones,
            base_batch_vars,
            BASE_PROD_VARS,
            LABEL_BASE_GKR,
            &proof.base_gkr,
            t,
        )
        .ok_or(IntMulError::BaseGkr)?;

        let mul_ones = vec![BinExt::ONE; n];
        let (mul_leaf, mul_q) = bitz_gkr::verify_zk(
            &mul_ones,
            log_n,
            MUL_PROD_VARS,
            LABEL_MUL_GKR,
            &proof.mul_gkr,
            t,
        )
        .ok_or(IntMulError::MulGkr)?;

        t.absorb_ext(LABEL_QHAT, &[proof.q_hat]);

        let bilin_deg = vec![3; self.bilin_vars()];
        let (z_bilin, f_bilin, q_bilin) =
            zk_sumcheck::verify(proof.q_hat, &proof.bilin, &bilin_deg, LABEL_BILIN, t)
                .ok_or(IntMulError::ProofShape)?;
        t.absorb_ext(LABEL_BILIN_FINALS, &proof.bilin_finals);
        let gamma = t.challenge_ext();

        let r_ml = &mul_leaf.point[..MUL_PROD_VARS];
        let r_mi = &mul_leaf.point[MUL_PROD_VARS..];
        let eq_r_ml = eq_table(r_ml);
        let z_k = &z_bilin[..BILIN_K_VARS];
        let z_i = &z_bilin[BILIN_K_VARS..BILIN_K_VARS + log_n];
        let z_rb = z_bilin[BILIN_K_VARS + log_n];
        let eq_z_k = eq_table(z_k);
        let eq_z_i = eq_table(z_i);

        let k_dot = (0..B_BITS).fold(BinExt::ZERO, |acc, k| acc ^ (eq_r_ml[k] * eq_z_k[k]));
        let i_dot = eq_eval(r_mi, z_i);
        let e_bi_eval = ((BinExt::ONE ^ z_rb) * k_dot * i_dot) ^ (z_rb * eq_z_k[0] * eq_z_i[0]);
        if f_bilin != e_bi_eval * proof.bilin_finals[0] * proof.bilin_finals[1] {
            return Err(IntMulError::BilinearFinal);
        }

        let r_bj = &base_leaf.point[..BASE_PROD_VARS];
        let r_bi = &base_leaf.point[BASE_PROD_VARS..];
        let eq_r_bj = eq_table(r_bj);
        let eq_r_bi = eq_table(r_bi);
        let base_i_sum = (0..active_base).fold(BinExt::ZERO, |acc, i| acc ^ eq_r_bi[i]);
        let base_const = eq_r_bj[A_BITS] * base_i_sum;
        let vb_const = z_rb * eq_z_k[0] * eq_z_i[0];
        let g2 = gamma * gamma;
        let g3 = g2 * gamma;
        let linear_target = (base_leaf.value ^ BinExt::ONE ^ base_const)
            ^ (gamma * (mul_leaf.value ^ BinExt::ONE ^ proof.q_hat))
            ^ (g2 * proof.bilin_finals[0])
            ^ (g3 * (proof.bilin_finals[1] ^ vb_const));

        let linear_deg = vec![2; self.linear_vars()];
        let (rho, f_linear, q_linear) =
            zk_sumcheck::verify(linear_target, &proof.linear, &linear_deg, LABEL_LINEAR, t)
                .ok_or(IntMulError::ProofShape)?;
        t.absorb_ext(LABEL_FINAL, &[proof.seg_val, proof.last_ldes[0], proof.last_ldes[1]]);
        t.absorb_ext(LABEL_FINAL, &proof.base_lde_splits);
        t.absorb_ext(LABEL_FINAL, &proof.mul_lde_splits);

        check_intmul_blinding(self.mode, &base_leaf.point, &mul_leaf.point, &z_bilin, &rho)?;

        // Analytically evaluate `W~(rho)` in `O(1024 + log N)`.
        let psi = frobenius_weights(&eq_z_k);
        let eq_off = eq_table(&rho[..SLOT_VARS]);
        let rho_i = &rho[SLOT_VARS..SLOT_VARS + log_n];
        let rho_b = rho[SLOT_VARS + log_n];

        let w0 = eval_data_linear_weight(
            self.mode,
            &eq_r_bj,
            r_bi,
            &eq_r_ml,
            r_mi,
            &eq_z_k,
            z_i,
            &psi,
            &eq_off,
            rho_i,
            gamma,
            BinExt::ONE ^ z_rb,
        );

        let eq_i = eq_table(rho_i);
        let i_z = eq_eval(z_i, rho_i);
        let rq_coeff = gamma ^ (g2 * z_rb * eq_z_k[0] * eq_z_i[0]);
        let rq0 = (0..256).fold(BinExt::ZERO, |acc, t_idx| acc ^ (BinExt::basis(t_idx) * eq_off[t_idx]));
        let rq1 = (0..64).fold(BinExt::ZERO, |acc, t_idx| acc ^ (BinExt::basis(256 + t_idx) * eq_off[t_idx]));
        let w_rq = rq_coeff * ((eq_i[0] * rq0) ^ (eq_i[1] * rq1));

        let k_q1 = (1..(1usize << BILIN_K_VARS)).fold(BinExt::ZERO, |acc, k| acc ^ (eq_z_k[k] * eq_off[256 + k]));
        let k_q2 = (1..(1usize << BILIN_K_VARS)).fold(BinExt::ZERO, |acc, k| acc ^ (eq_z_k[k] * eq_off[512 + k]));
        let w_vs_b = g2 * z_rb * i_z * k_q1;
        let w_vb_b = g3 * z_rb * i_z * k_q2;
        let w1 = w_rq ^ w_vs_b ^ w_vb_b;

        let w_rho = ((BinExt::ONE ^ rho_b) * w0) ^ (rho_b * w1);

        let tail2 = rho[2..].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let lde_contrib = tail2
            * ((base_leaf.kappa * eq_eval(&base_leaf.point[..2], &rho[..2]) * proof.last_ldes[0])
                ^ (gamma * mul_leaf.kappa * eq_eval(&mul_leaf.point[..2], &rho[..2]) * proof.last_ldes[1]));

        if f_linear != (w_rho * proof.seg_val) ^ lde_contrib {
            return Err(IntMulError::LinearFinal);
        }

        let mut base_lde_queries = Vec::with_capacity(BASE_PROD_VARS);
        for &(m, u, v, val) in &base_q.lde {
            base_lde_queries.push(lde_mask_query(u, v, val, proof.base_lde_splits[m]));
        }
        base_lde_queries.push(lde_mask_query(
            rho[0],
            rho[1],
            proof.last_ldes[0],
            proof.base_lde_splits[BASE_PROD_VARS - 1],
        ));

        let mut mul_lde_queries = Vec::with_capacity(MUL_PROD_VARS);
        for &(m, u, v, val) in &mul_q.lde {
            mul_lde_queries.push(lde_mask_query(u, v, val, proof.mul_lde_splits[m]));
        }
        mul_lde_queries.push(lde_mask_query(
            rho[0],
            rho[1],
            proof.last_ldes[1],
            proof.mul_lde_splits[MUL_PROD_VARS - 1],
        ));

        let mut all_queries = Vec::with_capacity(2 * BASE_PROD_VARS + 2 * MUL_PROD_VARS + 2);
        all_queries.extend(base_q.sumcheck);
        all_queries.extend(base_lde_queries);
        all_queries.extend(mul_q.sumcheck);
        all_queries.extend(mul_lde_queries);
        all_queries.push(q_bilin);
        all_queries.push(q_linear);

        let claim = self.build_claim(layout, &rho, proof.seg_val);
        Ok((vec![claim], all_queries))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use crate::zk::{ZkSlabProver, ZkSlabVerifier};
    use dsig_binfield::BinTarget;

    /// A bilinear point with `z_k = 0` puts all of `eq(z_k, .)` on `k = 0`, which holds no
    /// blinding bit: the whole table still spans `GF(2^320)` through `eq(z_i, .)` (`2^9`
    /// instances), but the blinding entries `k >= 1` are all weighted zero and hide nothing. The
    /// check refuses it; a random point passes.
    #[test]
    fn bilinear_blinding_span_counts_only_the_blinding_entries() {
        let mut rng = XofRng::from_seed([0xB1; 32]);
        let mut ext = || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
        let mode = IntMulMode::General { log_n: 9 };
        let log_n = mode.log_n();
        let base_pt: Vec<BinExt> = (0..4).map(|_| ext()).collect();
        let mul_pt: Vec<BinExt> = (0..4).map(|_| ext()).collect();
        let rho: Vec<BinExt> = (0..SLOT_VARS + log_n + 1).map(|_| ext()).collect();
        let mut z_bilin: Vec<BinExt> = (0..BILIN_K_VARS + log_n + 1).map(|_| ext()).collect();
        assert_eq!(check_intmul_blinding(mode, &base_pt, &mul_pt, &z_bilin, &rho), Ok(()));
        z_bilin[..BILIN_K_VARS].fill(BinExt::ZERO);
        assert!(eq_spans_gf320(&z_bilin[..BILIN_K_VARS + log_n]), "the whole table spans");
        assert_eq!(check_intmul_blinding(mode, &base_pt, &mul_pt, &z_bilin, &rho), Err(IntMulError::Blinding));
    }

    #[test]
    fn generator_order_and_poly1305_rfc8439_vector() {
        assert!(verify_generator_order());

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

    #[test]
    fn transparent_intmul_co_u64_general_fixed_base_codec_and_tamper_rejection() {
        // Test 64x64->128 helper + General mode (`log_n = 2`) + FixedBase mode (`log_n = 0` & `2`).
        let u64_insts = vec![
            IntMulInstance::from_u64(u64::MAX, u64::MAX),
            IntMulInstance::from_u64(0xDEAD_BEEF_CAFE_BABE, 0x0123_4567_89AB_CDEF),
            IntMulInstance::from_u64(0, u64::MAX),
            IntMulInstance::from_u64(1, 0xFEDC_BA98_7654_3210),
        ];
        for inst in &u64_insts {
            assert!(inst.holds());
            let (a, b, c) = inst.as_u64_mul().unwrap();
            assert_eq!(c, mul_u64_to_u128(a, b));
        }

        let mut rng = XofRng::from_seed([0x88; 32]);
        for (mode, insts) in [
            (IntMulMode::General { log_n: 2 }, u64_insts.clone()),
            (
                IntMulMode::FixedBase { log_n: 2 },
                vec![
                    IntMulInstance::from_u64(0x9E37_79B9_7F4A_7C15, 3),
                    IntMulInstance::from_u64(0x9E37_79B9_7F4A_7C15, u64::MAX),
                    IntMulInstance::from_u64(0x9E37_79B9_7F4A_7C15, 0),
                    IntMulInstance::from_u64(0x9E37_79B9_7F4A_7C15, 0x1234_5678),
                ],
            ),
            (
                IntMulMode::FixedBase { log_n: 0 },
                vec![IntMulInstance::from_ab([u64::MAX, u64::MAX, 3], [7, 11, 2])],
            ),
        ] {
            assert_eq!(IntMulCo::segment_vars(mode) + 1, mode.segment_vars(), "2x smaller than ZK");
            let layout = Layout::new(&[("mul", IntMulCo::segment_vars(mode))]).unwrap();
            let co = IntMulCo::new(&layout, "mul", mode).unwrap();
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, &insts, &mut words);

            let mut tp = BinTranscript::new(b"test-intmul-plain");
            let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"m", &mut tp).unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();

            let raw = proof.to_bytes();
            let dec = IntMulProof::from_bytes(&raw).expect("decodes");
            assert_eq!(dec, proof);
            assert!(IntMulProof::from_bytes(&raw[..raw.len() - 1]).is_none());
            assert!(IntMulProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

            let mut tv = BinTranscript::new(b"test-intmul-plain");
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"m", &mut tv).unwrap();
            sv.run(&co, &dec, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();

            // Tampering 1 bit of product `c` must fail MulGKR!
            let mut bad_insts = insts.clone();
            bad_insts[0].c[0] ^= 1 << 9;
            let mut bad_words = vec![0u64; layout.words()];
            co.fill(&layout, &bad_insts, &mut bad_words);
            let mut tp2 = BinTranscript::new(b"test-intmul-plain-bad");
            let mut sp2 = SlabProver::commit(layout, bad_words, BinTarget::Classical128, b"m", &mut tp2).unwrap();
            assert_eq!(sp2.run(&co, &mut rng, &mut tp2), Err(SlabError::Coprocessor(IntMulError::MulGkr)));
        }
    }

    #[test]
    fn intmul_fixed_base_poly1305_and_general_zk_spine_roundtrip() {
        let key: [u8; 32] = [
            0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33, 0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
            0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd, 0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b,
        ];
        let (r, steps, _) = poly1305_steps(&key, b"Cryptographic Forum Research Group");
        let mut fb_insts: Vec<IntMulInstance> = steps.iter().map(|s| s.to_intmul_instance(r)).collect();
        fb_insts.push(IntMulInstance::from_ab(r, [0, 0, 0]));

        let fb_mode = IntMulMode::FixedBase { log_n: 2 };
        let fb_layout = Layout::new(&[("poly1305", fb_mode.segment_vars())]).unwrap();
        let fb_co = IntMulZkCo::new(&fb_layout, "poly1305", fb_mode).unwrap();
        let mut rng = XofRng::from_seed([0x44; 32]);
        let mut data = vec![0u64; fb_layout.words()];
        fb_co.fill(&fb_layout, &fb_insts, &mut data, &mut rng);

        let shapes = vec![ZkCoProver::mask_degrees(&fb_co, &fb_layout)];
        let mut tp = BinTranscript::new(b"test-intmul-fb");
        let mut sp = ZkSlabProver::commit(fb_layout.clone(), &data, &shapes, b"poly", &mut rng, &mut tp).unwrap();
        let proof = sp.run(&fb_co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"test-intmul-fb");
        let mut sv = ZkSlabVerifier::new(fb_layout.clone(), &shapes, &opening, b"poly", &mut tv).unwrap();
        sv.run(&fb_co, &proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        let mut bad_insts = fb_insts.clone();
        bad_insts[1].c[0] ^= 1 << 11;
        let mut bad_data = vec![0u64; fb_layout.words()];
        fb_co.fill(&fb_layout, &bad_insts, &mut bad_data, &mut rng);
        let mut tp_bad = BinTranscript::new(b"test-intmul-fb-bad");
        let mut sp_bad = ZkSlabProver::commit(fb_layout.clone(), &bad_data, &shapes, b"poly", &mut rng, &mut tp_bad).unwrap();
        let bad_res = sp_bad.run(&fb_co, &mut rng, &mut tp_bad);
        assert!(bad_res.is_err(), "forged product bit must fail MulGKR verification");

        let gen_insts = vec![
            IntMulInstance::from_ab([u64::MAX, u64::MAX, 3], [u64::MAX, u64::MAX, 3]),
            IntMulInstance::from_ab([0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, 2], [7, 11, 1]),
            IntMulInstance::from_ab([0, 1, 3], [0xDEAD_BEEF_CAFE_BABE, 0, 2]),
            IntMulInstance::from_ab([1, 0, 0], [u64::MAX, 0, 3]),
        ];
        let gen_mode = IntMulMode::General { log_n: 2 };
        let gen_layout = Layout::new(&[("intmul", gen_mode.segment_vars())]).unwrap();
        let gen_co = IntMulZkCo::new(&gen_layout, "intmul", gen_mode).unwrap();
        let mut gen_data = vec![0u64; gen_layout.words()];
        gen_co.fill(&gen_layout, &gen_insts, &mut gen_data, &mut rng);

        let gen_shapes = vec![ZkCoProver::mask_degrees(&gen_co, &gen_layout)];
        let mut tp_g = BinTranscript::new(b"test-intmul-gen");
        let mut sp_g = ZkSlabProver::commit(gen_layout.clone(), &gen_data, &gen_shapes, b"gen", &mut rng, &mut tp_g).unwrap();
        let proof_g = sp_g.run(&gen_co, &mut rng, &mut tp_g).unwrap();
        let opening_g = sp_g.open(&mut tp_g).unwrap();

        let mut tv_g = BinTranscript::new(b"test-intmul-gen");
        let mut sv_g = ZkSlabVerifier::new(gen_layout.clone(), &gen_shapes, &opening_g, b"gen", &mut tv_g).unwrap();
        sv_g.run(&gen_co, &proof_g, &mut tv_g).unwrap();
        sv_g.finish(&opening_g, &mut tv_g).unwrap();
    }
}

//! `GF(2^320)^*` 130×130-bit unsigned integer multiplication coprocessor ([`IntMulCo`]) and
//! RFC 8439 Poly1305 step helper ([`Poly1305Step`] / [`Poly1305Block`]).
//!
//! Proves a batch of `N = 2^log_n` unsigned 130×130-bit integer multiplications `a_i * b_i = c_i`
//! with `a_i, b_i in [0, 2^130)` and `c_i in [0, 2^260)` over `GF(2^320)^*` (order
//! `2^320 - 1 > 2 * 2^260`, so zero wraparound checks are required). Also embeds 64×64→128
//! unsigned multiplication directly via [`IntMulInstance::from_u64`].
//!
//! # Algebraic reduction ([`IntMulCo`], transparent and hiding via [`crate::hidden::Coprocessor`])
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
//!    Runs on a `SLOT_VARS + log_n`-bit segment (zero `b = 1` blinding half) with `bitz_gkr`,
//!    a degree-3 bilinear sumcheck, and a degree-2 linear sumcheck reducing to one [`Claim`].

use std::sync::OnceLock;

use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold, mle_eval_bits};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::zk_sumcheck::RoundOracle;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::encode_round_evals;
use dsig_ring_switch::bitz_bridge::{GENERATOR, ORDER_FACTORS, U256, g_pow};
use dsig_ring_switch::bitz_gkr::{DenseOracle, GpLayer, GrandProductProof, LayerProdOracle};

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL_PLAIN: &[u8] = b"dsig-spine/intmul/plain";
const LABEL_PLAIN_BASE_ROUND: &[u8] = b"dsig-spine/intmul/plain/base-gkr/round";
const LABEL_PLAIN_BASE_CHILDREN: &[u8] = b"dsig-spine/intmul/plain/base-gkr/children";
const LABEL_PLAIN_MUL_ROUND: &[u8] = b"dsig-spine/intmul/plain/mul-gkr/round";
const LABEL_PLAIN_MUL_CHILDREN: &[u8] = b"dsig-spine/intmul/plain/mul-gkr/children";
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

    /// Segment bit variables for [`IntMulCo`] (`SLOT_VARS + log_n`, zero blinding half).
    pub const fn segment_vars(self) -> usize {
        SLOT_VARS + self.log_n()
    }

    /// Alias of [`Self::segment_vars`] (`SLOT_VARS + log_n`).
    pub const fn transparent_segment_vars(self) -> usize {
        SLOT_VARS + self.log_n()
    }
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
    w.count(p.layers.len());
    for layer in &p.layers {
        w.count(layer.rounds.len());
        for r in &layer.rounds {
            w.exts(r);
        }
        w.exts(&layer.children);
    }
}

fn read_gp_proof(r: &mut Reader<'_>) -> Option<GrandProductProof> {
    // Guard against huge allocation headers before reading: every layer has at least 2 children.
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
        let mut w = Writer::new();
        write_gp_proof(&mut w, &self.base_gkr);
        write_gp_proof(&mut w, &self.mul_gkr);
        w.ext(self.q_val);
        w.rounds(&self.bilin);
        w.exts(&self.bilin_finals);
        w.count(self.linear.len());
        for pair in &self.linear {
            w.exts(pair);
        }
        w.ext(self.seg_val);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let base_gkr = read_gp_proof(&mut r)?;
        let mul_gkr = read_gp_proof(&mut r)?;
        let q_val = r.ext()?;
        let bilin = r.rounds()?;
        let bilin_finals: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
        let lin_len = r.count()?;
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
    /// Bit stride between consecutive instance slots (`1 << 10 = 1024` bits).
    pub const SLOT_BITS: usize = 1 << SLOT_VARS;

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

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(), IntMulError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.mode.transparent_segment_vars()) {
            return Err(IntMulError::Segment);
        }
        let mode_tag = match self.mode {
            IntMulMode::General { .. } => 0u8,
            IntMulMode::FixedBase { .. } => 1u8,
        };
        t.absorb_small(
            LABEL_PLAIN,
            &[mode_tag, self.mode.log_n() as u8, BASE_PROD_VARS as u8, MUL_PROD_VARS as u8],
        );
        t.absorb_word(LABEL_PLAIN, self.seg.0 as u64);
        Ok(())
    }
}

/// Number of field elements sent by an all-`1` grand-product GKR of `(batch_vars, prod_vars)`:
/// `3` per cubic round across `prod_vars` layers plus `2` child evaluations per layer.
const fn ones_gkr_sends(batch_vars: usize, prod_vars: usize) -> usize {
    let rounds = prod_vars * batch_vars + prod_vars * (prod_vars - 1) / 2;
    3 * rounds + 2 * prod_vars
}

/// Prove an all-`1` output grand-product GKR over `leaves` (`2^(batch_vars + prod_vars)` entries),
/// sending every round polynomial and child evaluation through `tx` (plain or padded).
///
/// Uses constant-time layer halving and folding (`DenseOracle::new_ct`) so secret witness values
/// do not branch on `BinExt::ONE` or `lo == hi`.
fn prove_ones_gkr_in(
    leaves: Vec<BinExt>,
    batch_vars: usize,
    prod_vars: usize,
    round_label: &[u8],
    children_label: &[u8],
    tx: &mut Tx<'_>,
) -> (GrandProductProof, (Vec<BinExt>, BinExt)) {
    assert_eq!(leaves.len(), 1 << (batch_vars + prod_vars));
    let mut layers_v = Vec::with_capacity(prod_vars + 1);
    layers_v.push(leaves);
    for _ in 0..prod_vars {
        let prev = layers_v.last().expect("layer");
        let next = par::map_range(prev.len() / 2, 1 << 12, |y| prev[2 * y] * prev[2 * y + 1]);
        layers_v.push(next);
    }
    let _actual = layers_v.pop().expect("outputs");
    let mut point = tx.draw_challenges(batch_vars);
    let mut claim = BinExt::ONE;
    let mut layers = Vec::with_capacity(prod_vars);
    for _ in 0..prod_vars {
        let v = layers_v.pop().expect("layer");
        let half = v.len() / 2;
        let a = par::map_range(half, 1 << 12, |y| v[2 * y]);
        let b = par::map_range(half, 1 << 12, |y| v[2 * y + 1]);
        let mut oracle = DenseOracle::new_ct(eq_table(&point), a, b);
        let n = point.len();
        let mut rounds = Vec::with_capacity(n);
        let mut y_star = Vec::with_capacity(n);
        for _ in 0..n {
            let [c0, _eval1, c2, c3] = oracle.round_cubic();
            let sent = tx.send(round_label, &[c0, c2, c3]);
            let r = tx.draw_challenge();
            rounds.push([sent[0], sent[1], sent[2]]);
            y_star.push(r);
            oracle.bind(r);
        }
        let children = oracle.final_children();
        let sent_children = tx.send(children_label, &children);
        let lambda = tx.draw_challenge();
        claim = children[0] ^ (lambda * (children[0] ^ children[1]));
        point = core::iter::once(lambda).chain(y_star).collect();
        layers.push(GpLayer { rounds, children: [sent_children[0], sent_children[1]] });
    }
    (GrandProductProof { layers }, (point, claim))
}

/// Verify an all-`1` output grand-product GKR in the mode of `a` (`Plain` or `Recorder`).
///
/// Each layer's cubic round reduction is linear in `A::V` (`c1 = claim + c2 + c3`,
/// `p(r) = c0 + claim * r + c2 * (r + r^2) + c3 * (r + r^3)`), and each layer's child-product
/// check `eq(point, y*) * a * b = claim` takes one `a.mul`.
fn verify_ones_gkr_in<A: Algebra>(
    a: &mut A,
    batch_vars: usize,
    prod_vars: usize,
    round_label: &[u8],
    children_label: &[u8],
    proof: &GrandProductProof,
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, A::V)> {
    if proof.layers.len() != prod_vars {
        return None;
    }
    let mut point = t.challenge_exts(batch_vars);
    let mut claim = A::V::from(BinExt::ONE);
    for layer in &proof.layers {
        if layer.rounds.len() != point.len() {
            return None;
        }
        let mut y_star = Vec::with_capacity(point.len());
        for &msg in &layer.rounds {
            let m = a.recv(t, round_label, &msg);
            let r = t.challenge_ext();
            let r2 = r * r;
            let r3 = r2 * r;
            claim = m[0].clone() + claim * r + m[1].clone() * (r ^ r2) + m[2].clone() * (r ^ r3);
            y_star.push(r);
        }
        let ch = a.recv(t, children_label, &layer.children);
        let prod = a.mul(ch[0].clone(), ch[1].clone());
        let eq_v = eq_eval(&point, &y_star);
        if !a.zero(claim + prod * eq_v) {
            return None;
        }
        let lambda = t.challenge_ext();
        claim = ch[0].clone() + (ch[0].clone() + ch[1].clone()) * lambda;
        point = core::iter::once(lambda).chain(y_star).collect();
    }
    Some((point, claim))
}

fn prove_quad_bits_in(
    mut w: Vec<BinExt>,
    seg_words: &[u64],
    label: &[u8],
    tx: &mut Tx<'_>,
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
    rounds.push(tx.send_pair(label, [c0, c2]));
    let r0 = tx.draw_challenge();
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
        rounds.push(tx.send_pair(label, pair_products_c02(&w, &m)));
        let r = tx.draw_challenge();
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

/// One implementation for the transparent and hiding modes ([`crate::hidden`]): no `b = 1`
/// blinding half, no LDE layer masks, works down to `log_n = 0`. In hiding mode every GKR round,
/// child evaluation, bilinear round, linear round, and segment evaluation is padded, and the
/// verifier takes `8 + 9 + 1 = 18` products of hidden values (`BaseGKR` layers, `MulGKR` layers,
/// and the bilinear final `v_S * v_b`).
impl Coprocessor for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let log_n = self.mode.log_n();
        let base_batch_vars = self.mode.transparent_base_batch_vars();
        let sends = ones_gkr_sends(base_batch_vars, BASE_PROD_VARS)
            + ones_gkr_sends(log_n, MUL_PROD_VARS)
            + 1
            + 3 * (BILIN_K_VARS + log_n)
            + 2
            + 2 * self.mode.transparent_segment_vars()
            + 1;
        HiddenShape { sends, products: BASE_PROD_VARS + MUL_PROD_VARS + 1 }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(IntMulProof, Vec<Claim>), IntMulError> {
        tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let data_words = table.segment(self.seg);
        let n = self.mode.count();
        let log_n = self.mode.log_n();
        let base_batch_vars = self.mode.transparent_base_batch_vars();
        let base_batch = 1usize << base_batch_vars;

        // Step 1: BaseGKR (output = 1).
        let (s0_list, base_leaves) = build_base_leaves(self.mode, base_batch, data_words);
        let (base_gkr, (base_pt, _base_val)) = prove_ones_gkr_in(
            base_leaves,
            base_batch_vars,
            BASE_PROD_VARS,
            LABEL_PLAIN_BASE_ROUND,
            LABEL_PLAIN_BASE_CHILDREN,
            tx,
        );

        // Step 2: MulGKR (output = 1).
        let (s_chains, mul_leaves) = build_mul_leaves(self.mode, &s0_list, data_words);
        let (mul_gkr, (mul_pt, _mul_val)) = prove_ones_gkr_in(
            mul_leaves,
            log_n,
            MUL_PROD_VARS,
            LABEL_PLAIN_MUL_ROUND,
            LABEL_PLAIN_MUL_CHILDREN,
            tx,
        );

        // Step 3: Degree-3 bilinear sumcheck over `(k: 8, i: log_n)`.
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
        let sent_q = tx.send(LABEL_PLAIN_Q, &[q_val])[0];

        let mut bilin_oracle = BilinearOracle { e: e_bi, s: s_bi, b: b_bi };
        let mut bilin = Vec::with_capacity(bilin_vars);
        let mut z_bilin = Vec::with_capacity(bilin_vars);
        for _ in 0..bilin_vars {
            let evals = bilin_oracle.round_evals(3);
            let msg = encode_round_evals(&evals);
            bilin.push(tx.send(LABEL_PLAIN_BILIN, &msg));
            let r = tx.draw_challenge();
            z_bilin.push(r);
            bilin_oracle.bind(r);
        }
        let sent_bilin_finals: [BinExt; 2] =
            tx.send(LABEL_PLAIN_BILIN_FINALS, &[bilin_oracle.s[0], bilin_oracle.b[0]]).try_into().expect("two finals");
        let gamma = tx.draw_challenge();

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

        let (linear, rho, seg_val) = prove_quad_bits_in(w_tbl, data_words, LABEL_PLAIN_LINEAR, tx);
        debug_assert_eq!(seg_val, mle_eval_bits(data_words, &rho));
        let sent_seg_val = tx.send(LABEL_PLAIN_FINAL, &[seg_val])[0];

        let claim = (table.layout.lift(self.seg, &rho), seg_val);
        Ok((
            IntMulProof {
                base_gkr,
                mul_gkr,
                q_val: sent_q,
                bilin,
                bilin_finals: sent_bilin_finals,
                linear,
                seg_val: sent_seg_val,
            },
            vec![claim],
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
        let log_n = self.mode.log_n();
        let base_batch_vars = self.mode.transparent_base_batch_vars();

        let (base_pt, base_val) = verify_ones_gkr_in(
            a,
            base_batch_vars,
            BASE_PROD_VARS,
            LABEL_PLAIN_BASE_ROUND,
            LABEL_PLAIN_BASE_CHILDREN,
            &proof.base_gkr,
            t,
        )
        .ok_or(IntMulError::BaseGkr)?;

        let (mul_pt, mul_val) = verify_ones_gkr_in(
            a,
            log_n,
            MUL_PROD_VARS,
            LABEL_PLAIN_MUL_ROUND,
            LABEL_PLAIN_MUL_CHILDREN,
            &proof.mul_gkr,
            t,
        )
        .ok_or(IntMulError::MulGkr)?;

        let q_val = a.recv(t, LABEL_PLAIN_Q, &[proof.q_val]).pop().expect("one q_val");
        let bilin_vars = BILIN_K_VARS + log_n;
        let (z_bilin, f_bilin) =
            hidden::verify_rounds(a, t, LABEL_PLAIN_BILIN, q_val.clone(), &proof.bilin, bilin_vars, 3)
                .ok_or(IntMulError::ProofShape)?;
        let bf = a.recv(t, LABEL_PLAIN_BILIN_FINALS, &proof.bilin_finals);
        let gamma = t.challenge_ext();

        let r_ml = &mul_pt[..MUL_PROD_VARS];
        let r_mi = &mul_pt[MUL_PROD_VARS..];
        let eq_r_ml = eq_table(r_ml);
        let z_k = &z_bilin[..BILIN_K_VARS];
        let z_i = &z_bilin[BILIN_K_VARS..];
        let eq_z_k = eq_table(z_k);

        let k_dot = (0..B_BITS).fold(BinExt::ZERO, |acc, k| acc ^ (eq_r_ml[k] * eq_z_k[k]));
        let i_dot = eq_eval(r_mi, z_i);
        let prod_sb = a.mul(bf[0].clone(), bf[1].clone());
        if !a.zero(f_bilin + prod_sb * (k_dot * i_dot)) {
            return Err(IntMulError::BilinearFinal);
        }

        let r_bj = &base_pt[..BASE_PROD_VARS];
        let r_bi = &base_pt[BASE_PROD_VARS..];
        let eq_r_bj = eq_table(r_bj);
        let base_const = eq_r_bj[A_BITS];
        let g2 = gamma * gamma;
        let g3 = g2 * gamma;
        let linear_target = base_val
            + A::V::from(BinExt::ONE ^ base_const)
            + (mul_val + A::V::from(BinExt::ONE) + q_val) * gamma
            + bf[0].clone() * g2
            + bf[1].clone() * g3;

        let seg_vars = self.mode.transparent_segment_vars();
        let (rho, f_linear) =
            hidden::verify_quad_rounds(a, t, LABEL_PLAIN_LINEAR, linear_target, &proof.linear, seg_vars)
                .ok_or(IntMulError::ProofShape)?;
        let seg_val = a.recv(t, LABEL_PLAIN_FINAL, &[proof.seg_val]).pop().expect("one seg_val");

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
        if !a.zero(f_linear + seg_val.clone() * w_rho) {
            return Err(IntMulError::LinearFinal);
        }

        Ok(vec![(layout.lift(self.seg, &rho), seg_val)])
    }
}

impl CoProver for IntMulCo {
    type Proof = IntMulProof;
    type Error = IntMulError;

    fn prove(
        &self,
        table: &Bits<'_>,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(IntMulProof, Vec<Claim>), IntMulError> {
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
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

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
            assert_eq!(IntMulCo::segment_vars(mode), mode.segment_vars());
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

    fn intmul_sent_in_order(p: &IntMulProof) -> Vec<BinExt> {
        let mut out = Vec::new();
        for l in &p.base_gkr.layers {
            out.extend(l.rounds.iter().flatten().copied());
            out.extend(l.children);
        }
        for l in &p.mul_gkr.layers {
            out.extend(l.rounds.iter().flatten().copied());
            out.extend(l.children);
        }
        out.push(p.q_val);
        out.extend(p.bilin.iter().flatten().copied());
        out.extend(p.bilin_finals);
        out.extend(p.linear.iter().flatten().copied());
        out.push(p.seg_val);
        out
    }

    #[test]
    fn intmul_co_runs_hiding_across_all_pcs_modes_with_refusals_tamper_and_two_witnesses() {
        use crate::hidden::harness::{self, Cheat};
        use crate::zk::ZkPcsMode;

        let general_a = vec![
            IntMulInstance::from_u64(u64::MAX, u64::MAX),
            IntMulInstance::from_u64(0xDEAD_BEEF_CAFE_BABE, 0x0123_4567_89AB_CDEF),
        ];
        let general_b = vec![
            IntMulInstance::from_u64(0x1111_2222_3333_4444, 0x5555_6666_7777_8888),
            IntMulInstance::from_u64(17, 999_999_937),
        ];
        let fixed_a = vec![
            IntMulInstance::from_ab([0x0FFF_FFFC_0FFF_FFFC, 0x0FFF_FFFC_0FFF_FFFF, 0], [5, 1, 2]),
        ];
        let fixed_b = vec![
            IntMulInstance::from_ab([0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, 1], [99, 2, 3]),
        ];

        for (mode, insts_a, insts_b) in [
            (IntMulMode::General { log_n: 1 }, general_a, general_b),
            (IntMulMode::FixedBase { log_n: 0 }, fixed_a, fixed_b),
        ] {
            let layout = Layout::new(&[("mul", IntMulCo::segment_vars(mode))]).unwrap();
            let co = IntMulCo::new(&layout, "mul", mode).unwrap();
            let mut wa = vec![0u64; layout.words()];
            let mut wb = vec![0u64; layout.words()];
            co.fill(&layout, &insts_a, &mut wa);
            co.fill(&layout, &insts_b, &mut wb);

            // Round-trip under Uniform.
            let pcs_mode = ZkPcsMode::Uniform;
            let proof = harness::run(&layout, &wa, &co, pcs_mode, Cheat::default())
                .unwrap_or_else(|e| panic!("{mode:?} {pcs_mode:?}: {e}"));
            assert_eq!(intmul_sent_in_order(proof.inner()).len(), co.hidden_shape(&layout).sends);
            assert_eq!(proof.products().len(), 18);
            // Tampering each component of the hidden proof is refused at the opening.
            type HP = crate::hidden::HiddenProof<IntMulProof>;
            let tampers: [(&str, &dyn Fn(&mut HP)); 6] = [
                ("base_gkr child", &|p| p.tamper_for_test(|i, _, _, _| i.base_gkr.layers[0].children[0] ^= BinExt::ONE)),
                ("mul_gkr child", &|p| p.tamper_for_test(|i, _, _, _| i.mul_gkr.layers[0].children[1] ^= BinExt::ONE)),
                ("q_val", &|p| p.tamper_for_test(|i, _, _, _| i.q_val ^= BinExt::ONE)),
                ("bilin_finals", &|p| p.tamper_for_test(|i, _, _, _| i.bilin_finals[0] ^= BinExt::ONE)),
                ("seg_val", &|p| p.tamper_for_test(|i, _, _, _| i.seg_val ^= BinExt::ONE)),
                ("opened product", &|p| p.tamper_for_test(|_, _, _, o| o[0] ^= BinExt::ONE)),
            ];
            for (name, f) in tampers {
                let err = harness::run_tampered(&layout, &wa, &co, pcs_mode, Cheat::default(), f).unwrap_err();
                assert!(err.starts_with("finish: "), "{mode:?} {pcs_mode:?} {name}: {err}");
            }

            // Two-witness view-equivalence under shifted pads.
            harness::one_view_two_witnesses(&layout, &co, &wa, &wb, &intmul_sent_in_order);

            // Refusal teeth + check-off control on a forged product bit (fails MulGKR layer 0 = check 8).
            let mut bad_insts = insts_a.clone();
            bad_insts[0].c[0] ^= 1 << 7;
            let mut bad_w = vec![0u64; layout.words()];
            co.fill(&layout, &bad_insts, &mut bad_w);
            harness::refusals(&layout, &bad_w, &co, BASE_PROD_VARS);
        }
    }
}

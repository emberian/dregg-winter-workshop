// SPDX-License-Identifier: AGPL-3.0-or-later
//! One-transaction fault proof for native-float inference: one output of one matrix product of
//! an unmodified `BF16` / `FP8` engine, judged on the input the engine itself committed.
//!
//! An operator signs a [`HopReceipt`] with its pinned `ML-DSA-44` key. It names one registered matrix
//! and commits the operand rows the engine read (`x_in_root`) and the rows it wrote
//! (`y_out_root`). [`verify_hop_fault`] opens one row `x`, one registered column `W_j` and one output
//! `y`, forms the exact sum in integers and compares:
//!
//! ```text
//! |y - s·<x, W_j>|  >  |s·<x, W_j>| / 2^store_bits
//!                      + 2 (1 + 2^-store_bits) · depth / 2^24 · |s|·<|x|, |W_j|>
//!                      + 2^-floor_exp
//! ```
//!
//! with `s` the product of the row's and the column's scales. The right side is the radius of the
//! matrix's [`RoundingContract`]. `Dsig.Infer.SingleHop.honest_gemm_not_convicted` proves that no
//! engine within the contract satisfies the inequality, whatever order it adds in, so tile
//! layout, batching and hardware never cost an honest operator its bond. The reference is never chained
//! through another hop, so the radius is that of one product.
//!
//! # Who fixes the radius
//!
//! The contract is part of the matrix root the registry authority registered. A receipt
//! repeats it and is judged only when the two agree, so an operator cannot sign itself a
//! wider radius; [`HopReceipt::client_accepts`] is where a client refuses such a receipt before paying.
//!
//! # What one hop does not show
//!
//! The check covers the product, on operands the operator chose. That the operand is the previous block's
//! output, and the work between products, are not judged here
//! (`Dsig.Infer.SingleHop.tooth_zero_operand_trivialization` is why that matters to whoever samples hops). A
//! row holding an infinity or a NaN cannot be judged ([`HopError::NotFinite`]) and should be refused
//! by the client. The opening of `y` exists only if the operator hands it out.
//!
//! # Commitments
//!
//! ```text
//! matrix root = H("DRGHOP/MAT/v1" || contract(8) || K_le4 || N_le4 || column tree root)
//! column j    = H("DRGHOP/W/v1" || j_le4 || scale_f32 || salt(32) || W_j)
//! x row t     = H("DRGHOP/X/v1" || t_le4 || scale_f32 || salt(32) || x_t)
//! y tile i    = H("DRGHOP/Y/v1" || i_le4 || salt(32) || 128 outputs)     i = t * ceil(N/128) + j/128
//! ```
//!
//! Salts keep a column's scale and an activation from being guessed out of a public root. The
//! matrix root takes the place of a `PTQ1_0` root in the model record or its manifest. A
//! conviction publishes the one row, column and tile it opens.
//!
//! # Evidence
//!
//! Staged in a [`crate::scan_slash`] evidence account (same `INIT` / `WRITE` / `CLOSE`):
//!
//! ```text
//! payload = "DRGHOP01" || receipt(208) || cluster_genesis(32)
//!        || [manifest entry(44) || path]            when the model has more than one matrix
//!        || column tree root(32) || opening
//! opening = t(4) || j(4) || x scale(4) || W scale(4) || x salt(32) || W salt(32) || y salt(32)
//!        || x path || W path || y path || y tile || W_j || x_t
//! ```

use crate::col_dispute::dispute58::{merkle_verify_with, tree_depth};
use crate::receipt::{
    manifest_root_from_path_bytes, DeploymentDomain, Hashv, ManifestEntry, expected_manifest_depth,
};

/// Instruction opcodes.
pub mod ix {
    /// Opens a [`crate::pq_receipt::MldsaJobKind::LayerReceipt`] job; `WRITE`, `STEP` and `CLOSE` are shared.
    pub const OPEN_MLDSA_LAYER_JOB: u8 = 49;
    pub const SINGLE_HOP_COLUMN_SLASH: u8 = 50;
}

/// `SINGLE_HOP_COLUMN_SLASH`:
/// `[challenger (signer, w), config, operator_bond (w), operator_vault (w), finder_dregg (w),
///   treasury_dregg (w), dregg_mint, token_2022_program, model, evidence (w), mldsa_job (w),
///   opslash (w), system]`.
pub mod accounts {
    pub const LEN: usize = 13;
    pub const CHALLENGER: usize = 0;
    pub const CONFIG: usize = 1;
    pub const BOND: usize = 2;
    pub const VAULT: usize = 3;
    pub const FINDER_DREGG: usize = 4;
    pub const TREASURY_DREGG: usize = 5;
    pub const MINT: usize = 6;
    pub const TOKEN_PROGRAM: usize = 7;
    pub const MODEL: usize = 8;
    pub const EVIDENCE: usize = 9;
    pub const MLDSA_JOB: usize = 10;
    pub const OPSLASH: usize = 11;
    pub const SYSTEM: usize = 12;
}

pub const PAYLOAD_MAGIC: &[u8; 8] = b"DRGHOP01";
pub const RECEIPT_DOMAIN: &[u8] = b"DRGHOP/RCPT/v1";
pub const MATRIX_DOMAIN: &[u8] = b"DRGHOP/MAT/v1";
pub const W_LEAF_DOMAIN: &[u8] = b"DRGHOP/W/v1";
pub const W_NODE_DOMAIN: &[u8] = b"DRGHOP/WN/v1";
pub const X_LEAF_DOMAIN: &[u8] = b"DRGHOP/X/v1";
pub const X_NODE_DOMAIN: &[u8] = b"DRGHOP/XN/v1";
pub const Y_LEAF_DOMAIN: &[u8] = b"DRGHOP/Y/v1";
pub const Y_NODE_DOMAIN: &[u8] = b"DRGHOP/YN/v1";

/// Outputs per `y` leaf.
pub const Y_TILE: usize = 128;
/// Longest product judged: the accumulator's bins hold this many terms, and one transaction's compute
/// budget covers them.
pub const MAX_HOP_K: u32 = 16_384;
pub const MAX_HOP_N: u32 = 1 << 20;
pub const MAX_HOP_ROWS: u32 = 1 << 16;
/// `log2` of the inverse unit roundoff of the `binary32` accumulator.
pub const ACC_BITS: u32 = 24;

/// Storage formats, by the code a contract names them with.
pub mod fmt {
    pub const BF16: u8 = 0;
    pub const FP8_E4M3: u8 = 1;
    pub const FP16: u8 = 2;
    pub const FP32: u8 = 3;
}

const fn width(f: u8) -> usize {
    match f {
        fmt::FP8_E4M3 => 1,
        fmt::FP32 => 4,
        _ => 2,
    }
}

/// `(mantissa bits, exponent bits, exponent of a mantissa unit at biased exponent 1)`.
const fn layout(f: u8) -> (u32, u32, i32) {
    match f {
        fmt::BF16 => (7, 8, -133),
        fmt::FP8_E4M3 => (3, 4, -9),
        fmt::FP16 => (10, 5, -24),
        _ => (23, 8, -149),
    }
}

/// `(negative, mantissa, e)` with value `±mantissa · 2^(e + unit)`, `unit` the layout's third entry;
/// `None` for an infinity or a NaN.
#[inline(always)]
fn split_float(f: u8, bits: u32) -> Option<(bool, u64, u32)> {
    let (mb, eb, _) = layout(f);
    let frac = bits & ((1 << mb) - 1);
    let e = (bits >> mb) & ((1 << eb) - 1);
    let neg = (bits >> (mb + eb)) & 1 != 0;
    // `E4M3` spends only the all-ones mantissa of its top exponent on NaN.
    let special = if f == fmt::FP8_E4M3 { e == 15 && frac == 7 } else { e == (1 << eb) - 1 };
    if special {
        return None;
    }
    Some(if e == 0 {
        (neg, u64::from(frac), 0)
    } else {
        (neg, u64::from(frac | (1 << mb)), e.wrapping_sub(1))
    })
}

#[inline(always)]
fn bits_at(f: u8, s: &[u8]) -> u32 {
    match width(f) {
        1 => u32::from(s[0]),
        2 => u32::from(u16::from_le_bytes([s[0], s[1]])),
        _ => u32::from_le_bytes([s[0], s[1], s[2], s[3]]),
    }
}

/// What a compliant kernel of one matrix product may do (`8 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundingContract {
    pub x_fmt: u8,
    pub w_fmt: u8,
    pub y_fmt: u8,
    /// The output is stored with relative error at most `2^-store_bits`.
    pub store_bits: u8,
    /// Most `binary32` roundings between a product and the stored output, scale multiplications
    /// included. `K + 4` admits every order of the additions.
    pub depth: u16,
    /// Every underflow together moves the output by at most `2^-floor_exp`.
    pub floor_exp: u8,
}

impl RoundingContract {
    pub const LEN: usize = 8;

    /// The contract that admits every summation order of a `K`-term product in `x_fmt * w_fmt`,
    /// stored to nearest in `y_fmt`. Its radius grows with `K` and is about a sixth of a typical output at
    /// `K = 16,384`: register [`Self::tiled`] for a kernel whose lanes are known.
    pub const fn any_order(x_fmt: u8, w_fmt: u8, y_fmt: u8, dim_k: u32) -> Self {
        Self::with_depth(x_fmt, w_fmt, y_fmt, dim_k + 4)
    }

    /// The contract of a kernel that accumulates in `lanes` interleaved partial sums and then adds
    /// those up in any order: a path has at most `K / lanes + lanes` additions, the product and
    /// three scale multiplications.
    pub const fn tiled(x_fmt: u8, w_fmt: u8, y_fmt: u8, dim_k: u32, lanes: u32) -> Self {
        Self::with_depth(x_fmt, w_fmt, y_fmt, dim_k.div_ceil(lanes) + lanes + 4)
    }

    const fn with_depth(x_fmt: u8, w_fmt: u8, y_fmt: u8, depth: u32) -> Self {
        let (store_bits, floor_exp) = match y_fmt {
            fmt::BF16 => (8, 100),
            fmt::FP16 => (11, 24),
            _ => (24, 100),
        };
        Self { x_fmt, w_fmt, y_fmt, store_bits, depth: depth as u16, floor_exp }
    }

    pub fn encode(&self) -> [u8; Self::LEN] {
        let d = self.depth.to_le_bytes();
        [self.x_fmt, self.w_fmt, self.y_fmt, self.store_bits, d[0], d[1], self.floor_exp, 0]
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[7] != 0 {
            return None;
        }
        Some(Self {
            x_fmt: src[0],
            w_fmt: src[1],
            y_fmt: src[2],
            store_bits: src[3],
            depth: u16::from_le_bytes([src[4], src[5]]),
            floor_exp: src[6],
        })
    }

    /// Formats this verifier reads, and a radius no wider than directed rounding of a `K`-term sum needs:
    /// a looser contract would leave little to detect.
    pub fn valid_for(&self, dim_k: u32) -> bool {
        let (least_store, least_floor, most_floor) = match self.y_fmt {
            fmt::BF16 => (7, 80, 126),
            fmt::FP16 => (10, 20, 24),
            fmt::FP32 => (23, 80, 126),
            _ => return false,
        };
        self.x_fmt <= fmt::FP16
            && self.w_fmt <= fmt::FP16
            && (least_store..=24).contains(&self.store_bits)
            && (least_floor..=most_floor).contains(&self.floor_exp)
            && self.depth > 0
            && u32::from(self.depth) <= dim_k.saturating_add(4)
    }
}

/// Why evidence convicts nobody.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HopError {
    /// The payload or opening has the wrong length or framing.
    Malformed,
    /// Dimensions, row, column or contract out of range.
    InvalidStatement,
    /// The receipt's contract is not the registered one, or the matrix is not the registered matrix.
    InvalidMatrix,
    InvalidXProof,
    InvalidColumnProof,
    InvalidYProof,
    /// An operand or a scale is an infinity or a NaN, or the output is one and the exact sum is large
    /// enough that a compliant kernel may have overflowed.
    NotFinite,
    /// Everything authenticates and the output is within the contract's radius.
    WithinRadius,
}

/// The operator's signed statement about one matrix product (`208 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HopReceipt {
    /// Escrow or channel the answer is billed to (all-zero when unbilled).
    pub tab: [u8; 32],
    /// `OperatorBond` owner.
    pub worker: [u8; 32],
    pub model_id: u64,
    /// Index of the matrix in the model's manifest.
    pub layer_idx: u32,
    pub rows: u32,
    pub seq: u64,
    pub issued_slot: u64,
    pub fee: u64,
    pub contract: RoundingContract,
    pub x_in_root: [u8; 32],
    pub y_out_root: [u8; 32],
    /// `SHA-256` of the `ML-DSA-44` key that signs the receipt.
    pub mldsa44_pk_hash: [u8; 32],
}

impl HopReceipt {
    pub const LEN: usize = 32 * 5 + 8 * 6;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..32].copy_from_slice(&self.tab);
        out[32..64].copy_from_slice(&self.worker);
        out[64..72].copy_from_slice(&self.model_id.to_le_bytes());
        out[72..76].copy_from_slice(&self.layer_idx.to_le_bytes());
        out[76..80].copy_from_slice(&self.rows.to_le_bytes());
        out[80..88].copy_from_slice(&self.seq.to_le_bytes());
        out[88..96].copy_from_slice(&self.issued_slot.to_le_bytes());
        out[96..104].copy_from_slice(&self.fee.to_le_bytes());
        out[104..112].copy_from_slice(&self.contract.encode());
        out[112..144].copy_from_slice(&self.x_in_root);
        out[144..176].copy_from_slice(&self.y_out_root);
        out[176..208].copy_from_slice(&self.mldsa44_pk_hash);
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        let array = |at: usize| -> [u8; 32] { src[at..at + 32].try_into().unwrap() };
        let word = |at: usize| u64::from_le_bytes(src[at..at + 8].try_into().unwrap());
        let half = |at: usize| u32::from_le_bytes(src[at..at + 4].try_into().unwrap());
        Some(Self {
            tab: array(0),
            worker: array(32),
            model_id: word(64),
            layer_idx: half(72),
            rows: half(76),
            seq: word(80),
            issued_slot: word(88),
            fee: word(96),
            contract: RoundingContract::decode(&src[104..112])?,
            x_in_root: array(112),
            y_out_root: array(144),
            mldsa44_pk_hash: array(176),
        })
    }

    /// `SHA-256("DRGHOP/RCPT/v1" || program_id || cluster_genesis || receipt)`: what the operator's
    /// [`crate::pq_receipt::MldsaJobKind::LayerReceipt`] signature attests. There is no form
    /// without a deployment.
    pub fn digest_in(&self, h: Hashv, deployment: &DeploymentDomain) -> [u8; 32] {
        h(&[RECEIPT_DOMAIN, &deployment.program_id, &deployment.cluster_genesis, &self.encode()])
    }

    /// Whether a client should pay for an answer carrying this receipt: it is billed to the client's
    /// `tab`, names the registered contract, and is fresh enough to be judged later.
    pub fn client_accepts(
        &self,
        tab: &[u8; 32],
        registered: &RoundingContract,
        min_slot: u64,
        observed_slot: u64,
        max_skew: u64,
    ) -> bool {
        &self.tab == tab
            && &self.contract == registered
            && self.rows > 0
            && self.rows <= MAX_HOP_ROWS
            && self.x_in_root != [0; 32]
            && self.y_out_root != [0; 32]
            && self.issued_slot >= min_slot
            && observed_slot <= self.issued_slot.saturating_add(max_skew)
            && self.issued_slot <= observed_slot.saturating_add(max_skew)
    }
}

/// The root a registry record or manifest entry holds for a native-float matrix.
pub fn matrix_root(
    h: Hashv,
    contract: &RoundingContract,
    dim_k: u32,
    dim_n: u32,
    column_root: &[u8; 32],
) -> [u8; 32] {
    h(&[MATRIX_DOMAIN, &contract.encode(), &dim_k.to_le_bytes(), &dim_n.to_le_bytes(), column_root])
}

pub fn w_leaf(h: Hashv, j: u32, scale: u32, salt: &[u8], col: &[u8]) -> [u8; 32] {
    h(&[W_LEAF_DOMAIN, &j.to_le_bytes(), &scale.to_le_bytes(), salt, col])
}

pub fn x_leaf(h: Hashv, t: u32, scale: u32, salt: &[u8], row: &[u8]) -> [u8; 32] {
    h(&[X_LEAF_DOMAIN, &t.to_le_bytes(), &scale.to_le_bytes(), salt, row])
}

pub fn y_leaf(h: Hashv, i: u32, salt: &[u8], tile: &[u8]) -> [u8; 32] {
    h(&[Y_LEAF_DOMAIN, &i.to_le_bytes(), salt, tile])
}

// ----- exact arithmetic -------------------------------------------------------------------------

/// A nonnegative integer below `2^1152`. The largest value a verdict forms has under 900 bits; an
/// operation that would lose bits returns `None`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Wide([u64; Wide::N]);

impl Wide {
    const N: usize = 18;

    const fn of(v: u64) -> Self {
        let mut w = [0u64; Self::N];
        w[0] = v;
        Self(w)
    }

    fn mul(&mut self, m: u64) -> Option<()> {
        let mut carry = 0u64;
        for limb in self.0.iter_mut() {
            let t = u128::from(*limb).wrapping_mul(u128::from(m)).wrapping_add(u128::from(carry));
            *limb = t as u64;
            carry = (t >> 64) as u64;
        }
        (carry == 0).then_some(())
    }

    fn add(&mut self, o: &Self) -> Option<()> {
        let mut carry = false;
        for (a, b) in self.0.iter_mut().zip(o.0.iter()) {
            let (s, c1) = a.overflowing_add(*b);
            let (s, c2) = s.overflowing_add(u64::from(carry));
            *a = s;
            carry = c1 | c2;
        }
        (!carry).then_some(())
    }

    fn shl(&self, n: u32) -> Option<Self> {
        if self.bits().checked_add(n)? > 64 * Self::N as u32 {
            return None;
        }
        let (words, off) = ((n >> 6) as usize, n & 63);
        let mut out = [0u64; Self::N];
        let mut i = words;
        while i < Self::N {
            let src = i.wrapping_sub(words);
            out[i] = self.0[src] << off;
            if off != 0 && src > 0 {
                out[i] |= self.0[src.wrapping_sub(1)] >> 64u32.wrapping_sub(off);
            }
            i = i.wrapping_add(1);
        }
        Some(Self(out))
    }

    fn bits(&self) -> u32 {
        for i in (0..Self::N).rev() {
            if self.0[i] != 0 {
                return (i as u32).wrapping_mul(64).wrapping_add(64 - self.0[i].leading_zeros());
            }
        }
        0
    }

    fn gt(&self, o: &Self) -> bool {
        for i in (0..Self::N).rev() {
            if self.0[i] != o.0[i] {
                return self.0[i] > o.0[i];
            }
        }
        false
    }

    /// `|self - o|`.
    fn abs_diff(&self, o: &Self) -> Self {
        let (a, b) = if self.gt(o) { (self, o) } else { (o, self) };
        let mut out = [0u64; Self::N];
        let mut borrow = false;
        for i in 0..Self::N {
            let (d, b1) = a.0[i].overflowing_sub(b.0[i]);
            let (d, b2) = d.overflowing_sub(u64::from(borrow));
            out[i] = d;
            borrow = b1 | b2;
        }
        Self(out)
    }
}

/// Magnitudes of the positive (`[0]`) and negative (`[1]`) products, binned by exponent: bin `l`
/// counts units of `2^(16 l)`. A product has at most 22 bits, the shift inside a bin adds 15 and
/// [`MAX_HOP_K`] terms add 14, so a bin stays below `2^51`. Biased exponents sum to at most 506.
type Bins = [[u64; 32]; 2];

#[inline(never)]
fn accumulate<const X: u8, const W: u8>(x: &[u8], w: &[u8], bins: &mut Bins) -> Option<()> {
    for (a, b) in x.chunks_exact(width(X)).zip(w.chunks_exact(width(W))) {
        let (na, ma, ea) = split_float(X, bits_at(X, a))?;
        let (nb, mb, eb) = split_float(W, bits_at(W, b))?;
        let e = ea.wrapping_add(eb);
        let bin = &mut bins[usize::from(na ^ nb)][((e >> 4) & 31) as usize];
        *bin = bin.wrapping_add(ma.wrapping_mul(mb) << (e & 15));
    }
    Some(())
}

fn sum_products(c: &RoundingContract, x: &[u8], w: &[u8], bins: &mut Bins) -> Option<()> {
    use fmt::{BF16, FP16, FP8_E4M3 as FP8};
    match (c.x_fmt, c.w_fmt) {
        (BF16, BF16) => accumulate::<BF16, BF16>(x, w, bins),
        (BF16, FP8) => accumulate::<BF16, FP8>(x, w, bins),
        (BF16, FP16) => accumulate::<BF16, FP16>(x, w, bins),
        (FP8, BF16) => accumulate::<FP8, BF16>(x, w, bins),
        (FP8, FP8) => accumulate::<FP8, FP8>(x, w, bins),
        (FP8, FP16) => accumulate::<FP8, FP16>(x, w, bins),
        (FP16, BF16) => accumulate::<FP16, BF16>(x, w, bins),
        (FP16, FP8) => accumulate::<FP16, FP8>(x, w, bins),
        (FP16, FP16) => accumulate::<FP16, FP16>(x, w, bins),
        _ => None,
    }
}

fn collect(bins: &[u64; 32]) -> Option<Wide> {
    let mut out = Wide::of(0);
    // Horner from the top bin.
    for l in (0..32).rev() {
        out = out.shl(16)?;
        out.add(&Wide::of(bins[l]))?;
    }
    Some(out)
}

/// `Contract.convicts` of the Lean model on `s·<x, w>` and `y`: whether `y` is outside the
/// contract's radius. `None` when the values do not decide it ([`HopError::NotFinite`]).
#[inline(never)]
pub fn outside_radius(
    c: &RoundingContract,
    x: &[u8],
    w: &[u8],
    x_scale: u32,
    w_scale: u32,
    y_bits: u32,
) -> Option<bool> {
    let mut bins: Bins = [[0; 32]; 2];
    sum_products(c, x, w, &mut bins)?;
    let (sx_neg, sx, ex) = split_float(fmt::FP32, x_scale)?;
    let (sw_neg, sw, ew) = split_float(fmt::FP32, w_scale)?;
    let unit = |f: u8| layout(f).2;
    let (ex, ew) = (ex as i32 + unit(fmt::FP32), ew as i32 + unit(fmt::FP32));
    let flip = sx_neg ^ sw_neg;
    let mut pos = collect(&bins[usize::from(flip)])?;
    let mut neg = collect(&bins[usize::from(!flip)])?;
    let e0 = unit(c.x_fmt) + unit(c.w_fmt);

    let Some((y_neg, y, ey)) = split_float(c.y_fmt, y_bits) else {
        // Every partial value of a compliant run is below twice the magnitude of its terms plus the
        // floor (`runs_bounded`), so with two bits to spare it cannot overflow.
        let mut mag = pos;
        mag.add(&neg)?;
        let bits = |m: u64| 64 - m.leading_zeros() as i32;
        let top = (mag.bits() as i32 + e0).max(0) + (bits(sx) + ex).max(0) + (bits(sw) + ew).max(0);
        let limit = if c.y_fmt == fmt::FP16 { 13 } else { 125 };
        return (top <= limit).then_some(true);
    };
    let ey = ey as i32 + unit(c.y_fmt);

    // One unit `2^u` in which the sum, the output and the floor are integers.
    let es = e0 + ex + ew;
    let floor = -i32::from(c.floor_exp);
    let u = es.min(ey).min(floor);
    let scale = sx.wrapping_mul(sw);
    pos.mul(scale)?;
    neg.mul(scale)?;
    pos = pos.shl((es - u) as u32)?;
    neg = neg.shl((es - u) as u32)?;
    let y = Wide::of(y).shl((ey - u) as u32)?;

    let mut magnitude = pos;
    magnitude.add(&neg)?;
    let sum = pos.abs_diff(&neg);
    // `|y - (pos - neg)|`
    if y_neg {
        pos.add(&y)?;
    } else {
        neg.add(&y)?;
    }
    let mut error = pos.abs_diff(&neg);

    let store = 1u64 << c.store_bits;
    let both = store << ACC_BITS;
    error.mul(both)?;
    magnitude.mul(2 * (store + 1) * u64::from(c.depth))?;
    let mut radius = sum.shl(ACC_BITS)?;
    radius.add(&magnitude)?;
    radius.add(&Wide::of(both).shl((floor - u) as u32)?)?;
    Some(error.gt(&radius))
}

// ----- the fault proof --------------------------------------------------------------------------

/// What the signed receipt and the registry fix about the product.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HopStatement {
    pub contract: RoundingContract,
    pub dim_k: u32,
    pub dim_n: u32,
    pub rows: u32,
    pub column_root: [u8; 32],
    pub x_in_root: [u8; 32],
    pub y_out_root: [u8; 32],
}

/// The output the operator committed at row `row_t`, column `col_j` is outside the contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HopFault {
    pub row_t: u32,
    pub col_j: u32,
    /// The committed output, in the contract's output format.
    pub y_bits: u32,
}

const OPENING_HEAD: usize = 16 + 3 * 32;

fn tiles(dim_n: u32) -> usize {
    (dim_n as usize).div_ceil(Y_TILE)
}

fn take<'a>(src: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if src.len() < n {
        return None;
    }
    let (head, tail) = src.split_at(n);
    *src = tail;
    Some(head)
}

/// Judge an opening. `Ok` is a proven fault; [`HopError::WithinRadius`] means the output is one a
/// compliant engine may produce; every other error means the opening shows nothing.
#[inline(never)]
pub fn verify_hop_fault(h: Hashv, st: &HopStatement, opening: &[u8]) -> Result<HopFault, HopError> {
    let c = &st.contract;
    if st.dim_k == 0
        || st.dim_k > MAX_HOP_K
        || st.dim_n == 0
        || st.dim_n > MAX_HOP_N
        || st.rows == 0
        || st.rows > MAX_HOP_ROWS
        || !c.valid_for(st.dim_k)
    {
        return Err(HopError::InvalidStatement);
    }
    let mut rest = opening;
    let head = take(&mut rest, OPENING_HEAD).ok_or(HopError::Malformed)?;
    let field = |i: usize| u32::from_le_bytes([head[4 * i], head[4 * i + 1], head[4 * i + 2], head[4 * i + 3]]);
    let (row_t, col_j, x_scale, w_scale) = (field(0), field(1), field(2), field(3));
    if row_t >= st.rows || col_j >= st.dim_n {
        return Err(HopError::InvalidStatement);
    }
    let (x_salt, w_salt, y_salt) = (&head[16..48], &head[48..80], &head[80..112]);
    let (row, col) = (row_t as usize, col_j as usize);
    let (k, per_row) = (st.dim_k as usize, tiles(st.dim_n));
    let tile = col / Y_TILE;
    let tile_len = (st.dim_n as usize - tile * Y_TILE).min(Y_TILE);
    // Fits: `rows <= 2^16` and `per_row <= 2^13`.
    let y_idx = row * per_row + tile;
    let (d_x, d_w, d_y) = (
        tree_depth(st.rows as usize),
        tree_depth(st.dim_n as usize),
        tree_depth(st.rows as usize * per_row),
    );
    let x_path = take(&mut rest, d_x * 32).ok_or(HopError::Malformed)?;
    let w_path = take(&mut rest, d_w * 32).ok_or(HopError::Malformed)?;
    let y_path = take(&mut rest, d_y * 32).ok_or(HopError::Malformed)?;
    let y_tile = take(&mut rest, tile_len * width(c.y_fmt)).ok_or(HopError::Malformed)?;
    let w_col = take(&mut rest, k * width(c.w_fmt)).ok_or(HopError::Malformed)?;
    let x_row = take(&mut rest, k * width(c.x_fmt)).ok_or(HopError::Malformed)?;
    if !rest.is_empty() {
        return Err(HopError::Malformed);
    }

    let leaf = y_leaf(h, y_idx as u32, y_salt, y_tile);
    if !merkle_verify_with(h, Y_NODE_DOMAIN, &st.y_out_root, y_idx, d_y, leaf, y_path) {
        return Err(HopError::InvalidYProof);
    }
    let leaf = w_leaf(h, col_j, w_scale, w_salt, w_col);
    if !merkle_verify_with(h, W_NODE_DOMAIN, &st.column_root, col, d_w, leaf, w_path) {
        return Err(HopError::InvalidColumnProof);
    }
    let leaf = x_leaf(h, row_t, x_scale, x_salt, x_row);
    if !merkle_verify_with(h, X_NODE_DOMAIN, &st.x_in_root, row, d_x, leaf, x_path) {
        return Err(HopError::InvalidXProof);
    }

    let y_bits = bits_at(c.y_fmt, &y_tile[(col % Y_TILE) * width(c.y_fmt)..]);
    match outside_radius(c, x_row, w_col, x_scale, w_scale, y_bits) {
        None => Err(HopError::NotFinite),
        Some(false) => Err(HopError::WithinRadius),
        Some(true) => Ok(HopFault { row_t, col_j, y_bits }),
    }
}

/// An evidence payload, split.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HopEvidence<'a> {
    pub receipt: HopReceipt,
    pub cluster_genesis: [u8; 32],
    /// Manifest entry and path bytes, for a model of more than one matrix.
    pub manifest: Option<(ManifestEntry, &'a [u8])>,
    pub column_root: [u8; 32],
    pub opening: &'a [u8],
}

impl<'a> HopEvidence<'a> {
    pub fn split(payload: &'a [u8], num_layers: u32) -> Option<Self> {
        let mut rest = payload;
        if take(&mut rest, 8)? != PAYLOAD_MAGIC {
            return None;
        }
        let receipt = HopReceipt::decode(take(&mut rest, HopReceipt::LEN)?)?;
        let cluster_genesis: [u8; 32] = take(&mut rest, 32)?.try_into().ok()?;
        if cluster_genesis == [0; 32] {
            return None;
        }
        let manifest = if num_layers > 1 {
            let entry = ManifestEntry::decode(take(&mut rest, ManifestEntry::LEN)?)?;
            Some((entry, take(&mut rest, expected_manifest_depth(num_layers) * 32)?))
        } else {
            None
        };
        let column_root = take(&mut rest, 32)?.try_into().ok()?;
        Some(Self { receipt, cluster_genesis, manifest, column_root, opening: rest })
    }

    /// The statement the opening is judged against: the receipt's matrix, checked against the
    /// registered root (`registered_root`, with dimensions `dims` when the model has one matrix).
    pub fn statement(
        &self,
        h: Hashv,
        num_layers: u32,
        registered_root: &[u8; 32],
        dims: (u32, u32),
    ) -> Result<HopStatement, HopError> {
        let r = &self.receipt;
        let (root, dim_k, dim_n) = match &self.manifest {
            Some((entry, path)) => {
                if entry.matrix_idx != r.layer_idx
                    || manifest_root_from_path_bytes(h, num_layers, entry, path) != Some(*registered_root)
                {
                    return Err(HopError::InvalidMatrix);
                }
                (entry.matrix_ptq1_root, entry.dim_k, entry.dim_n)
            }
            None if r.layer_idx == 0 => (*registered_root, dims.0, dims.1),
            None => return Err(HopError::InvalidMatrix),
        };
        if root == [0; 32] || matrix_root(h, &r.contract, dim_k, dim_n, &self.column_root) != root {
            return Err(HopError::InvalidMatrix);
        }
        Ok(HopStatement {
            contract: r.contract,
            dim_k,
            dim_n,
            rows: r.rows,
            column_root: self.column_root,
            x_in_root: r.x_in_root,
            y_out_root: r.y_out_root,
        })
    }
}

/// Host-side commitments and openings.
#[cfg(feature = "alloc")]
pub mod host {
    use super::*;
    use crate::col_dispute::dispute58::host::MerkleTree58;
    use crate::receipt::sha256;
    use alloc::vec::Vec;

    /// One committed vector: its raw elements, its `f32` scale and its salt.
    #[derive(Clone, Debug, PartialEq)]
    pub struct Scaled {
        pub data: Vec<u8>,
        pub scale: f32,
        pub salt: [u8; 32],
    }

    /// Tree over the columns of a matrix. Its root goes into [`matrix_root`].
    pub fn column_tree(cols: &[Scaled]) -> MerkleTree58 {
        let leaves = cols.iter().enumerate();
        MerkleTree58::build(
            W_NODE_DOMAIN,
            leaves.map(|(j, c)| w_leaf(sha256, j as u32, c.scale.to_bits(), &c.salt, &c.data)).collect(),
        )
    }

    /// Tree over the operand rows; its root is `x_in_root`.
    pub fn row_tree(rows: &[Scaled]) -> MerkleTree58 {
        let leaves = rows.iter().enumerate();
        MerkleTree58::build(
            X_NODE_DOMAIN,
            leaves.map(|(t, r)| x_leaf(sha256, t as u32, r.scale.to_bits(), &r.salt, &r.data)).collect(),
        )
    }

    /// An output matrix cut into salted tiles; the tree's root is `y_out_root`.
    pub struct Outputs {
        pub tiles: Vec<(Vec<u8>, [u8; 32])>,
        pub tree: MerkleTree58,
    }

    impl Outputs {
        /// `rows[t]` holds the `N` outputs of row `t` in `y_fmt`; `salt(i)` is the salt of tile `i`.
        pub fn commit(y_fmt: u8, rows: &[Vec<u8>], mut salt: impl FnMut(u32) -> [u8; 32]) -> Self {
            let mut tiles = Vec::new();
            for row in rows {
                for tile in row.chunks(Y_TILE * width(y_fmt)) {
                    tiles.push((tile.to_vec(), salt(tiles.len() as u32)));
                }
            }
            let leaves = tiles.iter().enumerate();
            let leaves = leaves.map(|(i, (tile, salt))| y_leaf(sha256, i as u32, salt, tile)).collect();
            Self { tree: MerkleTree58::build(Y_NODE_DOMAIN, leaves), tiles }
        }
    }

    /// The opening of output `(t, j)`. `None` when the indices or trees do not fit each other.
    #[allow(clippy::too_many_arguments)]
    pub fn build_opening(
        dim_n: u32,
        t: u32,
        j: u32,
        x: &Scaled,
        x_tree: &MerkleTree58,
        w: &Scaled,
        w_tree: &MerkleTree58,
        y: &Outputs,
    ) -> Option<Vec<u8>> {
        let i = t as usize * tiles(dim_n) + j as usize / Y_TILE;
        if j >= dim_n || t as usize >> x_tree.depth != 0 || w_tree.depth != tree_depth(dim_n as usize) {
            return None;
        }
        let (tile, y_salt) = y.tiles.get(i)?;
        let mut out = Vec::new();
        for v in [t, j, x.scale.to_bits(), w.scale.to_bits()] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for part in [
            &x.salt[..],
            &w.salt[..],
            &y_salt[..],
            &x_tree.prove_bytes(t as usize),
            &w_tree.prove_bytes(j as usize),
            &y.tree.prove_bytes(i),
            tile,
            &w.data,
            &x.data,
        ] {
            out.extend_from_slice(part);
        }
        Some(out)
    }

    /// The evidence payload: the signed receipt, its deployment, the matrix's place in the model and
    /// the opening.
    pub fn build_payload(
        receipt: &HopReceipt,
        cluster_genesis: &[u8; 32],
        manifest: Option<(&ManifestEntry, &[[u8; 32]])>,
        column_root: &[u8; 32],
        opening: &[u8],
    ) -> Vec<u8> {
        let mut out = Vec::from(&PAYLOAD_MAGIC[..]);
        out.extend_from_slice(&receipt.encode());
        out.extend_from_slice(cluster_genesis);
        if let Some((entry, path)) = manifest {
            out.extend_from_slice(&entry.encode());
            for node in path {
                out.extend_from_slice(node);
            }
        }
        out.extend_from_slice(column_root);
        out.extend_from_slice(opening);
        out
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests;

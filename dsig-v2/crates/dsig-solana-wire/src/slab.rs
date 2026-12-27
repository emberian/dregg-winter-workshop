//! Zero-alloc stateful cursor verifier for `SolanaKeccakSlab` proofs of format [`PROOF_VERSION`] (Lean `WPRG` + `ShoutRead`
//! + `PublicIO` + Multi-Statement Batching `B = 2^{log_b}` + Wiedemann-Tower Galois–Vandermonde
//! Ring-Switching + Disjoint-Coset Interleaved ZK BaseFold) over both:
//! * [`TIER_EVERYDAY80`] (`Ext3 = GF(2^192)`, `32 B` Keccak-256 Merkle digests, rate `1/16`, `98` queries at an
//!   even code size and `109` at an odd one, `16` PoW bits),
//! * `EvmUnique80` / `EvmJohnson128` / `EvmJohnson106` (the `Everyday80` layout at
//!   `rho = 1/16`; `97` / `66` / `52` queries at an even code size and `108` / `74` / `57` at an odd one;
//!   `20` / `20` / `22` PoW bits), `SettleCommon128` / `SettleEveryday80` (the same layout at
//!   `rho = 2^-min(6, 20 - m)`, `22` / `20` PoW bits), and
//! * [`TIER_STANDARD128`] (`Ext5 = GF(2^320)`, `48 B` double-Keccak-256 Merkle digests, rate `1/8`, `223` queries
//!   at an even code size and `255` at an odd one, `20` PoW bits).
//!
//! The counts and each tier's target are the rows of `pcs.rs`'s table.
//!
//! All working tables (`eq_r_j`, `eq_r_i`, `eq_rho_j`, `eq_rho_w`, `s_work`,
//! `active_values`, `merkle_hashes`, `final_code`) live inside the caller-owned `StageBuffer`
//! account slice (`&mut [u8]`). The shared disjoint coset windows live in read-only program data.

use crate::field::{
    EXT3_BYTES, EXT5_BYTES, Ext3, Ext5, GF2_64, SlabExt, bit_reverse, deg3_next_claim_f,
    eq_at_index_f, eq_eval_f, fill_eq_table_f, prefix_eq_dot_f, quad_next_claim_f, xor_transform_f,
};
use crate::keccak::{DIGEST32_BYTES, DIGEST48_BYTES, Digest, Digest48, Keccak256Oracle};
use crate::meter::{CONST_UNIT, EQ_UNIT, METER, METER_S128, MeterPrices, Units};
use crate::pcs::{
    BaseFoldParams, MAX_FINAL_COEFFS, MAX_QUERIES, MAX_QUERIES_S128, MAX_TREES, STAGE0_SALT_BYTES,
    STAGE0_SALT_BYTES_S128, SolanaSecurityTier, TIER_EVERYDAY80, TIER_STANDARD128, affine_coeff,
    affine_fold_pair, hash_inner_leaf_4, hash_inner_leaf_4_s128, hash_merkle_node, hash_merkle_node_s128,
    hash_stage0_leaf, hash_stage0_leaf_s128, mask_join,
};
use crate::slbc::{
    BlockRef, CLUSTER_SPAN, DP_CAP, MAX_BLOCK_REFS, MAX_ODD_STRIDE, SLIR_ROW_WORK, SLIR_STEP_WORK,
    SlbcVk, affine_cluster_sum_f, eq_prefix_sum_f, eval_index_bit_sum_f,
};
use crate::transcript::{KeccakTranscript, KeccakTranscript48, SlabTranscript};
use crate::wire::*;
use crate::wprg::{COMPACT_VARS, FIELD_TAG, LeanShiftOp, MAX_ROW_VARS, MAX_WORD_VARS, VkView, WEIGHT_BUCKETS, bucket_amount};

pub const PROOF_MAGIC: &[u8; 4] = b"SLAB";
/// Format `3`: the outer zero-check carries a committed mask (its hypercube sum before the
/// rounds, its evaluation after the finals), and the mask block holds both masks' coefficients.
pub const PROOF_VERSION: u8 = 3;

/// Maximum total word-index variables including batch axis (`wv_s + log_b <= 16`).
pub const MAX_WORD_VARS_TOTAL: usize = MAX_WORD_VARS;
/// Maximum total outer row variables including batch axis (`rv_s + log_b <= 19`).
pub const MAX_ROW_VARS_TOTAL: usize = MAX_ROW_VARS + MAX_LOG_BATCH;
/// Maximum total ShoutRead read variables including batch axis (`6 + 3 = 9`).
pub const MAX_SHOUT_RVARS_TOTAL: usize = 6 + MAX_LOG_BATCH;
/// Maximum total BaseFold fold steps (`18 - 3 = 15`).
pub const MAX_TOTAL_FOLDS: usize = 15;

/// Crank cursor phases executed sequentially by [`verify_crank_step`].
pub const STEP_OUTER: u8 = 0;
pub const STEP_SHOUT_T: u8 = 1;
pub const STEP_SHOUT_GKR: u8 = 2;
pub const STEP_PUB_AND_INNER: u8 = 3;
pub const STEP_WPRG_WEIGHTS: u8 = 4;
pub const STEP_INNER_FINAL: u8 = 5;
pub const STEP_RING_SWITCH: u8 = 6;
pub const STEP_BF_SUMCHECK: u8 = 7;
pub const STEP_BF_WFINAL: u8 = 8;
pub const STEP_TREE0_LEAVES: u8 = 9;
pub const STEP_TREE0_MERKLE: u8 = 10;
pub const STEP_INNER_TREES: u8 = 11;
pub const STEP_FINAL_CHECK: u8 = 12;
pub const STEP_DONE: u8 = 13;
/// Steps taken only by a circuit with a scratch tail.
pub const STEP_OUTER_EQ: u8 = 14;
pub const STEP_OUTER_CONST: u8 = 15;
pub const STEP_INNER_EQ: u8 = 16;
pub const STEP_WEIGHT_FOLD: u8 = 17;
/// Steps taken only by an `SLBC` circuit with lowered blocks.
pub const STEP_SLIR_CONST: u8 = 18;
pub const STEP_SLIR_WEIGHTS: u8 = 19;
/// Template rows one `STEP_SLIR_CONST` / `STEP_SLIR_WEIGHTS` sub-step scans.
pub const SLIR_TPL_ROWS_PER_STEP: usize = 64;
/// Unstrided refs one `STEP_SLIR_WEIGHTS` sub-step evaluates.
pub const SLIR_FLAT_REFS_PER_STEP: usize = 32;

/// Default row chunk processed per `STEP_WPRG_WEIGHTS` step when `OP_VERIFY_CRANK` omits one.
pub const DEFAULT_ROW_CHUNK: usize = 512;
/// Default row chunk per `STEP_WPRG_WEIGHTS` step of a circuit with a scratch tail.
pub const DEFAULT_TAIL_ROW_CHUNK: usize = 96;
/// `eq` table entries built per `STEP_OUTER_EQ` / `STEP_INNER_EQ` step (`Everyday80`).
pub const EQ_FILL_CHUNK: usize = 1_024;
/// Work units of one `STEP_OUTER_CONST` step (`Everyday80`).
pub const CONST_STEP_BUDGET: usize = 8_000;
/// Distinct non-empty shift ops folded per `STEP_WEIGHT_FOLD` step (`Everyday80`).
pub const FOLD_OPS_PER_STEP: usize = 32;
/// Node hashes after which a chunked Merkle climb yields at the next level boundary (`Everyday80`).
pub const MERKLE_HASH_BUDGET: usize = 3_000;
/// Node hashes per chunked Merkle climb step for `Standard128` (`48 B` double-Keccak).
pub const MERKLE_HASH_BUDGET_S128: usize = 1_800;

/// Transcript domain tags (shared identically between host prover and SBF verifier).
pub const TAG_VK: u8 = 0x01;
pub const TAG_PUB_IO: u8 = 0x02;
pub const TAG_BATCH: u8 = 0x05;
pub const TAG_PARAMS: u8 = 0x03;
pub const TAG_ROOT0: u8 = 0x04;
pub const TAG_OUTER_RD: u8 = 0x10;
pub const TAG_OUTER_FIN: u8 = 0x11;
pub const TAG_ZK_OUTER_SUM: u8 = 0x12;
pub const TAG_ZK_OUTER_EVAL: u8 = 0x13;
pub const TAG_SHOUT_VREAD: u8 = 0x20;
pub const TAG_SHOUT_T_RD: u8 = 0x21;
pub const TAG_SHOUT_EK: u8 = 0x22;
pub const TAG_SHOUT_GKR_RD: u8 = 0x23;
pub const TAG_SHOUT_GKR_LR: u8 = 0x24;
pub const TAG_INNER_RD: u8 = 0x30;
pub const TAG_SEG_VAL: u8 = 0x31;
pub const TAG_RS_S: u8 = 0x40;
pub const TAG_BF_MASK: u8 = 0x50;
pub const TAG_BF_RD: u8 = 0x51;
pub const TAG_BF_ROOT: u8 = 0x52;
pub const TAG_BF_FINAL: u8 = 0x53;
pub const TAG_ZK_MASK_SUM: u8 = 0x32;
pub const TAG_ZK_MASK_EVAL: u8 = 0x33;

/// Coefficient slots of one half of the mask block, for each `GF(2^64)` limb.
pub const ZK_MASK_MAX_COEFFS: usize = 64;
/// The mask block numbers `2 * ZK_MASK_MAX_COEFFS` coefficient slots. The inner sumcheck's mask
/// has its coefficients from slot `0`, the outer zero-check's from this slot.
pub const ZK_OUTER_MASK_BASE: usize = 48;
const MAX_INNER_VARS: usize = 6 + MAX_WORD_VARS_TOTAL + 1;
const MAX_OUTER_VARS: usize = 6 + MAX_ROW_VARS_TOTAL + 1;

const _: () = assert!(2 * MAX_INNER_VARS + 1 <= ZK_OUTER_MASK_BASE);
const _: () = assert!(ZK_OUTER_MASK_BASE + 3 * MAX_OUTER_VARS + 1 <= 2 * ZK_MASK_MAX_COEFFS);

/// Number of mask coefficients for an inner sumcheck of `inner_vars` variables.
#[inline(always)]
pub const fn zk_mask_coeff_count(inner_vars: usize) -> usize {
    2 * inner_vars + 1
}

/// Number of mask coefficients for an outer zero-check of `outer_vars` variables: `a0`, then
/// `d_k`, `c_k`, `b_k` for each variable.
#[inline(always)]
pub const fn zk_outer_mask_coeff_count(outer_vars: usize) -> usize {
    3 * outer_vars + 1
}

/// First `P_M` slot of the mask block: the bottom of the upper half of the `m`-variable code.
#[inline(always)]
pub const fn zk_mask_offset(code_word_vars: usize) -> usize {
    1usize << (code_word_vars - 1)
}

/// `P_M` slots the mask block spans: two halves, each `ZK_MASK_MAX_COEFFS` coefficients for each
/// of the field's limb slots (`512` for `Ext3`, `1,024` for `Ext5`).
#[inline(always)]
pub const fn zk_mask_block_slots<F: SlabExt>() -> usize {
    2usize << (6 + F::MASK_LIMB_VARS)
}

/// The `P_M` slot, from the block's first, of limb `limb` of the coefficient in slot `slot`: the
/// low six bits of `slot`, then the limb, then the half.
#[inline(always)]
pub const fn zk_mask_slot<F: SlabExt>(slot: usize, limb: usize) -> usize {
    ((slot >> 6) << (6 + F::MASK_LIMB_VARS)) | (limb << 6) | (slot & 63)
}

/// `Ext3` basis element `Y^limb` (`limb < 3`): `Ext3([l0, l1, l2]) = sum_t from_gf64(l_t) * Y^t`.
#[inline(always)]
pub const fn zk_mask_limb_basis(limb: usize) -> Ext3 {
    let mut v = [0u64; 3];
    v[limb] = 1;
    Ext3(v)
}

/// The inner mask `g(x) = a0 prod x_i + sum_k (d_k + c_k x_k^2) prod_(i != k) x_i` at `rho`:
/// `g(rho) = sum_v coeff_v mono_v`, the coefficients in the order `a0, d, c`; `each(v, mono_v)` is
/// called once for each.
#[inline(never)]
pub fn zk_mask_monomials_with<F: SlabExt>(rho: &[F], mut each: impl FnMut(usize, F)) {
    let n = rho.len();
    let mut suffix = [F::ZERO; MAX_INNER_VARS];
    let mut acc = F::ONE;
    for i in (0..n).rev() {
        suffix[i] = acc;
        acc *= rho[i];
    }
    let total = acc;
    each(0, total);
    let mut prefix = F::ONE;
    for i in 0..n {
        each(1 + i, prefix * suffix[i]);
        each(1 + n + i, rho[i] * total);
        prefix *= rho[i];
    }
}

/// Generic `mono[v]` over [`SlabExt`] such that `g(rho) = sum_v coeff_v * mono[v]`.
pub fn zk_mask_monomials_f<F: SlabExt>(rho: &[F], mono: &mut [F; ZK_MASK_MAX_COEFFS]) {
    *mono = [F::ZERO; ZK_MASK_MAX_COEFFS];
    zk_mask_monomials_with(rho, |v, m| mono[v] = m);
}

/// `mono[v]` for `Ext3` (`Everyday80`).
pub fn zk_mask_monomials(rho: &[Ext3], mono: &mut [Ext3; ZK_MASK_MAX_COEFFS]) {
    zk_mask_monomials_f(rho, mono);
}

/// The outer mask `g(x) = a0 prod x_i + sum_k (d_k + c_k x_k^2 + b_k x_k^3) prod_(i != k) x_i` at
/// `r`: `g(r) = sum_v coeff_v mono_v`, the coefficients in the order `a0, d, c, b`;
/// `each(v, mono_v)` is called once for each.
#[inline(never)]
pub fn zk_outer_mask_monomials_with<F: SlabExt>(r: &[F], mut each: impl FnMut(usize, F)) {
    let n = r.len();
    let mut suffix = [F::ZERO; MAX_OUTER_VARS];
    let mut acc = F::ONE;
    for i in (0..n).rev() {
        suffix[i] = acc;
        acc *= r[i];
    }
    let total = acc;
    each(0, total);
    let mut prefix = F::ONE;
    for i in 0..n {
        each(1 + i, prefix * suffix[i]);
        let rt = r[i] * total;
        each(1 + n + i, rt);
        each(1 + 2 * n + i, r[i] * rt);
        prefix *= r[i];
    }
}

/// `sum_limb Y^limb eq(r_limb, limb)`: the weight of a coefficient's limb slots
/// (`r_limb.len() == F::MASK_LIMB_VARS`).
#[inline(never)]
fn zk_mask_limb_weight_f<F: SlabExt>(r_limb: &[F]) -> F {
    let mut v = [F::ZERO; 8];
    for (limb, slot) in v.iter_mut().enumerate().take(F::LIMBS) {
        *slot = F::limb_basis(limb);
    }
    let mut live = F::LIMBS;
    for &r in r_limb {
        for i in 0..live.div_ceil(2) {
            let a = v[2 * i];
            let b = if 2 * i + 1 < live { v[2 * i + 1] } else { F::ZERO };
            v[i] = a ^ (r * (a ^ b));
        }
        live = live.div_ceil(2);
    }
    v[0]
}

/// The mask block's weight in the opening, one value for each half of the block, at the point
/// `r_low` of the block's low variables (`r_low.len() == 6 + F::MASK_LIMB_VARS`): the multilinear
/// extension over a half's slots of `mu mono_in(rho)` on the inner mask's coefficients and
/// `mu^2 mono_out(r_outer)` on the outer mask's, each times its limb's basis element. Against the
/// committed coefficients the two halves' weights give `mu g_in(rho) + mu^2 g_out(r_outer)`.
#[inline(never)]
pub fn zk_mask_weights_f<F: SlabExt>(rho: &[F], r_outer: &[F], mu: F, r_low: &[F]) -> [F; 2] {
    let mut eq = [F::ZERO; ZK_MASK_MAX_COEFFS];
    fill_eq_table_f(&r_low[..6], &mut eq);
    let mut inner = F::ZERO;
    zk_mask_monomials_with(rho, |v, m| inner ^= m * eq[v]);
    let mut outer = [F::ZERO; 2];
    zk_outer_mask_monomials_with(r_outer, |v, m| {
        let slot = ZK_OUTER_MASK_BASE + v;
        outer[slot >> 6] ^= m * eq[slot & 63];
    });
    let limbs = zk_mask_limb_weight_f(&r_low[6..6 + F::MASK_LIMB_VARS]);
    let mu2 = mu.square();
    [limbs * ((mu * inner) ^ (mu2 * outer[0])), limbs * mu2 * outer[1]]
}

#[inline(always)]
fn rd_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}
#[inline(always)]
fn wr_u16(b: &mut [u8], off: usize, v: u16) {
    b[off..off + 2].copy_from_slice(&v.to_le_bytes());
}
#[inline(always)]
fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}
#[inline(always)]
fn wr_u32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}
#[inline(always)]
fn rd_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

/// The first 14 coordinates, seven roots and thirteen fold pairs retain their
/// original offsets so checks in flight can continue after an upgrade.
const BASE_TREES: usize = 7;
const BASE_FOLDS: usize = 13;
/// Sentinel value in `STAGE_MERKLE_LVL` indicating `crank_inner_tree` is resuming chunked fiber opens.
const MERKLE_LVL_OPENING_FIBERS: u8 = 0xFF;

/// Per-tier layout & Merkle hashing parameterization (`TierE80` vs `TierS128`).
trait TierLayout: Sized {
    type F: SlabExt;
    type T: SlabTranscript<Self::F>;

    const TIER: u8;
    const DIGEST_BYTES: usize;
    const SALT_BYTES: usize;
    const Q_CAP: usize;
    const HEADER_BYTES: usize;
    const SCRATCH_OFF: usize;
    const PAYLOAD_OFF: usize;
    const TR_PAD: usize;

    // Per-crank budgets tuned to keep every SBPFv3 crank comfortably under 1.4M CU.
    const DEFAULT_ROW_CHUNK_VAL: usize;
    const DEFAULT_TAIL_ROW_CHUNK_VAL: usize;
    const EQ_CHUNK: usize;
    const CONST_BUDGET: usize;
    const FOLD_OPS: usize;
    const MERKLE_BUDGET: usize;
    const LEAF0_CHUNK: usize;
    const INNER_FIBER_CHUNK: usize;
    const ALWAYS_CHUNK_MERKLE: bool;
    const SLIR_WORK: usize;
    /// What a counted crank charges for the tier's work.
    const METER: &'static MeterPrices;

    // Persistent state offsets inside `state_buf[..Self::STATE_BYTES]`.
    const ST_TRANSCRIPT: usize = 0;
    const ST_GAMMA_WORD: usize = Self::TR_PAD;
    const ST_BETA_SV: usize = Self::ST_GAMMA_WORD + Self::F::BYTES;
    const ST_BETA_SA: usize = Self::ST_BETA_SV + Self::F::BYTES;
    const ST_BETA_SHI: usize = Self::ST_BETA_SA + Self::F::BYTES;
    const ST_BETA_PUB: usize = Self::ST_BETA_SHI + Self::F::BYTES;
    const ST_ETA_PUB: usize = Self::ST_BETA_PUB + Self::F::BYTES;
    const ST_ETA_BATCH: usize = Self::ST_ETA_PUB + Self::F::BYTES;
    const ST_ALPHA_RS: usize = Self::ST_ETA_BATCH + Self::F::BYTES;
    const ST_GAMMA_BF: usize = Self::ST_ALPHA_RS + Self::F::BYTES;
    const ST_SCALE_DATA: usize = Self::ST_GAMMA_BF + Self::F::BYTES;
    const ST_R_RB: usize = Self::ST_SCALE_DATA + Self::F::BYTES;
    const ST_SEG_VAL: usize = Self::ST_R_RB + Self::F::BYTES;
    const ST_INNER_CLAIM: usize = Self::ST_SEG_VAL + Self::F::BYTES;
    const ST_BF_CLAIM: usize = Self::ST_INNER_CLAIM + Self::F::BYTES;
    const ST_W_DATA_ACC: usize = Self::ST_BF_CLAIM + Self::F::BYTES;
    const ST_RHO_B: usize = Self::ST_W_DATA_ACC + Self::F::BYTES;
    const ST_R_J: usize = Self::ST_RHO_B + Self::F::BYTES;
    const ST_R_I: usize = Self::ST_R_J + 6 * Self::F::BYTES;
    const ST_R_B: usize = Self::ST_R_I + COMPACT_VARS * Self::F::BYTES;
    const ST_RHO_J: usize = Self::ST_R_B + MAX_LOG_BATCH * Self::F::BYTES;
    const ST_RHO_W: usize = Self::ST_RHO_J + 6 * Self::F::BYTES;
    const ST_TAU_J_PUB: usize = Self::ST_RHO_W + COMPACT_VARS * Self::F::BYTES;
    const ST_TAU_J_SHOUT: usize = Self::ST_TAU_J_PUB + 6 * Self::F::BYTES;
    const ST_TAU_K_SHOUT: usize = Self::ST_TAU_J_SHOUT + 6 * Self::F::BYTES;
    const ST_R_GKR_K: usize = Self::ST_TAU_K_SHOUT + MAX_SHOUT_RVARS_TOTAL * Self::F::BYTES;
    const ST_R_GKR_B: usize = Self::ST_R_GKR_K + MAX_SHOUT_RVARS_TOTAL * Self::F::BYTES;
    const ST_SHOUT_VREAD: usize = Self::ST_R_GKR_B + 3 * Self::F::BYTES;
    const ST_SHOUT_ADDR: usize = Self::ST_SHOUT_VREAD + Self::F::BYTES;
    const ST_SHOUT_EK: usize = Self::ST_SHOUT_ADDR + Self::F::BYTES;
    const ST_CONST_ACC: usize = Self::ST_SHOUT_EK + Self::F::BYTES;
    const ST_SLIR_ACC: usize = Self::ST_CONST_ACC + Self::F::BYTES;
    const ST_SLIR_BLK: usize = Self::ST_SLIR_ACC + Self::F::BYTES;
    const ST_SLIR_PHASE: usize = Self::ST_SLIR_BLK + 4;
    const ST_SLIR_FLAG: usize = Self::ST_SLIR_PHASE + 4;
    /// `u32`: the rotation tables in the `SLIR` table region (kernel, low factors, template and
    /// instance tables) were written by this proof's `STEP_SLIR_WEIGHTS` and nothing since.
    const ST_SLIR_ROT_VALID: usize = Self::ST_SLIR_FLAG + 4;
    const ST_ZK_LAMBDA: usize = Self::ST_SLIR_FLAG + 8;
    const ST_ZK_MU: usize = Self::ST_ZK_LAMBDA + Self::F::BYTES;
    const ST_ZK_G_EVAL: usize = Self::ST_ZK_MU + Self::F::BYTES;
    /// The outer mask's evaluation at the outer point, from `STEP_OUTER` to the ring switch.
    const ST_ZK_G_OUT: usize = Self::ST_ZK_G_EVAL + Self::F::BYTES;
    /// `u64`: bit `b` set once block `b`'s weight is in `ST_W_DATA_ACC` through its rotation
    /// class (at most [`MAX_SLIR_BLOCKS`](crate::slbc::MAX_SLIR_BLOCKS) blocks).
    const ST_SLIR_DONE: usize = Self::ST_ZK_G_OUT + Self::F::BYTES;

    // Layout A scratch offsets.
    const SCR_EQ_R_J: usize = 0;
    const SCR_EQ_RHO_J: usize = 64 * Self::F::BYTES;
    const SCR_SMALL_BYTES: usize = 128 * Self::F::BYTES;

    // Layout B scratch offsets.
    const SCR_ACTIVE_IDX: usize = 0;
    const SCR_ACTIVE_VAL: usize = Self::SCR_ACTIVE_IDX + Self::Q_CAP * 4;
    const SCR_MERKLE_IDX: usize = Self::SCR_ACTIVE_VAL + Self::Q_CAP * Self::F::BYTES;
    const SCR_MERKLE_HASH: usize = Self::SCR_MERKLE_IDX + Self::Q_CAP * 4;
    const SCR_ROOTS: usize = Self::SCR_MERKLE_HASH + Self::Q_CAP * Self::DIGEST_BYTES;
    const SCR_FINAL_COEFFS: usize = Self::SCR_ROOTS + BASE_TREES * Self::DIGEST_BYTES;
    // Sorted fibers compact into ACTIVE in place. No second index/value
    // array is required, including across Standard128 continuations.
    // `2^final_vars` low coefficients and the affine fold's high one.
    const SCR_S_WORK: usize = Self::SCR_FINAL_COEFFS + (MAX_FINAL_COEFFS + 1) * Self::F::BYTES;
    const SCR_FINAL_CODE: usize = Self::SCR_S_WORK + 64 * Self::F::BYTES;
    const SCR_FINAL_TMP: usize = Self::SCR_FINAL_CODE + 64 * Self::F::BYTES;
    const SCR_DOM_TW: usize = Self::SCR_FINAL_TMP + 64 * Self::F::BYTES;
    const SCR_DOM_SH: usize = Self::SCR_DOM_TW + 16 * 20 * 8;
    const SCR_R_FOLD: usize = Self::SCR_DOM_SH + 16 * 8;
    /// The affine fold's second challenge `beta` of every fold round.
    const SCR_B_FOLD: usize = Self::SCR_R_FOLD + BASE_FOLDS * Self::F::BYTES;
    /// The mask join's second challenge `delta`.
    const SCR_D_MASK: usize = Self::SCR_B_FOLD + BASE_FOLDS * Self::F::BYTES;
    /// The final check's two transform buffers (`2^d_final` elements each, `d_final <= 7` at
    /// `rho = 1/16`), placed over regions dead by `STEP_FINAL_CHECK`: the Merkle hash workspace
    /// (all trees climbed) and `s_work | final_code | final_tmp` (ring switch and `W_final` done).
    const SCR_FINAL_A: usize = Self::SCR_S_WORK;
    const SCR_FINAL_B: usize = Self::SCR_MERKLE_HASH;

    // The wide shapes are single statements without ShoutRead (validate_proof_prefix).
    #[inline(always)]
    fn row_at(k: usize) -> usize {
        if k < COMPACT_VARS { Self::ST_R_I + k * Self::F::BYTES }
        else { Self::ST_TAU_J_SHOUT + (k - COMPACT_VARS) * Self::F::BYTES }
    }
    #[inline(always)]
    fn word_at(k: usize) -> usize {
        if k < COMPACT_VARS { Self::ST_RHO_W + k * Self::F::BYTES }
        else { Self::ST_TAU_J_SHOUT + (MAX_ROW_VARS - COMPACT_VARS + k - COMPACT_VARS) * Self::F::BYTES }
    }

    // Twiddles now live in COSET_WINDOWS. The old twiddle area holds
    // root 8 and the two additional (alpha, beta) pairs.
    #[inline(always)]
    fn root_at(tree: usize) -> usize {
        if tree < BASE_TREES { Self::SCR_ROOTS + tree * Self::DIGEST_BYTES } else { Self::SCR_DOM_TW }
    }
    #[inline(always)]
    fn fold_at(base: usize, step: usize) -> usize {
        if step < BASE_FOLDS { base + step * Self::F::BYTES }
        else {
            let pair = 2 * (step - BASE_FOLDS) + usize::from(base == Self::SCR_B_FOLD);
            Self::SCR_DOM_TW + Self::DIGEST_BYTES + pair * Self::F::BYTES
        }
    }

    /// Parameters of the wire tier `tier` at `wv_total`, `None` unless `tier` uses this layout.
    fn params(tier: u8, wv_total: usize) -> Option<BaseFoldParams>;
    fn hash_leaf0<H: Keccak256Oracle>(
        h: &H,
        m0: GF2_64,
        m1: GF2_64,
        w0: Self::F,
        w1: Self::F,
        salt: &[u8],
        out: &mut [u8],
    );
    fn hash_inner4<H: Keccak256Oracle>(h: &H, vals: &[Self::F; 4], out: &mut [u8]);
    fn hash_node<H: Keccak256Oracle>(
        h: &H,
        level: u8,
        parent_idx: u32,
        left: &[u8],
        right: &[u8],
        out: &mut [u8],
    );
}

struct TierE80;

impl TierLayout for TierE80 {
    type F = Ext3;
    type T = KeccakTranscript;

    const TIER: u8 = TIER_EVERYDAY80;
    const DIGEST_BYTES: usize = DIGEST32_BYTES;
    const SALT_BYTES: usize = STAGE0_SALT_BYTES;
    const Q_CAP: usize = 200;
    const HEADER_BYTES: usize = PROOF_HEADER_BYTES;
    const SCRATCH_OFF: usize = STAGE_SCRATCH_OFF;
    const PAYLOAD_OFF: usize = STAGE_PAYLOAD_OFF;
    const TR_PAD: usize = 40;

    const DEFAULT_ROW_CHUNK_VAL: usize = DEFAULT_ROW_CHUNK;
    const DEFAULT_TAIL_ROW_CHUNK_VAL: usize = DEFAULT_TAIL_ROW_CHUNK;
    const EQ_CHUNK: usize = EQ_FILL_CHUNK;
    const CONST_BUDGET: usize = CONST_STEP_BUDGET;
    const FOLD_OPS: usize = FOLD_OPS_PER_STEP;
    const MERKLE_BUDGET: usize = MERKLE_HASH_BUDGET;
    const LEAF0_CHUNK: usize = usize::MAX;
    const INNER_FIBER_CHUNK: usize = usize::MAX;
    const ALWAYS_CHUNK_MERKLE: bool = false;
    const SLIR_WORK: usize = SLIR_STEP_WORK;
    const METER: &'static MeterPrices = &METER;

    /// Serves every tier on the `Ext3` / `32 B` / `16 B` layout (`Everyday80`, `EvmUnique80`,
    /// `EvmJohnson128`); they differ only in rate, queries and grinding, read from `tier`.
    #[inline]
    fn params(tier: u8, wv_total: usize) -> Option<BaseFoldParams> {
        match SolanaSecurityTier::from_tag(tier) {
            Some(t) if t.is_ext3_layout() => BaseFoldParams::for_tier(t, wv_total),
            _ => None,
        }
    }

    #[inline]
    fn hash_leaf0<H: Keccak256Oracle>(
        h: &H,
        m0: GF2_64,
        m1: GF2_64,
        w0: Ext3,
        w1: Ext3,
        salt: &[u8],
        out: &mut [u8],
    ) {
        let s: &[u8; STAGE0_SALT_BYTES] = salt.try_into().unwrap();
        out.copy_from_slice(&hash_stage0_leaf(h, m0, m1, w0, w1, s));
    }

    #[inline]
    fn hash_inner4<H: Keccak256Oracle>(h: &H, vals: &[Ext3; 4], out: &mut [u8]) {
        out.copy_from_slice(&hash_inner_leaf_4(h, vals));
    }

    #[inline]
    fn hash_node<H: Keccak256Oracle>(
        h: &H,
        level: u8,
        parent_idx: u32,
        left: &[u8],
        right: &[u8],
        out: &mut [u8],
    ) {
        let l: &Digest = left.try_into().unwrap();
        let r: &Digest = right.try_into().unwrap();
        out.copy_from_slice(&hash_merkle_node(h, level, parent_idx, l, r));
    }
}

struct TierS128;

impl TierLayout for TierS128 {
    type F = Ext5;
    type T = KeccakTranscript48;

    const TIER: u8 = TIER_STANDARD128;
    const DIGEST_BYTES: usize = DIGEST48_BYTES;
    const SALT_BYTES: usize = STAGE0_SALT_BYTES_S128;
    const Q_CAP: usize = MAX_QUERIES_S128;
    const HEADER_BYTES: usize = PROOF_HEADER_BYTES_S128;
    const SCRATCH_OFF: usize = STAGE_SCRATCH_OFF_S128;
    const PAYLOAD_OFF: usize = STAGE_PAYLOAD_OFF_S128;
    const TR_PAD: usize = 56;

    const DEFAULT_ROW_CHUNK_VAL: usize = 256;
    const DEFAULT_TAIL_ROW_CHUNK_VAL: usize = 50;
    const EQ_CHUNK: usize = 480;
    const CONST_BUDGET: usize = 8_000;
    const FOLD_OPS: usize = 16;
    const MERKLE_BUDGET: usize = MERKLE_HASH_BUDGET_S128;
    // A standard draw has at most 255 unique leaves (`NUM_QUERIES_S128_ODD`): two slices of what a
    // transaction holds.
    const LEAF0_CHUNK: usize = 128;
    const INNER_FIBER_CHUNK: usize = 128;
    const ALWAYS_CHUNK_MERKLE: bool = true;
    const SLIR_WORK: usize = 1_152;
    const METER: &'static MeterPrices = &METER_S128;

    #[inline]
    fn params(tier: u8, wv_total: usize) -> Option<BaseFoldParams> {
        if tier == TIER_STANDARD128 { BaseFoldParams::standard128(wv_total) } else { None }
    }

    #[inline]
    fn hash_leaf0<H: Keccak256Oracle>(
        h: &H,
        m0: GF2_64,
        m1: GF2_64,
        w0: Ext5,
        w1: Ext5,
        salt: &[u8],
        out: &mut [u8],
    ) {
        let s: &[u8; STAGE0_SALT_BYTES_S128] = salt.try_into().unwrap();
        out.copy_from_slice(&hash_stage0_leaf_s128(h, m0, m1, w0, w1, s));
    }

    #[inline]
    fn hash_inner4<H: Keccak256Oracle>(h: &H, vals: &[Ext5; 4], out: &mut [u8]) {
        out.copy_from_slice(&hash_inner_leaf_4_s128(h, vals));
    }

    #[inline]
    fn hash_node<H: Keccak256Oracle>(
        h: &H,
        level: u8,
        parent_idx: u32,
        left: &[u8],
        right: &[u8],
        out: &mut [u8],
    ) {
        let l: &Digest48 = left.try_into().unwrap();
        let r: &Digest48 = right.try_into().unwrap();
        out.copy_from_slice(&hash_merkle_node_s128(h, level, parent_idx, l, r));
    }
}

/// Named `(name, absolute byte offset in the StageBuffer, byte length)` fields of the crank state
/// and of the openings' scratch (layout B) for every `Ext3` tier (`Everyday80`, `EvmUnique80`,
/// `EvmJohnson128`), for step-by-step checkpoints of a host verification. Field elements are
/// `24 B` little-endian `Ext3`; vectors hold their maximum length (unused tail zero or stale);
/// `transcript` is the `36 B` `KeccakTranscript` (`state[32] | counter u32`). Scratch fields are
/// meaningful only after the step that writes them.
pub const EXT3_CRANK_FIELDS: &[(&str, usize, usize)] = &[
    ("transcript", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_TRANSCRIPT, 36),
    ("gamma_word", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_GAMMA_WORD, EXT3_BYTES),
    ("beta_sv", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_BETA_SV, EXT3_BYTES),
    ("beta_sa", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_BETA_SA, EXT3_BYTES),
    ("beta_shi", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_BETA_SHI, EXT3_BYTES),
    ("beta_pub", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_BETA_PUB, EXT3_BYTES),
    ("eta_pub", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_ETA_PUB, EXT3_BYTES),
    ("eta_batch", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_ETA_BATCH, EXT3_BYTES),
    ("alpha_rs", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_ALPHA_RS, EXT3_BYTES),
    ("gamma_bf", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_GAMMA_BF, EXT3_BYTES),
    ("scale_data", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_SCALE_DATA, EXT3_BYTES),
    ("r_rb", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_R_RB, EXT3_BYTES),
    ("seg_val", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_SEG_VAL, EXT3_BYTES),
    ("inner_claim", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_INNER_CLAIM, EXT3_BYTES),
    ("bf_claim", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_BF_CLAIM, EXT3_BYTES),
    ("w_data_acc", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_W_DATA_ACC, EXT3_BYTES),
    ("rho_b", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_RHO_B, EXT3_BYTES),
    ("r_j", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_R_J, 6 * EXT3_BYTES),
    ("r_i", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_R_I, COMPACT_VARS * EXT3_BYTES),
    ("r_b", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_R_B, MAX_LOG_BATCH * EXT3_BYTES),
    ("rho_j", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_RHO_J, 6 * EXT3_BYTES),
    ("rho_w", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_RHO_W, COMPACT_VARS * EXT3_BYTES),
    ("tau_j_pub", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_TAU_J_PUB, 6 * EXT3_BYTES),
    ("tau_j_shout", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_TAU_J_SHOUT, 6 * EXT3_BYTES),
    ("tau_k_shout", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_TAU_K_SHOUT, MAX_SHOUT_RVARS_TOTAL * EXT3_BYTES),
    ("r_gkr_k", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_R_GKR_K, MAX_SHOUT_RVARS_TOTAL * EXT3_BYTES),
    ("r_gkr_b", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_R_GKR_B, 3 * EXT3_BYTES),
    ("shout_vread", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_SHOUT_VREAD, EXT3_BYTES),
    ("shout_addr", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_SHOUT_ADDR, EXT3_BYTES),
    ("shout_ek", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_SHOUT_EK, EXT3_BYTES),
    ("const_acc", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_CONST_ACC, EXT3_BYTES),
    ("slir_acc", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_SLIR_ACC, EXT3_BYTES),
    ("zk_lambda", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_ZK_LAMBDA, EXT3_BYTES),
    ("zk_mu", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_ZK_MU, EXT3_BYTES),
    ("zk_g_eval", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_ZK_G_EVAL, EXT3_BYTES),
    ("zk_g_out", STAGE_STATE_OFF + <TierE80 as TierLayout>::ST_ZK_G_OUT, EXT3_BYTES),
    ("active_idx_u32", STAGE_SCRATCH_OFF + <TierE80 as TierLayout>::SCR_ACTIVE_IDX, <TierE80 as TierLayout>::Q_CAP * 4),
    ("roots", STAGE_SCRATCH_OFF + <TierE80 as TierLayout>::SCR_ROOTS, BASE_TREES * DIGEST32_BYTES),
    ("final_coeffs", STAGE_SCRATCH_OFF + <TierE80 as TierLayout>::SCR_FINAL_COEFFS, (MAX_FINAL_COEFFS + 1) * EXT3_BYTES),
    ("r_fold", STAGE_SCRATCH_OFF + <TierE80 as TierLayout>::SCR_R_FOLD, BASE_FOLDS * EXT3_BYTES),
    ("b_fold", STAGE_SCRATCH_OFF + <TierE80 as TierLayout>::SCR_B_FOLD, BASE_FOLDS * EXT3_BYTES),
    ("d_mask", STAGE_SCRATCH_OFF + <TierE80 as TierLayout>::SCR_D_MASK, EXT3_BYTES),
];

/// Offsets inside the table region (`tbl`).
const TBL_EQ_R_I: usize = 0;
const TBL_SHOUT_R_T_ENTRY: usize = 256;

#[inline(always)]
fn tbl_eq_rho_w<F: SlabExt>(vk: &VkView<'_>) -> usize {
    vk.wprg.row_table_entries() * F::BYTES
}

#[inline(always)]
fn tbl_buckets<F: SlabExt>(vk: &VkView<'_>) -> usize {
    (vk.wprg.row_table_entries() + vk.wprg.word_table_entries()) * F::BYTES
}

#[inline(always)]
fn ws_dp_off<F: SlabExt>() -> usize {
    TBL_EQ_R_I + MAX_BLOCK_REFS * F::BYTES
}

const _: () = {
    // Everyday80 layout assertions.
    // With Shout disabled, the prefix through inner final fits even at
    // maximum public I/O. Ring switch starts after all scratch is released.
    let prefix = PROOF_HEADER_BYTES + MAX_BATCH_COUNT * (2 + 10 * 64);
    let outer = 3 * (6 + COMPACT_VARS + MAX_LOG_BATCH + 1) + 3 + 2;
    let inner = 2 * (6 + COMPACT_VARS + 1) + 3;
    assert!(prefix + (outer + inner) * EXT3_BYTES <= STAGE_COMPACT_HEAD);
    assert!(TierE80::ST_SLIR_DONE + 8 <= STAGE_STATE_BYTES);
    assert!(crate::slbc::MAX_SLIR_BLOCKS <= 64);
    assert!(TierE80::SCR_SMALL_BYTES + 2 * 512 * EXT3_BYTES <= STAGE_SCRATCH_BYTES);
    assert!(TierE80::SCR_SMALL_BYTES + (512 + TBL_SHOUT_R_T_ENTRY + 8) * EXT3_BYTES <= STAGE_SCRATCH_BYTES);
    assert!(MAX_QUERIES <= TierE80::Q_CAP);
    assert!(TierE80::SCR_D_MASK + EXT3_BYTES <= STAGE_SCRATCH_BYTES);

    // Standard128 layout assertions.
    assert!(TierS128::ST_SLIR_DONE + 8 <= STAGE_STATE_BYTES_S128);
    assert!(TierS128::SCR_SMALL_BYTES + 2 * 512 * EXT5_BYTES <= STAGE_SCRATCH_BYTES_S128);
    assert!(TierS128::SCR_SMALL_BYTES + (512 + TBL_SHOUT_R_T_ENTRY + 8) * EXT5_BYTES <= STAGE_SCRATCH_BYTES_S128);
    assert!(MAX_QUERIES_S128 <= TierS128::Q_CAP);
    assert!(TierS128::SCR_D_MASK + EXT5_BYTES <= STAGE_SCRATCH_BYTES_S128);

    // Final-check transform buffers: `2^7` `Ext3` (`EvmUnique80`/`EvmJohnson128`, `final_vars = 3`
    // at `rho = 1/16`) and `2^6` `Ext5` fit both dead regions, which overlap nothing the check reads.
    assert!(TierE80::SCR_FINAL_A + 128 * EXT3_BYTES <= TierE80::SCR_DOM_TW);
    assert!(128 * EXT3_BYTES <= TierE80::Q_CAP * DIGEST32_BYTES);
    assert!(TierE80::SCR_FINAL_B >= TierE80::SCR_ACTIVE_VAL + TierE80::Q_CAP * EXT3_BYTES);
    assert!(TierE80::SCR_FINAL_B + 128 * EXT3_BYTES <= TierE80::SCR_ROOTS);
    assert!(TierS128::SCR_FINAL_A + 64 * EXT5_BYTES <= TierS128::SCR_DOM_TW);
    assert!(TierS128::SCR_FINAL_B + 64 * EXT5_BYTES <= TierS128::SCR_ROOTS);

    // Shared SLIR workspace & coset assertions.
    assert!(MAX_BLOCK_REFS + 4 * DP_CAP <= 512);
    assert!(CLUSTER_SPAN < DP_CAP);
    assert!(COSET_WINDOWS.len() == crate::field::MAX_COSET_D);
    assert!(MAX_ROW_VARS + MAX_WORD_VARS_TOTAL - 2 * COMPACT_VARS <= 6);
    assert!(MAX_TREES == BASE_TREES + 1);
    assert!(DIGEST48_BYTES + 2 * (MAX_TOTAL_FOLDS - BASE_FOLDS) * EXT5_BYTES <= 16 * 20 * 8);
};

/// Fixed proof header length for `Everyday80` (`44 B`: `12 B` prefix + `32 B` `root0`).
pub const PROOF_HEADER_BYTES: usize = 44;
/// Fixed proof header length for `Standard128` (`60 B`: `12 B` prefix + `48 B` `root0`).
pub const PROOF_HEADER_BYTES_S128: usize = 60;

/// Fixed proof header length for `tier` (`44` for `Everyday80`, `60` for `Standard128`).
#[inline]
pub const fn proof_header_bytes_for_tier(tier: u8) -> Option<usize> {
    match tier {
        t if SolanaSecurityTier::is_ext3_tag(t) => {
            Some(PROOF_HEADER_BYTES)
        }
        TIER_STANDARD128 => Some(PROOF_HEADER_BYTES_S128),
        _ => None,
    }
}

/// Parse the batched public I/O section (`B = 1 << log_b` concatenated canonical `pub_io` blocks)
/// and return `(log_b, pub_blocks_slice)` for either `Everyday80` or `Standard128` proofs.
pub fn parse_batched_pub_io(proof: &[u8]) -> Option<(usize, &[u8])> {
    if proof.len() < 12 {
        return None;
    }
    let hdr_len = proof_header_bytes_for_tier(proof[5])?;
    if proof.len() < hdr_len + 2 {
        return None;
    }
    let log_b = proof[8] as usize;
    if log_b > MAX_LOG_BATCH || proof[9] != 0 {
        return None;
    }
    let total_pub_bytes = rd_u16(proof, 10) as usize;
    let end = hdr_len.checked_add(total_pub_bytes)?;
    if proof.len() < end {
        return None;
    }
    Some((log_b, &proof[hdr_len..end]))
}

/// Compute `statements_root = keccak256(B_u16_le || pub_io_digest_0 || ... || pub_io_digest_{B-1})`
/// while strictly validating every block's length and word indices against `num_words`.
pub fn compute_statements_root<H: Keccak256Oracle>(
    h: &H,
    log_b: usize,
    pub_blocks: &[u8],
    num_words: usize,
) -> Option<Digest> {
    let batch_count = 1usize << log_b;
    let mut root_buf = [0u8; 2 + 32 * MAX_BATCH_COUNT];
    root_buf[0..2].copy_from_slice(&(batch_count as u16).to_le_bytes());

    let mut pos = 0usize;
    for inst in 0..batch_count {
        if pos + 2 > pub_blocks.len() {
            return None;
        }
        let num_pub = rd_u16(pub_blocks, pos) as usize;
        if num_pub > crate::slbc::MAX_SLBC_PUB {
            return None;
        }
        let blk_len = 2usize.checked_add(10 * num_pub)?;
        let blk_end = pos.checked_add(blk_len)?;
        if blk_end > pub_blocks.len() {
            return None;
        }
        let blk = &pub_blocks[pos..blk_end];
        for p in 0..num_pub {
            let w_idx = rd_u16(blk, 2 + 10 * p) as usize;
            if w_idx >= num_words {
                return None;
            }
        }
        let d = h.keccak256(blk);
        root_buf[2 + inst * 32..2 + (inst + 1) * 32].copy_from_slice(&d);
        pos = blk_end;
    }
    if pos != pub_blocks.len() {
        return None;
    }
    Some(h.keccak256(&root_buf[..2 + 32 * batch_count]))
}

/// Validate the proof header and batched public I/O prefix when freezing a Stage PDA.
/// Refuses any tier mismatch between `expected_tier` and `proof[5]` (preventing `E80 -> S128`
/// downgrades or cross-tier confusion).
pub fn validate_proof_prefix<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    expected_tier: u8,
    expected_batch_count: u16,
    expected_statements_root: &Digest,
    proof: &[u8],
) -> Result<(), u32> {
    let Some(expected_tier_enum) = SolanaSecurityTier::from_tag(expected_tier) else {
        return Err(ERR_PROOF_FORMAT);
    };
    let hdr_len = proof_header_bytes_for_tier(expected_tier).ok_or(ERR_PROOF_FORMAT)?;
    if proof.len() < hdr_len + 2 || &proof[0..4] != PROOF_MAGIC || proof[4] != PROOF_VERSION {
        return Err(ERR_PROOF_FORMAT);
    }
    if proof[5] != expected_tier {
        let proof_tier = SolanaSecurityTier::from_tag(proof[5]).ok_or(ERR_PROOF_FORMAT)?;
        if !proof_tier.satisfies(expected_tier_enum) {
            return Err(ERR_TIER_DOWNGRADE);
        }
        return Err(ERR_PROOF_FORMAT);
    }
    let wv_s = proof[6] as usize;
    let rv_s = proof[7] as usize;
    if wv_s != vk.wprg.word_vars_for_tier(expected_tier) || rv_s != vk.row_vars() {
        return Err(ERR_PROOF_FORMAT);
    }
    let (log_b, pub_blocks) = parse_batched_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let batch_count = 1u16 << log_b;
    if batch_count != expected_batch_count {
        return Err(ERR_PROOF_FORMAT);
    }
    let wv_total = wv_s + log_b;
    // Wide axes use four of the six otherwise idle Shout challenge slots.
    if (wv_total > COMPACT_VARS || rv_s > COMPACT_VARS) && (vk.shout.enabled() || log_b != 0) {
        return Err(ERR_PROOF_FORMAT);
    }
    let _params = BaseFoldParams::for_tier(expected_tier_enum, wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let computed_root =
        compute_statements_root(h, log_b, pub_blocks, vk.wprg.num_words).ok_or(ERR_PROOF_FORMAT)?;
    if computed_root != *expected_statements_root {
        return Err(ERR_PUBLIC_IO_MISMATCH);
    }
    if let Some(s) = &vk.slbc {
        check_pinned_pub_words(s, log_b, pub_blocks)?;
    }
    Ok(())
}

fn check_pinned_pub_words(s: &SlbcVk<'_>, log_b: usize, pub_blocks: &[u8]) -> Result<(), u32> {
    let mut pos = 0usize;
    for _ in 0..(1usize << log_b) {
        let num_pub = rd_u16(pub_blocks, pos) as usize;
        if num_pub != s.hdr.n_pub {
            return Err(ERR_PUBLIC_IO_MISMATCH);
        }
        for p in 0..num_pub {
            if rd_u16(pub_blocks, pos + 2 + 10 * p) as usize != s.hdr.pub_word(s.slbc, p) {
                return Err(ERR_PUBLIC_IO_MISMATCH);
            }
        }
        pos += 2 + 10 * num_pub;
    }
    Ok(())
}

/// Four-bit subset tables transpose eight public rows per pass. This
/// bounds 256*64 independent bit tests by 32*64 paired accumulations.
/// Outline to keep the two tables and the 64 accumulators in separate
/// SBF frames on the wider tier.
#[inline(never)]
fn shout_transpose<F: SlabExt>(vk: &VkView<'_>, weights: &[u8], acc: &mut [F; 64]) {
    const M: u64 = 0x1111_1111_1111_1111;
    let mut tab = [[F::ZERO; 16]; 2];
    for first in (0..vk.shout.table_len()).step_by(8) {
        let mut entries = [0u64; 8];
        for (k, entry) in entries.iter_mut().enumerate() {
            *entry = vk.shout.table_entry(first + k);
            let v = F::read_le(weights, (first + k) * F::BYTES);
            let half = 1 << (k & 3);
            let t = &mut tab[k >> 2];
            for j in 0..half {
                t[j + half] = t[j] ^ v;
            }
        }
        for k in 0..4 {
            let mix = |i: usize| {
                ((entries[i] >> k) & M)
                    | (((entries[i + 1] >> k) & M) << 1)
                    | (((entries[i + 2] >> k) & M) << 2)
                    | (((entries[i + 3] >> k) & M) << 3)
            };
            let (mut a, mut b) = (mix(0), mix(4));
            for t in 0..16 {
                acc[4 * t + k] ^= tab[0][(a & 15) as usize] ^ tab[1][(b & 15) as usize];
                a >>= 4;
                b >>= 4;
            }
        }
    }
}

#[inline(never)]
fn eval_shout_table_mle_from_scratch<L: TierLayout>(
    vk: &VkView<'_>,
    scratch: &[u8],
    tbl: &[u8],
    eq_t_off: usize,
) -> L::F {
    let mut bit_acc = [L::F::ZERO; 64];
    let table_len = vk.shout.table_len();
    if table_len >= 64 {
        shout_transpose(vk, &tbl[eq_t_off..], &mut bit_acc);
    } else {
        for tidx in 0..table_len {
            let mut x = vk.shout.table_entry(tidx);
            let et = L::F::read_le(tbl, eq_t_off + tidx * L::F::BYTES);
            while x != 0 {
                bit_acc[x.trailing_zeros() as usize] ^= et;
                x &= x - 1;
            }
        }
    }
    let mut t_mle = L::F::ZERO;
    for (j, sum_t) in bit_acc.iter().copied().enumerate() {
        if !sum_t.is_zero() {
            t_mle ^= L::F::read_le(scratch, L::SCR_EQ_RHO_J + j * L::F::BYTES) * sum_t;
        }
    }
    t_mle
}

#[inline(always)]
fn load_r_i<L: TierLayout>(state_buf: &[u8], n: usize) -> [L::F; MAX_ROW_VARS] {
    let mut r = [L::F::ZERO; MAX_ROW_VARS];
    for (k, slot) in r.iter_mut().enumerate().take(n) {
        *slot = L::F::read_le(state_buf, L::row_at(k));
    }
    r
}

#[inline(never)]
fn flat_scale<F: SlabExt>(vk: &VkView<'_>, r_i: &[F]) -> F {
    match &vk.slbc {
        None => F::ONE,
        Some(s) => eq_at_index_f(&r_i[s.flat_vars..], s.flat_base >> s.flat_vars),
    }
}

fn step_after_consts(vk: &VkView<'_>) -> u8 {
    if vk.shout.enabled() { STEP_SHOUT_T } else { STEP_PUB_AND_INNER }
}

/// Enter the step after the flat rows' weights. At `STEP_SLIR_WEIGHTS` no block is contracted yet and no rotation table written.
fn after_flat_weights<L: TierLayout>(vk: &VkView<'_>, header: &mut [u8], state_buf: &mut [u8]) {
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    header[STAGE_CRANK_STEP] = if vk.n_blocks() > 0 { STEP_SLIR_WEIGHTS } else { STEP_INNER_FINAL };
    state_buf[L::ST_SLIR_DONE..L::ST_SLIR_DONE + 8].fill(0);
    wr_u32(state_buf, L::ST_SLIR_ROT_VALID, 0);
}

fn slir_advance<L: TierLayout>(
    header: &mut [u8],
    state_buf: &mut [u8],
    next: usize,
    n_blocks: usize,
    done_step: u8,
) {
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    wr_u32(state_buf, L::ST_SLIR_PHASE, 0);
    wr_u32(state_buf, L::ST_SLIR_FLAG, 0);
    if next >= n_blocks {
        wr_u32(state_buf, L::ST_SLIR_BLK, 0);
        header[STAGE_CRANK_STEP] = done_step;
    } else {
        wr_u32(state_buf, L::ST_SLIR_BLK, next as u32);
    }
}

#[inline(never)]
fn fill_eq_in_scratch<F: SlabExt>(scratch: &mut [u8], base_off: usize, r: &[F]) {
    fill_eq_prefix(scratch, base_off, r, r.len());
}

// Security padding enlarges the word cube, but WPRG, public and Shout
// indices are validated against num_words. For every addressable word
// all of the padding bits are zero. Factor their shared equality term
// into the root weight before expanding only the live low-bit table.
#[inline(never)]
fn fill_eq_prefix<F: SlabExt>(scratch: &mut [u8], base_off: usize, r: &[F], low: usize) {
    let (r, high) = r.split_at(low);
    eq_at_index_f(high, 0).write_le(scratch, base_off);
    for (var, &rv) in r.iter().enumerate() {
        let half = 1usize << var;
        if half >= 4 {
            let pre = rv.pre_mul();
            for idx in 0..half {
                let c = F::read_le(scratch, base_off + idx * F::BYTES);
                let hi = F::pre_mul_apply(&pre, c);
                hi.write_le(scratch, base_off + (idx + half) * F::BYTES);
                (c ^ hi).write_le(scratch, base_off + idx * F::BYTES);
            }
        } else {
            for idx in 0..half {
                let c = F::read_le(scratch, base_off + idx * F::BYTES);
                let hi = c * rv;
                hi.write_le(scratch, base_off + (idx + half) * F::BYTES);
                (c ^ hi).write_le(scratch, base_off + idx * F::BYTES);
            }
        }
    }
}

/// Expand only indices 0..count. Starting at the most significant
/// coordinate leaves ceil(count / 2^k) live prefixes with k bits to go.
/// Visit parents backwards so neither child overwrites an unread parent.
/// The cursor counts completed parents, including unary boundary nodes.
#[inline(never)]
fn fill_eq_resumable<F: SlabExt>(
    buf: &mut [u8],
    base_off: usize,
    r: &[F],
    count: usize,
    (tile_bits, high): (usize, &mut [u8]),
    mut cursor: usize,
    mut budget: usize,
) -> Option<usize> {
    if cursor == 0 {
        F::ONE.write_le(buf, base_off);
    }
    let mut done = 0;
    for var in (0..r.len()).rev() {
        let children = count.div_ceil(1 << var);
        let parents = children.div_ceil(2);
        if cursor < done + parents {
            if budget == 0 {
                return Some(cursor);
            }
            let end = done + parents - cursor;
            // Copy once before the first split within a tile. A resume
            // halfway through this level has already overwritten parents.
            if var + 1 == tile_bits && end == parents && !high.is_empty() {
                let bytes = parents * F::BYTES;
                high[..bytes].copy_from_slice(&buf[base_off..base_off + bytes]);
            }
            let start = end.saturating_sub(budget);
            let pre = r[var].pre_mul();
            for idx in (start..end).rev() {
                let c = F::read_le(buf, base_off + idx * F::BYTES);
                let hi = F::pre_mul_apply(&pre, c);
                if 2 * idx + 1 < children {
                    hi.write_le(buf, base_off + (2 * idx + 1) * F::BYTES);
                }
                (c ^ hi).write_le(buf, base_off + 2 * idx * F::BYTES);
            }
            budget -= end - start;
            cursor += end - start;
            if start != 0 {
                return Some(cursor);
            }
        }
        done += parents;
    }
    None
}

/// [`fill_eq_resumable`] under the crank meter: a fixed crank expands `budget` parents, a
/// counted one [`EQ_UNIT`] parents at a time while its budget allows (the caller has paid for
/// the first unit). Both resume from the same cursor and leave the same table.
#[allow(clippy::too_many_arguments)]
fn fill_eq_metered<L: TierLayout>(
    buf: &mut [u8],
    base_off: usize,
    r: &[L::F],
    count: usize,
    (tile_bits, high): (usize, &mut [u8]),
    mut cursor: usize,
    budget: usize,
    units: &mut Units,
) -> Option<usize> {
    if !units.counted() {
        return fill_eq_resumable(buf, base_off, r, count, (tile_bits, high), cursor, budget);
    }
    loop {
        cursor = fill_eq_resumable(buf, base_off, r, count, (tile_bits, &mut *high), cursor, EQ_UNIT)?;
        if !units.more(EQ_UNIT as u64 * L::METER.eq_parent) {
            return Some(cursor);
        }
    }
}

#[inline]
fn mle_u64_from_scratch<F: SlabExt>(mut word: u64, scratch: &[u8], base_off: usize) -> F {
    let mut acc = F::ZERO;
    while word != 0 {
        let j = word.trailing_zeros() as usize;
        acc ^= F::read_le(scratch, base_off + j * F::BYTES);
        word &= word - 1;
    }
    acc
}

/// `Σ_d eq(a, d + s) eq(b, d)` over the `d` with `d + s < 2^n`, and the same at `d + s - 2^n` over the others: `s < 2^n`, `n` the
/// points' coordinates.
#[inline(never)]
fn shift_add<F: SlabExt>(a: &[F], b: &[F], s: u8) -> (F, F) {
    let mut nc = F::ONE;
    let mut c = F::ZERO;
    for (k, (&ak, &bk)) in a.iter().zip(b).enumerate() {
        let p11 = ak * bk;
        let p10 = ak ^ p11;
        let p01 = bk ^ p11;
        let p_eq = F::ONE ^ ak ^ bk;
        (nc, c) = match (k, (s >> k) & 1) {
            (0, 0) => (p_eq, F::ZERO),
            (0, _) => (p10, p01),
            (_, 0) => ((nc * p_eq) ^ (c * p10), c * p01),
            _ => (nc * p10, (nc * p01) ^ (c * p_eq)),
        };
    }
    (nc, c)
}

fn shift_bilinear_scratch<L: TierLayout>(
    op: LeanShiftOp,
    r_j: &[L::F; 6],
    rho_j: &[L::F; 6],
    scratch: &[u8],
) -> L::F {
    let last = || L::F::read_le(scratch, L::SCR_EQ_RHO_J + 63 * L::F::BYTES);
    // A shift of both 32-bit halves keeps bit 5.
    let halves = |low: L::F| (L::F::ONE ^ r_j[5] ^ rho_j[5]) * low;
    match op {
        LeanShiftOp::Id
        | LeanShiftOp::Sll(0) | LeanShiftOp::Srl(0) | LeanShiftOp::Sar(0) | LeanShiftOp::Rotr64(0)
        | LeanShiftOp::Rotr32(0) | LeanShiftOp::Sll32(0) | LeanShiftOp::Srl32(0) => eq_eval_f(r_j, rho_j),
        LeanShiftOp::Sll(64..) | LeanShiftOp::Srl(64..) | LeanShiftOp::Sll32(32..) | LeanShiftOp::Srl32(32..) => L::F::ZERO,
        LeanShiftOp::Srl(63) => L::F::read_le(scratch, L::SCR_EQ_R_J) * last(),
        LeanShiftOp::Sar(63..) => last(),
        LeanShiftOp::Sll(s) => shift_add(r_j, rho_j, s).0,
        LeanShiftOp::Srl(s) => shift_add(rho_j, r_j, s).0,
        LeanShiftOp::Sar(s) => {
            let mut top = L::F::ZERO;
            for dst in 64 - s as usize..64 {
                top ^= L::F::read_le(scratch, L::SCR_EQ_R_J + dst * L::F::BYTES);
            }
            shift_add(rho_j, r_j, s).0 ^ top * last()
        }
        LeanShiftOp::Rotr64(s) => {
            let (nc, c) = shift_add(rho_j, r_j, s & 63);
            nc ^ c
        }
        LeanShiftOp::Rotr32(s) => {
            let (nc, c) = shift_add(&rho_j[..5], &r_j[..5], s & 31);
            halves(nc ^ c)
        }
        LeanShiftOp::Sll32(s) => halves(shift_add(&r_j[..5], &rho_j[..5], s).0),
        LeanShiftOp::Srl32(s) => halves(shift_add(&rho_j[..5], &r_j[..5], s).0),
        LeanShiftOp::Field(s, n) => {
            // Bit `d <= n` reads bit `d + s` below `reach`, and bit 63 from there on.
            let (s, n) = (s as usize, n as usize);
            let reach = 64 - s;
            let (kept, whole) = field_split(s, n);
            let eq_r = |d: usize| L::F::read_le(scratch, L::SCR_EQ_R_J + d * L::F::BYTES);
            let (mut sum, bits) = if whole {
                (shift_add(rho_j, r_j, s as u8).0, kept..reach)
            } else {
                (L::F::ZERO, 0..kept)
            };
            for d in bits {
                sum ^= eq_r(d) * L::F::read_le(scratch, L::SCR_EQ_RHO_J + (d + s) * L::F::BYTES);
            }
            if n >= reach {
                let mut top = L::F::ZERO;
                for d in reach..=n {
                    top ^= eq_r(d);
                }
                sum ^= top * last();
            }
            sum
        }
    }
}

/// How the bits of the field `(s, n)` that a shift right by `s` does not fill are summed: how many
/// there are, and whether as the whole shift less the bits past them (else one by one).
fn field_split(s: usize, n: usize) -> (usize, bool) {
    let reach = 64 - s;
    let kept = (n + 1).min(reach);
    (kept, reach - kept + 22 < kept)
}

/// The field products of [`shift_bilinear_scratch`] at most.
fn shift_products(op: LeanShiftOp) -> u64 {
    match op {
        LeanShiftOp::Id
        | LeanShiftOp::Sll(0 | 64..) | LeanShiftOp::Srl(0 | 63..) | LeanShiftOp::Sar(0 | 63..) | LeanShiftOp::Rotr64(0)
        | LeanShiftOp::Rotr32(0) | LeanShiftOp::Sll32(0 | 32..) | LeanShiftOp::Srl32(0 | 32..) => 5,
        LeanShiftOp::Field(s, n) => {
            let (kept, whole) = field_split(s as usize, n as usize);
            1 + if whole { 64 - s as u64 - kept as u64 + 22 } else { kept as u64 }
        }
        _ => 22,
    }
}

struct SmallShiftCache<F: SlabExt> {
    keys: [u16; 12],
    vals: [F; 12],
    len: usize,
}

impl<F: SlabExt> SmallShiftCache<F> {
    fn new() -> Self {
        Self { keys: [0; 12], vals: [F::ZERO; 12], len: 0 }
    }

    #[inline]
    fn get<L: TierLayout<F = F>>(
        &mut self,
        op: LeanShiftOp,
        r_j: &[F; 6],
        rho_j: &[F; 6],
        scratch: &[u8],
    ) -> F {
        let key = op.pack_u16();
        for i in 0..self.len {
            if self.keys[i] == key {
                return self.vals[i];
            }
        }
        let v = shift_bilinear_scratch::<L>(op, r_j, rho_j, scratch);
        if self.len < 12 {
            self.keys[self.len] = key;
            self.vals[self.len] = v;
            self.len += 1;
        }
        v
    }
}

/// The part of the flat weights that the fields ([`LeanShiftOp::Field`]) of a crank's rows make. A field
/// has no weight bucket: its products go into `ST_W_DATA_ACC`, which [`crank_weight_fold`] adds the folded
/// buckets to and scales.
struct FieldWeights<F: SlabExt> {
    cache: SmallShiftCache<F>,
    acc: F,
}

impl<F: SlabExt> FieldWeights<F> {
    fn new() -> Self {
        Self { cache: SmallShiftCache::new(), acc: F::ZERO }
    }

    /// Adds `weight` times the bilinear form of the field `(tag, arg)`.
    #[inline(never)]
    fn add<L: TierLayout<F = F>>(&mut self, (tag, arg): (u8, u8), weight: F, state_buf: &[u8], scratch: &[u8]) {
        let point = |at: usize| core::array::from_fn(|k| F::read_le(state_buf, at + k * F::BYTES));
        let op = LeanShiftOp::Field(arg, tag - FIELD_TAG);
        self.acc ^= weight * self.cache.get::<L>(op, &point(L::ST_R_J), &point(L::ST_RHO_J), scratch);
    }
}

include!(concat!(env!("OUT_DIR"), "/coset_windows.rs"));

// At step s the free bits select e_(s+1)..e_(d-1). The next bit
// selects the affine shift e_d. All three consumers pass only free bits.
#[inline(always)]
fn dom_twiddle(d: usize, step: usize, j: usize) -> GF2_64 {
    let row = &COSET_WINDOWS[step];
    let x = j | (1 << (d - step - 1));
    GF2_64((row[x & 15] ^ row[16 + ((x >> 4) & 15)] ^ row[32 + ((x >> 8) & 15)]
        ^ row[48 + ((x >> 12) & 15)] ^ row[64 + ((x >> 16) & 15)] ^ row[80 + ((x >> 20) & 15)]) as u64)
}

/// The step-`step` coordinate of the point at index `idx`: `dom_twiddle(idx >> 1)` plus the low bit.
#[inline(always)]
fn dom_point(d: usize, step: usize, idx: usize) -> GF2_64 {
    GF2_64(dom_twiddle(d, step, idx >> 1).0 ^ (idx & 1) as u64)
}

#[test]
fn window_twiddles_match_disjoint_domains() {
    for d in 1..=crate::field::MAX_COSET_D {
        let steps = d.min(COSET_WINDOWS.len());
        let dom = crate::field::CosetDomain::disjoint(d, steps);
        for step in 0..steps {
            for j in 0..(1 << (d - step - 1)) {
                assert_eq!(dom_twiddle(d, step, j), dom.twiddle(step, j));
            }
        }
    }
}

#[test]
fn crank_shortcuts_match_full_tables_and_interpolation() {
    fn check<F: SlabExt>() {
        let mut seed = 71u64;
        let mut draw = || {
            let mut raw = [0; DIGEST48_BYTES];
            for chunk in raw.chunks_exact_mut(8) {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                chunk.copy_from_slice(&seed.to_le_bytes());
            }
            F::from_challenge_bytes(&raw)
        };
        for _ in 0..8 {
            let coords: [F; 9] = core::array::from_fn(|_| draw());
            let mut full = [F::ZERO; 512];
            fill_eq_table_f(&coords, &mut full);
            for count in [1, 2, 3, 17, 255, 256, 301, 511, 512] {
                let mut table = [0xA5; 512 * EXT5_BYTES];
                let mut cursor = 0;
                while let Some(next) = fill_eq_resumable(&mut table, 0, &coords, count, (TILE_BITS, &mut []), cursor, 7) {
                    assert!(next > cursor);
                    cursor = next;
                }
                for (i, &val) in full.iter().take(count).enumerate() {
                    assert_eq!(F::read_le(&table, i * F::BYTES), val);
                }
                assert!(table[count * F::BYTES..].iter().all(|&v| v == 0xA5));
            }
            for low in 0..=9 {
                let mut table = [0xA5; 512 * EXT5_BYTES];
                fill_eq_prefix(&mut table, 0, &coords, low);
                for (i, &val) in full.iter().take(1 << low).enumerate() {
                    assert_eq!(F::read_le(&table, i * F::BYTES), val);
                }
                assert!(table[(1 << low) * F::BYTES..].iter().all(|&v| v == 0xA5));
            }
            let [g0, g1, g2, g3] = core::array::from_fn(|_| draw());
            for r in [F::ZERO, F::ONE, F::X0, F::X0_PLUS_ONE, draw()] {
                let r1 = r ^ F::ONE;
                let r2 = r ^ F::X0;
                let r3 = r ^ F::X0_PLUS_ONE;
                let want = ((g0 * r1) ^ (g1 * r)) * (r2 * r3)
                    ^ ((g2 * r3) ^ (g3 * r2)) * (r * r1);
                assert_eq!(deg3_next_claim_f(g0 ^ g1, g0, g2, g3, r), want);
            }
        }
    }
    check::<Ext3>();
    check::<Ext5>();
}

#[inline(always)]
fn fold_hex_in_scratch<L: TierLayout>(scratch: &[u8], group: usize) -> L::F {
    let base = group * 16;
    let mut t = [L::F::ZERO; 8];
    for k in 0..8 {
        let s0 = L::F::read_le(scratch, L::SCR_S_WORK + (base + 2 * k) * L::F::BYTES);
        let s1 = L::F::read_le(scratch, L::SCR_S_WORK + (base + 2 * k + 1) * L::F::BYTES);
        t[k] = s0 ^ s1.mul_x0();
    }
    for k in 0..4 {
        t[k] = t[2 * k] ^ t[2 * k + 1].mul_x1();
    }
    let u0 = t[0] ^ t[1].mul_x2();
    let u1 = t[2] ^ t[3].mul_x2();
    u0 ^ u1.mul_x3()
}

#[inline(never)]
fn mul_ap_acc4<F: SlabExt>(ap: F, i0: F, i1: F, i2: F, i3: F, acc: &mut [F; 4]) {
    let pre_ap = ap.pre_mul();
    acc[0] ^= F::pre_mul_apply(&pre_ap, i0);
    acc[1] ^= F::pre_mul_apply(&pre_ap, i1);
    acc[2] ^= F::pre_mul_apply(&pre_ap, i2);
    acc[3] ^= F::pre_mul_apply(&pre_ap, i3);
}

#[inline(never)]
fn ring_switch_lhs_d4_in_scratch<L: TierLayout>(scratch: &mut [u8], alpha: L::F) -> L::F {
    let pre_alpha = alpha.pre_mul();
    let mut acc = [L::F::ZERO; 4];
    let mut ap = L::F::ONE;

    #[inline(always)]
    fn fold_top4<F: SlabExt>(a0: F, a1: F, a2: F, a3: F) -> F {
        (a0 ^ a1.mul_x4()) ^ (a2 ^ a3.mul_x4()).mul_x5()
    }

    for r in 0..16 {
        let a0 = [
            fold_hex_in_scratch::<L>(scratch, 0),
            fold_hex_in_scratch::<L>(scratch, 1),
            fold_hex_in_scratch::<L>(scratch, 2),
            fold_hex_in_scratch::<L>(scratch, 3),
        ];
        let i0 = fold_top4(a0[0], a0[1], a0[2], a0[3]);
        let b0 = a0[0].frob16();
        let b1 = a0[1].frob16();
        let b2 = a0[2].frob16();
        let b3 = a0[3].frob16();
        let i1 = fold_top4(b0, b1, b2, b3);
        let i2 = fold_top4(a0[0].frob32(), a0[1].frob32(), a0[2].frob32(), a0[3].frob32());
        let i3 = fold_top4(b0.frob32(), b1.frob32(), b2.frob32(), b3.frob32());

        if r == 0 {
            acc[0] ^= i0;
            acc[1] ^= i1;
            acc[2] ^= i2;
            acc[3] ^= i3;
        } else {
            mul_ap_acc4(ap, i0, i1, i2, i3, &mut acc);
        }

        if r + 1 < 16 {
            ap = L::F::pre_mul_apply(&pre_alpha, ap);
            for u in 0..64 {
                let off = L::SCR_S_WORK + u * L::F::BYTES;
                let sq = L::F::read_le(scratch, off).square();
                sq.write_le(scratch, off);
            }
        }
    }

    let a16 = L::F::pre_mul_apply(&pre_alpha, ap);
    let a32 = a16.square();
    let a48 = a32 * a16;
    acc[0] ^ (a16 * acc[1]) ^ (a32 * acc[2]) ^ (a48 * acc[3])
}

fn read_proof_elem<F: SlabExt>(proof: &[u8], cursor: &mut usize) -> Result<F, u32> {
    let end = cursor.checked_add(F::BYTES).ok_or(ERR_PROOF_FORMAT)?;
    let slice = proof.get(*cursor..end).ok_or(ERR_PROOF_FORMAT)?;
    *cursor = end;
    Ok(F::read_le(slice, 0))
}

fn read_proof_bytes<'a>(proof: &'a [u8], cursor: &mut usize, len: usize) -> Result<&'a [u8], u32> {
    let end = cursor.checked_add(len).ok_or(ERR_PROOF_FORMAT)?;
    let slice = proof.get(*cursor..end).ok_or(ERR_PROOF_FORMAT)?;
    *cursor = end;
    Ok(slice)
}

fn read_proof_u64(proof: &[u8], cursor: &mut usize) -> Result<u64, u32> {
    let slice = read_proof_bytes(proof, cursor, 8)?;
    Ok(u64::from_le_bytes(slice.try_into().unwrap()))
}

#[inline(always)]
fn stage_log_b(stage: &[u8]) -> Result<usize, u32> {
    let bc = rd_u16(stage, STAGE_BATCH_COUNT) as usize;
    if bc == 0 || !bc.is_power_of_two() || bc > MAX_BATCH_COUNT {
        return Err(ERR_PROOF_FORMAT);
    }
    Ok(bc.trailing_zeros() as usize)
}

/// How much work one crank transaction does.
///
/// `Chunks` stops every phase at its fixed chunk (`row_chunk` rows of weights, `0` for the
/// verifier's default), so every machine takes the same steps: host replays and fixed schedules.
/// `Counted` carries a compute budget: the verifier charges each unit of work its price
/// ([`crate::meter::METER`]) and keeps working, unit by unit and sub-step by sub-step, while the
/// counted total plus the next unit's price stays within `budget`; a crank's first unit always
/// runs. A transaction that carries another instruction after the crank passes a smaller budget.
/// The count depends only on the key, the proof and the stage, so a counted crank stops at the
/// same place on every machine. Either way the stage passes through the same states; only where
/// a crank stops differs, and every phase resumes from its cursor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Crank {
    Chunks { row_chunk: usize },
    Counted { budget: u64 },
}

/// Advance the deterministic verifier cursor inside `stage` by ONE atomic sub-step for
/// [`TIER_STANDARD128`] or a tier on the `Ext3` layout ([`SolanaSecurityTier::is_ext3_tag`]), with each phase stopped at its fixed chunk (`row_chunk` weight rows,
/// `0` for the default).
pub fn verify_crank_step<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    row_chunk: usize,
) -> Result<bool, u32> {
    verify_crank(h, vk, stage, 1, Crank::Chunks { row_chunk })
}

/// One crank: up to `max_steps` sub-steps. A fixed crank runs exactly that many (fewer if
/// verification ends). A counted crank starts a further sub-step only when its price, or its
/// first unit's, fits the budget, and never starts the fusible tail (the last tree and the final
/// check) as a continuation: that tail is left for its own crank or for the transaction that
/// consumes the receipt, which the SDK schedules from the stage header (`zk_stage_can_finish`).
/// The prices are the tier's own ([`crate::meter::METER`], [`crate::meter::METER_S128`]).
pub fn verify_crank<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    max_steps: usize,
    crank: Crank,
) -> Result<bool, u32> {
    if stage.len() < STAGE_STATE_OFF {
        return Err(ERR_PROOF_FORMAT);
    }
    let tier = stage[STAGE_TIER];
    let (budget, row_chunk) = match crank {
        Crank::Chunks { row_chunk } => (None, row_chunk),
        Crank::Counted { budget } => (Some(budget), 0),
    };
    let mut units = Units::new(budget);
    for k in 0..max_steps.max(1) {
        if k > 0 && units.counted() && !starts_in_crank(vk, stage)? {
            return Ok(false);
        }
        #[cfg(all(feature = "meter-log", target_os = "solana"))]
        let before = meter_mark(stage, &units);
        let done = match tier {
            t if SolanaSecurityTier::is_ext3_tag(t) => {
                verify_crank_step_tier::<TierE80, H>(h, vk, stage, row_chunk, &mut units)?
            }
            TIER_STANDARD128 => {
                verify_crank_step_tier::<TierS128, H>(h, vk, stage, row_chunk, &mut units)?
            }
            _ => return Err(ERR_PROOF_FORMAT),
        };
        #[cfg(all(feature = "meter-log", target_os = "solana"))]
        meter_log(before, stage, &units);
        if done {
            return Ok(true);
        }
        if units.out() {
            return Ok(false);
        }
    }
    Ok(false)
}

/// Where a sub-step starts, for `meter-log`: the step with its `SLIR` block and phase (or, in the
/// trees, the tree, active entries, Merkle count and level), the row cursor, the counted total.
#[cfg(all(feature = "meter-log", target_os = "solana"))]
fn meter_mark(stage: &[u8], units: &Units) -> [u64; 3] {
    let state = &stage[STAGE_STATE_OFF..];
    let step = stage[STAGE_CRANK_STEP];
    let at = if (STEP_TREE0_LEAVES..=STEP_FINAL_CHECK).contains(&step) {
        (stage[STAGE_TREE_CURSOR] as u64) << 8
            | (rd_u16(stage, STAGE_ACTIVE_COUNT) as u64) << 16
            | (rd_u16(stage, STAGE_MERKLE_COUNT) as u64) << 32
            | (stage[STAGE_MERKLE_LVL] as u64) << 48
    } else {
        (rd_u32(state, TierE80::ST_SLIR_BLK) as u64) << 8
            | (rd_u32(state, TierE80::ST_SLIR_PHASE) as u64) << 24
    };
    [step as u64 | at, rd_u32(stage, STAGE_ROW_CURSOR) as u64, units.spent()]
}

/// Log one sub-step (where it started and ended, what the meter charged for it), then the
/// validator's own remaining compute, so each sub-step's counted price sits beside its cost.
#[cfg(all(feature = "meter-log", target_os = "solana"))]
fn meter_log(before: [u64; 3], stage: &[u8], units: &Units) {
    let after = meter_mark(stage, units);
    // SAFETY: the logging syscalls only read their arguments.
    unsafe {
        pinocchio::syscalls::sol_log_64_(before[0], before[1], after[0], after[1], after[2] - before[2]);
        pinocchio::syscalls::sol_log_compute_units_();
    }
}

/// Whether a counted crank may start the stage's next sub-step as a continuation: not the final
/// check, not the fusible tail (the last tree, where the tree crank carries the final check, on
/// tailed keys and always-chunked tiers), and nothing that reads past the head of a compact stage
/// still being written.
fn starts_in_crank(vk: &VkView<'_>, stage: &[u8]) -> Result<bool, u32> {
    let step = stage[STAGE_CRANK_STEP];
    let tier = stage[STAGE_TIER];
    if stage[STAGE_PHASE] == PHASE_VERIFIED || step == STEP_FINAL_CHECK || step == STEP_DONE {
        return Ok(false);
    }
    let e80 = SolanaSecurityTier::is_ext3_tag(tier);
    if step == STEP_INNER_TREES && (vk.wprg.needs_scratch_tail() || !e80) {
        let layout_tier = if e80 { TierE80::TIER } else { TierS128::TIER };
        let vars = vk.wprg.word_vars_for_tier(layout_tier) + stage_log_b(stage)?;
        let trees = if e80 {
            TierE80::params(tier, vars)
        } else {
            TierS128::params(tier, vars)
        }
        .ok_or(ERR_PROOF_FORMAT)?
        .num_trees;
        if stage[STAGE_TREE_CURSOR] as usize + 1 >= trees {
            return Ok(false);
        }
    }
    Ok(!(stage[STAGE_LAYOUT] != 0
        && rd_u32(stage, STAGE_WRITTEN) != rd_u32(stage, STAGE_PROOF_LEN)
        && step >= STEP_RING_SWITCH
        && step <= STEP_DONE))
}

/// The meter's price of a sub-step that runs whole; `None` for the phases that charge their own
/// units (equality tables, constants, weights, the weight fold, `SLIR`). The prices are measured on
/// [`TIER_EVERYDAY80`] and [`TIER_STANDARD128`]; another tier's whole sub-step runs only as a crank's first unit.
fn whole_step_price<L: TierLayout>(vk: &VkView<'_>, stage: &[u8], step: u8) -> Option<u64> {
    let m = L::METER;
    let tier = stage[STAGE_TIER];
    Some(match step {
        STEP_OUTER_EQ | STEP_INNER_EQ | STEP_OUTER_CONST | STEP_WPRG_WEIGHTS | STEP_WEIGHT_FOLD
        | STEP_SLIR_CONST | STEP_SLIR_WEIGHTS => return None,
        _ if tier != L::TIER => u64::MAX,
        STEP_OUTER => m.outer,
        STEP_SHOUT_T | STEP_SHOUT_GKR => m.shout,
        STEP_PUB_AND_INNER => m.pub_inner,
        STEP_INNER_FINAL => m.inner_final,
        STEP_RING_SWITCH => m.ring_switch,
        STEP_BF_SUMCHECK => m.bf_sumcheck,
        STEP_BF_WFINAL => m.bf_wfinal,
        STEP_TREE0_LEAVES => m.tree0_leaves,
        STEP_TREE0_MERKLE => m.tree0_merkle,
        STEP_INNER_TREES => inner_tree_price::<L>(vk, stage).unwrap_or(u64::MAX),
        _ => m.final_check,
    })
}

/// The meter's price of an inner-tree sub-step: per entry it opens (or, resuming a climb, per
/// node it climbs from), a fiber's fold and a hash for each level of the tree's height.
fn inner_tree_price<L: TierLayout>(vk: &VkView<'_>, stage: &[u8]) -> Option<u64> {
    let vars = vk.wprg.word_vars_for_tier(L::TIER) + stage_log_b(stage).ok()?;
    let params = L::params(stage[STAGE_TIER], vars)?;
    let tree = stage[STAGE_TREE_CURSOR] as usize;
    let folded: usize = params.fold_schedule.get(..=tree)?.iter().sum();
    let height = params.d0().checked_sub(folded)? as u64;
    let entries = rd_u16(stage, STAGE_ACTIVE_COUNT).max(rd_u16(stage, STAGE_MERKLE_COUNT)) as u64;
    Some(L::METER.tree_setup + entries * (L::METER.tree_fiber + L::METER.tree_level * height))
}

/// The meter's price of weight row `i`: the row and each of its wiring terms, each term also
/// rebuilding its word's weight from factors when the word table is factored
/// ([`factored_word_table`]).
fn row_price<L: TierLayout>(vk: &VkView<'_>, i: usize, sparse: bool) -> u64 {
    let terms: usize = (0..3)
        .map(|side| {
            let (lo, hi) = vk.wprg.row_term_range(i, side);
            hi - lo
        })
        .sum();
    let term = L::METER.weight_term + if sparse { L::METER.weight_sparse_term } else { 0 };
    // A field pays for its own form and for the side, row and form products of its term.
    let fields: u64 = (0..3)
        .flat_map(|side| vk.wprg.side_terms(i, side).chunks_exact(6))
        .filter(|t| t[4] >= FIELD_TAG)
        .map(|t| L::METER.fold_product * (3 + shift_products(LeanShiftOp::Field(t[5], t[4] - FIELD_TAG))))
        .sum();
    L::METER.weight_row + term * terms as u64 + fields
}

/// The meter's price of an equality sub-step's start and first unit: a tiled table's first
/// sub-step also builds the tile factors.
fn eq_start_price<L: TierLayout>(vk: &VkView<'_>, cursor: usize) -> u64 {
    let tile = if cursor == 0 && tiled::<L>(vk) { L::METER.eq_tile } else { 0 };
    L::METER.eq_setup + tile + EQ_UNIT as u64 * L::METER.eq_parent
}

fn verify_crank_step_tier<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    row_chunk: usize,
    units: &mut Units,
) -> Result<bool, u32> {
    let phase = stage[STAGE_PHASE];
    if phase == PHASE_VERIFIED {
        return Ok(true);
    }
    if phase != PHASE_FROZEN && phase != PHASE_VERIFYING {
        return Err(ERR_NOT_FROZEN);
    }
    let proof_len = rd_u32(stage, STAGE_PROOF_LEN) as usize;
    let tailed = vk.wprg.needs_scratch_tail();
    let tail_need = vk.wprg.scratch_tail_bytes_for_tier(L::TIER);
    let step = stage[STAGE_CRANK_STEP];
    let layout = stage[STAGE_LAYOUT];
    let proof_len = if layout == 0 {
        if stage.len() < L::PAYLOAD_OFF + proof_len + tail_need {
            return Err(ERR_PROOF_FORMAT);
        }
        proof_len
    } else {
        let tail_need = compact_tail_len(vk);
        // Before ring switch the split determines the location of live scratch.
        // After ring switch split_stage exposes only the written prefix.
        // An early tree can verify before later siblings arrive. The final two
        // trees require the entire proof so the last tree remains separately
        // schedulable alongside application consumption.
        let size = compact_size(stage[STAGE_TIER], layout, proof_len, tail_need)
            .ok_or(ERR_PROOF_FORMAT)?;
        let written = rd_u32(stage, STAGE_WRITTEN) as usize;
        if stage.len() < size || stage_tail_len(stage) != tail_need
            || vk.shout.enabled()
            || written < STAGE_COMPACT_HEAD
            || written > compact_write_limit(stage).ok_or(ERR_PROOF_FORMAT)?
        {
            return Err(ERR_PROOF_FORMAT);
        }
        if written != proof_len && step == STEP_INNER_TREES {
            let vars = vk.wprg.word_vars_for_tier(L::TIER) + stage_log_b(stage)?;
            let params = L::params(stage[STAGE_TIER], vars).ok_or(ERR_PROOF_FORMAT)?;
            if stage[STAGE_TREE_CURSOR] as usize + 2 >= params.num_trees {
                return Err(ERR_INCOMPLETE_UPLOAD);
            }
        }
        match step {
            STEP_FINAL_CHECK..=STEP_DONE if written != proof_len => return Err(ERR_INCOMPLETE_UPLOAD),
            STEP_RING_SWITCH..=STEP_DONE => written,
            _ => compact_head(layout).ok_or(ERR_PROOF_FORMAT)?,
        }
    };
    let row_chunk = match (row_chunk, tailed) {
        (0, _) if units.counted() => usize::MAX,
        (0, false) => L::DEFAULT_ROW_CHUNK_VAL,
        (0, true) => L::DEFAULT_TAIL_ROW_CHUNK_VAL,
        (n, _) => n,
    };
    if let Some(price) = whole_step_price::<L>(vk, stage, step)
        && !units.more(price)
    {
        return Ok(false);
    }
    stage[STAGE_PHASE] = PHASE_VERIFYING;

    match step {
        STEP_OUTER => {
            crank_outer::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_SHOUT_T => {
            crank_shout_t::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_SHOUT_GKR => {
            crank_shout_gkr::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_PUB_AND_INNER => {
            crank_pub_and_inner::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_WPRG_WEIGHTS => {
            if tailed {
                crank_wprg_weights_bucketed::<L>(vk, stage, proof_len, row_chunk, units)?;
            } else {
                crank_wprg_weights::<L>(vk, stage, proof_len, row_chunk, units)?;
            }
            Ok(false)
        }
        STEP_OUTER_EQ if tailed || L::TIER == TIER_STANDARD128 => {
            crank_outer_eq::<L>(vk, stage, proof_len, units)?;
            Ok(false)
        }
        STEP_OUTER_CONST if tailed || L::TIER == TIER_STANDARD128 => {
            crank_outer_const::<L>(vk, stage, proof_len, units)?;
            Ok(false)
        }
        STEP_INNER_EQ if tailed || L::TIER == TIER_STANDARD128 => {
            crank_inner_eq::<L>(vk, stage, proof_len, units)?;
            Ok(false)
        }
        STEP_WEIGHT_FOLD if tailed => {
            crank_weight_fold::<L>(vk, stage, proof_len, units)?;
            Ok(false)
        }
        STEP_SLIR_CONST if vk.n_blocks() > 0 => {
            crank_slir_const::<L>(vk, stage, proof_len, units)?;
            Ok(false)
        }
        STEP_SLIR_WEIGHTS if vk.n_blocks() > 0 => {
            crank_slir_weights::<L>(vk, stage, proof_len, units)?;
            Ok(false)
        }
        STEP_INNER_FINAL => {
            crank_inner_final::<L>(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_RING_SWITCH => {
            crank_ring_switch::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_BF_SUMCHECK => {
            crank_bf_sumcheck::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_BF_WFINAL => {
            crank_bf_wfinal_and_pow::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_TREE0_LEAVES => {
            crank_tree0_leaves::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_TREE0_MERKLE => {
            crank_tree0_merkle::<L, H>(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_INNER_TREES | STEP_FINAL_CHECK => {
            if step == STEP_INNER_TREES {
                crank_inner_tree::<L, H>(h, vk, stage, proof_len)?;
                // A last tree has at most 64 fibers for the two Solana
                // tiers (128 for EVM). Its climb and final code fit one
                // crank. Keep the small, fixed E80 packed schedules.
                if stage[STAGE_CRANK_STEP] != STEP_FINAL_CHECK
                    || (!L::ALWAYS_CHUNK_MERKLE && !tailed)
                {
                    return Ok(false);
                }
            }
            crank_final_check::<L>(vk, stage, proof_len)?;
            stage[STAGE_CRANK_STEP] = STEP_DONE;
            stage[STAGE_PHASE] = PHASE_VERIFIED;
            Ok(true)
        }
        STEP_DONE => {
            stage[STAGE_PHASE] = PHASE_VERIFIED;
            Ok(true)
        }
        _ => Err(ERR_PROOF_FORMAT),
    }
}

#[inline(always)]
fn split_stage<L: TierLayout>(
    stage: &mut [u8],
    proof_len: usize,
) -> (&mut [u8], &mut [u8], &mut [u8], &[u8], &mut [u8]) {
    let (head_state_scr, proof_full) = stage.split_at_mut(L::PAYLOAD_OFF);
    let (head_state, scratch) = head_state_scr.split_at_mut(L::SCRATCH_OFF);
    let (header, state_buf) = head_state.split_at_mut(STAGE_STATE_OFF);
    let (proof, tail) = proof_full.split_at_mut(proof_len);
    // A roomy head can still be uploading when verification starts. Never expose
    // unreceived bytes (including zero-filled account storage) to a proof reader.
    let visible = if header[STAGE_LAYOUT] == 0 {
        proof_len
    } else {
        proof_len.min(rd_u32(header, STAGE_WRITTEN) as usize)
    };
    (header, state_buf, scratch, &proof[..visible], tail)
}

#[inline(always)]
fn split_tables<'a, L: TierLayout>(
    vk: &VkView<'_>,
    scratch: &'a mut [u8],
    tail: &'a mut [u8],
) -> Result<(&'a mut [u8], &'a mut [u8]), u32> {
    if vk.wprg.needs_scratch_tail() {
        // verify_crank_step_tier checked the layout-specific reservation.
        Ok((scratch, tail))
    } else {
        Ok(scratch.split_at_mut(L::SCR_SMALL_BYTES))
    }
}

/// Work of the three constants of a row in [`const_sum_rows`], in the units of [`CONST_UNIT`], each what 75 compute units pay for on the `Ext3` layout: a load and a sum for
/// each bit that is set (or is not, where those are fewer), and a field product (17 units) for each side after the first and for the row. A word of zeros or of ones costs
/// next to nothing.
fn const_row_work(c: [u64; 3]) -> usize {
    const PRODUCT: usize = 17;
    let (mut work, mut any) = (2, false);
    for (side, word) in c.into_iter().enumerate() {
        if word == u64::MAX {
            work += 2;
        } else if word != 0 {
            let ones = word.count_ones() as usize;
            work += 4 + ones.min(64 - ones) * 3 / 2 + if side == 0 { 0 } else { PRODUCT };
            any = true;
        }
    }
    work + if any { PRODUCT } else { 0 }
}

#[inline(never)]
fn const_sum_rows<L: TierLayout>(
    vk: &VkView<'_>,
    small: &[u8],
    tbl: &[u8],
    lo: usize,
    hi: usize,
    gamma_word: L::F,
    budget: usize,
) -> (L::F, usize) {
    let pre_gamma = gamma_word.pre_mul();
    let pre_g2 = (gamma_word * gamma_word).pre_mul();
    let mut dense = [L::F::ZERO; 3];
    let mut sum = L::F::ZERO;
    let mut spent = 0usize;
    let mut i = lo;
    while i < hi {
        let c = vk.wprg.row_consts(i);
        // The first row always runs, and no other that would go past the budget.
        let work = const_row_work(c);
        if spent != 0 && spent.saturating_add(work) > budget {
            break;
        }
        spent += work;
        if (c[0] | c[1] | c[2]) != 0 {
            let ei = L::F::read_le(tbl, TBL_EQ_R_I + i * L::F::BYTES);
            let mut row_acc = L::F::ZERO;
            let mut any = false;
            for side in 0..3 {
                let mut word = c[side];
                if word == 0 {
                    continue;
                }
                if word == u64::MAX {
                    dense[side] ^= ei;
                    continue;
                }
                if word.count_ones() > 32 {
                    word = !word;
                    dense[side] ^= ei;
                }
                let m = mle_u64_from_scratch::<L::F>(word, small, L::SCR_EQ_R_J);
                row_acc ^= match side {
                    0 => m,
                    1 => L::F::pre_mul_apply(&pre_gamma, m),
                    _ => L::F::pre_mul_apply(&pre_g2, m),
                };
                any = true;
            }
            if any {
                sum ^= ei * row_acc;
            }
        }
        i += 1;
    }
    (
        sum ^ dense[0]
            ^ L::F::pre_mul_apply(&pre_gamma, dense[1])
            ^ L::F::pre_mul_apply(&pre_g2, dense[2]),
        i,
    )
}

#[inline(never)]
fn crank_outer<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let vk_digest: Digest = stage[STAGE_VK_DIGEST..STAGE_VK_DIGEST + 32].try_into().unwrap();
    let statements_root: Digest =
        stage[STAGE_STATEMENTS_ROOT..STAGE_STATEMENTS_ROOT + 32].try_into().unwrap();
    let tier = stage[STAGE_TIER];
    let batch_count = rd_u16(stage, STAGE_BATCH_COUNT);
    let log_b = stage_log_b(stage)?;
    let (header, state_buf, scratch, proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    validate_proof_prefix(h, vk, tier, batch_count, &statements_root, proof)?;

    let wv_s = vk.wprg.word_vars_for_tier(L::TIER);
    let rv_s = vk.row_vars();
    let wv_total = wv_s + log_b;
    let params = L::params(tier, wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let root0 = &proof[12..12 + L::DIGEST_BYTES];
    let (_, pub_blocks) = parse_batched_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let mut cur = L::HEADER_BYTES + pub_blocks.len();

    let mut t = L::T::init(h, b"solana-keccak-slab");
    t.absorb_bytes(h, TAG_VK, &vk_digest);
    t.absorb_bytes(h, TAG_PUB_IO, &statements_root);
    t.absorb_u64_val(h, TAG_BATCH, batch_count as u64);
    t.absorb_bytes(h, TAG_PARAMS, &params.descriptor());
    t.absorb_bytes(h, TAG_ROOT0, root0);

    // The outer mask's hypercube sum, then its scalar: the zero-check runs on
    // `eq (a b + c) + lambda g`, whose sum is `lambda` times that sum.
    let outer_mask_sum = read_proof_elem::<L::F>(proof, &mut cur)?;
    t.absorb_elems(h, TAG_ZK_OUTER_SUM, &[outer_mask_sum]);
    let outer_lambda = t.challenge_nonzero(h);

    let mut tau_j = [L::F::ZERO; 6];
    let mut tau_i = [L::F::ZERO; MAX_ROW_VARS];
    let mut tau_b = [L::F::ZERO; MAX_LOG_BATCH];
    t.fill_chal(h, &mut tau_j);
    t.fill_chal(h, &mut tau_i[..rv_s]);
    t.fill_chal(h, &mut tau_b[..log_b]);

    let outer_vars = 6 + rv_s + log_b + 1;
    let mut r_outer = [L::F::ZERO; 6 + MAX_ROW_VARS_TOTAL + 1];
    let mut outer_claim = outer_lambda * outer_mask_sum;
    for r_slot in r_outer.iter_mut().take(outer_vars) {
        let g0 = read_proof_elem::<L::F>(proof, &mut cur)?;
        let g2 = read_proof_elem::<L::F>(proof, &mut cur)?;
        let g3 = read_proof_elem::<L::F>(proof, &mut cur)?;
        t.absorb_elems(h, TAG_OUTER_RD, &[g0, g2, g3]);
        let r = t.challenge(h);
        outer_claim = deg3_next_claim_f(outer_claim, g0, g2, g3, r);
        *r_slot = r;
    }

    let va = read_proof_elem::<L::F>(proof, &mut cur)?;
    let vb = read_proof_elem::<L::F>(proof, &mut cur)?;
    let vc = read_proof_elem::<L::F>(proof, &mut cur)?;
    t.absorb_elems(h, TAG_OUTER_FIN, &[va, vb, vc]);
    let outer_mask_eval = read_proof_elem::<L::F>(proof, &mut cur)?;
    t.absorb_elems(h, TAG_ZK_OUTER_EVAL, &[outer_mask_eval]);
    let gamma_word = t.challenge_nonzero(h);

    let r_j: [L::F; 6] = r_outer[0..6].try_into().unwrap();
    let r_i = &r_outer[6..6 + rv_s];
    let r_b = &r_outer[6 + rv_s..6 + rv_s + log_b];
    let r_rb = r_outer[6 + rv_s + log_b];
    if r_rb.is_zero() || r_rb == L::F::ONE {
        return Err(ERR_OUTER_SUMCHECK);
    }
    let scale_data = L::F::ONE ^ r_rb;
    let i_dot = prefix_eq_dot_f(&tau_i[..rv_s], r_i, vk.row_span());
    let b_dot = eq_eval_f(&tau_b[..log_b], r_b);
    let e_eval = scale_data * eq_eval_f(&tau_j, &r_j) * i_dot * b_dot;
    if outer_claim != (e_eval * ((va * vb) ^ vc)) ^ (outer_lambda * outer_mask_eval) {
        return Err(ERR_OUTER_SUMCHECK);
    }

    fill_eq_in_scratch(small, L::SCR_EQ_R_J, &r_j);
    let g2 = gamma_word * gamma_word;
    let word_claim = va ^ (gamma_word * vb) ^ (g2 * vc);
    let defer_outer_eq =
        vk.wprg.needs_scratch_tail() || (L::TIER == TIER_STANDARD128 && vk.flat_region().1 >= 7);
    let word_target = if defer_outer_eq {
        L::F::ZERO.write_le(state_buf, L::ST_CONST_ACC);
        word_claim
    } else {
        let (_, fv) = vk.flat_region();
        fill_eq_in_scratch(tbl, TBL_EQ_R_I, &r_i[..fv]);
        let (const_sum, _) =
            const_sum_rows::<L>(vk, small, tbl, 0, vk.wprg.num_and_rows, gamma_word, usize::MAX);
        word_claim ^ (scale_data * flat_scale(vk, r_i) * const_sum)
    };

    t.write_state(state_buf, L::ST_TRANSCRIPT);
    gamma_word.write_le(state_buf, L::ST_GAMMA_WORD);
    scale_data.write_le(state_buf, L::ST_SCALE_DATA);
    r_rb.write_le(state_buf, L::ST_R_RB);
    outer_mask_eval.write_le(state_buf, L::ST_ZK_G_OUT);
    word_target.write_le(state_buf, L::ST_W_DATA_ACC);
    for k in 0..6 {
        r_j[k].write_le(state_buf, L::ST_R_J + k * L::F::BYTES);
    }
    for k in 0..rv_s {
        r_i[k].write_le(state_buf, L::row_at(k));
    }
    for k in 0..log_b {
        r_b[k].write_le(state_buf, L::ST_R_B + k * L::F::BYTES);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    wr_u32(state_buf, L::ST_SLIR_BLK, 0);
    wr_u32(state_buf, L::ST_SLIR_PHASE, 0);
    wr_u32(state_buf, L::ST_SLIR_FLAG, 0);
    header[STAGE_CRANK_STEP] = if defer_outer_eq {
        STEP_OUTER_EQ
    } else if vk.n_blocks() > 0 {
        STEP_SLIR_CONST
    } else {
        step_after_consts(vk)
    };
    Ok(())
}

#[inline(never)]
fn crank_outer_eq<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    units: &mut Units,
) -> Result<(), u32> {
    let cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    if !units.more(eq_start_price::<L>(vk, cursor)) {
        return Ok(());
    }
    let (_, fv) = vk.flat_region();
    let (header, state_buf, scratch, _proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let r_i = load_r_i::<L>(state_buf, fv);
    let budget = eq_budget::<L>(vk, cursor);
    let high = if tiled::<L>(vk) {
        if cursor == 0 {
            tile_coeffs(small, &r_i, L::F::read_le(state_buf, L::ST_GAMMA_WORD));
        }
        &mut small[ROW_HIGH * L::F::BYTES..]
    } else {
        &mut []
    };
    if let Some(next) = fill_eq_metered::<L>(
        tbl, TBL_EQ_R_I, &r_i[..fv], vk.wprg.num_and_rows, (TILE_BITS, high), cursor, budget, units,
    ) {
        wr_u32(header, STAGE_ROW_CURSOR, next as u32);
    } else {
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = STEP_OUTER_CONST;
    }
    Ok(())
}

#[inline(never)]
fn crank_outer_const<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    units: &mut Units,
) -> Result<(), u32> {
    if !units.more(L::METER.const_setup + L::METER.const_chunk) {
        return Ok(());
    }
    let lo = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let gamma_word = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
    let rows = vk.wprg.num_and_rows;
    let (part, hi) = if units.counted() {
        // Constant rows in chunks of `CONST_UNIT` work units while the budget allows.
        let mut part = L::F::ZERO;
        let mut hi = lo;
        loop {
            let (p, next) = const_sum_rows::<L>(vk, small, tbl, hi, rows, gamma_word, CONST_UNIT);
            part ^= p;
            hi = next;
            if hi >= rows || !units.more(L::METER.const_chunk) {
                break (part, hi);
            }
        }
    } else {
        const_sum_rows::<L>(vk, small, tbl, lo, rows, gamma_word, L::CONST_BUDGET)
    };
    let acc = L::F::read_le(state_buf, L::ST_CONST_ACC) ^ part;
    if hi >= vk.wprg.num_and_rows {
        let scale_data = L::F::read_le(state_buf, L::ST_SCALE_DATA);
        let r_i = load_r_i::<L>(state_buf, vk.row_vars());
        let scale = scale_data * flat_scale(vk, &r_i[..vk.row_vars()]);
        let word_target = L::F::read_le(state_buf, L::ST_W_DATA_ACC) ^ (scale * acc);
        word_target.write_le(state_buf, L::ST_W_DATA_ACC);
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] =
            if vk.n_blocks() > 0 { STEP_SLIR_CONST } else { step_after_consts(vk) };
    } else {
        acc.write_le(state_buf, L::ST_CONST_ACC);
        wr_u32(header, STAGE_ROW_CURSOR, hi as u32);
    }
    Ok(())
}

#[inline(never)]
fn crank_shout_t<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w::<L::F>(vk);
    let mut t = L::T::read_state(state_buf, L::ST_TRANSCRIPT);

    let rvars_total = vk.shout.read_vars() + log_b;
    let log_t = vk.shout.log_table;
    let mut tau_k_shout = [L::F::ZERO; MAX_SHOUT_RVARS_TOTAL];
    let mut tau_j_shout = [L::F::ZERO; 6];
    t.fill_chal(h, &mut tau_k_shout[..rvars_total]);
    t.fill_chal(h, &mut tau_j_shout);

    let shout_v_read = read_proof_elem::<L::F>(proof, &mut cur)?;
    t.absorb_elems(h, TAG_SHOUT_VREAD, &[shout_v_read]);

    let mut r_t = [L::F::ZERO; 8];
    let mut t_claim = shout_v_read;
    for slot in r_t.iter_mut().take(log_t) {
        let c0 = read_proof_elem::<L::F>(proof, &mut cur)?;
        let c2 = read_proof_elem::<L::F>(proof, &mut cur)?;
        t.absorb_elems(h, TAG_SHOUT_T_RD, &[c0, c2]);
        let r = t.challenge(h);
        t_claim = quad_next_claim_f(t_claim, c0, c2, r);
        *slot = r;
    }
    let ek_val = read_proof_elem::<L::F>(proof, &mut cur)?;
    t.absorb_elems(h, TAG_SHOUT_EK, &[ek_val]);

    fill_eq_in_scratch(small, L::SCR_EQ_RHO_J, &tau_j_shout);
    fill_eq_in_scratch(tbl, rho_w_off, &r_t[..log_t]);
    let t_mle = eval_shout_table_mle_from_scratch::<L>(vk, small, tbl, rho_w_off);
    if t_claim != t_mle * ek_val {
        return Err(ERR_SHOUT_SUMCHECK);
    }

    for b in 0..log_t {
        r_t[b].write_le(tbl, rho_w_off + (TBL_SHOUT_R_T_ENTRY + b) * L::F::BYTES);
    }
    t.write_state(state_buf, L::ST_TRANSCRIPT);
    shout_v_read.write_le(state_buf, L::ST_SHOUT_VREAD);
    ek_val.write_le(state_buf, L::ST_SHOUT_EK);
    for k in 0..6 {
        tau_j_shout[k].write_le(state_buf, L::ST_TAU_J_SHOUT + k * L::F::BYTES);
    }
    for k in 0..rvars_total {
        tau_k_shout[k].write_le(state_buf, L::ST_TAU_K_SHOUT + k * L::F::BYTES);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_SHOUT_GKR;
    Ok(())
}

#[inline(never)]
fn crank_shout_gkr<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, tail) = split_stage::<L>(stage, proof_len);
    let (_small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w::<L::F>(vk);
    let mut t = L::T::read_state(state_buf, L::ST_TRANSCRIPT);

    let rvars_total = vk.shout.read_vars() + log_b;
    let log_t = vk.shout.log_table;
    let depth = vk.shout.gkr_depth();
    let ek_val = L::F::read_le(state_buf, L::ST_SHOUT_EK);

    let mut cur_z = [L::F::ZERO; MAX_SHOUT_RVARS_TOTAL + 3];
    for k in 0..rvars_total {
        cur_z[k] = L::F::read_le(state_buf, L::ST_TAU_K_SHOUT + k * L::F::BYTES);
    }
    let mut cur_z_len = rvars_total;
    let mut cur_claim = ek_val;
    for _layer in 0..depth {
        let mut r_layer = [L::F::ZERO; MAX_SHOUT_RVARS_TOTAL + 3];
        let mut sc = cur_claim;
        for slot in r_layer.iter_mut().take(cur_z_len) {
            let g0 = read_proof_elem::<L::F>(proof, &mut cur)?;
            let g2 = read_proof_elem::<L::F>(proof, &mut cur)?;
            let g3 = read_proof_elem::<L::F>(proof, &mut cur)?;
            t.absorb_elems(h, TAG_SHOUT_GKR_RD, &[g0, g2, g3]);
            let r = t.challenge(h);
            sc = deg3_next_claim_f(sc, g0, g2, g3, r);
            *slot = r;
        }
        let left = read_proof_elem::<L::F>(proof, &mut cur)?;
        let right = read_proof_elem::<L::F>(proof, &mut cur)?;
        t.absorb_elems(h, TAG_SHOUT_GKR_LR, &[left, right]);
        if sc != eq_eval_f(&cur_z[..cur_z_len], &r_layer[..cur_z_len]) * left * right {
            return Err(ERR_SHOUT_SUMCHECK);
        }
        let chal = t.challenge(h);
        cur_claim = left ^ (chal * (left ^ right));
        for pos in (0..cur_z_len).rev() {
            cur_z[pos + 1] = r_layer[pos];
        }
        cur_z[0] = chal;
        cur_z_len += 1;
    }

    let mut const_leaf = L::F::ZERO;
    for b in 0..log_t {
        let r_tb = L::F::read_le(tbl, rho_w_off + (TBL_SHOUT_R_T_ENTRY + b) * L::F::BYTES);
        const_leaf ^= eq_at_index_f(&cur_z[..depth], b) * (L::F::ONE ^ r_tb);
    }
    let shout_addr_target = cur_claim ^ const_leaf;

    t.write_state(state_buf, L::ST_TRANSCRIPT);
    shout_addr_target.write_le(state_buf, L::ST_SHOUT_ADDR);
    for k in 0..depth {
        cur_z[k].write_le(state_buf, L::ST_R_GKR_B + k * L::F::BYTES);
    }
    for k in 0..rvars_total {
        cur_z[depth + k].write_le(state_buf, L::ST_R_GKR_K + k * L::F::BYTES);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_PUB_AND_INNER;
    Ok(())
}

// The proof stores public words in ascending exponent order. Walking
// the immutable blocks backwards lets both reductions use Horner, even
// when neighboring instances disclose different numbers of words.
#[inline(never)]
fn public_starts(blocks: &[u8], count: usize) -> [usize; MAX_BATCH_COUNT] {
    let mut starts = [0; MAX_BATCH_COUNT];
    let mut pos = 0;
    for offset in &mut starts[..count] {
        *offset = pos;
        pos += 2 + 10 * rd_u16(blocks, pos) as usize;
    }
    starts
}

#[inline(never)]
fn public_targets<F: SlabExt>(blocks: &[u8], count: usize, eta_pub: F, eta_batch: F, bit_eq: &[u8]) -> F {
    let mul = eta_pub.pre_mul();
    let starts = public_starts(blocks, count);
    let mut total = F::ZERO;
    for &pos in starts[..count].iter().rev() {
        let mut v = F::ZERO;
        for p in (0..rd_u16(blocks, pos) as usize).rev() {
            if !v.is_zero() {
                v = F::pre_mul_apply(&mul, v);
            }
            let word = rd_u64(blocks, pos + 4 + 10 * p);
            if word.count_ones() > 32 {
                v ^= F::ONE ^ mle_u64_from_scratch::<F>(!word, bit_eq, 0);
            } else {
                v ^= mle_u64_from_scratch::<F>(word, bit_eq, 0);
            }
        }
        total = if total.is_zero() { v } else { eta_batch * total ^ v };
    }
    total
}

#[inline(never)]
fn public_weights<F: SlabExt>(
    blocks: &[u8], rho_batch: &[F], eta_pub: F, eta_batch: F, words: WordWeights<'_>,
) -> F {
    let count = 1 << rho_batch.len();
    let starts = public_starts(blocks, count);
    let first = rd_u16(blocks, 0) as usize;
    let shared = starts[1..count].iter().all(|&pos| {
        rd_u16(blocks, pos) as usize == first
            && (0..first).all(|i| rd_u16(blocks, pos + 2 + 10 * i) == rd_u16(blocks, 2 + 10 * i))
    });
    let mul = eta_pub.pre_mul();
    let eval = |pos: usize| {
        let mut v = F::ZERO;
        for i in (0..rd_u16(blocks, pos) as usize).rev() {
            let w = rd_u16(blocks, pos + 2 + 10 * i) as usize;
            if !v.is_zero() {
                v = F::pre_mul_apply(&mul, v);
            }
            v ^= words.at::<F>(w);
        }
        v
    };
    if shared {
        // Sum_i eta_batch^i eq(rho_batch,i) factors by address bit.
        let mut total = eval(0);
        let mut x = eta_batch;
        for (k, &r) in rho_batch.iter().enumerate() {
            if k > 0 {
                x = x.square();
            }
            total *= F::ONE ^ r ^ (r * x);
        }
        total
    } else {
        let mut eq = [F::ZERO; MAX_BATCH_COUNT];
        fill_eq_table_f(rho_batch, &mut eq);
        let mut total = F::ZERO;
        for i in (0..count).rev() {
            if i + 1 < count {
                total *= eta_batch;
            }
            total ^= eq[i] * eval(starts[i]);
        }
        total
    }
}

#[inline(never)]
fn crank_pub_and_inner<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let wv_s = vk.wprg.word_vars_for_tier(L::TIER);
    let log_b = stage_log_b(stage)?;
    let batch_count = 1usize << log_b;
    let wv_total = wv_s + log_b;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let (_, pub_blocks) = parse_batched_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let mut t = L::T::read_state(state_buf, L::ST_TRANSCRIPT);
    let word_target = L::F::read_le(state_buf, L::ST_W_DATA_ACC);
    let shout_v_read =
        if vk.shout.enabled() { L::F::read_le(state_buf, L::ST_SHOUT_VREAD) } else { L::F::ZERO };
    let shout_addr_target =
        if vk.shout.enabled() { L::F::read_le(state_buf, L::ST_SHOUT_ADDR) } else { L::F::ZERO };

    let mut tau_j_pub = [L::F::ZERO; 6];
    t.fill_chal(h, &mut tau_j_pub);
    let eta_pub = t.challenge_nonzero(h);
    let eta_batch = t.challenge_nonzero(h);
    fill_eq_in_scratch(small, L::SCR_EQ_RHO_J, &tau_j_pub);

    let pub_target = public_targets(
        pub_blocks, batch_count, eta_pub, eta_batch, &small[L::SCR_EQ_RHO_J..],
    );

    let beta_sv = t.challenge_nonzero(h);
    let beta_sa = t.challenge_nonzero(h);
    let beta_shi = t.challenge_nonzero(h);
    let beta_pub = t.challenge_nonzero(h);

    let mut inner_claim = word_target ^ (beta_pub * pub_target);
    if vk.shout.enabled() {
        inner_claim ^= (beta_sv * shout_v_read) ^ (beta_sa * shout_addr_target);
    }

    let mask_sum = read_proof_elem::<L::F>(proof, &mut cur)?;
    t.absorb_elems(h, TAG_ZK_MASK_SUM, &[mask_sum]);
    let zk_lambda = t.challenge_nonzero(h);
    inner_claim ^= zk_lambda * mask_sum;

    let inner_vars = 6 + wv_total + 1;
    let mut rho = [L::F::ZERO; 6 + MAX_WORD_VARS_TOTAL + 1];
    for slot in rho.iter_mut().take(inner_vars) {
        let c0 = read_proof_elem::<L::F>(proof, &mut cur)?;
        let c2 = read_proof_elem::<L::F>(proof, &mut cur)?;
        t.absorb_elems(h, TAG_INNER_RD, &[c0, c2]);
        let r = t.challenge(h);
        inner_claim = quad_next_claim_f(inner_claim, c0, c2, r);
        *slot = r;
    }
    let seg_val = read_proof_elem::<L::F>(proof, &mut cur)?;
    t.absorb_elems(h, TAG_SEG_VAL, &[seg_val]);
    let mask_eval = read_proof_elem::<L::F>(proof, &mut cur)?;
    t.absorb_elems(h, TAG_ZK_MASK_EVAL, &[mask_eval]);
    let rho_b = rho[6 + wv_total];
    if rho_b.is_zero() || rho_b == L::F::ONE {
        return Err(ERR_INNER_SUMCHECK);
    }

    let defer_eq = vk.wprg.needs_scratch_tail() || L::TIER == TIER_STANDARD128;
    fill_eq_in_scratch(small, L::SCR_EQ_RHO_J, &rho[0..6]);
    if !defer_eq {
        let low = vk.wprg.num_words.next_power_of_two().trailing_zeros() as usize;
        fill_eq_prefix(tbl, tbl_eq_rho_w::<L::F>(vk), &rho[6..6 + wv_s], low);
    }

    t.write_state(state_buf, L::ST_TRANSCRIPT);
    beta_sv.write_le(state_buf, L::ST_BETA_SV);
    beta_sa.write_le(state_buf, L::ST_BETA_SA);
    beta_shi.write_le(state_buf, L::ST_BETA_SHI);
    beta_pub.write_le(state_buf, L::ST_BETA_PUB);
    eta_pub.write_le(state_buf, L::ST_ETA_PUB);
    eta_batch.write_le(state_buf, L::ST_ETA_BATCH);
    seg_val.write_le(state_buf, L::ST_SEG_VAL);
    inner_claim.write_le(state_buf, L::ST_INNER_CLAIM);
    L::F::ZERO.write_le(state_buf, L::ST_W_DATA_ACC);
    rho_b.write_le(state_buf, L::ST_RHO_B);
    zk_lambda.write_le(state_buf, L::ST_ZK_LAMBDA);
    mask_eval.write_le(state_buf, L::ST_ZK_G_EVAL);
    for k in 0..6 {
        rho[k].write_le(state_buf, L::ST_RHO_J + k * L::F::BYTES);
        tau_j_pub[k].write_le(state_buf, L::ST_TAU_J_PUB + k * L::F::BYTES);
    }
    for k in 0..wv_total {
        rho[6 + k].write_le(state_buf, L::word_at(k));
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    header[STAGE_CRANK_STEP] = if defer_eq { STEP_INNER_EQ } else { STEP_WPRG_WEIGHTS };
    Ok(())
}

#[inline(never)]
fn crank_inner_eq<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    units: &mut Units,
) -> Result<(), u32> {
    let cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let wv_s = vk.wprg.word_vars_for_tier(L::TIER);
    // A factored word table builds only its high factors (and the low cache) in the first
    // sub-step, then goes straight to the weights.
    let factored = factored_word_table::<L>(vk);
    let price = if cursor == 0 && factored {
        let entries = (1usize << (wv_s - RUN_TILE_BITS)) + (1 << RUN_TILE_BITS);
        L::METER.eq_setup + entries as u64 * L::METER.eq_parent
    } else {
        eq_start_price::<L>(vk, cursor)
    };
    if !units.more(price) {
        return Ok(());
    }
    let (header, state_buf, scratch, _proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let mut rho_w = [L::F::ZERO; MAX_WORD_VARS_TOTAL];
    for k in 0..wv_s {
        rho_w[k] = L::F::read_le(state_buf, L::word_at(k));
    }
    let budget = eq_budget::<L>(vk, cursor);
    let high = if tiled::<L>(vk) {
        if cursor == 0 {
            tile_correlations(small, &load_r_i::<L>(state_buf, TILE_BITS), &rho_w);
        }
        (TILE_BITS, &mut small[WORD_HIGH * L::F::BYTES..])
    } else if vk.n_blocks() > 0 && vk.wprg.needs_scratch_tail() && wv_s <= COMPACT_VARS {
        if cursor == 0 && L::TIER == TIER_EVERYDAY80 && (header[STAGE_LAYOUT] != 0 || factored) {
            fill_eq_in_scratch(small, RUN_LOW_CACHE * L::F::BYTES, &rho_w[..RUN_TILE_BITS]);
            if factored {
                // At most 2^10 high entries. Clear every cache tag and all
                // buckets before switching from expansion to the flat scan.
                fill_eq_in_scratch(small, RUN_HIGH * L::F::BYTES, &rho_w[RUN_TILE_BITS..wv_s]);
                let lo = tbl_eq_rho_w::<L::F>(vk);
                tbl[lo..lo + (SPARSE_WORD_ENTRIES + WEIGHT_BUCKETS) * L::F::BYTES].fill(0);
                header[STAGE_CRANK_STEP] = STEP_WPRG_WEIGHTS;
                return Ok(());
            }
        }
        (RUN_TILE_BITS, &mut small[RUN_HIGH * L::F::BYTES..])
    } else {
        (TILE_BITS, &mut small[..0])
    };
    if let Some(next) = fill_eq_metered::<L>(
        tbl, tbl_eq_rho_w::<L::F>(vk), &rho_w[..wv_s], vk.wprg.num_words, high, cursor, budget, units,
    ) {
        wr_u32(header, STAGE_ROW_CURSOR, next as u32);
    } else {
        if vk.wprg.needs_scratch_tail() {
            let bk = tbl_buckets::<L::F>(vk);
            tbl[bk..bk + WEIGHT_BUCKETS * L::F::BYTES].fill(0);
        }
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = STEP_WPRG_WEIGHTS;
    }
    Ok(())
}

// Preserve the high prefixes of the two equality tables in the free
// region of the old Layout A scratch. Their first 128 entries (eq_j and
// eq_rho_j) remain live. The subsequent BaseFold phase reuses this space.
const TILE_BITS: usize = 5;
const TILE: usize = 1 << TILE_BITS;
const MAX_TILES: usize = 448;
const ROW_HIGH: usize = 128;
const WORD_HIGH: usize = ROW_HIGH + MAX_TILES;
const COEFFS: usize = WORD_HIGH + MAX_TILES;
const CORR: usize = COEFFS + 3 * TILE;
const _: () = assert!((CORR + 2 * TILE) * EXT3_BYTES <= STAGE_SCRATCH_BYTES);

#[inline(always)]
/// A banked key with fewer flat terms than words never expands its word table, in any layout:
/// `STEP_INNER_EQ` builds only the high and low factors (`RUN_HIGH`, `RUN_LOW_CACHE`, about
/// `2^(word_vars - 4) + 16` entries instead of one per word), the flat weights rebuild each term's
/// word weight from them through a cache at the table's start, the buckets follow the cache, and
/// public and unstrided `SLIR` words read the factors too.
fn factored_word_table<L: TierLayout>(vk: &VkView<'_>) -> bool {
    L::TIER == TIER_EVERYDAY80 && vk.wprg.needs_scratch_tail() && vk.wprg.word_vars() <= COMPACT_VARS && !vk.shout.enabled() && sparse_words(vk)
}

fn tiled<L: TierLayout>(vk: &VkView<'_>) -> bool {
    L::TIER == TIER_EVERYDAY80
        && vk.slbc.is_none()
        && (1024..=MAX_TILES * TILE).contains(&vk.wprg.num_and_rows)
        && (TILE..=MAX_TILES * TILE).contains(&vk.wprg.num_words)
}

/// Charge the low-factor setup to the first equality crank and spread
/// those products over the remaining cranks. The faster GF64 kernel
/// leaves room for five cranks on the 6,092-word key.
#[inline(always)]
fn eq_budget<L: TierLayout>(vk: &VkView<'_>, cursor: usize) -> usize {
    if tiled::<L>(vk) {
        if cursor == 0 { 1128 } else { 1248 }
    } else {
        L::EQ_CHUNK
    }
}

/// Inside one 32-row tile, eq(i) = high(i / 32) * low(i % 32).
/// Cache the three cyclic predecessor/successor shapes for every low
/// index. Cycles crossing a boundary take the original path there.
#[inline(never)]
fn tile_coeffs<F: SlabExt>(scratch: &mut [u8], r: &[F], gamma: F) {
    let mut low = [F::ZERO; TILE];
    fill_eq_table_f(&r[..TILE_BITS], &mut low);
    let g = gamma.pre_mul();
    for (j, &e) in low.iter().enumerate() {
        let a = F::pre_mul_apply(&g, e);
        let b = F::pre_mul_apply(&g, a);
        a.write_le(scratch, (CORR + j) * F::BYTES);
        b.write_le(scratch, (CORR + TILE + j) * F::BYTES);
    }
    for (j, &e) in low.iter().enumerate() {
        let first = F::read_le(scratch, (CORR + (j + 4) % TILE) * F::BYTES);
        let prev = F::read_le(scratch, (CORR + (j + TILE - 1) % TILE) * F::BYTES);
        let next = F::read_le(scratch, (CORR + TILE + (j + 1) % TILE) * F::BYTES);
        let last = F::read_le(scratch, (CORR + TILE + (j + TILE - 4) % TILE) * F::BYTES);
        (e ^ first ^ next).write_le(scratch, (COEFFS + j) * F::BYTES);
        (e ^ prev ^ next).write_le(scratch, (COEFFS + TILE + j) * F::BYTES);
        (e ^ prev ^ last).write_le(scratch, (COEFFS + 2 * TILE + j) * F::BYTES);
    }
}

/// Low-bit correlation at signed displacement d = word - row. Multiplying
/// by a new bit contributes shifts -2^k, 0, +2^k with coefficients
/// r(1+w), 1+r+w, (1+r)w. Compute all 63 displacements in 119 products.
/// The middle product follows by XOR since all three coefficients sum to 1.
#[inline(never)]
fn tile_correlations<F: SlabExt>(scratch: &mut [u8], rows: &[F], words: &[F]) {
    let off = |j| (CORR + j) * F::BYTES;
    F::ONE.write_le(scratch, off(TILE));
    for k in 0..TILE_BITS {
        let n = 1 << k;
        let r = rows[k];
        let w = words[k];
        let joint = r * w;
        let left = (r ^ joint).pre_mul();
        let right = (w ^ joint).pre_mul();
        // Two live inputs per residue modulo n, except at displacement zero.
        // Both must be loaded before writing either output in that residue.
        for i in 0..n {
            let j = TILE + i;
            let (a, al, ar) = if i == 0 {
                (F::ZERO, F::ZERO, F::ZERO)
            } else {
                let a = F::read_le(scratch, off(j - n));
                (a, F::pre_mul_apply(&left, a), F::pre_mul_apply(&right, a))
            };
            let b = F::read_le(scratch, off(j));
            let bl = F::pre_mul_apply(&left, b);
            let br = F::pre_mul_apply(&right, b);
            al.write_le(scratch, off(j - 2 * n));
            (a ^ al ^ ar ^ bl).write_le(scratch, off(j - n));
            (b ^ bl ^ br ^ ar).write_le(scratch, off(j));
            br.write_le(scratch, off(j + n));
        }
    }
}

/// Fold a checked contiguous run of independent C outputs across rounds.
/// Only the unaligned ends need individual row/word products. For aligned
/// row blocks, a word at residue d lands either in the same word block
/// (difference d) or in its successor (difference d - TILE).
#[inline(never)]
fn output_dot<F: SlabExt>(
    scratch: &[u8], tbl: &[u8], words: usize, mut row: usize, mut word: usize, end: usize,
) -> F {
    let mut acc = F::ZERO;
    let d = (word + TILE - row % TILE) % TILE;
    let lo = F::read_le(scratch, (CORR + TILE + d) * F::BYTES);
    let hi = F::read_le(scratch, (CORR + d) * F::BYTES);
    while row < end {
        if row % TILE == 0 && end - row >= TILE {
            let r = F::read_le(scratch, (ROW_HIGH + row / TILE) * F::BYTES);
            let at = (WORD_HIGH + word / TILE) * F::BYTES;
            let mut inner = lo * F::read_le(scratch, at);
            if d != 0 {
                inner ^= hi * F::read_le(scratch, at + F::BYTES);
            }
            acc ^= r * inner;
            row += TILE;
            word += TILE;
        } else {
            acc ^= F::read_le(tbl, TBL_EQ_R_I + row * F::BYTES)
                * F::read_le(tbl, words + word * F::BYTES);
            row += 1;
            word += 1;
        }
    }
    acc
}

#[test]
fn tiled_chi_coefficients_and_output_dots_match_dense() {
    // Non-power-of-two tables. Resume mid-level while capturing the high
    // prefixes, exercise all 32 displacements, both signs, and short tails.
    const N: usize = 319;
    const WORDS: usize = N * EXT3_BYTES;
    let mut seed = 71u64;
    let mut draw = || Ext3(core::array::from_fn(|_| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed
    }));
    let rows: [Ext3; 9] = core::array::from_fn(|_| draw());
    let words: [Ext3; 9] = core::array::from_fn(|_| draw());
    let gamma = draw();
    let mut table = [0xA5; WORDS * 2];
    let mut scratch = [0xA5; STAGE_SCRATCH_BYTES];
    tile_coeffs(&mut scratch, &rows, gamma);
    tile_correlations(&mut scratch, &rows, &words);
    for (point, base, high) in [(&rows, 0, ROW_HIGH), (&words, WORDS, WORD_HIGH)] {
        let mut cursor = 0;
        while let Some(next) = fill_eq_resumable(
            &mut table, base, point, N, (TILE_BITS, &mut scratch[high * EXT3_BYTES..]), cursor, 3,
        ) {
            assert!(next > cursor);
            cursor = next;
        }
    }
    let eq = |i| Ext3::read_le(&table, i * EXT3_BYTES);
    for base in TILE..=2 * TILE - 5 {
        let high = Ext3::read_le(&scratch, (ROW_HIGH + base / TILE) * EXT3_BYTES);
        for (j, shape) in [0, 1, 1, 1, 2].into_iter().enumerate() {
            let off = COEFFS + shape * TILE + (base + j) % TILE;
            let expected = eq(base + j)
                ^ gamma * (eq(base + (j + 4) % 5) ^ gamma * eq(base + (j + 1) % 5));
            assert_eq!(high * Ext3::read_le(&scratch, off * EXT3_BYTES), expected);
        }
    }
    for d in 0..TILE {
        for (row, word, len) in [(0, d, TILE), (77, d, 225), (d, 111, 195), (31, d, 5), (64, 64 + d, 224)] {
            let dot = output_dot::<Ext3>(&scratch, &table, WORDS, row, word, row + len);
            let expected = (0..len).fold(Ext3::ZERO, |s, i| s ^ eq(row + i) * eq(N + word + i));
            assert_eq!(dot, expected);
        }
    }
}

/// Recognize a Keccak chi row directly on the frozen CSR. For each A_i
/// the same linear form appears as B_(i-1) and as the tail of C_(i+1).
/// Check every byte, including shift arguments, before sharing anything.
/// A crank may split a cycle. In that case use the ordinary path.
#[inline(never)]
fn chi_cycle(vk: &VkView<'_>, base: usize) -> bool {
    for j in 0..5 {
        let a = vk.wprg.side_terms(base + j, 0);
        if a.len() != 66 || a != vk.wprg.side_terms(base + (j + 4) % 5, 1) {
            return false;
        }
        // A field has no bucket and pays for its own form.
        if a.chunks_exact(6).any(|t| t[4] >= FIELD_TAG) {
            return false;
        }
        let c = vk.wprg.side_terms(base + (j + 1) % 5, 2);
        if c.len() != 72 || c[4] != 0 || &c[6..] != a {
            return false;
        }
    }
    true
}

/// Fold side weights before the word products. Deposit the combined
/// coefficient in A; only the independent output stays in C. This leaves
/// the existing gamma fold and all shift evaluations unchanged.
#[inline(never)]
fn add_chi_cycle<F: SlabExt>(vk: &VkView<'_>, tbl: &mut [u8], base: usize, gamma: F, tiles: &[u8]) {
    let words = tbl_eq_rho_w::<F>(vk);
    let buckets = tbl_buckets::<F>(vk);
    let in_tile = !tiles.is_empty() && base / TILE == (base + 4) / TILE;
    let scale = if in_tile {
        F::read_le(tiles, (ROW_HIGH + base / TILE) * F::BYTES)
    } else {
        gamma
    }.pre_mul();
    let mut out = F::read_le(tbl, buckets + 1024 * F::BYTES);
    for j in 0..5 {
        let row = |k| F::read_le(tbl, TBL_EQ_R_I + (base + k) * F::BYTES);
        let coeff = if in_tile {
            let shape = match j { 0 => 0, 4 => 2, _ => 1 };
            let lo = COEFFS + shape * TILE + (base + j) % TILE;
            F::pre_mul_apply(&scale, F::read_le(tiles, lo * F::BYTES))
        } else {
            let prev = row((j + 4) % 5);
            let next = row((j + 1) % 5);
            row(j) ^ F::pre_mul_apply(&scale, prev ^ F::pre_mul_apply(&scale, next))
        }.pre_mul();
        if tiles.is_empty() {
            let c = vk.wprg.side_terms(base + j, 2);
            out ^= row(j) * F::read_le(tbl, words + rd_u32(c, 0) as usize * F::BYTES);
        }
        // Group consecutive identical operations. No assumption about
        // rotation amounts, ordering, or number of groups.
        let mut terms = vk.wprg.side_terms(base + j, 0);
        while !terms.is_empty() {
            let (tag, arg) = (terms[4], terms[5]);
            let mut sum = F::ZERO;
            loop {
                sum ^= F::read_le(tbl, words + rd_u32(terms, 0) as usize * F::BYTES);
                terms = &terms[6..];
                if terms.is_empty() || terms[4] != tag || terms[5] != arg {
                    break;
                }
            }
            if let Some(amount) = bucket_amount(tag, arg) {
                let off = buckets + (tag as usize * 64 + amount as usize) * F::BYTES;
                (F::read_le(tbl, off) ^ F::pre_mul_apply(&coeff, sum)).write_le(tbl, off);
            }
        }
    }
    if tiles.is_empty() {
        out.write_le(tbl, buckets + 1024 * F::BYTES);
    }
}

#[inline(never)]
fn crank_wprg_weights_bucketed<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    row_chunk: usize,
    units: &mut Units,
) -> Result<(), u32> {
    let row_cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w::<L::F>(vk);
    let sparse = factored_word_table::<L>(vk);
    let bk_off = if sparse {
        rho_w_off + SPARSE_WORD_ENTRIES * L::F::BYTES
    } else {
        tbl_buckets::<L::F>(vk)
    };
    let mut row_end = row_cursor.saturating_add(row_chunk).min(vk.wprg.num_and_rows);

    let tiles = if tiled::<L>(vk) { &small[..] } else { &[][..] };
    let gamma = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
    let mut fields = FieldWeights::<L::F>::new();
    let counted = units.counted();
    let mut i = row_cursor;
    while i < row_end {
        let chi = !sparse && i + 5 <= row_end && chi_cycle(vk, i);
        let first = i;
        let start = if chi { rd_u32(vk.wprg.side_terms(i, 2), 0) as usize } else { 0 };
        let contiguous = |row: usize| (0..5).all(|j| {
            rd_u32(vk.wprg.side_terms(row + j, 2), 0) as usize == start + row - first + j
        });
        // A chi run pays for its start (with the closing output dot) and each cycle.
        let run = chi && !tiles.is_empty() && contiguous(i);
        if counted {
            let mut price = if chi {
                L::METER.chi_run + L::METER.chi_cycle
            } else {
                row_price::<L>(vk, i, sparse)
            };
            if i == row_cursor {
                price += L::METER.weight_setup;
            }
            if !units.more(price) {
                row_end = i;
                break;
            }
        }
        if chi {
            if !run {
                add_chi_cycle(vk, tbl, i, gamma, &[]);
                i += 5;
                continue;
            }
            loop {
                add_chi_cycle(vk, tbl, i, gamma, tiles);
                i += 5;
                if i + 5 > row_end
                    || !chi_cycle(vk, i)
                    || !contiguous(i)
                    || counted && !units.more(L::METER.chi_cycle)
                {
                    break;
                }
            }
            let off = bk_off + 1024 * L::F::BYTES;
            let dot = output_dot::<L::F>(tiles, tbl, rho_w_off, first, start, i);
            (L::F::read_le(tbl, off) ^ dot).write_le(tbl, off);
            continue;
        }
        let ei = L::F::read_le(tbl, TBL_EQ_R_I + i * L::F::BYTES);
        let mut keys = [0u16; 8];
        let mut xors = [L::F::ZERO; 8];
        let mut n = 0usize;
        for side in 0..3 {
            for t in vk.wprg.side_terms(i, side).chunks_exact(6) {
                let w = u32::from_le_bytes([t[0], t[1], t[2], t[3]]) as usize;
                let field = t[4] >= FIELD_TAG;
                let amt = if field { 0 } else {
                    let Some(amt) = bucket_amount(t[4], t[5]) else {
                        continue;
                    };
                    amt
                };
                let eq_w = if sparse {
                    cached_word::<L::F>(small, tbl, rho_w_off, w)
                } else {
                    L::F::read_le(tbl, rho_w_off + w * L::F::BYTES)
                };
                if field {
                    let weight = (0..side).fold(ei * eq_w, |x, _| x * gamma);
                    fields.add::<L>((t[4], t[5]), weight, state_buf, small);
                    continue;
                }
                let slot = (side * 512 + (t[4] as usize) * 64 + amt as usize) as u16;
                let mut k = 0usize;
                while k < n && keys[k] != slot {
                    k += 1;
                }
                if k < n {
                    xors[k] ^= eq_w;
                } else if n < 8 {
                    keys[n] = slot;
                    xors[n] = eq_w;
                    n += 1;
                } else {
                    let off = bk_off + (slot as usize) * L::F::BYTES;
                    let cur = L::F::read_le(tbl, off);
                    (cur ^ (ei * eq_w)).write_le(tbl, off);
                }
            }
        }
        if n >= 2 {
            let pre_ei = ei.pre_mul();
            for k in 0..n {
                let off = bk_off + (keys[k] as usize) * L::F::BYTES;
                let cur = L::F::read_le(tbl, off);
                (cur ^ L::F::pre_mul_apply(&pre_ei, xors[k])).write_le(tbl, off);
            }
        } else {
            for k in 0..n {
                let off = bk_off + (keys[k] as usize) * L::F::BYTES;
                let cur = L::F::read_le(tbl, off);
                (cur ^ (ei * xors[k])).write_le(tbl, off);
            }
        }
        i += 1;
    }
    if !fields.acc.is_zero() {
        (L::F::read_le(state_buf, L::ST_W_DATA_ACC) ^ fields.acc).write_le(state_buf, L::ST_W_DATA_ACC);
    }

    if row_end >= vk.wprg.num_and_rows {
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = STEP_WEIGHT_FOLD;
    } else {
        wr_u32(header, STAGE_ROW_CURSOR, row_end as u32);
    }
    Ok(())
}

#[inline(never)]
fn crank_weight_fold<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    units: &mut Units,
) -> Result<(), u32> {
    if !units.more(L::METER.fold_setup) {
        return Ok(());
    }
    let mut slot = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let bk_off = if factored_word_table::<L>(vk) {
        tbl_eq_rho_w::<L::F>(vk) + SPARSE_WORD_ENTRIES * L::F::BYTES
    } else if header[STAGE_LAYOUT] == 0 {
        tbl_buckets::<L::F>(vk)
    } else {
        stage_tail_len(header) - WEIGHT_BUCKETS * L::F::BYTES
    };

    let gamma_word = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
    let pre_gamma = gamma_word.pre_mul();
    let pre_g2 = (gamma_word * gamma_word).pre_mul();
    let mut r_j = [L::F::ZERO; 6];
    let mut rho_j = [L::F::ZERO; 6];
    for k in 0..6 {
        r_j[k] = L::F::read_le(state_buf, L::ST_R_J + k * L::F::BYTES);
        rho_j[k] = L::F::read_le(state_buf, L::ST_RHO_J + k * L::F::BYTES);
    }

    let mut acc = L::F::ZERO;
    let mut folded = 0usize;
    let cap = if units.counted() { usize::MAX } else { L::FOLD_OPS };
    while slot < 512 && folded < cap {
        let va = L::F::read_le(tbl, bk_off + slot * L::F::BYTES);
        let vb = L::F::read_le(tbl, bk_off + (512 + slot) * L::F::BYTES);
        let vc = L::F::read_le(tbl, bk_off + (1024 + slot) * L::F::BYTES);
        if !(va.is_zero() && vb.is_zero() && vc.is_zero()) {
            let op = LeanShiftOp::decode((slot >> 6) as u8, (slot & 63) as u8)
                .ok_or(ERR_PROOF_FORMAT)?;
            // The three sides and the shift's own.
            let price = L::METER.fold_product * (3 + shift_products(op));
            if folded == 0 {
                units.charge(price);
            } else if !units.more(price) {
                break;
            }
            let sides = va ^ L::F::pre_mul_apply(&pre_gamma, vb) ^ L::F::pre_mul_apply(&pre_g2, vc);
            acc ^= sides * shift_bilinear_scratch::<L>(op, &r_j, &rho_j, small);
            folded += 1;
        }
        slot += 1;
    }

    let mut w_data_acc = L::F::read_le(state_buf, L::ST_W_DATA_ACC) ^ acc;
    if slot >= 512 {
        let r_i = load_r_i::<L>(state_buf, vk.row_vars());
        let scale = L::F::read_le(state_buf, L::ST_SCALE_DATA) * flat_scale(vk, &r_i[..vk.row_vars()]);
        w_data_acc = scale * w_data_acc;
        after_flat_weights::<L>(vk, header, state_buf);
    } else {
        wr_u32(header, STAGE_ROW_CURSOR, slot as u32);
    }
    w_data_acc.write_le(state_buf, L::ST_W_DATA_ACC);
    Ok(())
}

#[inline(never)]
fn scale_row_xors_in_place<F: SlabExt>(ei: F, xors: &mut [F]) {
    if xors.len() >= 2 {
        let pre = ei.pre_mul();
        for x in xors.iter_mut() {
            *x = F::pre_mul_apply(&pre, *x);
        }
    } else {
        for x in xors.iter_mut() {
            *x = ei * *x;
        }
    }
}

#[inline(never)]
fn load_flat_scale_from_state<L: TierLayout>(vk: &VkView<'_>, state_buf: &[u8], scale_data: L::F) -> L::F {
    if vk.slbc.is_some() {
        let r_i = load_r_i::<L>(state_buf, vk.row_vars());
        scale_data * flat_scale(vk, &r_i[..vk.row_vars()])
    } else {
        scale_data
    }
}

#[inline(never)]
fn crank_wprg_weights<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    row_chunk: usize,
    units: &mut Units,
) -> Result<(), u32> {
    let row_cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w::<L::F>(vk);

    let gamma_word = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
    let scale_data = L::F::read_le(state_buf, L::ST_SCALE_DATA);
    let mut r_j = [L::F::ZERO; 6];
    let mut rho_j = [L::F::ZERO; 6];
    for k in 0..6 {
        r_j[k] = L::F::read_le(state_buf, L::ST_R_J + k * L::F::BYTES);
        rho_j[k] = L::F::read_le(state_buf, L::ST_RHO_J + k * L::F::BYTES);
    }

    let mut row_end = row_cursor.saturating_add(row_chunk).min(vk.wprg.num_and_rows);
    let mut cache = SmallShiftCache::<L::F>::new();
    let g2 = gamma_word * gamma_word;
    let side_coeffs = [L::F::ONE, gamma_word, g2];
    let mut chunk_acc = L::F::ZERO;

    // A key is the side above the operation's two bytes.
    let mut b_keys = [0u32; 12];
    let mut b_vals = [L::F::ZERO; 12];
    let mut b_len = 0usize;

    let counted = units.counted();
    for i in row_cursor..row_end {
        let setup = if i == row_cursor { L::METER.weight_setup } else { 0 };
        if counted && !units.more(setup + row_price::<L>(vk, i, false)) {
            row_end = i;
            break;
        }
        let ei = L::F::read_le(tbl, TBL_EQ_R_I + i * L::F::BYTES);
        let mut r_keys = [0u32; 12];
        let mut r_xors = [L::F::ZERO; 12];
        let mut r_len = 0usize;
        for side in 0..3 {
            let (lo, hi) = vk.wprg.row_term_range(i, side);
            if lo == hi {
                continue;
            }
            for idx in lo..hi {
                let (w, op) = vk.wprg.term(idx);
                let eq_w = L::F::read_le(tbl, rho_w_off + w * L::F::BYTES);
                let bucket_key = ((side as u32) << 16) | op.pack_u16() as u32;
                let mut found = false;
                for k in 0..r_len {
                    if r_keys[k] == bucket_key {
                        r_xors[k] ^= eq_w;
                        found = true;
                        break;
                    }
                }
                if !found {
                    if r_len < 12 {
                        r_keys[r_len] = bucket_key;
                        r_xors[r_len] = eq_w;
                        r_len += 1;
                    } else {
                        let sc = if side == 0 { eq_w } else { side_coeffs[side] * eq_w };
                        chunk_acc ^= ei * sc * cache.get::<L>(op, &r_j, &rho_j, small);
                    }
                }
            }
        }
        scale_row_xors_in_place(ei, &mut r_xors[..r_len]);
        for k in 0..r_len {
            let prod = r_xors[k];
            let bucket_key = r_keys[k];
            let mut found = false;
            for b in 0..b_len {
                if b_keys[b] == bucket_key {
                    b_vals[b] ^= prod;
                    found = true;
                    break;
                }
            }
            if !found {
                if b_len < 12 {
                    b_keys[b_len] = bucket_key;
                    b_vals[b_len] = prod;
                    b_len += 1;
                } else {
                    let side = (bucket_key >> 16) as usize;
                    let op = LeanShiftOp::decode(bucket_key as u8, (bucket_key >> 8) as u8).unwrap();
                    let sc = if side == 0 { prod } else { side_coeffs[side] * prod };
                    chunk_acc ^= sc * cache.get::<L>(op, &r_j, &rho_j, small);
                }
            }
        }
    }
    for b in 0..b_len {
        let bk = b_keys[b];
        let side = (bk >> 16) as usize;
        let op = LeanShiftOp::decode(bk as u8, (bk >> 8) as u8).unwrap();
        let sc = if side == 0 { b_vals[b] } else { side_coeffs[side] * b_vals[b] };
        chunk_acc ^= sc * cache.get::<L>(op, &r_j, &rho_j, small);
    }

    let scale = load_flat_scale_from_state::<L>(vk, state_buf, scale_data);
    let mut w_data_acc = L::F::read_le(state_buf, L::ST_W_DATA_ACC);
    w_data_acc ^= scale * chunk_acc;
    w_data_acc.write_le(state_buf, L::ST_W_DATA_ACC);
    wr_u32(header, STAGE_ROW_CURSOR, row_end as u32);
    if row_end >= vk.wprg.num_and_rows {
        after_flat_weights::<L>(vk, header, state_buf);
    }
    Ok(())
}

/// Without an Index reference the entire constant phase is independent
/// of the term stream. In particular, never scan a full permutation bank
/// just to discover that its 1,088 terms are all affine.
#[inline(never)]
fn static_template<F: SlabExt>(
    block: &crate::slbc::BlockView<'_>,
    r_i: &[F],
    gamma: F,
    bit_eq: &[u8],
    eq: &mut [u8],
) -> F {
    let tv = block.tpl_vars;
    let mut terms = [F::ZERO; 3];
    let mut ones = [F::ZERO; 3];
    let mut ready = false;
    for i in 0..block.n_rows {
        let c = block.row_consts(i);
        if c == [0; 3] {
            continue;
        }
        if !ready {
            fill_eq_in_scratch(eq, 0, &r_i[..tv]);
            ready = true;
        }
        let weight = F::read_le(eq, i * F::BYTES);
        for side in 0..3 {
            let mut bits = c[side];
            if bits.count_ones() > 32 {
                ones[side] ^= weight;
                bits = !bits;
            }
            if bits != 0 {
                terms[side] ^= weight * mle_u64_from_scratch::<F>(bits, bit_eq, 0);
            }
        }
    }
    if !ready {
        return F::ZERO;
    }
    let [a, b, c] = core::array::from_fn(|i| terms[i] ^ ones[i]);
    a ^ gamma * (b ^ gamma * c)
}

/// What a static block's template constants are multiplied by: its instances' prefix sum (one
/// on a whole cube) and its sub-cube selector.
fn static_scale<F: SlabExt>(block: &crate::slbc::BlockView<'_>, r_i: &[F]) -> F {
    let (tv, cv) = (block.tpl_vars, block.tpl_vars + block.inst_vars);
    let hi = eq_at_index_f(&r_i[cv..], block.row_base >> cv);
    if block.count.is_power_of_two() { hi } else { hi * eq_prefix_sum_f(&r_i[tv..cv], block.count) }
}

/// Whether a block's constants are summed in closed form (no `.index` code, at most 64 rows).
fn static_ok(block: &crate::slbc::BlockView<'_>) -> bool {
    block.n_rows <= 64 && (0..block.n_refs).all(|i| block.reference(i) != BlockRef::Index)
}

/// The template-row run a `SLIR` sub-step of `phase` takes from `t_cur`, paid for: a fixed crank
/// takes up to `L::SLIR_WORK` units, a counted one what its budget affords at
/// `slir_unit` a unit, at least the first row when that fits. `None` when it does not.
fn slir_run<L: TierLayout>(
    blk: &crate::slbc::BlockView<'_>,
    t_cur: usize,
    phase: usize,
    units: &mut Units,
) -> Option<(usize, usize)> {
    if !units.counted() {
        return Some(blk.row_run_end(t_cur, SLIR_TPL_ROWS_PER_STEP, phase, L::SLIR_WORK));
    }
    let (c, w) = blk.row_work(t_cur);
    let first = if phase == 0 { c } else { w };
    if !units.more(L::METER.slir_setup + L::METER.slir_unit * first as u64) {
        return None;
    }
    let max_work = first.saturating_add((units.room() / L::METER.slir_unit) as usize);
    let (end, work) = blk.row_run_end(t_cur, SLIR_TPL_ROWS_PER_STEP, phase, max_work);
    units.charge(L::METER.slir_unit * (work - first) as u64);
    Some((end, work))
}

#[inline(never)]
fn crank_slir_const<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    units: &mut Units,
) -> Result<(), u32> {
    let s = vk.slbc.as_ref().ok_or(ERR_PROOF_FORMAT)?;
    let rv_s = vk.row_vars();
    let t_cur = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, _tbl) = split_tables::<L>(vk, scratch, tail)?;
    let b = rd_u32(state_buf, L::ST_SLIR_BLK) as usize;
    let blk = s.block(b).ok_or(ERR_PROOF_FORMAT)?;
    let r_i = load_r_i::<L>(state_buf, rv_s);
    let (tv, cv) = (blk.tpl_vars, blk.tpl_vars + blk.inst_vars);
    let r_r = &r_i[tv..cv];

    // The second bit table is dead until the Shout/public draws. Count
    // dense constants conservatively even if every one has 32 set bits.
    if t_cur == 0 && rd_u32(state_buf, L::ST_SLIR_PHASE) == 0 {
        let mut next = b;
        let mut sum = L::F::ZERO;
        let mut rows_left = if L::TIER == TIER_EVERYDAY80 { 128 } else { 32 };
        let gamma = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
        let (rj, tmp) = small.split_at_mut(L::SCR_EQ_RHO_J);
        if b == 0 {
            // The step's first sub-step: no block summed yet.
            state_buf[L::ST_SLIR_DONE..L::ST_SLIR_DONE + 8].fill(0);
        }
        // A static block's template constants are summed once for it and every later static
        // block with the same constants and template variables (`WordRowsShared.constClass_eq`);
        // those are marked in `ST_SLIR_DONE` and skipped.
        let mut done = rd_u64(state_buf, L::ST_SLIR_DONE);
        while next < s.n_blocks && next - b < 4 {
            if (done >> next) & 1 != 0 {
                next += 1;
                continue;
            }
            let block = s.block(next).ok_or(ERR_PROOF_FORMAT)?;
            if block.n_rows > rows_left || !static_ok(&block) {
                break;
            }
            let mut bits = 1u64 << next;
            let mut scanned = 0usize;
            for (i, c) in s.blocks_from(next + 1).enumerate() {
                scanned += 1;
                let idx = next + 1 + i;
                if (done >> idx) & 1 == 0
                    && c.tpl_vars == block.tpl_vars
                    && c.consts() == block.consts()
                    && static_ok(&c)
                {
                    bits |= 1 << idx;
                }
            }
            let setup = if next == b { L::METER.slir_setup } else { 0 };
            let members = (bits.count_ones() - 1) as u64;
            let price = setup
                + L::METER.slir_static * (SLIR_ROW_WORK * block.n_rows) as u64
                + L::METER.rot_scan * scanned as u64
                + L::METER.slir_member * members;
            if !units.more(price) {
                if next == b {
                    return Ok(());
                }
                break;
            }
            let stat = static_template(&block, &r_i[..rv_s], gamma, &rj[L::SCR_EQ_R_J..], tmp);
            let mut scale = L::F::ZERO;
            for (i, c) in s.blocks_from(next).enumerate() {
                if (bits >> (next + i)) & 1 != 0 {
                    scale ^= static_scale(&c, &r_i[..rv_s]);
                }
            }
            sum ^= stat * scale;
            done |= bits;
            rows_left -= block.n_rows;
            next += 1;
        }
        while next < s.n_blocks && (done >> next) & 1 != 0 {
            next += 1;
        }
        state_buf[L::ST_SLIR_DONE..L::ST_SLIR_DONE + 8].copy_from_slice(&done.to_le_bytes());
        if next > b {
            let target =
                L::F::read_le(state_buf, L::ST_W_DATA_ACC) ^ (L::F::read_le(state_buf, L::ST_SCALE_DATA) * sum);
            target.write_le(state_buf, L::ST_W_DATA_ACC);
            slir_advance::<L>(header, state_buf, next, s.n_blocks, step_after_consts(vk));
            return Ok(());
        }
    }

    let block_const = if rd_u32(state_buf, L::ST_SLIR_PHASE) == 0 {
        let Some((end, _)) = slir_run::<L>(&blk, t_cur, 0, units) else {
            return Ok(());
        };
        let gamma = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
        let g2 = gamma * gamma;
        let (mut stat, mut flag) = if t_cur == 0 {
            small[L::SCR_EQ_RHO_J..L::SCR_EQ_RHO_J + 64 * L::F::BYTES].fill(0);
            (L::F::ZERO, 0u32)
        } else {
            (
                L::F::read_le(state_buf, L::ST_SLIR_ACC),
                rd_u32(state_buf, L::ST_SLIR_FLAG),
            )
        };
        for t in t_cur..end {
            let et = eq_at_index_f(&r_i[..tv], t);
            let coeffs = [et, et * gamma, et * g2];
            let c = blk.row_consts(t);
            for side in 0..3 {
                if c[side] != 0 {
                    stat ^= coeffs[side] * mle_u64_from_scratch::<L::F>(c[side], small, L::SCR_EQ_R_J);
                }
                for term in blk.side_terms(t, side).chunks_exact(6) {
                    let code = u32::from_le_bytes([term[0], term[1], term[2], term[3]]) as usize;
                    if blk.reference(code) != BlockRef::Index {
                        continue;
                    }
                    flag = 1;
                    let op = LeanShiftOp::decode(term[4], term[5]).ok_or(ERR_PROOF_FORMAT)?;
                    let pre = coeffs[side].pre_mul();
                    for dst in 0..64 {
                        if let Some(src) = op.src_bit(dst) {
                            let at = L::SCR_EQ_RHO_J + src * L::F::BYTES;
                            let v = L::F::read_le(small, at)
                                ^ L::F::pre_mul_apply(&pre, L::F::read_le(small, L::SCR_EQ_R_J + dst * L::F::BYTES));
                            v.write_le(small, at);
                        }
                    }
                }
            }
        }
        if end < blk.n_rows {
            stat.write_le(state_buf, L::ST_SLIR_ACC);
            wr_u32(state_buf, L::ST_SLIR_FLAG, flag);
            wr_u32(header, STAGE_ROW_CURSOR, end as u32);
            return Ok(());
        }
        let static_part = stat * eq_prefix_sum_f(r_r, blk.count);
        if flag != 0 {
            static_part.write_le(state_buf, L::ST_SLIR_ACC);
            wr_u32(state_buf, L::ST_SLIR_PHASE, 1);
            wr_u32(header, STAGE_ROW_CURSOR, 0);
            return Ok(());
        }
        static_part
    } else {
        if !units.more(L::METER.slir_tail) {
            return Ok(());
        }
        L::F::read_le(state_buf, L::ST_SLIR_ACC)
            ^ eval_index_bit_sum_f(r_r, blk.count, blk.idx_base, small, L::SCR_EQ_RHO_J)
    };

    let scale = L::F::read_le(state_buf, L::ST_SCALE_DATA) * eq_at_index_f(&r_i[cv..rv_s], blk.row_base >> cv);
    let target = L::F::read_le(state_buf, L::ST_W_DATA_ACC) ^ (scale * block_const);
    target.write_le(state_buf, L::ST_W_DATA_ACC);
    slir_advance::<L>(header, state_buf, b + 1, s.n_blocks, step_after_consts(vk));
    Ok(())
}

// Rotation classes reuse the old row table (or the final 512 slots in compact layouts). Offsets
// below are in field elements: `[0, n_refs)` holds the class's coefficient of each reference,
// then the per-class side-A contractions and strip sums, then the tables that carry over from
// class to class while `ST_SLIR_ROT_VALID` holds: the template table, the low word factors, the
// 64 rotation bilinears, a tag, and one slot per class position (a tag, its instance table and
// its window of strip sums).
const RUN_HIGH: usize = 128; // in small, after the two live bit tables
const RUN_TILE_BITS: usize = 4;
const RUN_LOW_CACHE: usize = RUN_HIGH + (1 << (COMPACT_VARS - RUN_TILE_BITS));
const RUN_A: usize = 128;
const RUN_STRIP: usize = RUN_A + 32;
const RUN_T: usize = RUN_STRIP + ROT_STRIPS;
const RUN_LO: usize = RUN_T + 32;
const RUN_ROT: usize = RUN_LO + 16;
const RUN_META: usize = RUN_ROT + 64;
const RUN_SLOT: usize = RUN_META + 1;
/// Blocks one rotation class contracts at most (slots for its strip windows); a class also stops
/// growing where its price would pass a crank's budget.
const ROT_CLASS: usize = 4;
/// 16-word strips a class's references span at most: `(15 + 100 + 15) / 16`.
const ROT_STRIPS: usize = 8;
/// A slot: its tag, an instance table of up to 32 entries, a window of strip sums.
const SLOT_ENTRIES: usize = 1 + 32 + ROT_STRIPS;
const _: () = {
    assert!(RUN_SLOT + ROT_CLASS * SLOT_ENTRIES <= 512);
    assert!(RUN_STRIP + ROT_STRIPS <= RUN_T);
    assert!(MAX_BLOCK_REFS <= RUN_A);
    assert!((RUN_LOW_CACHE + (1 << RUN_TILE_BITS)) * EXT3_BYTES <= STAGE_SCRATCH_BYTES);
    assert!(RUN_LOW_CACHE * EXT5_BYTES <= STAGE_SCRATCH_BYTES_S128);
    assert!(WEIGHT_BUCKETS >= 512);
};

// A compact SLIR pass no longer owns either dense equality table. The high
// factors already cached for rotation runs and 16 low factors reproduce any
// public or unstrided word exactly with one extra field multiplication.
enum WordWeights<'a> {
    Dense(&'a [u8]),
    Factored(&'a [u8]),
}

impl WordWeights<'_> {
    #[inline(always)]
    fn at<F: SlabExt>(&self, word: usize) -> F {
        match self {
            Self::Dense(table) => F::read_le(table, word * F::BYTES),
            Self::Factored(small) => {
                let hi = RUN_HIGH + (word >> RUN_TILE_BITS);
                let lo = RUN_LOW_CACHE + (word & ((1 << RUN_TILE_BITS) - 1));
                F::read_le(small, hi * F::BYTES) * F::read_le(small, lo * F::BYTES)
            }
        }
    }
}

// One direct-mapped line per low byte. Tags are exact one-based word
// indices (zero denotes empty), so collisions can only cost another product.
#[inline(never)]
fn cached_word<F: SlabExt>(small: &[u8], tbl: &mut [u8], base: usize, word: usize) -> F {
    const _: () = assert!(256 * 32 <= SPARSE_WORD_ENTRIES * EXT3_BYTES);
    let line = base + (word & 255) * 32;
    let tag = word as u32 + 1;
    if rd_u32(tbl, line) == tag {
        return F::read_le(tbl, line + 8);
    }
    let v = WordWeights::Factored(small).at::<F>(word);
    wr_u32(tbl, line, tag);
    v.write_le(tbl, line + 8);
    v
}

/// Eligibility depends only on frozen, validated structure. All reference
/// codes name consecutive affine words. A 16-aligned stride preserves the
/// low four bits, and Id is rotation by zero. Cap group count to bound CU.
#[inline(never)]
fn rotation_run(block: &crate::slbc::BlockView<'_>) -> Option<(usize, usize)> {
    let refs = rotation_refs(block)?;
    rotation_template(block).then_some(refs)
}

/// The reference half of [`rotation_run`]: at most 32 instances and 100 consecutive affine
/// references at one 16-aligned stride; their first word and the stride.
#[inline(never)]
fn rotation_refs(block: &crate::slbc::BlockView<'_>) -> Option<(usize, usize)> {
    if block.count > 32 || block.n_refs == 0 || block.n_refs > 100 {
        return None;
    }
    let BlockRef::Affine { off, stride } = block.reference(0) else {
        return None;
    };
    if stride & 15 != 0 || stride == 0 {
        return None;
    }
    for i in 1..block.n_refs {
        if block.reference(i)
            != (BlockRef::Affine {
                off: off + i as u32,
                stride,
            })
        {
            return None;
        }
    }
    Some((off as usize, stride as usize))
}

/// The template half of [`rotation_run`], a function of [`crate::slbc::BlockView::template`]
/// and the row count: every term a rotation, at most 224 runs of equal rotations.
fn rotation_template(block: &crate::slbc::BlockView<'_>) -> bool {
    if block.n_rows > 32 || block.total_terms > 1088 {
        return false;
    }
    let mut groups = 0;
    for t in 0..block.n_rows {
        for side in 0..3 {
            let mut last = 64;
            for term in block.side_terms(t, side).chunks_exact(6) {
                if term[4] != 0 && term[4] != 5 {
                    return false;
                }
                let rot = term[5] & 63;
                if rot != last {
                    groups += 1;
                    last = rot;
                }
            }
        }
    }
    groups <= 224
}

/// All cyclic shifts at once. Even offsets have no carry. Odd offsets
/// read the old value and its successor, wrapping at the end of the word.
#[inline(never)]
fn rotation_kernel<F: SlabExt>(u: &[F], v: &[F], out: &mut [u8]) {
    let first = u[5] ^ v[5];
    (F::ONE ^ first).write_le(out, 0);
    first.write_le(out, F::BYTES);
    for k in (0..5).rev() {
        let n = 32 >> k;
        let carry = (u[k] * (F::ONE ^ v[k])).pre_mul();
        let cross = (u[k] ^ v[k]).pre_mul();
        let mut next = F::read_le(out, 0);
        for i in (0..n).rev() {
            let w = F::read_le(out, i * F::BYTES);
            let mix = F::pre_mul_apply(&cross, w);
            (w ^ mix).write_le(out, 2 * i * F::BYTES);
            (mix ^ F::pre_mul_apply(&carry, w ^ next)).write_le(out, (2 * i + 1) * F::BYTES);
            next = w;
        }
    }
}

/// A block of a rotation class: the block, its first reference word and its stride.
#[derive(Clone, Copy)]
struct RotMember<'a> {
    blk: crate::slbc::BlockView<'a>,
    off: usize,
    stride: usize,
}

/// `c` as a member of the class `lead` leads: the same template (rows, terms, so the same
/// rotation runs and the same coefficient of each reference) and rotation references whose
/// first word agrees with the leader's modulo 16, so code `c` of every member reads its words
/// through one low factor (`Dsig.Verifier.WordRowsShared.classAt_eq`).
fn joins_class<'a>(lead: &RotMember<'_>, c: &crate::slbc::BlockView<'a>) -> Option<RotMember<'a>> {
    let l = &lead.blk;
    if c.tpl_vars != l.tpl_vars
        || c.n_rows != l.n_rows
        || c.n_refs != l.n_refs
        || c.total_terms != l.total_terms
        || c.template() != l.template()
    {
        return None;
    }
    let (off, stride) = rotation_refs(c)?;
    ((off ^ lead.off) & 15 == 0).then_some(RotMember { blk: *c, off, stride })
}

/// 16-word strips a member of a class reads at instance zero, as many as each other.
#[inline(always)]
fn class_strips(m: &RotMember<'_>) -> usize {
    ((m.off & 15) + m.blk.n_refs + 15) >> 4
}

/// Byte offset of slot `pos`: tag `[tv, iv, stride, h_lo, n]` (`u32`), instance table, window.
#[inline(always)]
fn slot_at<F: SlabExt>(pos: usize) -> usize {
    (RUN_SLOT + pos * SLOT_ENTRIES) * F::BYTES
}

/// The window slot `pos` holds for member `m`: whether its instance table is `m`'s, and where its
/// strip sums start and how many it holds (none unless the stride is `m`'s too).
fn slot_window<F: SlabExt>(tbl: &[u8], pos: usize, m: &RotMember<'_>) -> (bool, usize, usize) {
    let at = slot_at::<F>(pos);
    let inst = rd_u32(tbl, at) as usize == m.blk.tpl_vars && rd_u32(tbl, at + 4) as usize == m.blk.inst_vars;
    if !inst || rd_u32(tbl, at + 8) as usize != m.stride {
        return (inst, 0, 0);
    }
    (true, rd_u32(tbl, at + 12) as usize, rd_u32(tbl, at + 16) as usize)
}

/// The products [`fill_slot`] takes for the member `m` at position `pos` of a class: none when the slot holds its strip sums.
fn slot_work<F: SlabExt>(tbl: &[u8], pos: usize, m: &RotMember<'_>) -> usize {
    let (inst, h_lo, n_old) = slot_window::<F>(tbl, pos, m);
    let h0 = m.off >> 4;
    let sums = (h0..h0 + class_strips(m)).filter(|h| !(h_lo..h_lo + n_old).contains(h)).count() * m.blk.count;
    sums + if inst { 0 } else { 1usize << m.blk.inst_vars }
}

/// The meter's price of contracting `class`, its members' strip sums in their slots and the rotation tables built.
fn class_price<L: TierLayout>(class: &[RotMember<'_>], tbl: &[u8]) -> u64 {
    let (m, blk) = (L::METER, &class[0].blk);
    let fill = rd_u32(tbl, RUN_META * L::F::BYTES) as usize != blk.tpl_vars;
    m.rot_term * blk.total_terms as u64
        + m.rot_ref * blk.n_refs as u64
        + m.rot_member * class.len() as u64
        + if fill { m.rot_fill } else { 0 }
}

/// `Σ_{k < count} I[k] · high((h + k · s16))`: one strip's instance sum, `I` the instance table at
/// byte `inst`, `high` the high word factors in `small`.
#[inline(never)]
fn strip_sum<F: SlabExt>(tbl: &[u8], small: &[u8], inst: usize, count: usize, h: usize, s16: usize) -> F {
    let mut acc = F::ZERO;
    for k in 0..count {
        let at = (RUN_HIGH + h + k * s16) * F::BYTES;
        acc ^= F::read_le(tbl, inst + k * F::BYTES) * F::read_le(small, at);
    }
    acc
}

/// The strip sums of the member `m` at position `pos` of a class: the instance sum of each 16-word strip its references span, but
/// for those the slot's window already holds from the class before.
#[inline(never)]
fn fill_slot<F: SlabExt>(tbl: &mut [u8], small: &[u8], pos: usize, m: &RotMember<'_>, r_i: &[F]) {
    let b = F::BYTES;
    let (tv, cv, n_strips) = (m.blk.tpl_vars, m.blk.tpl_vars + m.blk.inst_vars, class_strips(m));
    let at = slot_at::<F>(pos);
    let (inst_ok, h_lo, n_old) = slot_window::<F>(tbl, pos, m);
    let (inst, win) = (at + b, at + (1 + 32) * b);
    if !inst_ok {
        fill_eq_in_scratch(tbl, inst, &r_i[tv..cv]);
        wr_u32(tbl, at, tv as u32);
        wr_u32(tbl, at + 4, m.blk.inst_vars as u32);
    }
    let h0 = m.off >> 4;
    let mut sums = [F::ZERO; ROT_STRIPS];
    for (j, sum) in sums.iter_mut().enumerate().take(n_strips) {
        let h = h0 + j;
        *sum = if (h_lo..h_lo + n_old).contains(&h) {
            F::read_le(tbl, win + (h - h_lo) * b)
        } else {
            strip_sum::<F>(tbl, small, inst, m.blk.count, h, m.stride >> 4)
        };
    }
    for (j, sum) in sums.iter().enumerate().take(n_strips) {
        sum.write_le(tbl, win + j * b);
    }
    wr_u32(tbl, at + 8, m.stride as u32);
    wr_u32(tbl, at + 12, h0 as u32);
    wr_u32(tbl, at + 16, n_strips as u32);
}

/// One rotation class in closed form (`Dsig.Verifier.WordRowsShared.classAt_eq`): each member's
/// strip sums ([`fill_slot`]) scaled by the member's sub-cube selector and added up across the
/// class; each reference's coefficient the summed strip times its low factor; then one pass over
/// the shared template. Returns the sum of the members' weights, sub-cube selectors included.
#[inline(never)]
fn contract_class<L: TierLayout>(
    class: &[RotMember<'_>],
    tbl: &mut [u8],
    state_buf: &[u8],
    r_i: &[L::F],
    gamma: L::F,
) -> L::F {
    let b = L::F::BYTES;
    let lead = &class[0];
    let tv = lead.blk.tpl_vars;
    if rd_u32(tbl, RUN_META * b) as usize != tv {
        fill_eq_in_scratch(tbl, RUN_T * b, &r_i[..tv]);
        wr_u32(tbl, RUN_META * b, tv as u32);
    }
    let n_strips = class_strips(lead);
    let scale_data = L::F::read_le(state_buf, L::ST_SCALE_DATA);
    let mut hat = [L::F::ZERO; ROT_STRIPS];
    for (pos, m) in class.iter().enumerate() {
        let win = slot_at::<L::F>(pos) + (1 + 32) * b;
        let cv = tv + m.blk.inst_vars;
        let hi = (scale_data * eq_at_index_f(&r_i[cv..], m.blk.row_base >> cv)).pre_mul();
        for (j, acc) in hat.iter_mut().enumerate().take(n_strips) {
            *acc ^= L::F::pre_mul_apply(&hi, L::F::read_le(tbl, win + j * b));
        }
    }
    let mut code = 0usize;
    let mut low = lead.off & 15;
    for strip in hat.iter().take(n_strips) {
        let pre = strip.pre_mul();
        while low < 16 && code < lead.blk.n_refs {
            let lo = L::F::read_le(tbl, (RUN_LO + low) * b);
            L::F::pre_mul_apply(&pre, lo).write_le(tbl, code * b);
            code += 1;
            low += 1;
        }
        low = 0;
    }
    contract_run(&lead.blk, tbl, gamma)
}

/// The class `lead` (block `b`) leads: it, then the later blocks that join it and are not in
/// `done`, at most [`ROT_CLASS`] in all and only while `fits` accepts the class with the next one
/// (its contraction is one unit of work: a crank runs it whole); how many, their bits, and how many later
/// blocks it read.
fn gather_class<'a>(
    s: &crate::slbc::SlbcVk<'a>,
    b: usize,
    lead: RotMember<'a>,
    done: u64,
    fits: impl Fn(&[RotMember<'_>]) -> bool,
) -> ([RotMember<'a>; ROT_CLASS], usize, u64, usize) {
    let mut class = [lead; ROT_CLASS];
    let (mut n, mut bits, mut scanned) = (1usize, 1u64 << b, 0usize);
    for (i, c) in s.blocks_from(b + 1).enumerate() {
        if n == ROT_CLASS {
            break;
        }
        scanned += 1;
        let idx = b + 1 + i;
        if (done >> idx) & 1 != 0 {
            continue;
        }
        if let Some(m) = joins_class(&lead, &c) {
            class[n] = m;
            if !fits(&class[..n + 1]) {
                break;
            }
            n += 1;
            bits |= 1 << idx;
        }
    }
    (class, n, bits, scanned)
}

/// The blocks of the class block `b` would lead with nothing contracted yet (as a bit set), or
/// `None` when the rotation kernel does not take it.
#[cfg(test)]
pub(crate) fn rotation_class_bits(s: &crate::slbc::SlbcVk<'_>, b: usize) -> Option<u64> {
    let blk = s.block(b)?;
    let (off, stride) = rotation_run(&blk)?;
    Some(gather_class(s, b, RotMember { blk, off, stride }, 0, |_| true).2)
}

/// `STEP_SLIR_WEIGHTS` at a rotation block `b`: every block from `b` on not yet contracted leads
/// a rotation class (it and up to [`ROT_CLASS`]` - 1` later blocks that join it), contracted
/// whole into `ST_W_DATA_ACC`; its members are marked in `ST_SLIR_DONE` and skipped when the
/// cursor reaches them. The kernel and the low factors are built when the sub-step finds the
/// rotation tables stale. They are a unit of work, as are the strip sums of each member and the
/// contraction of a class; the tables carry a class over from one crank to the next. A counted
/// crank goes on while its budget allows, a fixed one does the tables, a class's strip sums, or its
/// contraction. Returns `false`, having written nothing, when block `b` is neither
/// contracted already nor a rotation block (the generic path takes it).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn crank_rotation_classes<L: TierLayout>(
    s: &crate::slbc::SlbcVk<'_>,
    b: usize,
    header: &mut [u8],
    state_buf: &mut [u8],
    small: &[u8],
    tbl: &mut [u8],
    r_i: &[L::F],
    rho_w: &[L::F],
    units: &mut Units,
) -> Result<bool, u32> {
    let mut done = rd_u64(state_buf, L::ST_SLIR_DONE);
    let mut valid = rd_u32(state_buf, L::ST_SLIR_ROT_VALID) != 0;
    let gamma = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
    let mut next = b;
    let mut first = true;
    'classes: loop {
        while next < s.n_blocks && (done >> next) & 1 != 0 {
            next += 1;
        }
        if next >= s.n_blocks {
            break;
        }
        let blk = s.block(next).ok_or(ERR_PROOF_FORMAT)?;
        let Some((off, stride)) = rotation_run(&blk) else {
            if next == b {
                return Ok(false);
            }
            break;
        };
        if !valid {
            let setup = if first { L::METER.rot_setup } else { 0 };
            if !units.more(setup + L::METER.rot_kernel) {
                break;
            }
            let mut r_j = [L::F::ZERO; 6];
            let mut rho_j = [L::F::ZERO; 6];
            for k in 0..6 {
                r_j[k] = L::F::read_le(state_buf, L::ST_R_J + k * L::F::BYTES);
                rho_j[k] = L::F::read_le(state_buf, L::ST_RHO_J + k * L::F::BYTES);
            }
            rotation_kernel(&r_j, &rho_j, &mut tbl[RUN_ROT * L::F::BYTES..]);
            fill_eq_in_scratch(tbl, RUN_LO * L::F::BYTES, &rho_w[..RUN_TILE_BITS]);
            wr_u32(tbl, RUN_META * L::F::BYTES, u32::MAX);
            for pos in 0..ROT_CLASS {
                wr_u32(tbl, slot_at::<L::F>(pos), u32::MAX);
            }
            wr_u32(state_buf, L::ST_SLIR_ROT_VALID, 1);
            (valid, first) = (true, false);
            if !units.counted() {
                return Ok(true);
            }
        }
        let fits = |c: &[RotMember<'_>]| class_price::<L>(c, tbl) <= L::METER.budget - L::METER.crank;
        let (class, n, bits, scanned) = gather_class(s, next, RotMember { blk, off, stride }, done, fits);
        let class = &class[..n];
        // What this sub-step has not yet paid for: its start, and finding the class.
        let mut start = L::METER.rot_scan * scanned as u64 + if first { L::METER.rot_setup } else { 0 };
        let mut filled = false;
        for (pos, m) in class.iter().enumerate() {
            let work = slot_work::<L::F>(tbl, pos, m);
            if work != 0 {
                if !units.more(start + L::METER.rot_strip * work as u64) {
                    break 'classes;
                }
                fill_slot(tbl, small, pos, m, r_i);
                (start, filled) = (0, true);
            }
        }
        if filled && !units.counted() {
            return Ok(true);
        }
        if !units.more(start + class_price::<L>(class, tbl)) {
            break;
        }
        let w = contract_class::<L>(class, tbl, state_buf, r_i, gamma);
        (L::F::read_le(state_buf, L::ST_W_DATA_ACC) ^ w).write_le(state_buf, L::ST_W_DATA_ACC);
        done |= bits;
        state_buf[L::ST_SLIR_DONE..L::ST_SLIR_DONE + 8].copy_from_slice(&done.to_le_bytes());
        next += 1;
        first = false;
        if !units.counted() {
            break;
        }
    }
    while next < s.n_blocks && (done >> next) & 1 != 0 {
        next += 1;
    }
    slir_advance::<L>(header, state_buf, next, s.n_blocks, STEP_INNER_FINAL);
    Ok(true)
}

/// Contract each run of equal rotations once. The instance dot, shift
/// kernel and bit-selector factors are independent of side and row.
#[inline(never)]
fn rotated_side<F: SlabExt>(mut terms: &[u8], tbl: &[u8]) -> F {
    let mut inner = F::ZERO;
    while !terms.is_empty() {
        let rot = terms[5] & 63;
        let mut group = F::ZERO;
        loop {
            group ^= F::read_le(tbl, rd_u32(terms, 0) as usize * F::BYTES);
            terms = &terms[6..];
            if terms.is_empty() || terms[5] & 63 != rot {
                break;
            }
        }
        inner ^= group * F::read_le(tbl, (RUN_ROT + rot as usize) * F::BYTES);
    }
    inner
}

/// The same chi operand occurs across adjacent rows (B_i = A_{i+1},
/// C_i = output + A_{i-1}). Compare the entire frozen linear stream
/// before reusing the contraction. Row cuts and wraps use the generic path.
#[inline(never)]
fn contract_run<F: SlabExt>(block: &crate::slbc::BlockView<'_>, tbl: &mut [u8], gamma: F) -> F {
    for t in 0..block.n_rows {
        rotated_side::<F>(block.side_terms(t, 0), tbl).write_le(tbl, (RUN_A + t) * F::BYTES);
    }
    let a = |t| F::read_le(tbl, (RUN_A + t) * F::BYTES);
    let mut sums = [F::ZERO; 3];
    for t in 0..block.n_rows {
        let b = block.side_terms(t, 1);
        let b = if t + 1 < block.n_rows && b == block.side_terms(t + 1, 0) {
            a(t + 1)
        } else {
            rotated_side(b, tbl)
        };
        let c = block.side_terms(t, 2);
        let c = if t != 0 && c.len() >= 6 && c[4] == 0 && &c[6..] == block.side_terms(t - 1, 0) {
            a(t - 1) ^ F::read_le(tbl, rd_u32(c, 0) as usize * F::BYTES) * F::read_le(tbl, RUN_ROT * F::BYTES)
        } else {
            rotated_side(c, tbl)
        };
        let et = F::read_le(tbl, (RUN_T + t) * F::BYTES).pre_mul();
        for (s, x) in sums.iter_mut().zip([a(t), b, c]) {
            *s ^= F::pre_mul_apply(&et, x);
        }
    }
    sums[0] ^ gamma * (sums[1] ^ gamma * sums[2])
}

#[inline(never)]
fn crank_slir_weights<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    units: &mut Units,
) -> Result<(), u32> {
    let s = vk.slbc.as_ref().ok_or(ERR_PROOF_FORMAT)?;
    let rv_s = vk.row_vars();
    let wv_s = vk.wprg.word_vars_for_tier(L::TIER);
    let t_cur = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    // The compact upload can cover the old eq(row), eq(word) and the front
    // of the folded buckets. Restrict all SLIR writes to the live suffix.
    let compact = header[STAGE_LAYOUT] != 0;
    let tbl = if compact {
        let end = tbl.len();
        &mut tbl[end - SLIR_COMPACT_BYTES..end]
    } else {
        tbl
    };
    let b = rd_u32(state_buf, L::ST_SLIR_BLK) as usize;
    let blk = s.block(b).ok_or(ERR_PROOF_FORMAT)?;
    if blk.n_refs > MAX_BLOCK_REFS {
        return Err(ERR_PROOF_FORMAT);
    }
    let r_i = load_r_i::<L>(state_buf, rv_s);
    let mut rho_w = [L::F::ZERO; MAX_WORD_VARS_TOTAL];
    for (k, slot) in rho_w.iter_mut().enumerate().take(wv_s) {
        *slot = L::F::read_le(state_buf, L::word_at(k));
    }
    let rho_w = &rho_w[..wv_s];
    let tv = blk.tpl_vars;
    let coeff_at = |code: usize| TBL_EQ_R_I + code * L::F::BYTES;

    let phase = rd_u32(state_buf, L::ST_SLIR_PHASE);
    if phase == 0 {
        // Reading a block for rotations costs a pass over its terms: skip it when even the
        // cheaper of its two forms does not fit.
        if t_cur == 0 && units.counted() {
            let row = L::METER.slir_setup + L::METER.slir_unit * blk.row_work(0).1 as u64;
            let class = L::METER.rot_setup + L::METER.rot_term * blk.total_terms as u64;
            if !units.affords(row.min(class)) {
                return Ok(());
            }
        }
        if t_cur == 0
            && wv_s <= COMPACT_VARS
            && vk.wprg.needs_scratch_tail()
            && crank_rotation_classes::<L>(s, b, header, state_buf, small, tbl, &r_i[..rv_s], rho_w, units)?
        {
            return Ok(());
        }
        let gamma = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
        let g2 = gamma * gamma;
        let mut r_j = [L::F::ZERO; 6];
        let mut rho_j = [L::F::ZERO; 6];
        for k in 0..6 {
            r_j[k] = L::F::read_le(state_buf, L::ST_R_J + k * L::F::BYTES);
            rho_j[k] = L::F::read_le(state_buf, L::ST_RHO_J + k * L::F::BYTES);
        }
        let Some((end, _)) = slir_run::<L>(&blk, t_cur, 1, units) else {
            return Ok(());
        };
        if t_cur == 0 {
            tbl[coeff_at(0)..coeff_at(blk.n_refs)].fill(0);
            L::F::ZERO.write_le(state_buf, L::ST_SLIR_ACC);
            // The closing DP of this block writes over the rotation tables.
            wr_u32(state_buf, L::ST_SLIR_ROT_VALID, 0);
        }
        let mut cache = SmallShiftCache::<L::F>::new();
        for t in t_cur..end {
            let et = eq_at_index_f(&r_i[..tv], t);
            let coeffs = [et, et * gamma, et * g2];
            for side in 0..3 {
                for term in blk.side_terms(t, side).chunks_exact(6) {
                    let code = u32::from_le_bytes([term[0], term[1], term[2], term[3]]) as usize;
                    if blk.reference(code) == BlockRef::Index {
                        continue;
                    }
                    let op = LeanShiftOp::decode(term[4], term[5]).ok_or(ERR_PROOF_FORMAT)?;
                    let v = coeffs[side] * cache.get::<L>(op, &r_j, &rho_j, small);
                    let cur = L::F::read_le(tbl, coeff_at(code));
                    (cur ^ v).write_le(tbl, coeff_at(code));
                }
            }
        }
        if end < blk.n_rows {
            wr_u32(header, STAGE_ROW_CURSOR, end as u32);
        } else {
            wr_u32(header, STAGE_ROW_CURSOR, 0);
            wr_u32(state_buf, L::ST_SLIR_PHASE, 1);
        }
        return Ok(());
    }

    slir_weights_tail::<L>(
        vk, s, &blk, b, header, state_buf, small, tbl, &r_i[..rv_s], rho_w, compact, units,
    )
}

#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn slir_weights_tail<L: TierLayout>(
    vk: &VkView<'_>,
    s: &crate::slbc::SlbcVk<'_>,
    blk: &crate::slbc::BlockView<'_>,
    b: usize,
    header: &mut [u8],
    state_buf: &mut [u8],
    small: &[u8],
    tbl: &mut [u8],
    r_i: &[L::F],
    rho_w: &[L::F],
    compact: bool,
    units: &mut Units,
) -> Result<(), u32> {
    if !units.more(L::METER.slir_tail) {
        return Ok(());
    }
    let rv_s = r_i.len();
    let wv_s = rho_w.len();
    let (tv, cv) = (blk.tpl_vars, blk.tpl_vars + blk.inst_vars);
    let r_r = &r_i[tv..cv];
    let coeff_at = |code: usize| TBL_EQ_R_I + code * L::F::BYTES;
    let ws_dp = ws_dp_off::<L::F>();
    let count = blk.count;
    let unstrided = |stride: u32| stride == 0 || count == 1;
    let mut lead = None;
    for code in 0..blk.n_refs {
        if let BlockRef::Affine { stride, .. } = blk.reference(code)
            && !L::F::read_le(tbl, coeff_at(code)).is_zero()
        {
            lead = Some(stride);
            break;
        }
    }
    let part = if lead.is_none() {
        L::F::ZERO
    } else if lead.is_some_and(unstrided) {
        let mut g = L::F::ZERO;
        let mut taken = 0usize;
        for code in 0..blk.n_refs {
            if taken == SLIR_FLAT_REFS_PER_STEP {
                break;
            }
            let BlockRef::Affine { off, stride } = blk.reference(code) else {
                continue;
            };
            let c = L::F::read_le(tbl, coeff_at(code));
            if !unstrided(stride) || c.is_zero() {
                continue;
            }
            let words = if compact || factored_word_table::<L>(vk) {
                WordWeights::Factored(small)
            } else {
                WordWeights::Dense(&tbl[tbl_eq_rho_w::<L::F>(vk)..])
            };
            g ^= c * words.at::<L::F>(off as usize);
            L::F::ZERO.write_le(tbl, coeff_at(code));
            taken += 1;
        }
        g * eq_prefix_sum_f(r_r, count)
    } else {
        let lead_stride = lead.ok_or(ERR_PROOF_FORMAT)?;
        let tz = lead_stride.trailing_zeros() as usize;
        let s_odd = (lead_stride >> tz) as usize;
        if s_odd > MAX_ODD_STRIDE || tz > wv_s {
            return Err(ERR_PROOF_FORMAT);
        }
        let mut base_hi = usize::MAX;
        for code in 0..blk.n_refs {
            if let BlockRef::Affine { off, stride } = blk.reference(code)
                && stride == lead_stride
                && !L::F::read_le(tbl, coeff_at(code)).is_zero()
            {
                base_hi = base_hi.min((off as usize) >> tz);
            }
        }
        tbl[ws_dp..ws_dp + (CLUSTER_SPAN + 1) * L::F::BYTES].fill(0);
        let mut lo_eq = [L::F::ZERO; 16];
        if (1..=4).contains(&tz) {
            fill_eq_table_f(&rho_w[..tz], &mut lo_eq[..1 << tz]);
        }
        let mut d_len = 1usize;
        for code in 0..blk.n_refs {
            let BlockRef::Affine { off, stride } = blk.reference(code) else {
                continue;
            };
            let c = L::F::read_le(tbl, coeff_at(code));
            let d = ((off as usize) >> tz).wrapping_sub(base_hi);
            if stride != lead_stride || c.is_zero() || d > CLUSTER_SPAN {
                continue;
            }
            let lo_mask = (1usize << tz) - 1;
            let w = if tz == 0 {
                c
            } else if tz <= 4 {
                c * lo_eq[off as usize & lo_mask]
            } else {
                c * eq_at_index_f(&rho_w[..tz], off as usize & lo_mask)
            };
            let at = ws_dp + d * L::F::BYTES;
            (L::F::read_le(tbl, at) ^ w).write_le(tbl, at);
            L::F::ZERO.write_le(tbl, coeff_at(code));
            d_len = d_len.max(d + 1);
        }
        affine_cluster_sum_f(tbl, ws_dp, r_r, count, &rho_w[tz..], base_hi, s_odd, d_len).ok_or(ERR_PROOF_FORMAT)?
    };
    let total = L::F::read_le(state_buf, L::ST_SLIR_ACC) ^ part;
    // The DP consumes references by clearing coefficients. Advance now
    // when the last cluster was consumed, without an empty crank.
    if (0..blk.n_refs).all(|code| L::F::read_le(tbl, coeff_at(code)).is_zero()) {
        let scale = L::F::read_le(state_buf, L::ST_SCALE_DATA) * eq_at_index_f(&r_i[cv..rv_s], blk.row_base >> cv);
        let w = L::F::read_le(state_buf, L::ST_W_DATA_ACC) ^ (scale * total);
        w.write_le(state_buf, L::ST_W_DATA_ACC);
        slir_advance::<L>(header, state_buf, b + 1, s.n_blocks, STEP_INNER_FINAL);
    } else {
        total.write_le(state_buf, L::ST_SLIR_ACC);
    }
    Ok(())
}

/// Outlined batched Public I/O weight evaluation to keep `crank_inner_final` SBF stack frame `< 2 KiB`.
#[inline(never)]
fn eval_pub_weights<L: TierLayout>(
    state_buf: &[u8],
    proof: &[u8],
    words: WordWeights<'_>,
    batch_count: usize,
    rho_j: &[L::F; 6],
    rho_batch: &[L::F],
) -> Result<L::F, u32> {
    let beta_pub = L::F::read_le(state_buf, L::ST_BETA_PUB);
    let eta_pub = L::F::read_le(state_buf, L::ST_ETA_PUB);
    let eta_batch = L::F::read_le(state_buf, L::ST_ETA_BATCH);
    let mut tau_j_pub = [L::F::ZERO; 6];
    for k in 0..6 {
        tau_j_pub[k] = L::F::read_le(state_buf, L::ST_TAU_J_PUB + k * L::F::BYTES);
    }
    let (_, pub_blocks) = parse_batched_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    debug_assert_eq!(batch_count, 1 << rho_batch.len());
    let pub_w_acc = public_weights(pub_blocks, rho_batch, eta_pub, eta_batch, words);
    Ok(beta_pub * eq_eval_f(&tau_j_pub, rho_j) * pub_w_acc)
}

#[inline(never)]
fn crank_inner_final<L: TierLayout>(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let wv_s = vk.wprg.word_vars_for_tier(L::TIER);
    let rv_s = vk.row_vars();
    let log_b = stage_log_b(stage)?;
    let batch_count = 1usize << log_b;
    let wv_total = wv_s + log_b;
    let rv_total = rv_s + log_b;
    let (header, state_buf, scratch, proof, tail) = split_stage::<L>(stage, proof_len);
    let (small, tbl) = split_tables::<L>(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w::<L::F>(vk);

    let gamma_word = L::F::read_le(state_buf, L::ST_GAMMA_WORD);
    let g2 = gamma_word * gamma_word;
    let w_data_single = L::F::read_le(state_buf, L::ST_W_DATA_ACC);
    let r_rb = L::F::read_le(state_buf, L::ST_R_RB);
    let rho_b = L::F::read_le(state_buf, L::ST_RHO_B);
    let seg_val = L::F::read_le(state_buf, L::ST_SEG_VAL);
    let inner_claim = L::F::read_le(state_buf, L::ST_INNER_CLAIM);

    let mut r_j = [L::F::ZERO; 6];
    let mut rho_j = [L::F::ZERO; 6];
    let mut r_rows = [L::F::ZERO; MAX_ROW_VARS_TOTAL];
    let mut rho_w_full = [L::F::ZERO; MAX_WORD_VARS_TOTAL];
    for k in 0..6 {
        r_j[k] = L::F::read_le(state_buf, L::ST_R_J + k * L::F::BYTES);
        rho_j[k] = L::F::read_le(state_buf, L::ST_RHO_J + k * L::F::BYTES);
    }
    for k in 0..rv_s {
        r_rows[k] = L::F::read_le(state_buf, L::row_at(k));
    }
    for k in 0..log_b {
        r_rows[rv_s + k] = L::F::read_le(state_buf, L::ST_R_B + k * L::F::BYTES);
    }
    for k in 0..wv_total {
        rho_w_full[k] = L::F::read_le(state_buf, L::word_at(k));
    }
    let r_b = &r_rows[rv_s..rv_total];
    let rho_batch = &rho_w_full[wv_s..wv_total];

    let w_data_total = eq_eval_f(r_b, rho_batch) * w_data_single;

    let sub_total = wv_total - 2;
    let mv = rv_total.min(sub_total);
    let j_inner = eq_eval_f(&r_j, &rho_j);
    let i_inner = eq_eval_f(&r_rows[..mv], &rho_w_full[..mv]);
    let mut pad_i = L::F::ONE;
    for k in mv..rv_total {
        pad_i *= L::F::ONE ^ r_rows[k];
    }
    let mut pad_w = L::F::ONE;
    for k in mv..sub_total {
        pad_w *= L::F::ONE ^ rho_w_full[k];
    }
    let mut eq_quad = [L::F::ZERO; 4];
    fill_eq_table_f(&rho_w_full[sub_total..wv_total], &mut eq_quad);
    let quad_factor = eq_quad[0] ^ (gamma_word * eq_quad[1]) ^ (g2 * eq_quad[2]);
    let w_blind = r_rb * pad_i * pad_w * j_inner * i_inner * quad_factor;

    let mut w_shout = L::F::ZERO;
    if vk.shout.enabled() {
        w_shout = eval_shout_weights::<L>(vk, state_buf, small, tbl, rho_w_off, log_b, &rho_j, rho_batch);
    }

    let words = if header[STAGE_LAYOUT] != 0 && vk.n_blocks() > 0 || factored_word_table::<L>(vk) {
        WordWeights::Factored(small)
    } else {
        WordWeights::Dense(&tbl[rho_w_off..])
    };
    let w_pub = eval_pub_weights::<L>(state_buf, proof, words, batch_count, &rho_j, rho_batch)?;

    let w_total = ((L::F::ONE ^ rho_b) * (w_data_total ^ w_shout ^ w_pub)) ^ (rho_b * w_blind);
    let mask_term = L::F::read_le(state_buf, L::ST_ZK_LAMBDA) * L::F::read_le(state_buf, L::ST_ZK_G_EVAL);
    if inner_claim != (w_total * seg_val) ^ mask_term {
        return Err(ERR_INNER_SUMCHECK);
    }

    header[STAGE_CRANK_STEP] = STEP_RING_SWITCH;
    Ok(())
}

/// Outlined ShoutRead weight evaluation to keep `crank_inner_final` SBF stack frame `< 2 KiB` even for `Ext5`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_shout_weights<L: TierLayout>(
    vk: &VkView<'_>,
    state_buf: &[u8],
    small: &mut [u8],
    tbl: &mut [u8],
    rho_w_off: usize,
    log_b: usize,
    rho_j: &[L::F; 6],
    rho_batch: &[L::F],
) -> L::F {
    let beta_sv = L::F::read_le(state_buf, L::ST_BETA_SV);
    let beta_sa = L::F::read_le(state_buf, L::ST_BETA_SA);
    let beta_shi = L::F::read_le(state_buf, L::ST_BETA_SHI);
    let rvars_s = vk.shout.read_vars();
    let rvars_total = rvars_s + log_b;
    let depth = vk.shout.gkr_depth();

    let mut tau_j_shout = [L::F::ZERO; 6];
    let mut tau_k_shout = [L::F::ZERO; MAX_SHOUT_RVARS_TOTAL];
    let mut r_gkr_k = [L::F::ZERO; MAX_SHOUT_RVARS_TOTAL];
    let mut r_gkr_b = [L::F::ZERO; 3];
    for k in 0..6 {
        tau_j_shout[k] = L::F::read_le(state_buf, L::ST_TAU_J_SHOUT + k * L::F::BYTES);
    }
    for k in 0..rvars_total {
        tau_k_shout[k] = L::F::read_le(state_buf, L::ST_TAU_K_SHOUT + k * L::F::BYTES);
        r_gkr_k[k] = L::F::read_le(state_buf, L::ST_R_GKR_K + k * L::F::BYTES);
    }
    for k in 0..depth {
        r_gkr_b[k] = L::F::read_le(state_buf, L::ST_R_GKR_B + k * L::F::BYTES);
    }
    // log_table is a power of two. The address bits are exactly
    // the low cube times a zero selector on the remaining bits.
    let lo = eq_eval_f(&tau_j_shout[..depth], &rho_j[..depth]);
    let rho_zero = eq_at_index_f(&rho_j[depth..], 0);
    let tau_zero = eq_at_index_f(&tau_j_shout[depth..], 0);
    let eq_js_rho = lo * eq_eval_f(&tau_j_shout[depth..], &rho_j[depth..]);
    let hi_bit_dot = eq_js_rho ^ lo * tau_zero * rho_zero;
    let lo_bit_dot = eq_eval_f(&r_gkr_b[..depth], &rho_j[..depth]) * rho_zero;

    fill_eq_in_scratch(small, L::SCR_EQ_R_J, &tau_k_shout[..rvars_s]);
    fill_eq_in_scratch(tbl, TBL_EQ_R_I, &r_gkr_k[..rvars_s]);

    let mut sv_acc = L::F::ZERO;
    let mut sa_acc = L::F::ZERO;
    let mut shi_acc = L::F::ZERO;
    for k in 0..vk.shout.num_reads {
        let (aw, vw) = vk.shout.read_pair(k);
        let ek_tau = L::F::read_le(small, L::SCR_EQ_R_J + k * L::F::BYTES);
        let ek_gkr = L::F::read_le(tbl, TBL_EQ_R_I + k * L::F::BYTES);
        let eq_vw = L::F::read_le(tbl, rho_w_off + vw * L::F::BYTES);
        let eq_aw = L::F::read_le(tbl, rho_w_off + aw * L::F::BYTES);
        sv_acc ^= ek_tau * eq_vw;
        sa_acc ^= ek_gkr * eq_aw;
        shi_acc ^= ek_tau * eq_aw;
    }
    let eq_tau_kb = eq_eval_f(&tau_k_shout[rvars_s..rvars_total], rho_batch);
    let eq_gkr_kb = eq_eval_f(&r_gkr_k[rvars_s..rvars_total], rho_batch);
    let sv = beta_sv * eq_js_rho * sv_acc ^ beta_shi * hi_bit_dot * shi_acc;
    let sa = beta_sa * lo_bit_dot * sa_acc;
    if log_b == 0 { sv ^ sa } else { sv * eq_tau_kb ^ sa * eq_gkr_kb }
}

#[inline(never)]
fn crank_ring_switch<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    _vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, _tail) = split_stage::<L>(stage, proof_len);
    let mut t = L::T::read_state(state_buf, L::ST_TRANSCRIPT);
    let seg_val = L::F::read_le(state_buf, L::ST_SEG_VAL);

    let mut s_dot = L::F::ZERO;
    let s_start = cur;
    for u in 0..64 {
        let su = read_proof_elem::<L::F>(proof, &mut cur)?;
        su.write_le(scratch, L::SCR_S_WORK + u * L::F::BYTES);
        s_dot ^= su * L::F::read_le(scratch, L::SCR_EQ_RHO_J + u * L::F::BYTES);
    }
    if s_dot != seg_val {
        return Err(ERR_RING_SWITCH);
    }
    t.absorb_bytes(h, TAG_RS_S, &proof[s_start..cur]);
    let alpha_rs = t.challenge_nonzero(h);
    let zk_mu = t.challenge_nonzero(h);

    // Both masks' evaluations join the opening's claim: `mu g_in(rho) + mu^2 g_out(r_outer)`.
    let target_rs = ring_switch_lhs_d4_in_scratch::<L>(scratch, alpha_rs)
        ^ (zk_mu * L::F::read_le(state_buf, L::ST_ZK_G_EVAL))
        ^ (zk_mu.square() * L::F::read_le(state_buf, L::ST_ZK_G_OUT));

    t.write_state(state_buf, L::ST_TRANSCRIPT);
    alpha_rs.write_le(state_buf, L::ST_ALPHA_RS);
    zk_mu.write_le(state_buf, L::ST_ZK_MU);
    target_rs.write_le(state_buf, L::ST_W_DATA_ACC);
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_BF_SUMCHECK;
    Ok(())
}

const S_WORK_Z0_SLOT: usize = 0;
const S_WORK_Z1_SLOT: usize = 16;
const S_WORK_WLO_SLOT: usize = 32;
const S_WORK_WHI_SLOT: usize = 36;
const S_WORK_AP_SLOT: usize = 40;
/// The mask block's two final weights, between `Standard128`'s mask call and its last call.
const S_WORK_MASK_SLOT: usize = 41;

// A 17th coordinate in each point goes beyond the two mask slots.
#[inline(always)]
fn z_slot(start: usize, k: usize) -> usize {
    if k < 16 { start + k } else { S_WORK_MASK_SLOT + 2 + start / 16 }
}
const _: () = assert!(MAX_WORD_VARS_TOTAL <= 16 && S_WORK_MASK_SLOT + 3 < 64);

#[inline(never)]
fn crank_bf_sumcheck<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars_for_tier(L::TIER) + log_b;
    let params = L::params(stage[STAGE_TIER], wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let total_folds = params.total_folds();
    let z_len = params.code_word_vars - 1;
    let r_cur = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, proof, _tail) = split_stage::<L>(stage, proof_len);

    let alpha_rs = L::F::read_le(state_buf, L::ST_ALPHA_RS);
    let mut r_fold = [L::F::ZERO; MAX_TOTAL_FOLDS];
    let mut z0 = [L::F::ZERO; MAX_WORD_VARS_TOTAL + 1];
    let mut w_lo = [L::F::ZERO; 4];
    let mut w_hi = [L::F::ZERO; 4];
    let mut ap = L::F::ONE;

    if r_cur == 0 {
        let mut cur = rd_u32(header, STAGE_PROOF_CURSOR) as usize;
        let mut t = L::T::read_state(state_buf, L::ST_TRANSCRIPT);
        let target_rs = L::F::read_le(state_buf, L::ST_W_DATA_ACC);
        let rho_b = L::F::read_le(state_buf, L::ST_RHO_B);
        for k in 0..wv_total {
            z0[k] = L::F::read_le(state_buf, L::word_at(k));
        }
        z0[wv_total] = rho_b;

        // The mask joins by the affine combiner: `m + (gamma + delta Y) omega`, so the claim gains
        // `gamma <omega, w> + delta <low(Y omega), w>`.
        let mask_claim = read_proof_elem::<L::F>(proof, &mut cur)?;
        let e_mask = read_proof_elem::<L::F>(proof, &mut cur)?;
        t.absorb_elems(h, TAG_BF_MASK, &[mask_claim, e_mask]);
        let gamma_bf = t.challenge_nonzero(h);
        let delta_bf = t.challenge(h);
        delta_bf.write_le(scratch, L::SCR_D_MASK);

        let mut bf_claim = target_rs ^ (gamma_bf * mask_claim) ^ (delta_bf * e_mask);
        scratch[L::SCR_ROOTS..L::SCR_ROOTS + L::DIGEST_BYTES]
            .copy_from_slice(&proof[12..12 + L::DIGEST_BYTES]);

        let mut tree_idx = 0usize;
        let mut next_commit_step = params.fold_schedule[0];
        // Each fold round is the affine fold's ([CWYZ26]): `(c0, c2)` of the round polynomial and
        // `(e0, e1)` of the term `low(Y p_o)`, then `(r, beta)`; the claim becomes
        // `q(r) + beta (e0 + r e1)`.
        for step in 0..total_folds {
            let c0 = read_proof_elem::<L::F>(proof, &mut cur)?;
            let c2 = read_proof_elem::<L::F>(proof, &mut cur)?;
            let e0 = read_proof_elem::<L::F>(proof, &mut cur)?;
            let e1 = read_proof_elem::<L::F>(proof, &mut cur)?;
            t.absorb_elems(h, TAG_BF_RD, &[c0, c2, e0, e1]);
            let r = t.challenge(h);
            let beta = t.challenge(h);
            bf_claim = quad_next_claim_f(bf_claim, c0, c2, r) ^ (beta * (e0 ^ (r * e1)));
            r_fold[step] = r;
            beta.write_le(scratch, L::fold_at(L::SCR_B_FOLD, step));

            if step + 1 == next_commit_step && tree_idx + 1 < params.num_trees {
                tree_idx += 1;
                let root_t = read_proof_bytes(proof, &mut cur, L::DIGEST_BYTES)?;
                t.absorb_bytes(h, TAG_BF_ROOT, root_t);
                let dst_off = L::root_at(tree_idx);
                scratch[dst_off..dst_off + L::DIGEST_BYTES].copy_from_slice(root_t);
                next_commit_step += params.fold_schedule[tree_idx];
            }
        }

        let n_final = 1usize << params.final_vars;
        let fc_start = cur;
        for i in 0..=n_final {
            let c = read_proof_elem::<L::F>(proof, &mut cur)?;
            c.write_le(scratch, L::SCR_FINAL_COEFFS + i * L::F::BYTES);
        }
        t.absorb_bytes(h, TAG_BF_FINAL, &proof[fc_start..cur]);

        t.write_state(state_buf, L::ST_TRANSCRIPT);
        gamma_bf.write_le(state_buf, L::ST_GAMMA_BF);
        bf_claim.write_le(state_buf, L::ST_BF_CLAIM);
        for step in 0..total_folds {
            r_fold[step].write_le(scratch, L::fold_at(L::SCR_R_FOLD, step));
        }
        for k in 0..z_len {
            z0[k].frob16().write_le(scratch, L::SCR_S_WORK + z_slot(S_WORK_Z1_SLOT, k) * L::F::BYTES);
        }
        wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    } else {
        for step in 0..total_folds {
            r_fold[step] = L::F::read_le(scratch, L::fold_at(L::SCR_R_FOLD, step));
        }
        for k in 0..z_len {
            z0[k] = L::F::read_le(scratch, L::SCR_S_WORK + z_slot(S_WORK_Z0_SLOT, k) * L::F::BYTES);
        }
        for u in 0..4 {
            w_lo[u] = L::F::read_le(scratch, L::SCR_S_WORK + (S_WORK_WLO_SLOT + u) * L::F::BYTES);
            w_hi[u] = L::F::read_le(scratch, L::SCR_S_WORK + (S_WORK_WHI_SLOT + u) * L::F::BYTES);
        }
        ap = L::F::read_le(scratch, L::SCR_S_WORK + S_WORK_AP_SLOT * L::F::BYTES);
    }

    let r_end = if L::TIER == TIER_STANDARD128 {
        (r_cur + if params.code_word_vars > 16 { 4 } else { 8 }).min(16)
    } else {
        16
    };
    ring_switch_w_final_paired_chunk(
        alpha_rs,
        &r_fold[..total_folds],
        &mut z0[..z_len],
        params.final_vars,
        r_cur,
        r_end,
        &mut ap,
        &mut w_lo,
        &mut w_hi,
    );

    if r_end < 16 {
        for k in 0..z_len {
            z0[k].write_le(scratch, L::SCR_S_WORK + z_slot(S_WORK_Z0_SLOT, k) * L::F::BYTES);
        }
        for u in 0..4 {
            w_lo[u].write_le(scratch, L::SCR_S_WORK + (S_WORK_WLO_SLOT + u) * L::F::BYTES);
            w_hi[u].write_le(scratch, L::SCR_S_WORK + (S_WORK_WHI_SLOT + u) * L::F::BYTES);
        }
        ap.write_le(scratch, L::SCR_S_WORK + S_WORK_AP_SLOT * L::F::BYTES);
        wr_u32(header, STAGE_ROW_CURSOR, r_end as u32);
        return Ok(());
    }

    let a16 = alpha_rs * ap;
    let a32 = a16.square();
    let active_u = 1usize << (params.final_vars - 1);
    for i in 0..active_u {
        let v = w_lo[i] ^ (a32 * w_hi[i]);
        v.write_le(scratch, L::SCR_FINAL_TMP + i * L::F::BYTES);
    }
    a16.write_le(state_buf, L::ST_W_DATA_ACC);
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    header[STAGE_CRANK_STEP] = STEP_BF_WFINAL;
    Ok(())
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn ring_switch_w_final_paired_chunk<F: SlabExt>(
    alpha: F,
    r_fold: &[F],
    z_cur: &mut [F],
    final_vars: usize,
    r_start: usize,
    r_end: usize,
    ap: &mut F,
    w_lo: &mut [F; 4],
    w_hi: &mut [F; 4],
) {
    let tf = r_fold.len();
    let tail_vars = final_vars - 1;
    // For phi = Frobenius^32, product_t(a_t + phi(z_t)) =
    // phi(product_t(phi^-1(a_t) + z_t)). Challenges stay constant
    // throughout the chunk; only one product needs mapping per round.
    let mut one_plus_r = [F::ZERO; MAX_TOTAL_FOLDS];
    let mut inverse = [F::ZERO; MAX_TOTAL_FOLDS];
    for t in 0..tf {
        one_plus_r[t] = F::ONE ^ r_fold[t];
        inverse[t] = one_plus_r[t].inverse_frob32();
    }
    let pre_alpha = alpha.pre_mul();

    #[inline(always)]
    fn accum_tail<F: SlabExt>(prod: F, z_tail: &[F], tail_vars: usize, dst: &mut [F; 4]) {
        if tail_vars == 1 {
            let t1 = prod * z_tail[0];
            dst[0] ^= prod ^ t1;
            dst[1] ^= t1;
        } else {
            let p1 = prod * z_tail[0];
            let p0 = prod ^ p1;
            let q2 = p0 * z_tail[1];
            let q3 = p1 * z_tail[1];
            dst[0] ^= p0 ^ q2;
            dst[1] ^= p1 ^ q3;
            dst[2] ^= q2;
            dst[3] ^= q3;
        }
    }

    for r in r_start..r_end {
        let mut prod0 = one_plus_r[0] ^ z_cur[0];
        for t in 1..tf {
            prod0 *= one_plus_r[t] ^ z_cur[t];
        }
        if r != 0 {
            prod0 *= *ap;
        }
        accum_tail(prod0, &z_cur[tf..], tail_vars, w_lo);

        let mut prod2 = inverse[0] ^ z_cur[0];
        for t in 1..tf {
            prod2 *= inverse[t] ^ z_cur[t];
        }
        prod2 = prod2.frob32();
        if r != 0 {
            prod2 *= *ap;
        }
        let z2_tail = if tail_vars == 1 {
            [z_cur[tf].frob32(), F::ZERO]
        } else {
            [z_cur[tf].frob32(), z_cur[tf + 1].frob32()]
        };
        accum_tail(prod2, &z2_tail, tail_vars, w_hi);

        if r + 1 < 16 {
            *ap = F::pre_mul_apply(&pre_alpha, *ap);
            for zc in z_cur.iter_mut() {
                *zc = zc.square();
            }
        }
    }
}

/// Outlined HVZK mask weight evaluation (keeps `crank_bf_wfinal_and_pow`'s frame small on SBF):
/// the mask block's weight on the final polynomial's entries `n_final / 2` and `n_final / 2 + 1`.
/// The block sits at the bottom of the upper half, so every variable above its half-select bit
/// is zero but the top one. The half-select bit is variable `6 + MASK_LIMB_VARS`: where a fold
/// binds it, both halves weigh entry `n_final / 2`; where it is the final polynomial's first
/// variable (`Standard128` at `m = 12`), the second half weighs the entry beside it.
#[inline(never)]
fn eval_zk_mask_final<L: TierLayout>(
    state_buf: &[u8],
    r_fold: &[L::F],
    wv_total: usize,
    rv_s: usize,
    log_b: usize,
) -> [L::F; 2] {
    let inner_vars = 6 + wv_total + 1;
    let mut rho = [L::F::ZERO; MAX_INNER_VARS];
    for k in 0..6 {
        rho[k] = L::F::read_le(state_buf, L::ST_RHO_J + k * L::F::BYTES);
    }
    for k in 0..wv_total {
        rho[6 + k] = L::F::read_le(state_buf, L::word_at(k));
    }
    rho[6 + wv_total] = L::F::read_le(state_buf, L::ST_RHO_B);
    let outer_vars = 6 + rv_s + log_b + 1;
    let mut r_outer = [L::F::ZERO; MAX_OUTER_VARS];
    for k in 0..6 {
        r_outer[k] = L::F::read_le(state_buf, L::ST_R_J + k * L::F::BYTES);
    }
    for k in 0..rv_s {
        r_outer[6 + k] = L::F::read_le(state_buf, L::row_at(k));
    }
    for k in 0..log_b {
        r_outer[6 + rv_s + k] = L::F::read_le(state_buf, L::ST_R_B + k * L::F::BYTES);
    }
    r_outer[6 + rv_s + log_b] = L::F::read_le(state_buf, L::ST_R_RB);
    let low_vars = 6 + L::F::MASK_LIMB_VARS;
    let [w0, w1] = zk_mask_weights_f(
        &rho[..inner_vars],
        &r_outer[..outer_vars],
        L::F::read_le(state_buf, L::ST_ZK_MU),
        &r_fold[..low_vars],
    );
    match r_fold.get(low_vars) {
        Some(&half) => {
            let mut tail = L::F::ONE;
            for &r in &r_fold[low_vars + 1..] {
                tail *= L::F::ONE ^ r;
            }
            [tail * (w0 ^ (half * (w0 ^ w1))), L::F::ZERO]
        }
        None => [w0, w1],
    }
}

/// Outlined PoW verification and query sampling (keeps `crank_bf_wfinal_and_pow` stack `< 2 KiB`!).
#[inline(never)]
fn verify_pow_and_sample_queries<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    t: &mut L::T,
    params: &BaseFoldParams,
    proof: &[u8],
    cur: &mut usize,
    scratch: &mut [u8],
) -> Result<usize, u32> {
    let pow_nonce = read_proof_u64(proof, cur)?;
    if !t.check_pow(h, params.pow_bits, pow_nonce) {
        return Err(ERR_POW_FAILED);
    }
    let mut q_idx = [0u32; MAX_QUERIES_S128];
    let unique_q = t.sample_queries(h, params.stage0_leaves(), params.queries, &mut q_idx[..L::Q_CAP]);
    for (i, &q) in q_idx[..unique_q].iter().enumerate() {
        wr_u32(scratch, L::SCR_ACTIVE_IDX + 4 * i, q);
    }
    Ok(unique_q)
}

#[inline(never)]
fn crank_bf_wfinal_and_pow<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars_for_tier(L::TIER) + log_b;
    let params = L::params(stage[STAGE_TIER], wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let total_folds = params.total_folds();
    let n_final = 1usize << params.final_vars;
    let z_len = params.code_word_vars - 1;
    let r_cur = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, _tail) = split_stage::<L>(stage, proof_len);

    let alpha_rs = L::F::read_le(state_buf, L::ST_ALPHA_RS);
    let mut r_fold = [L::F::ZERO; MAX_TOTAL_FOLDS];
    for step in 0..total_folds {
        r_fold[step] = L::F::read_le(scratch, L::fold_at(L::SCR_R_FOLD, step));
    }
    let mut z1 = [L::F::ZERO; MAX_WORD_VARS_TOTAL + 1];
    for k in 0..z_len {
        z1[k] = L::F::read_le(scratch, L::SCR_S_WORK + z_slot(S_WORK_Z1_SLOT, k) * L::F::BYTES);
    }
    let mut w_lo = [L::F::ZERO; 4];
    let mut w_hi = [L::F::ZERO; 4];
    let mut ap = L::F::ONE;
    if r_cur != 0 {
        for u in 0..4 {
            w_lo[u] = L::F::read_le(scratch, L::SCR_S_WORK + (S_WORK_WLO_SLOT + u) * L::F::BYTES);
            w_hi[u] = L::F::read_le(scratch, L::SCR_S_WORK + (S_WORK_WHI_SLOT + u) * L::F::BYTES);
        }
        ap = L::F::read_le(scratch, L::SCR_S_WORK + S_WORK_AP_SLOT * L::F::BYTES);
    }

    // The row cursor counts the sixteen pair rounds; `Standard128`, whose field products cost
    // more than twice `Everyday80`'s, goes on to `16` (rounds done, the mask block's weights
    // next, in a call of their own) and `17` (weights stored, the dot check, grinding and
    // sampling next). Short Standard128 domains fit ten pairs then six; larger ones eight, then
    // four at a time.
    let split = L::TIER == TIER_STANDARD128 || params.code_word_vars > 16;
    let r_end = if r_cur >= 16 {
        16
    } else if L::TIER == TIER_STANDARD128 {
        if params.code_word_vars == 12 {
            if r_cur == 0 { 10 } else { (r_cur + 6).min(16) }
        } else if params.code_word_vars > 16 {
            (r_cur + 4).min(16)
        } else if r_cur == 0 { 8 } else { (r_cur + 4).min(16) }
    } else if params.code_word_vars > 16 {
        (r_cur + 8).min(16)
    } else {
        16
    };
    if r_cur < 16 {
        ring_switch_w_final_paired_chunk(
            alpha_rs,
            &r_fold[..total_folds],
            &mut z1[..z_len],
            params.final_vars,
            r_cur,
            r_end,
            &mut ap,
            &mut w_lo,
            &mut w_hi,
        );
    }

    if r_end < 16 || (split && r_cur < 16) {
        for k in 0..z_len {
            z1[k].write_le(scratch, L::SCR_S_WORK + z_slot(S_WORK_Z1_SLOT, k) * L::F::BYTES);
        }
        for u in 0..4 {
            w_lo[u].write_le(scratch, L::SCR_S_WORK + (S_WORK_WLO_SLOT + u) * L::F::BYTES);
            w_hi[u].write_le(scratch, L::SCR_S_WORK + (S_WORK_WHI_SLOT + u) * L::F::BYTES);
        }
        ap.write_le(scratch, L::SCR_S_WORK + S_WORK_AP_SLOT * L::F::BYTES);
        wr_u32(header, STAGE_ROW_CURSOR, r_end as u32);
        return Ok(());
    }

    let mut t = L::T::read_state(state_buf, L::ST_TRANSCRIPT);
    let a16 = L::F::read_le(state_buf, L::ST_W_DATA_ACC);
    let bf_claim = L::F::read_le(state_buf, L::ST_BF_CLAIM);
    let mut final_hyp = [L::F::ZERO; MAX_FINAL_COEFFS];
    for i in 0..n_final {
        final_hyp[i] = L::F::read_le(scratch, L::SCR_FINAL_COEFFS + i * L::F::BYTES);
    }
    let a32 = a16.square();
    let s_hi = a32 * a16;
    // The upper half of the domain holds the mask block alone: its weight is on the half's first
    // entry, and on the next one where the block's half-select bit is not folded.
    xor_transform_f(&mut final_hyp[..n_final]);
    let active_u = n_final / 2;
    let mask_at = L::SCR_S_WORK + S_WORK_MASK_SLOT * L::F::BYTES;
    let mask_w = if split && r_cur == 16 {
        let w = eval_zk_mask_final::<L>(state_buf, &r_fold[..total_folds], wv_total, vk.row_vars(), log_b);
        w[0].write_le(scratch, mask_at);
        w[1].write_le(scratch, mask_at + L::F::BYTES);
        wr_u32(header, STAGE_ROW_CURSOR, 17);
        return Ok(());
    } else if split {
        [L::F::read_le(scratch, mask_at), L::F::read_le(scratch, mask_at + L::F::BYTES)]
    } else {
        eval_zk_mask_final::<L>(state_buf, &r_fold[..total_folds], wv_total, vk.row_vars(), log_b)
    };
    let mut dot_val = (mask_w[0] * final_hyp[active_u]) ^ (mask_w[1] * final_hyp[active_u + 1]);
    for i in 0..active_u {
        let w = L::F::read_le(scratch, L::SCR_FINAL_TMP + i * L::F::BYTES)
            ^ (a16 * w_lo[i]) ^ (s_hi * w_hi[i]);
        dot_val ^= w * final_hyp[i];
    }
    if dot_val != bf_claim {
        return Err(ERR_BASEFOLD_SUMCHECK);
    }

    let unique_q = verify_pow_and_sample_queries::<L, H>(h, &mut t, &params, proof, &mut cur, scratch)?;

    t.write_state(state_buf, L::ST_TRANSCRIPT);
    wr_u16(header, STAGE_ACTIVE_COUNT, unique_q as u16);
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    header[STAGE_TREE_CURSOR] = 0;
    header[STAGE_MERKLE_LVL] = 0;
    wr_u16(header, STAGE_MERKLE_COUNT, 0);
    header[STAGE_CRANK_STEP] = STEP_TREE0_LEAVES;
    Ok(())
}

#[inline(never)]
fn crank_tree0_leaves<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars_for_tier(L::TIER) + log_b;
    let params = L::params(stage[STAGE_TIER], wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let start = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, _tail) = split_stage::<L>(stage, proof_len);

    let gamma = L::F::read_le(state_buf, L::ST_GAMMA_BF);
    let delta = L::F::read_le(scratch, L::SCR_D_MASK);
    let r0 = L::F::read_le(scratch, L::SCR_R_FOLD);
    let beta0 = L::F::read_le(scratch, L::SCR_B_FOLD);

    let leaf0_bytes: usize = 16 + 2 * L::F::BYTES + L::SALT_BYTES;
    let end = start.saturating_add(L::LEAF0_CHUNK).min(count);
    let chunk_bytes = (end - start).checked_mul(leaf0_bytes).ok_or(ERR_PROOF_FORMAT)?;
    let leaves_end = cur.checked_add(chunk_bytes).ok_or(ERR_PROOF_FORMAT)?;
    if leaves_end > proof.len() {
        return Err(ERR_PROOF_FORMAT);
    }

    for i in start..end {
        let q = rd_u32(scratch, L::SCR_ACTIVE_IDX + 4 * i) as usize;
        let base = cur + (i - start) * leaf0_bytes;
        let m0 = GF2_64(rd_u64(proof, base));
        let m1 = GF2_64(rd_u64(proof, base + 8));
        let w0 = L::F::read_le(proof, base + 16);
        let w1 = L::F::read_le(proof, base + 16 + L::F::BYTES);
        let salt = &proof[base + 16 + 2 * L::F::BYTES..base + leaf0_bytes];

        wr_u32(scratch, L::SCR_MERKLE_IDX + 4 * i, q as u32);
        let h_off = L::SCR_MERKLE_HASH + i * L::DIGEST_BYTES;
        L::hash_leaf0(h, m0, m1, w0, w1, salt, &mut scratch[h_off..h_off + L::DIGEST_BYTES]);

        let tw = dom_twiddle(params.d0(), 0, q);
        let y = dom_point(params.d0(), 1, q);
        let [lo, hi] = mask_join(gamma, delta, [m0, m1], [w0, w1], tw);
        let folded = affine_fold_pair::<L::F>(r0, beta0, lo, hi, tw, y);
        folded.write_le(scratch, L::SCR_ACTIVE_VAL + i * L::F::BYTES);
    }
    cur = leaves_end;

    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    if end >= count {
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = STEP_TREE0_MERKLE;
        if merkle_chunked::<L>(&params)
            && full_climb_fits::<L>(count, params.d0() - 1, end - start, true)
        {
            return crank_tree0_merkle::<L, H>(h, vk, stage, proof_len);
        }
    } else {
        wr_u32(header, STAGE_ROW_CURSOR, end as u32);
    }
    Ok(())
}

#[inline(always)]
fn merkle_chunked<L: TierLayout>(params: &BaseFoldParams) -> bool {
    L::ALWAYS_CHUNK_MERKLE || params.code_word_vars >= 14
}

/// An occupied-parent bound for the sorted, deduplicated leaf frontier.
/// At level h there are at most 2^h nodes, and a parent needs at least
/// one opened leaf. Only fuse a complete climb when both the bounded
/// leaf work and the worst-case sibling placement fit the same crank.
/// The CU prices include parent addressing, framing and hash writes.
#[inline]
fn full_climb_fits<L: TierLayout>(leaves: usize, height: usize, just_opened: usize, first: bool) -> bool {
    let mut parents = 0;
    for h in 0..height {
        parents += leaves.min(1 << h);
    }
    let (leaf_cost, hash_cost) = if L::TIER == TIER_STANDARD128 {
        (if first { 7000 } else { 9100 }, 600)
    } else {
        (if first { 3500 } else { 4450 }, 325)
    };
    parents <= L::MERKLE_BUDGET && parents * hash_cost + just_opened * leaf_cost <= 1_260_000
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn crank_merkle_climb<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    expected_root: &[u8],
    height: usize,
    start_count: usize,
    budget: usize,
    header: &mut [u8],
    scratch: &mut [u8],
    proof: &[u8],
) -> Result<bool, u32> {
    let mut cur = rd_u32(header, STAGE_PROOF_CURSOR) as usize;
    let mut count = rd_u16(header, STAGE_MERKLE_COUNT) as usize;
    let mut lvl = header[STAGE_MERKLE_LVL] as usize;
    if count == 0 {
        count = start_count;
        lvl = 0;
    }
    let done = climb_octopus_merkle_in_scratch::<L, H>(
        h, expected_root, height, &mut lvl, &mut count, budget, scratch, proof, &mut cur,
    )
    .ok_or(ERR_MERKLE_FAILED)?;
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    if done {
        header[STAGE_MERKLE_LVL] = 0;
        wr_u16(header, STAGE_MERKLE_COUNT, 0);
    } else {
        header[STAGE_MERKLE_LVL] = lvl as u8;
        wr_u16(header, STAGE_MERKLE_COUNT, count as u16);
    }
    Ok(done)
}

#[inline(never)]
fn crank_tree0_merkle<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars_for_tier(L::TIER) + log_b;
    let params = L::params(stage[STAGE_TIER], wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let (header, _state_buf, scratch, proof, _tail) = split_stage::<L>(stage, proof_len);

    let mut root0 = [0u8; DIGEST48_BYTES];
    root0[..L::DIGEST_BYTES].copy_from_slice(&scratch[L::SCR_ROOTS..L::SCR_ROOTS + L::DIGEST_BYTES]);
    let height0 = params.d0() - params.fold_schedule[0];
    let budget = if merkle_chunked::<L>(&params) { L::MERKLE_BUDGET } else { usize::MAX };
    if crank_merkle_climb::<L, H>(
        h,
        &root0[..L::DIGEST_BYTES],
        height0,
        count,
        budget,
        header,
        scratch,
        proof,
    )? {
        header[STAGE_TREE_CURSOR] = 1;
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = STEP_INNER_TREES;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn climb_octopus_merkle_in_scratch<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    expected_root: &[u8],
    height: usize,
    lvl: &mut usize,
    count: &mut usize,
    budget: usize,
    scratch: &mut [u8],
    proof: &[u8],
    sib_cursor: &mut usize,
) -> Option<bool> {
    if *count == 0 {
        return None;
    }
    let dig = L::DIGEST_BYTES;
    let mut hashed = 0usize;
    let mut node_h = [0u8; DIGEST48_BYTES];
    while *lvl < height {
        if hashed >= budget {
            return Some(false);
        }
        let mut out_len = 0usize;
        let mut i = 0usize;
        while i < *count {
            let idx = rd_u32(scratch, L::SCR_MERKLE_IDX + 4 * i) as usize;
            let parent = idx >> 1;
            // Input hashes can alias the eventual parent slot. Borrow them
            // only until compression finishes, then write the parent once.
            let base = L::SCR_MERKLE_HASH + i * dig;
            let known = &scratch[base..base + dig];
            i += 1;
            let sibling = if idx & 1 == 0
                && i < *count
                && rd_u32(scratch, L::SCR_MERKLE_IDX + 4 * i) as usize == idx + 1
            {
                i += 1;
                &scratch[base + dig..base + 2 * dig]
            } else {
                let sib = proof.get(*sib_cursor..*sib_cursor + dig)?;
                *sib_cursor += dig;
                sib
            };
            let (left, right) = if idx & 1 == 0 { (known, sibling) } else { (sibling, known) };
            L::hash_node(h, *lvl as u8, parent as u32, left, right, &mut node_h[..dig]);
            wr_u32(scratch, L::SCR_MERKLE_IDX + 4 * out_len, parent as u32);
            scratch[L::SCR_MERKLE_HASH + out_len * dig..L::SCR_MERKLE_HASH + (out_len + 1) * dig]
                .copy_from_slice(&node_h[..dig]);
            out_len += 1;
        }
        hashed += out_len;
        *count = out_len;
        *lvl += 1;
    }
    if *count == 1
        && rd_u32(scratch, L::SCR_MERKLE_IDX) == 0
        && &scratch[L::SCR_MERKLE_HASH..L::SCR_MERKLE_HASH + dig] == expected_root
    {
        Some(true)
    } else {
        None
    }
}

#[inline(never)]
fn crank_inner_tree<L: TierLayout, H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars_for_tier(L::TIER) + log_b;
    let params = L::params(stage[STAGE_TIER], wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let tree_idx = stage[STAGE_TREE_CURSOR] as usize;
    if tree_idx == 0 || tree_idx >= params.num_trees {
        return Err(ERR_PROOF_FORMAT);
    }
    let (header, _state_buf, scratch, proof, _tail) = split_stage::<L>(stage, proof_len);

    let mut step0 = 0usize;
    for t in 0..tree_idx {
        step0 += params.fold_schedule[t];
    }
    let k_fold = params.fold_schedule[tree_idx];
    if k_fold != 2 {
        return Err(ERR_PROOF_FORMAT);
    }
    let height = params.d0() - step0 - k_fold;
    let chunked = merkle_chunked::<L>(&params);

    // Open and fold this tree's fibers (resumable in `INNER_FIBER_CHUNK` chunks for S128).
    let merkle_cnt = rd_u16(header, STAGE_MERKLE_COUNT) as usize;
    let opening = merkle_cnt == 0 || header[STAGE_MERKLE_LVL] == MERKLE_LVL_OPENING_FIBERS;
    if opening {
        let count = rd_u16(header, STAGE_ACTIVE_COUNT) as usize;
        let mut cur = rd_u32(header, STAGE_PROOF_CURSOR) as usize;
        let mut a_pos = if merkle_cnt == 0 { 0usize } else { rd_u32(header, STAGE_ROW_CURSOR) as usize };
        let mut next_count = if merkle_cnt == 0 { 0usize } else { merkle_cnt };
        let r0 = L::F::read_le(scratch, L::fold_at(L::SCR_R_FOLD, step0));
        let r1 = L::F::read_le(scratch, L::fold_at(L::SCR_R_FOLD, step0 + 1));
        let b0 = L::F::read_le(scratch, L::fold_at(L::SCR_B_FOLD, step0));
        let b1 = L::F::read_le(scratch, L::fold_at(L::SCR_B_FOLD, step0 + 1));

        let mut done_fibers = 0usize;
        while a_pos < count && done_fibers < L::INNER_FIBER_CHUNK {
            let fib = (rd_u32(scratch, L::SCR_ACTIVE_IDX + 4 * a_pos) as usize) >> 2;
            let mut full_fiber = [L::F::ZERO; 4];
            // The active indices are strictly increasing. Fill each slot
            // once, choosing either the next known value or a proof word.
            for (slot, v) in full_fiber.iter_mut().enumerate() {
                if a_pos < count && rd_u32(scratch, L::SCR_ACTIVE_IDX + 4 * a_pos) as usize == (fib << 2) + slot {
                    *v = L::F::read_le(scratch, L::SCR_ACTIVE_VAL + a_pos * L::F::BYTES);
                    a_pos += 1;
                } else {
                    *v = read_proof_elem::<L::F>(proof, &mut cur)?;
                }
            }
            wr_u32(scratch, L::SCR_MERKLE_IDX + 4 * next_count, fib as u32);
            let h_off = L::SCR_MERKLE_HASH + next_count * L::DIGEST_BYTES;
            L::hash_inner4(h, &full_fiber, &mut scratch[h_off..h_off + L::DIGEST_BYTES]);

            // The fiber's pairs `2 fib, 2 fib + 1` land on the next step's points `y0, y0 + 1`
            // (`point` is `twiddle(fib)` plus the low bit), which fold to `fib` on the one after.
            let base_j = fib << 1;
            let tw0 = dom_twiddle(params.d0(), step0, base_j);
            let tw1 = tw0 ^ GF2_64(COSET_WINDOWS[step0][1] as u64);
            let tw_hi = dom_twiddle(params.d0(), step0 + 1, fib);
            // One product per fold: the coefficients at `y0 = tw_hi` and `y0 + 1` differ by `b0`.
            let c0 = affine_coeff(r0, b0, tw_hi);
            let u0 = L::F::fold_pair_direct(full_fiber[0], full_fiber[1], tw0, c0);
            let u1 = L::F::fold_pair_direct(full_fiber[2], full_fiber[3], tw1, c0 ^ b0);
            let y_hi = dom_point(params.d0(), step0 + 2, fib);
            let folded = affine_fold_pair::<L::F>(r1, b1, u0, u1, tw_hi, y_hi);

            // Each completed fiber consumes at least one active slot.
            // Its output can overwrite an already consumed input; the
            // original suffix starts at a_pos on the next crank.
            wr_u32(scratch, L::SCR_ACTIVE_IDX + 4 * next_count, fib as u32);
            folded.write_le(scratch, L::SCR_ACTIVE_VAL + next_count * L::F::BYTES);
            next_count += 1;
            done_fibers += 1;
        }
        wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
        if a_pos < count {
            wr_u32(header, STAGE_ROW_CURSOR, a_pos as u32);
            header[STAGE_MERKLE_LVL] = MERKLE_LVL_OPENING_FIBERS;
            wr_u16(header, STAGE_MERKLE_COUNT, next_count as u16);
            return Ok(());
        }
        if next_count == 0 {
            return Err(ERR_MERKLE_FAILED);
        }
        wr_u16(header, STAGE_ACTIVE_COUNT, next_count as u16);
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_MERKLE_LVL] = 0;
        wr_u16(header, STAGE_MERKLE_COUNT, next_count as u16);
        if chunked && !full_climb_fits::<L>(next_count, height, done_fibers, false) {
            return Ok(());
        }
    }

    let mut root_t = [0u8; DIGEST48_BYTES];
    let r_off = L::root_at(tree_idx);
    root_t[..L::DIGEST_BYTES].copy_from_slice(&scratch[r_off..r_off + L::DIGEST_BYTES]);
    let budget = if chunked { L::MERKLE_BUDGET } else { usize::MAX };
    let start_count = rd_u16(header, STAGE_MERKLE_COUNT) as usize;
    if crank_merkle_climb::<L, H>(
        h,
        &root_t[..L::DIGEST_BYTES],
        height,
        start_count,
        budget,
        header,
        scratch,
        proof,
    )? {
        if tree_idx + 1 < params.num_trees {
            header[STAGE_TREE_CURSOR] = (tree_idx + 1) as u8;
            wr_u32(header, STAGE_ROW_CURSOR, 0);
        } else {
            header[STAGE_CRANK_STEP] = STEP_FINAL_CHECK;
        }
    }
    Ok(())
}

/// The final codeword's symbol at `pos` without the rest of the code: the additive transform of
/// [`crank_final_check`] read back through the cone above `pos`, `2^final_vars - 1` butterflies
/// over the `2^final_vars` coefficients. `stage` is the transform's stage (`final_vars - 1` first),
/// `i` the index into that stage's output.
fn final_code_at<F: SlabExt>(params: &BaseFoldParams, coeffs: &[F], stage: usize, i: usize) -> F {
    let m = params.final_vars;
    let d_final = params.d_final();
    let step = params.total_folds() + stage;
    if stage + 1 == m {
        let half_bits = d_final - m;
        let group = i >> (half_bits + 1);
        let j = (i >> 1) & ((1 << half_bits) - 1);
        let even = coeffs[bit_reverse(2 * group, m)];
        let odd = coeffs[bit_reverse(2 * group + 1, m)];
        let lo = even ^ odd.mul_twiddle(dom_twiddle(params.d0(), step, j).0 as u32);
        return if i & 1 == 1 { lo ^ odd } else { lo };
    }
    let p = i >> 1;
    let half_bits = d_final - stage - 1;
    let j = p & ((1 << half_bits) - 1);
    let base = (p >> half_bits) << (half_bits + 1);
    let o = final_code_at(params, coeffs, stage + 1, base + (1 << half_bits) + j);
    let lo = final_code_at(params, coeffs, stage + 1, base + j) ^ o.mul_twiddle(dom_twiddle(params.d0(), step, j).0 as u32);
    if i & 1 == 1 { lo ^ o } else { lo }
}

#[inline(never)]
fn crank_final_check<L: TierLayout>(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars_for_tier(L::TIER) + log_b;
    let params = L::params(stage[STAGE_TIER], wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    if cur != proof_len {
        return Err(ERR_PROOF_FORMAT);
    }
    let scratch = &mut stage[L::SCRATCH_OFF..L::PAYLOAD_OFF];

    let n_final = 1usize << params.final_vars;
    let d_final = params.d_final();
    let code_len = 1usize << d_final;
    let code_bytes = code_len * L::F::BYTES;
    let mut final_coeffs = [L::F::ZERO; MAX_FINAL_COEFFS];
    for i in 0..n_final {
        final_coeffs[i] = L::F::read_le(scratch, L::SCR_FINAL_COEFFS + i * L::F::BYTES);
    }
    // The affine folds' high coefficient: its basis polynomial is the coordinate of step
    // `code_word_vars`, one value on each block of `2^final_vars` final points.
    let high = L::F::read_le(scratch, L::SCR_FINAL_COEFFS + n_final * L::F::BYTES);
    if count == 0 {
        return Err(ERR_FINAL_POLY_FAILED);
    }
    // A final code larger than the transform buffers (rate `1/32` and `1/64` settlement shapes)
    // is read at the queried points only.
    if code_bytes > L::SCR_DOM_TW - L::SCR_FINAL_A || code_bytes > L::SCR_ROOTS - L::SCR_FINAL_B {
        for i in 0..count {
            let pos = rd_u32(scratch, L::SCR_ACTIVE_IDX + 4 * i) as usize;
            if pos >= code_len {
                return Err(ERR_FINAL_POLY_FAILED);
            }
            let y = dom_point(params.d0(), params.code_word_vars, pos >> params.final_vars);
            let expected = final_code_at(&params, &final_coeffs[..n_final], 0, pos) ^ high.mul_twiddle(y.0 as u32);
            if L::F::read_le(scratch, L::SCR_ACTIVE_VAL + i * L::F::BYTES) != expected {
                return Err(ERR_FINAL_POLY_FAILED);
            }
        }
        return Ok(());
    }

    let m = params.final_vars;
    let start_step = params.total_folds();
    // The first butterfly reads the same two coefficients at every
    // address in its group. Start there directly instead of materializing
    // a bit-reversed table with 8 or 16 identical copies of each value.
    let half = 1 << (d_final - m);
    for group in 0..n_final / 2 {
        let even = final_coeffs[bit_reverse(2 * group, m)];
        let odd = final_coeffs[bit_reverse(2 * group + 1, m)];
        for j in 0..half {
            let tw = dom_twiddle(params.d0(), start_step + m - 1, j);
            let lo = even ^ odd.mul_twiddle(tw.0 as u32);
            let off = L::SCR_FINAL_A + 2 * (group * half + j) * L::F::BYTES;
            lo.write_le(scratch, off);
            (lo ^ odd).write_le(scratch, off + L::F::BYTES);
        }
    }
    let mut in_code = true;
    for s in (0..m - 1).rev() {
        let half_bits = d_final - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let block = half << 1;
        let (src_off, dst_off) = if in_code {
            (L::SCR_FINAL_A, L::SCR_FINAL_B)
        } else {
            (L::SCR_FINAL_B, L::SCR_FINAL_A)
        };
        for p in 0..(code_len / 2) {
            let group = p >> half_bits;
            let j = p & half_mask;
            let base = group * block;
            let tw = dom_twiddle(params.d0(), start_step + s, j);
            let o = L::F::read_le(scratch, src_off + (base + half + j) * L::F::BYTES);
            let lo = L::F::read_le(scratch, src_off + (base + j) * L::F::BYTES) ^ o.mul_twiddle(tw.0 as u32);
            lo.write_le(scratch, dst_off + (2 * p) * L::F::BYTES);
            (lo ^ o).write_le(scratch, dst_off + (2 * p + 1) * L::F::BYTES);
        }
        in_code = !in_code;
    }
    let final_off = if in_code { L::SCR_FINAL_A } else { L::SCR_FINAL_B };

    for i in 0..count {
        let pos = rd_u32(scratch, L::SCR_ACTIVE_IDX + 4 * i) as usize;
        if pos >= code_len {
            return Err(ERR_FINAL_POLY_FAILED);
        }
        let y = dom_point(params.d0(), params.code_word_vars, pos >> m);
        let expected = L::F::read_le(scratch, final_off + pos * L::F::BYTES)
            ^ high.mul_twiddle(y.0 as u32);
        let got = L::F::read_le(scratch, L::SCR_ACTIVE_VAL + i * L::F::BYTES);
        if got != expected {
            return Err(ERR_FINAL_POLY_FAILED);
        }
    }
    Ok(())
}

/// [`final_code_at`] is the full transform of [`crank_final_check`] at every position, on the
/// `Everyday80` shapes and the settlement shapes whose final code exceeds the transform buffers.
#[test]
fn final_code_at_a_point_is_the_full_transform() {
    let mut seed = 0x5e77_1e00u64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        Ext3::from_challenge_bytes(&seed.to_le_bytes().repeat(4))
    };
    for tier in [SolanaSecurityTier::Everyday80, SolanaSecurityTier::SettleCommon128] {
        for wv in [9, 10, 13, 14] {
            let p = BaseFoldParams::for_tier(tier, wv).unwrap();
            let (m, d_final) = (p.final_vars, p.d_final());
            let mut coeffs = [Ext3::ZERO; MAX_FINAL_COEFFS];
            coeffs.iter_mut().take(1 << m).for_each(|c| *c = draw());
            let coeffs = &coeffs[..1 << m];
            // The full transform, as crank_final_check runs it.
            let half = 1 << (d_final - m);
            let len = 1usize << d_final;
            assert!(len <= 512);
            let mut code = [Ext3::ZERO; 512];
            for group in 0..(1 << m) / 2 {
                let (even, odd) = (coeffs[bit_reverse(2 * group, m)], coeffs[bit_reverse(2 * group + 1, m)]);
                for j in 0..half {
                    let lo = even ^ odd.mul_twiddle(dom_twiddle(p.d0(), p.total_folds() + m - 1, j).0 as u32);
                    code[2 * (group * half + j)] = lo;
                    code[2 * (group * half + j) + 1] = lo ^ odd;
                }
            }
            for s in (0..m - 1).rev() {
                let half_bits = d_final - s - 1;
                let mut next = [Ext3::ZERO; 512];
                for q in 0..len / 2 {
                    let (j, base) = (q & ((1 << half_bits) - 1), (q >> half_bits) << (half_bits + 1));
                    let o = code[base + (1 << half_bits) + j];
                    let lo = code[base + j] ^ o.mul_twiddle(dom_twiddle(p.d0(), p.total_folds() + s, j).0 as u32);
                    next[2 * q] = lo;
                    next[2 * q + 1] = lo ^ o;
                }
                code = next;
            }
            for (pos, &want) in code[..len].iter().enumerate() {
                assert_eq!(final_code_at(&p, coeffs, 0, pos), want, "{tier:?} wv {wv} pos {pos}");
            }
        }
    }
}

#[test]
fn public_horner_matches_ragged_and_shared_order() {
    fn check<F: SlabExt>() {
        let mut seed = 71u64;
        let mut draw = || {
            let mut bytes = [0; DIGEST48_BYTES];
            for word in bytes.chunks_exact_mut(8) {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                word.copy_from_slice(&seed.to_le_bytes());
            }
            F::from_challenge_bytes(&bytes)
        };
        let mut table = [0u8; 64 * EXT5_BYTES];
        let mut words = [0u8; 64 * EXT5_BYTES];
        let tau: [F; 6] = core::array::from_fn(|_| draw());
        fill_eq_in_scratch(&mut table, 0, &tau);
        for i in 0..64 {
            draw().write_le(&mut words, i * F::BYTES);
        }
        let eta = draw();
        let beta = draw();
        let rho: [F; 3] = core::array::from_fn(|_| draw());
        for log in 0..=3 {
            for mode in 0..3 {
                let mut b = [0u8; 8 * (2 + 10 * 7)];
                let mut pos = 0;
                let mut bp = F::ONE;
                let mut target = F::ZERO;
                let mut weight = F::ZERO;
                for inst in 0..1 << log {
                    let n = if mode == 2 { inst } else { 6 };
                    wr_u16(&mut b, pos, n as u16);
                    pos += 2;
                    let mut ep = F::ONE;
                    for j in 0..n {
                        let idx = if mode == 0 { j } else { j + inst };
                        let val = if j == 0 {
                            u64::MAX
                        } else {
                            seed.rotate_left((j * 7 + inst) as u32)
                        };
                        wr_u16(&mut b, pos, idx as u16);
                        b[pos + 2..pos + 10].copy_from_slice(&val.to_le_bytes());
                        target ^= bp * ep * mle_u64_from_scratch::<F>(val, &table, 0);
                        weight ^= bp * ep * eq_at_index_f(&rho[..log], inst) * F::read_le(&words, idx * F::BYTES);
                        pos += 10;
                        ep *= eta;
                    }
                    bp *= beta;
                }
                assert_eq!(public_targets(&b[..pos], 1 << log, eta, beta, &table), target);
                let dense = WordWeights::Dense(&words);
                assert_eq!(public_weights(&b[..pos], &rho[..log], eta, beta, dense), weight);
            }
        }
    }
    check::<Ext3>();
    check::<Ext5>();
}

#[test]
fn slir_strip_sums_and_rotations_match_dense() {
    let mut seed = 11u64;
    let mut draw = || {
        Ext3(core::array::from_fn(|_| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            seed
        }))
    };
    let x: [Ext3; 6] = core::array::from_fn(|_| draw());
    let y: [Ext3; 6] = core::array::from_fn(|_| draw());
    let z: [Ext3; 10] = core::array::from_fn(|_| draw());
    let mut t = [0u8; 512 * EXT3_BYTES];
    rotation_kernel(&x, &y, &mut t);
    for s in 0..64 {
        let mut want = Ext3::ZERO;
        for j in 0..64 {
            want ^= eq_at_index_f(&x, j) * eq_at_index_f(&y, (j + s) % 64);
        }
        assert_eq!(Ext3::read_le(&t, s * EXT3_BYTES), want);
    }
    let mut small = [0u8; STAGE_SCRATCH_BYTES];
    let mut buf = [0u8; 1024 * EXT3_BYTES];
    let mut cursor = 0;
    while let Some(next) = fill_eq_resumable(
        &mut buf,
        0,
        &z,
        957,
        (4, &mut small[RUN_HIGH * EXT3_BYTES..]),
        cursor,
        5,
    ) {
        cursor = next;
    }
    let inst = slot_at::<Ext3>(1) + EXT3_BYTES;
    fill_eq_in_scratch(&mut t, inst, &x[..3]);
    fill_eq_in_scratch(&mut t, RUN_LO * EXT3_BYTES, &z[..4]);
    fill_eq_in_scratch(&mut small, RUN_LOW_CACHE * EXT3_BYTES, &z[..RUN_TILE_BITS]);
    let mut cache = [0u8; SPARSE_WORD_ENTRIES * EXT3_BYTES];
    for word in (0..957).chain((0..957).rev()) {
        let dense = Ext3::read_le(&buf, word * EXT3_BYTES);
        assert_eq!(cached_word::<Ext3>(&small, &mut cache, 0, word), dense);
        assert_eq!(cached_word::<Ext3>(&small, &mut cache, 0, word), dense);
    }
    // Reference `128 + i` of an instance 128 words apart: its strip's instance sum times its
    // low factor is the strided sum over instances.
    for i in 0..61 {
        let mut want = Ext3::ZERO;
        for k in 0..7 {
            want ^= eq_at_index_f(&x[..3], k) * eq_at_index_f(&z, 128 + i + 128 * k);
        }
        let strip = strip_sum::<Ext3>(&t, &small, inst, 7, (128 + i) >> 4, 8);
        assert_eq!(strip * Ext3::read_le(&t, (RUN_LO + (i & 15)) * EXT3_BYTES), want);
    }
}

/// Every shift's bilinear form is the sum over its bits, in both fields.
#[test]
fn shift_forms_are_the_sums_over_the_bits() {
    fn check<L: TierLayout>(at: impl Fn(u64) -> L::F) {
        let point = |from: u64| core::array::from_fn::<L::F, 6, _>(|i| at(from + i as u64));
        let (r, rho) = (point(1), point(7));
        let mut scratch = [0u8; 128 * EXT5_BYTES];
        fill_eq_in_scratch(&mut scratch, L::SCR_EQ_R_J, &r);
        fill_eq_in_scratch(&mut scratch, L::SCR_EQ_RHO_J, &rho);
        let mut shifts = 0;
        for (tag, arg) in (0..=255u8).flat_map(|t| (0..=255u8).map(move |a| (t, a))) {
            let Some(op) = LeanShiftOp::decode(tag, arg) else { continue };
            let mut want = L::F::ZERO;
            for dst in 0..64 {
                if let Some(src) = op.src_bit(dst) {
                    want ^= eq_at_index_f(&r, dst) * eq_at_index_f(&rho, src);
                }
            }
            assert_eq!(shift_bilinear_scratch::<L>(op, &r, &rho, &scratch), want, "{op:?}");
            shifts += 1;
        }
        assert_eq!(shifts, 1 + 7 * 256 + 64 * 64);
    }
    let word = |i: u64| i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1234_5678;
    check::<TierE80>(|i| Ext3(core::array::from_fn(|l| word(8 * i + l as u64))));
    check::<TierS128>(|i| Ext5(core::array::from_fn(|l| word(8 * i + l as u64))));
}

/// Generate with the dreggference-wire evm_fixtures example, args <dir> b12.
/// Replay the actual slab to completion, overwriting every released byte at
/// the earliest allowed step. This exercises more overlap than 4 KiB packets.
#[test]
#[ignore = "set COMPACT_FIXTURES to the evm_fixtures b12 output directory"]
fn compact_banked_d12_retires_only_dead_bytes() {
    extern crate std;
    use crate::keccak::{HostKeccak256, sbf_vk_digest};
    let dir = std::path::PathBuf::from(std::env::var_os("COMPACT_FIXTURES").unwrap());
    let key = std::fs::read(dir.join("pool5_joinsplit_banked_d12.vk.bin")).unwrap();
    let proof_hex = std::fs::read_to_string(
        dir.join("pool5_joinsplit_banked_d12_everyday80.proof.hex"),
    ).unwrap();
    let proof: std::vec::Vec<_> = proof_hex.trim().as_bytes().chunks_exact(2)
        .map(|b| u8::from_str_radix(core::str::from_utf8(b).unwrap(), 16).unwrap())
        .collect();
    let vk = VkView::parse(&key).unwrap();
    assert!(sparse_words(&vk));
    let h = HostKeccak256;
    let (log_b, blocks) = parse_batched_pub_io(&proof).unwrap();
    let root = compute_statements_root(&h, log_b, blocks, vk.wprg.num_words).unwrap();
    let digest = sbf_vk_digest(&h, &key);
    let run = |layout: u8, p: &[u8]| -> Result<usize, u32> {
        let tail = compact_tail_len(&vk);
        let bytes = compact_size(TIER_EVERYDAY80, layout, p.len(), tail).unwrap();
        // The account holds the proof, or the layout's head and the scratch where those are longer.
        assert_eq!(bytes, STAGE_PAYLOAD_OFF + p.len().max(compact_head(layout).unwrap() + tail));
        let mut s = std::vec![0u8; bytes];
        s[..8].copy_from_slice(STAGE_MAGIC);
        s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&digest);
        s[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&root);
        s[STAGE_TIER] = TIER_EVERYDAY80;
        s[STAGE_PHASE] = PHASE_FROZEN;
        wr_u16(&mut s, STAGE_BATCH_COUNT, 1 << log_b);
        wr_u32(&mut s, STAGE_PROOF_LEN, p.len() as u32);
        wr_u32(&mut s, STAGE_TAIL_LEN, tail as u32);
        s[STAGE_LAYOUT] = layout;
        let mut n = 0;
        let mut eq_steps = 0;
        for _ in 0..256 {
            let step = s[STAGE_CRANK_STEP];
            eq_steps += usize::from(step == STEP_INNER_EQ);
            let limit = if n == 0 { STAGE_COMPACT_HEAD } else { compact_write_limit(&s).unwrap() };
            s[STAGE_PAYLOAD_OFF + n..STAGE_PAYLOAD_OFF + limit].copy_from_slice(&p[n..limit]);
            n = limit;
            wr_u32(&mut s, STAGE_WRITTEN, n as u32);
            if step == STEP_INNER_TREES && s[STAGE_TREE_CURSOR] as usize + 1
                == BaseFoldParams::everyday80(p[6] as usize + log_b).unwrap().num_trees {
                let mut short = s.clone();
                wr_u32(&mut short, STAGE_WRITTEN, (n - 1) as u32);
                assert_eq!(verify_crank_step(&h, &vk, &mut short, 0), Err(ERR_INCOMPLETE_UPLOAD));
            }
            let done = verify_crank_step(&h, &vk, &mut s, 0)?;
            assert!(s[STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + n] == p[..n]);
            if done {
                assert_eq!(s[STAGE_PHASE], PHASE_VERIFIED);
                assert_eq!(rd_u32(&s, STAGE_PROOF_CURSOR) as usize, p.len());
                return Ok(eq_steps);
            }
        }
        panic!("compact D12 did not finish");
    };
    // Under the shared layout the scratch lies wholly inside the proof's bytes.
    assert_eq!(
        compact_size(TIER_EVERYDAY80, COMPACT_SHARED, proof.len(), compact_tail_len(&vk)),
        Some(STAGE_PAYLOAD_OFF + proof.len()),
    );
    assert_eq!(run(COMPACT_SHARED, &proof), Ok(1));
    assert_eq!(run(COMPACT_SHARED_ROOMY, &proof), Ok(1));
    let mut altered = proof.clone();
    *altered.last_mut().unwrap() ^= 1;
    assert!(run(COMPACT_SHARED, &altered).is_err());
    let mut extra = proof;
    extra.push(0);
    assert_eq!(run(COMPACT_SHARED_ROOMY, &extra), Err(ERR_PROOF_FORMAT));
}

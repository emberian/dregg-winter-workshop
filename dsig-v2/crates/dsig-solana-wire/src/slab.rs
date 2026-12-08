//! Zero-alloc stateful cursor verifier for `SolanaKeccakSlab` v2 proofs (Lean `WPRG` + `ShoutRead`
//! + `PublicIO` + Multi-Statement Batching `B = 2^{log_b}` + Wiedemann-Tower Galois–Vandermonde
//! Ring-Switching + Disjoint-Coset Interleaved ZK BaseFold).
//!
//! All working tables (`eq_r_j`, `eq_r_i`, `eq_rho_j`, `eq_rho_w`, `s_work`, `CosetDomain`,
//! `active_values`, `merkle_hashes`, `final_code`) live inside the caller-owned `StageBuffer`
//! account slice (`&mut [u8]`), keeping every Solana `SBPFv3` stack frame well under 4 KiB.
//!
//! A circuit of at most `2^9` words and `2^9` rows keeps its row and word `eq` tables in the fixed
//! scratch and evaluates its weights row by row. A larger one (up to `2^13` each) keeps them in
//! the stage's scratch tail, builds them over several cranks, accumulates its weights into
//! per-`(side, shift op)` buckets, and climbs its Merkle trees a bounded number of hashes per crank.

use crate::field::{
    EXT3_BYTES, Ext3, GF2_64, PreFoldExt3, PreMulExt3, bit_reverse, deg3_next_claim, eq_at_index,
    eq_eval, prefix_eq_dot, quad_next_claim, xor_transform_ext3,
};
use crate::keccak::{Digest, Keccak256Oracle};
use crate::pcs::{
    BaseFoldParams, MAX_FINAL_COEFFS, MAX_QUERIES, MAX_TREES, STAGE0_SALT_BYTES, TIER_EVERYDAY80,
    hash_inner_leaf_4, hash_merkle_node, hash_stage0_leaf,
};
use crate::transcript::KeccakTranscript;
use crate::wire::*;
use crate::slbc::{
    BlockRef, CLUSTER_SPAN, DP_CAP, MAX_BLOCK_REFS, MAX_ODD_STRIDE, SlbcVk, affine_cluster_sum,
    eq_at_index_in_range, eq_prefix_sum, eval_index_bit_sum,
};
use crate::wprg::{LeanShiftOp, MAX_ROW_VARS, VkView, WEIGHT_BUCKETS, bucket_amount};

pub const PROOF_MAGIC: &[u8; 4] = b"SLAB";
pub const PROOF_VERSION: u8 = 2;

/// Maximum total word-index variables including batch axis (`wv_s + log_b <= 13`).
pub const MAX_WORD_VARS_TOTAL: usize = 13;
/// Maximum total outer row variables including batch axis (`rv_s + log_b <= 16`).
pub const MAX_ROW_VARS_TOTAL: usize = MAX_ROW_VARS + MAX_LOG_BATCH;
/// Maximum total ShoutRead read variables including batch axis (`6 + 3 = 9`).
pub const MAX_SHOUT_RVARS_TOTAL: usize = 6 + MAX_LOG_BATCH;
/// Maximum total BaseFold fold steps (`15 - 2 = 13`).
pub const MAX_TOTAL_FOLDS: usize = 13;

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
/// Steps taken only by an `SLBC` circuit with lowered blocks: each block's constant sum after the
/// flat one, and each block's weight after the flat weights, in closed form over `count`.
pub const STEP_SLIR_CONST: u8 = 18;
pub const STEP_SLIR_WEIGHTS: u8 = 19;
/// Template rows one `STEP_SLIR_CONST` / `STEP_SLIR_WEIGHTS` sub-step scans.
pub const SLIR_TPL_ROWS_PER_STEP: usize = 64;
/// Unstrided refs one `STEP_SLIR_WEIGHTS` sub-step evaluates.
pub const SLIR_FLAT_REFS_PER_STEP: usize = 32;

/// Default row chunk processed per `STEP_WPRG_WEIGHTS` step when `OP_VERIFY_CRANK` omits one.
/// Per-row cost is roughly `4.5K CU`, so circuits with more than `~250` rows (the `440`-row `K = 4`
/// conservation kernel) must pass a smaller chunk to keep each crank under `1.4M CU`.
pub const DEFAULT_ROW_CHUNK: usize = 512;
/// Default row chunk per `STEP_WPRG_WEIGHTS` step of a circuit with a scratch tail.
pub const DEFAULT_TAIL_ROW_CHUNK: usize = 96;
/// `eq` table entries built per `STEP_OUTER_EQ` / `STEP_INNER_EQ` step.
pub const EQ_FILL_CHUNK: usize = 1_024;
/// Work units of one `STEP_OUTER_CONST` step (see `const_sum_rows`).
pub const CONST_STEP_BUDGET: usize = 8_000;
/// Distinct non-empty shift ops folded per `STEP_WEIGHT_FOLD` step.
pub const FOLD_OPS_PER_STEP: usize = 32;
/// Node hashes after which a chunked Merkle climb yields at the next level boundary.
pub const MERKLE_HASH_BUDGET: usize = 3_000;

/// Transcript domain tags (shared identically between host prover and SBF verifier).
pub const TAG_VK: u8 = 0x01;
pub const TAG_PUB_IO: u8 = 0x02;
pub const TAG_BATCH: u8 = 0x05;
pub const TAG_PARAMS: u8 = 0x03;
pub const TAG_ROOT0: u8 = 0x04;
pub const TAG_OUTER_RD: u8 = 0x10;
pub const TAG_OUTER_FIN: u8 = 0x11;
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

// HVZK mask of the inner sumcheck (GLM audit S-1).
//
// The inner sumcheck over `x = (j, w, b)` proves `sum_x W(x) M(x)`. Its blind half (`b = 1`)
// cannot hide the round that folds `b`: that round's `s(0)` sums only the data half. So the prover
// also commits, inside `P_M`, the `2n + 1` coefficients (`n = 6 + wv_total + 1`) of
//
//   g(x) = a_0 * prod_l x_l + sum_i (d_i + c_i * x_i^2) * prod_{l != i} x_l,
//
// sends `G = sum_x g(x) = a_0 + sum_i c_i`, draws `lambda`, and runs the sumcheck on
// `W M + lambda g`. In round `k` the mask contributes `P_k (d_k + c_k X^2) + X * (...)` with
// `P_k = prod_{l<k} rho_l`, so the published `c0` and `c2` of every round each carry a fresh
// uniform coefficient (`d_k`, `c_k`) that occurs in no other message. The product `prod_{l != i} x_l`
// replaces Libra's plain sum of univariates, whose hypercube sums vanish in characteristic 2.
// `G` is masked by `a_0`. The prover then sends `g(rho)`; it is fixed by the round chain and the
// already public `W(rho) * seg_val`, so it adds no information. The verifier binds `g(rho)` to the
// committed coefficients through the BaseFold opening with weight `mu * L`, `L` below.
//
// Coefficient `v` (`0 = a_0`, `1 + i = d_i`, `1 + n + i = c_i`) is an `Ext3`; its three `GF(2^64)`
// limbs live at `P_M[zk_mask_offset(m) + (limb << 6 | v)]`, the bottom of the upper half, below
// the pads. `L[limb << 6 | v] = Y^limb * mono_v(rho)`.

/// Mask coefficient slots: three limbs of up to `64` coefficients.
pub const ZK_MASK_MAX_COEFFS: usize = 64;
pub const ZK_MASK_SLOTS: usize = 3 * ZK_MASK_MAX_COEFFS;
const MAX_INNER_VARS: usize = 6 + MAX_WORD_VARS_TOTAL + 1;

const _: () = assert!(2 * MAX_INNER_VARS + 1 <= ZK_MASK_MAX_COEFFS);

/// Number of mask coefficients for an inner sumcheck of `inner_vars` variables.
#[inline(always)]
pub const fn zk_mask_coeff_count(inner_vars: usize) -> usize {
    2 * inner_vars + 1
}

/// First `P_M` slot of the mask block: the bottom of the upper half of the `m`-variable code.
#[inline(always)]
pub const fn zk_mask_offset(code_word_vars: usize) -> usize {
    1usize << (code_word_vars - 1)
}

/// `Ext3` basis element `Y^limb` (`limb < 3`): `Ext3([l0, l1, l2]) = sum_t from_gf64(l_t) * Y^t`.
#[inline(always)]
pub const fn zk_mask_limb_basis(limb: usize) -> Ext3 {
    let mut v = [0u64; 3];
    v[limb] = 1;
    Ext3(v)
}

/// `mono[v]` such that `g(rho) = sum_v coeff_v * mono[v]`; entries past `2n + 1` are zero.
pub fn zk_mask_monomials(rho: &[Ext3], mono: &mut [Ext3; ZK_MASK_MAX_COEFFS]) {
    let n = rho.len();
    let mut suffix = [Ext3::ZERO; MAX_INNER_VARS];
    let mut acc = Ext3::ONE;
    for i in (0..n).rev() {
        suffix[i] = acc;
        acc *= rho[i];
    }
    let total = acc;
    *mono = [Ext3::ZERO; ZK_MASK_MAX_COEFFS];
    mono[0] = total;
    let mut prefix = Ext3::ONE;
    for i in 0..n {
        mono[1 + i] = prefix * suffix[i];
        mono[1 + n + i] = rho[i] * total;
        prefix *= rho[i];
    }
}

/// `sum_{s < 256} L[s] * eq(r8, s)`: the mask weight's multilinear extension in the low eight
/// variables of its block.
pub fn zk_mask_weight_mle(rho: &[Ext3], r8: &[Ext3]) -> Ext3 {
    let mut v = [Ext3::ZERO; ZK_MASK_MAX_COEFFS];
    zk_mask_monomials(rho, &mut v);
    let mut len = ZK_MASK_MAX_COEFFS;
    for &r in &r8[..6] {
        len /= 2;
        for i in 0..len {
            let (a, b) = (v[2 * i], v[2 * i + 1]);
            v[i] = a ^ (r * (a ^ b));
        }
    }
    let (r6, r7) = (r8[6], r8[7]);
    let e0 = (Ext3::ONE ^ r6) * (Ext3::ONE ^ r7);
    let e1 = r6 * (Ext3::ONE ^ r7);
    let e2 = (Ext3::ONE ^ r6) * r7;
    let limbs = e0 ^ (e1 * zk_mask_limb_basis(1)) ^ (e2 * zk_mask_limb_basis(2));
    limbs * v[0]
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
#[inline(always)]
fn rd_ext3(b: &[u8], off: usize) -> Ext3 {
    assert!(off + EXT3_BYTES <= b.len());
    // SAFETY: bounds checked above; Solana SBPF and host targets are little-endian and
    // `read_unaligned` handles arbitrary byte alignment in 3 single-cycle `ldxdw` instructions.
    unsafe {
        let p = b.as_ptr().add(off).cast::<u64>();
        Ext3([
            u64::from_le(core::ptr::read_unaligned(p)),
            u64::from_le(core::ptr::read_unaligned(p.add(1))),
            u64::from_le(core::ptr::read_unaligned(p.add(2))),
        ])
    }
}
#[inline(always)]
fn wr_ext3(b: &mut [u8], off: usize, v: Ext3) {
    assert!(off + EXT3_BYTES <= b.len());
    // SAFETY: bounds checked above; `write_unaligned` emits 3 single-cycle `stxdw` instructions.
    unsafe {
        let p = b.as_mut_ptr().add(off).cast::<u64>();
        core::ptr::write_unaligned(p, v.0[0].to_le());
        core::ptr::write_unaligned(p.add(1), v.0[1].to_le());
        core::ptr::write_unaligned(p.add(2), v.0[2].to_le());
    }
}
/// Evaluate bit-transposed `T~(r_t, tau_j_shout)` reading `eq_t` from the word table at
/// `tbl[eq_t_off..]` and `eq_j` from `SCR_EQ_RHO_J` into a stack-resident `[Ext3; 64]`
/// (`1,536 B`, zero bounds checks).
#[inline(never)]
fn eval_shout_table_mle_from_scratch(
    vk: &VkView<'_>,
    scratch: &[u8],
    tbl: &[u8],
    eq_t_off: usize,
) -> Ext3 {
    let mut bit_acc = [Ext3::ZERO; 64];
    let table_len = vk.shout.table_len();
    let mut or_mask = 0u64;
    for tidx in 0..table_len {
        let entry = vk.shout.table_entry(tidx);
        if entry == 0 {
            continue;
        }
        or_mask |= entry;
        let et = rd_ext3(tbl, eq_t_off + tidx * EXT3_BYTES);
        let mut x = entry;
        while x != 0 {
            let j = x.trailing_zeros() as usize;
            x &= x - 1;
            // SAFETY: `x != 0`, so `j = x.trailing_zeros() <= 63 < 64`.
            unsafe {
                *bit_acc.get_unchecked_mut(j) ^= et;
            }
        }
    }
    let mut t_mle = Ext3::ZERO;
    while or_mask != 0 {
        let j = or_mask.trailing_zeros() as usize;
        or_mask &= or_mask - 1;
        // SAFETY: `or_mask != 0`, so `j <= 63 < 64`.
        let sum_t = unsafe { *bit_acc.get_unchecked(j) };
        t_mle ^= rd_ext3(scratch, SCR_EQ_RHO_J + j * EXT3_BYTES) * sum_t;
    }
    t_mle
}

/// Fixed offsets inside `StageBuffer[STAGE_STATE_OFF..STAGE_SCRATCH_OFF]` (`2,432 B` persistent state).
const ST_TRANSCRIPT: usize = 0; // 36 B (padded to 40)
const ST_GAMMA_WORD: usize = 40;
const ST_BETA_SV: usize = 64;
const ST_BETA_SA: usize = 88;
const ST_BETA_SHI: usize = 112;
const ST_BETA_PUB: usize = 136;
const ST_ETA_PUB: usize = 160;
const ST_ETA_BATCH: usize = 184;
const ST_ALPHA_RS: usize = 208;
const ST_GAMMA_BF: usize = 232;
const ST_SCALE_DATA: usize = 256;
const ST_R_RB: usize = 280;
const ST_SEG_VAL: usize = 304;
const ST_INNER_CLAIM: usize = 328;
const ST_BF_CLAIM: usize = 352;
const ST_W_DATA_ACC: usize = 376;
const ST_RHO_B: usize = 400;
const ST_R_J: usize = 424; // 6 * 24 = 144 B -> 568
const ST_R_I: usize = 568; // 13 * 24 = 312 B -> 880
const ST_R_B: usize = 880; // 3 * 24 = 72 B -> 952
const ST_RHO_J: usize = 952; // 6 * 24 = 144 B -> 1096
const ST_RHO_W: usize = 1096; // 13 * 24 = 312 B -> 1408 (rho_w_single[..wv_s] || rho_batch[..log_b])
const ST_TAU_J_PUB: usize = 1408; // 6 * 24 = 144 B -> 1552
const ST_TAU_J_SHOUT: usize = 1552; // 6 * 24 = 144 B -> 1696
const ST_TAU_K_SHOUT: usize = 1696; // 9 * 24 = 216 B -> 1912
const ST_R_GKR_K: usize = 1912; // 9 * 24 = 216 B -> 2128
const ST_R_GKR_B: usize = 2128; // 3 * 24 = 72 B -> 2200
const ST_SHOUT_VREAD: usize = 2200;
const ST_SHOUT_ADDR: usize = 2224;
const ST_SHOUT_EK: usize = 2248;
const ST_CONST_ACC: usize = 2272; // -> 2296
/// `SLBC` block cursor: running block sum, block index, sub-phase and an `Index`-ref flag.
const ST_SLIR_ACC: usize = 2296; // -> 2320
const ST_SLIR_BLK: usize = 2320;
const ST_SLIR_PHASE: usize = 2324;
const ST_SLIR_FLAG: usize = 2328; // -> 2332
/// HVZK inner-sumcheck mask: `lambda`, `mu` and the claimed `g(rho)`.
const ST_ZK_LAMBDA: usize = 2336;
const ST_ZK_MU: usize = 2360;
const ST_ZK_G_EVAL: usize = 2384; // -> 2408 <= 2432

const _: () = {
    assert!(ST_R_B == ST_R_I + MAX_ROW_VARS * EXT3_BYTES);
    assert!(ST_TAU_J_PUB == ST_RHO_W + MAX_WORD_VARS_TOTAL * EXT3_BYTES);
    assert!(ST_CONST_ACC + EXT3_BYTES <= ST_SLIR_ACC);
    assert!(ST_SLIR_FLAG + 4 <= ST_ZK_LAMBDA);
    assert!(ST_ZK_G_EVAL + EXT3_BYTES <= STAGE_STATE_BYTES);
};

/// Fixed offsets inside `StageBuffer[STAGE_SCRATCH_OFF..STAGE_PAYLOAD_OFF]` (`28,672 B`).
/// Layout A (`STEP_OUTER` .. `STEP_INNER_FINAL`): the two 64-entry tables, then the table region.
const SCR_EQ_R_J: usize = 0; // 64 * 24 = 1,536 B
const SCR_EQ_RHO_J: usize = 1_536; // 64 * 24 = 1,536 B
const SCR_SMALL_BYTES: usize = 3_072;

/// Offsets inside the table region: the rest of the fixed scratch for a circuit without a scratch
/// tail (`2 * 512` entries), the scratch tail otherwise.
const TBL_EQ_R_I: usize = 0;
/// `ShoutRead` table-sumcheck point, parked past the 256-entry `eq(r_t)` table that shares the
/// word table's slot until `STEP_PUB_AND_INNER`.
const TBL_SHOUT_R_T_ENTRY: usize = 256;

#[inline(always)]
fn tbl_eq_rho_w(vk: &VkView<'_>) -> usize {
    vk.wprg.row_table_entries() * EXT3_BYTES
}

#[inline(always)]
fn tbl_buckets(vk: &VkView<'_>) -> usize {
    (vk.wprg.row_table_entries() + vk.wprg.word_table_entries()) * EXT3_BYTES
}

/// `STEP_SLIR_WEIGHTS` workspace in the row-table slot (free once the flat weights are done):
/// per-ref coefficients, then the four carry-automaton arrays.
const WS_REF_COEFF: usize = TBL_EQ_R_I;
const WS_DP: usize = WS_REF_COEFF + MAX_BLOCK_REFS * EXT3_BYTES;

const _: () = {
    // The row table always has at least `2^9` entries.
    assert!(WS_DP + 4 * DP_CAP * EXT3_BYTES <= 512 * EXT3_BYTES);
    assert!(CLUSTER_SPAN < DP_CAP);
};

/// Layout B (`STEP_RING_SWITCH` .. `STEP_FINAL_CHECK`), fixed scratch only:
const SCR_ACTIVE_IDX: usize = 0; // 200 * 4 = 800 B
const SCR_ACTIVE_VAL: usize = 800; // 200 * 24 = 4,800 B -> 5,600
const SCR_MERKLE_IDX: usize = 5_600; // 200 * 4 = 800 B -> 6,400
const SCR_MERKLE_HASH: usize = 6_400; // 200 * 32 = 6,400 B -> 12,800
const SCR_ROOTS: usize = 12_800; // 7 * 32 = 224 B -> 13,024
const SCR_FINAL_COEFFS: usize = 13_024; // 8 * 24 = 192 B -> 13,216
const SCR_NEXT_IDX: usize = 13_216; // 200 * 4 = 800 B -> 14,016
const SCR_NEXT_VAL: usize = 14_016; // 200 * 24 = 4,800 B -> 18,816
const SCR_S_WORK: usize = 18_816; // 64 * 24 = 1,536 B -> 20,352
const SCR_FINAL_CODE: usize = 20_352; // 64 * 24 = 1,536 B -> 21,888
const SCR_FINAL_TMP: usize = 21_888; // 64 * 24 = 1,536 B -> 23,424
const SCR_DOM_TW: usize = 23_424; // 16 * 20 * 8 = 2,560 B -> 25,984
const SCR_DOM_SH: usize = 25_984; // 16 * 8 = 128 B -> 26,112
const SCR_R_FOLD: usize = 26_112; // 13 * 24 = 312 B -> 26,424 <= 28,672

/// Basis width of one stored twiddle row (`>= d0 = 18`).
const DOM_W: usize = 20;

const _: () = {
    assert!(SCR_SMALL_BYTES + 2 * 512 * EXT3_BYTES <= STAGE_SCRATCH_BYTES);
    assert!(SCR_SMALL_BYTES + (512 + TBL_SHOUT_R_T_ENTRY + 8) * EXT3_BYTES <= STAGE_SCRATCH_BYTES);
    assert!(SCR_MERKLE_IDX == SCR_ACTIVE_VAL + 200 * EXT3_BYTES && MAX_QUERIES <= 200);
    assert!(SCR_ROOTS + MAX_TREES * 32 <= SCR_FINAL_COEFFS);
    assert!(SCR_FINAL_COEFFS + MAX_FINAL_COEFFS * EXT3_BYTES <= SCR_NEXT_IDX);
    assert!(SCR_DOM_SH == SCR_DOM_TW + 16 * DOM_W * 8 && DOM_W >= crate::field::MAX_COSET_D);
    assert!(SCR_R_FOLD + MAX_TOTAL_FOLDS * EXT3_BYTES <= STAGE_SCRATCH_BYTES);
};

/// Fixed v2 proof header (44 bytes):
/// `magic[4]="SLAB" | version[1]=2 | tier[1]=1 | word_vars_single[1] | row_vars_single[1]
///  | log_b[1] | reserved[1]=0 | pub_io_total_bytes[2] | root0[32]`
/// followed immediately by `B = 1 << log_b` packed canonical `pub_io` blocks totaling
/// `pub_io_total_bytes` bytes.
pub const PROOF_HEADER_BYTES: usize = 44;

/// Parse the batched public I/O section (`B = 1 << log_b` concatenated canonical `pub_io` blocks)
/// and return `(log_b, pub_blocks_slice)`.
pub fn parse_batched_pub_io(proof: &[u8]) -> Option<(usize, &[u8])> {
    if proof.len() < PROOF_HEADER_BYTES + 2 {
        return None;
    }
    let log_b = proof[8] as usize;
    if log_b > MAX_LOG_BATCH || proof[9] != 0 {
        return None;
    }
    let total_pub_bytes = rd_u16(proof, 10) as usize;
    let end = PROOF_HEADER_BYTES.checked_add(total_pub_bytes)?;
    if proof.len() < end {
        return None;
    }
    Some((log_b, &proof[PROOF_HEADER_BYTES..end]))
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
        if num_pub > 64 {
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

/// Validate the v2 proof header and batched public I/O prefix when freezing a Stage PDA.
pub fn validate_proof_prefix<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    expected_tier: u8,
    expected_batch_count: u16,
    expected_statements_root: &Digest,
    proof: &[u8],
) -> Result<(), u32> {
    if proof.len() < PROOF_HEADER_BYTES + 2 || &proof[0..4] != PROOF_MAGIC {
        return Err(ERR_PROOF_FORMAT);
    }
    if proof[4] != PROOF_VERSION || proof[5] != expected_tier || expected_tier != TIER_EVERYDAY80 {
        return Err(ERR_PROOF_FORMAT);
    }
    let wv_s = proof[6] as usize;
    let rv_s = proof[7] as usize;
    if wv_s != vk.wprg.word_vars() || rv_s != vk.row_vars() {
        return Err(ERR_PROOF_FORMAT);
    }
    let (log_b, pub_blocks) = parse_batched_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let batch_count = 1u16 << log_b;
    if batch_count != expected_batch_count {
        return Err(ERR_PROOF_FORMAT);
    }
    let wv_total = wv_s + log_b;
    let _params = BaseFoldParams::everyday80(wv_total).ok_or(ERR_PROOF_FORMAT)?;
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

/// Every statement of an `SLBC` proof names exactly the circuit's `pubIoWords`, in order
/// (block lengths were already checked by [`compute_statements_root`]).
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

/// Single-instance outer row point `r_i` (`n <= MAX_ROW_VARS` entries) from the crank state.
#[inline(always)]
fn load_r_i(state_buf: &[u8], n: usize) -> [Ext3; MAX_ROW_VARS] {
    let mut r = [Ext3::ZERO; MAX_ROW_VARS];
    for (k, slot) in r.iter_mut().enumerate().take(n) {
        *slot = rd_ext3(state_buf, ST_R_I + k * EXT3_BYTES);
    }
    r
}

/// `eq(r_i, flat_base + .)` factor of the flat region: its table spans `r_i[..flat_vars]`.
#[inline(never)]
fn flat_scale(vk: &VkView<'_>, r_i: &[Ext3]) -> Ext3 {
    match &vk.slbc {
        None => Ext3::ONE,
        Some(s) => eq_at_index(&r_i[s.flat_vars..], s.flat_base >> s.flat_vars),
    }
}

/// Step after the flat constant sum (and after the last block constant).
fn step_after_consts(vk: &VkView<'_>) -> u8 {
    if vk.shout.enabled() { STEP_SHOUT_T } else { STEP_PUB_AND_INNER }
}

/// Step after the flat weights.
fn step_after_flat_weights(vk: &VkView<'_>) -> u8 {
    if vk.n_blocks() > 0 { STEP_SLIR_WEIGHTS } else { STEP_INNER_FINAL }
}

/// Move the block cursor to block `next`, or to `done_step` after the last block.
fn slir_advance(header: &mut [u8], state_buf: &mut [u8], next: usize, n_blocks: usize, done_step: u8) {
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    wr_u32(state_buf, ST_SLIR_PHASE, 0);
    wr_u32(state_buf, ST_SLIR_FLAG, 0);
    if next >= n_blocks {
        wr_u32(state_buf, ST_SLIR_BLK, 0);
        header[STAGE_CRANK_STEP] = done_step;
    } else {
        wr_u32(state_buf, ST_SLIR_BLK, next as u32);
    }
}

/// Fill `eq(r, .)` directly into `scratch[base_off .. base_off + (1 << r.len()) * 24]`
/// (LSB-first: bit `k` of index binds `r[k]`, zero stack!) using [`PreMulExt3`] for `half >= 4`.
#[inline(never)]
fn fill_eq_in_scratch(scratch: &mut [u8], base_off: usize, r: &[Ext3]) {
    wr_ext3(scratch, base_off, Ext3::ONE);
    for (var, &rv) in r.iter().enumerate() {
        let half = 1usize << var;
        if half >= 4 {
            let pre = PreMulExt3::new(rv);
            for idx in 0..half {
                let c = rd_ext3(scratch, base_off + idx * EXT3_BYTES);
                let hi = pre.mul(c);
                wr_ext3(scratch, base_off + (idx + half) * EXT3_BYTES, hi);
                wr_ext3(scratch, base_off + idx * EXT3_BYTES, c ^ hi);
            }
        } else {
            for idx in 0..half {
                let c = rd_ext3(scratch, base_off + idx * EXT3_BYTES);
                let hi = c * rv;
                wr_ext3(scratch, base_off + (idx + half) * EXT3_BYTES, hi);
                wr_ext3(scratch, base_off + idx * EXT3_BYTES, c ^ hi);
            }
        }
    }
}

/// Advance the in-place `eq(r, .)` table build at `buf[base_off..]` by at most `budget` entry
/// updates. `cursor` counts completed updates in layer order (layer `v` has `2^v` of them), so the
/// table is complete at `cursor == (1 << r.len()) - 1`. Returns the new cursor.
#[inline(never)]
fn fill_eq_resumable(
    buf: &mut [u8],
    base_off: usize,
    r: &[Ext3],
    mut cursor: usize,
    mut budget: usize,
) -> usize {
    let total = (1usize << r.len()) - 1;
    if cursor == 0 {
        wr_ext3(buf, base_off, Ext3::ONE);
    }
    while cursor < total && budget > 0 {
        let var = (usize::BITS - 1 - (cursor + 1).leading_zeros()) as usize;
        let half = 1usize << var;
        let start = cursor + 1 - half;
        let end = half.min(start + budget);
        let pre = PreMulExt3::new(r[var]);
        for idx in start..end {
            let c = rd_ext3(buf, base_off + idx * EXT3_BYTES);
            let hi = pre.mul(c);
            wr_ext3(buf, base_off + (idx + half) * EXT3_BYTES, hi);
            wr_ext3(buf, base_off + idx * EXT3_BYTES, c ^ hi);
        }
        budget -= end - start;
        cursor += end - start;
    }
    cursor
}

/// Evaluate `mle_u64(word, eq_64)` reading `eq_64` directly from `scratch[base_off..]` (zero stack).
#[inline]
fn mle_u64_from_scratch(mut word: u64, scratch: &[u8], base_off: usize) -> Ext3 {
    let mut acc = Ext3::ZERO;
    while word != 0 {
        let j = word.trailing_zeros() as usize;
        acc ^= rd_ext3(scratch, base_off + j * EXT3_BYTES);
        word &= word - 1;
    }
    acc
}

/// 6-bit binary carry-addition DP computing `(S_nc, S_c)` in `<= 18` `Ext3` multiplies (instead of 64!):
/// * `S_nc = sum_{x + s < 64} eq(a, x + s) * eq(b, x)`
/// * `S_c  = sum_{x + s >= 64} eq(a, (x + s) % 64) * eq(b, x)`
#[inline(never)]
fn dp_shift_add_6(a: &[Ext3; 6], b: &[Ext3; 6], s: u8) -> (Ext3, Ext3) {
    let mut nc = Ext3::ONE;
    let mut c = Ext3::ZERO;
    for k in 0..6 {
        let ak = a[k];
        let bk = b[k];
        let p11 = ak * bk;
        let p10 = ak ^ p11;
        let p01 = bk ^ p11;
        let p_eq = Ext3::ONE ^ ak ^ bk; // p00 ^ p11 = (1 ^ ak ^ bk ^ p11) ^ p11
        if ((s >> k) & 1) == 0 {
            if k == 0 {
                nc = p_eq;
                c = Ext3::ZERO;
            } else {
                let n_nc = (nc * p_eq) ^ (c * p10);
                let n_c = c * p01;
                nc = n_nc;
                c = n_c;
            }
        } else if k == 0 {
            nc = p10;
            c = p01;
        } else {
            let n_nc = nc * p10;
            let n_c = (nc * p01) ^ (c * p_eq);
            nc = n_nc;
            c = n_c;
        }
    }
    (nc, c)
}

/// Compute `shift_bilinear(op)` using `O(6)` carry-DP for `Sll`/`Srl`/`Rotr64` (~15 muls instead
/// of 64!) and exact closed-form shortcuts for `Id`, `Srl(63)`, `Sar(63)`.
fn shift_bilinear_scratch(op: LeanShiftOp, r_j: &[Ext3; 6], rho_j: &[Ext3; 6], scratch: &[u8]) -> Ext3 {
    match op {
        LeanShiftOp::Id => eq_eval(r_j, rho_j),
        LeanShiftOp::Sll(0) | LeanShiftOp::Srl(0) | LeanShiftOp::Sar(0) => eq_eval(r_j, rho_j),
        LeanShiftOp::Sll(s) if s >= 64 => Ext3::ZERO,
        LeanShiftOp::Srl(s) if s >= 64 => Ext3::ZERO,
        LeanShiftOp::Srl(63) => {
            rd_ext3(scratch, SCR_EQ_R_J) * rd_ext3(scratch, SCR_EQ_RHO_J + 63 * EXT3_BYTES)
        }
        LeanShiftOp::Sar(63) => rd_ext3(scratch, SCR_EQ_RHO_J + 63 * EXT3_BYTES),
        LeanShiftOp::Sll(s) => dp_shift_add_6(r_j, rho_j, s).0,
        LeanShiftOp::Srl(s) => dp_shift_add_6(rho_j, r_j, s).0,
        LeanShiftOp::Rotr64(s) => {
            let s = s & 63;
            if s == 0 {
                eq_eval(r_j, rho_j)
            } else {
                let (nc, c) = dp_shift_add_6(rho_j, r_j, s);
                nc ^ c
            }
        }
        _ => {
            let mut acc = Ext3::ZERO;
            for dst in 0..64 {
                if let Some(src) = op.src_bit(dst) {
                    let er = rd_ext3(scratch, SCR_EQ_R_J + dst * EXT3_BYTES);
                    let erho = rd_ext3(scratch, SCR_EQ_RHO_J + src * EXT3_BYTES);
                    acc ^= er * erho;
                }
            }
            acc
        }
    }
}

/// Compact 12-entry memoization cache (~312 B on stack) for `shift_bilinear_scratch`.
struct SmallShiftCache {
    keys: [u16; 12],
    vals: [Ext3; 12],
    len: usize,
}

impl SmallShiftCache {
    const fn new() -> Self {
        Self { keys: [0; 12], vals: [Ext3::ZERO; 12], len: 0 }
    }

    #[inline]
    fn get(&mut self, op: LeanShiftOp, r_j: &[Ext3; 6], rho_j: &[Ext3; 6], scratch: &[u8]) -> Ext3 {
        let key = op.pack_u16();
        for i in 0..self.len {
            if self.keys[i] == key {
                return self.vals[i];
            }
        }
        let v = shift_bilinear_scratch(op, r_j, rho_j, scratch);
        if self.len < 12 {
            self.keys[self.len] = key;
            self.vals[self.len] = v;
            self.len += 1;
        }
        v
    }
}

/// Build the disjoint coset domain `e_d + span(e_0, ..., e_{d-1})` directly into scratch
/// using only 320 B of stack (two `[GF2_64; 20]`).
#[inline(never)]
fn store_disjoint_dom_in_scratch(scratch: &mut [u8], d: usize, steps: usize) {
    let mut basis = [GF2_64::ZERO; DOM_W];
    for i in 0..d {
        basis[i] = GF2_64::new(1u64 << i);
    }
    let mut cur_shift = GF2_64::new(1u64 << d);
    let mut cur_len = d;
    for step in 0..steps {
        let g0_inv = basis[0].inverse();
        let s = cur_shift * g0_inv;
        scratch[SCR_DOM_SH + step * 8..SCR_DOM_SH + (step + 1) * 8].copy_from_slice(&s.0.to_le_bytes());
        let mut next_basis = [GF2_64::ZERO; DOM_W];
        for i in 0..DOM_W {
            let w_bits = if i + 1 < cur_len {
                let w = basis[i + 1] * g0_inv;
                next_basis[i] = w.square() ^ w;
                w.0
            } else {
                0
            };
            let off = SCR_DOM_TW + (step * DOM_W + i) * 8;
            scratch[off..off + 8].copy_from_slice(&w_bits.to_le_bytes());
        }
        cur_shift = s.square() ^ s;
        basis = next_basis;
        cur_len -= 1;
    }
}

#[inline(always)]
fn dom_twiddle_scratch(scratch: &[u8], step: usize, mut j: usize) -> GF2_64 {
    let mut acc = rd_u64(scratch, SCR_DOM_SH + step * 8);
    let row_base = SCR_DOM_TW + step * DOM_W * 8;
    while j != 0 {
        let bit = j.trailing_zeros() as usize;
        acc ^= rd_u64(scratch, row_base + bit * 8);
        j &= j - 1;
    }
    GF2_64(acc)
}

/// Evaluate ALL 64 Frobenius steps of Wiedemann-tower Galois–Vandermonde Ring-Switching LHS
/// in ONLY 16 outer iterations using the exact `T_4 = GF(2^16)` Frobenius decomposition
/// `i = r + 16 * q` (`r in 0..16`, `q in 0..4`):
/// * Since `beta_{u_lo} in T_4` is fixed by `x -> x^(2^16)`, folding the inner 4 tower layers
///   (`64 -> 4`) happens only **16 times** (instead of 64) and `s_work[0..64]` is squared only
///   **15 times** (`960` `Ext3::square` instead of `4,032` — **4.2x fewer!**).
/// * The 4 high-limb combinations `q = 0, 1, 2, 3` come from 4-element `frob16` / `frob32` maps!
#[inline(never)]
fn ring_switch_lhs_d4_in_scratch(scratch: &mut [u8], alpha: Ext3) -> Ext3 {
    let pre_alpha = PreMulExt3::new(alpha);
    let mut t = [Ext3::ZERO; 32];
    let mut acc0 = Ext3::ZERO;
    let mut acc1 = Ext3::ZERO;
    let mut acc2 = Ext3::ZERO;
    let mut acc3 = Ext3::ZERO;
    let mut ap = Ext3::ONE;

    #[inline(always)]
    fn fold_top4(a: [Ext3; 4]) -> Ext3 {
        (a[0] ^ a[1].mul_x4()) ^ (a[2] ^ a[3].mul_x4()).mul_x5()
    }

    for r in 0..16 {
        // Fold inner 4 tower layers (`T_0..T_4`: `64 -> 32 -> 16 -> 8 -> 4`).
        for k in 0..32 {
            let s0 = rd_ext3(scratch, SCR_S_WORK + (2 * k) * EXT3_BYTES);
            let s1 = rd_ext3(scratch, SCR_S_WORK + (2 * k + 1) * EXT3_BYTES);
            t[k] = s0 ^ s1.mul_x0();
        }
        for k in 0..16 {
            t[k] = t[2 * k] ^ t[2 * k + 1].mul_x1();
        }
        for k in 0..8 {
            t[k] = t[2 * k] ^ t[2 * k + 1].mul_x2();
        }
        let a0 = [
            t[0] ^ t[1].mul_x3(),
            t[2] ^ t[3].mul_x3(),
            t[4] ^ t[5].mul_x3(),
            t[6] ^ t[7].mul_x3(),
        ];
        let a1 = [a0[0].frob16(), a0[1].frob16(), a0[2].frob16(), a0[3].frob16()];
        let a2 = [a0[0].frob32(), a0[1].frob32(), a0[2].frob32(), a0[3].frob32()];
        let a3 = [a1[0].frob32(), a1[1].frob32(), a1[2].frob32(), a1[3].frob32()];

        let i0 = fold_top4(a0);
        let i1 = fold_top4(a1);
        let i2 = fold_top4(a2);
        let i3 = fold_top4(a3);

        if r == 0 {
            acc0 ^= i0;
            acc1 ^= i1;
            acc2 ^= i2;
            acc3 ^= i3;
        } else {
            let pre_ap = PreMulExt3::new(ap);
            acc0 ^= pre_ap.mul(i0);
            acc1 ^= pre_ap.mul(i1);
            acc2 ^= pre_ap.mul(i2);
            acc3 ^= pre_ap.mul(i3);
        }

        if r + 1 < 16 {
            ap = pre_alpha.mul(ap);
            for u in 0..64 {
                let off = SCR_S_WORK + u * EXT3_BYTES;
                let sq = rd_ext3(scratch, off).square();
                wr_ext3(scratch, off, sq);
            }
        }
    }

    // `ap` is now `alpha^15`, so `alpha^16 = pre_alpha.mul(ap)`!
    let a16 = pre_alpha.mul(ap);
    let a32 = a16 * a16;
    let a48 = a32 * a16;
    acc0 ^ (a16 * acc1) ^ (a32 * acc2) ^ (a48 * acc3)
}

fn read_proof_ext3(proof: &[u8], cursor: &mut usize) -> Result<Ext3, u32> {
    let end = cursor.checked_add(EXT3_BYTES).ok_or(ERR_PROOF_FORMAT)?;
    let slice = proof.get(*cursor..end).ok_or(ERR_PROOF_FORMAT)?;
    *cursor = end;
    Ok(Ext3::from_bytes(slice.try_into().unwrap()))
}

fn read_proof_digest(proof: &[u8], cursor: &mut usize) -> Result<Digest, u32> {
    let end = cursor.checked_add(32).ok_or(ERR_PROOF_FORMAT)?;
    let slice = proof.get(*cursor..end).ok_or(ERR_PROOF_FORMAT)?;
    *cursor = end;
    Ok(slice.try_into().unwrap())
}

fn read_proof_u64(proof: &[u8], cursor: &mut usize) -> Result<u64, u32> {
    let end = cursor.checked_add(8).ok_or(ERR_PROOF_FORMAT)?;
    let slice = proof.get(*cursor..end).ok_or(ERR_PROOF_FORMAT)?;
    *cursor = end;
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

/// Advance the deterministic verifier cursor inside `stage` by ONE atomic sub-step.
/// Multiple sub-steps can be packed into a single `OP_VERIFY_CRANK` transaction (`max_steps`).
///
/// `row_chunk` is the number of rows one `STEP_WPRG_WEIGHTS` step evaluates; `0` selects
/// [`DEFAULT_ROW_CHUNK`], or [`DEFAULT_TAIL_ROW_CHUNK`] for a circuit with a scratch tail.
pub fn verify_crank_step<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    row_chunk: usize,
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
    if stage.len() < STAGE_PAYLOAD_OFF + proof_len + vk.wprg.scratch_tail_bytes() {
        return Err(ERR_PROOF_FORMAT);
    }
    let row_chunk = match (row_chunk, tailed) {
        (0, false) => DEFAULT_ROW_CHUNK,
        (0, true) => DEFAULT_TAIL_ROW_CHUNK,
        (n, _) => n,
    };
    let step = stage[STAGE_CRANK_STEP];
    stage[STAGE_PHASE] = PHASE_VERIFYING;

    match step {
        STEP_OUTER => {
            crank_outer(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_SHOUT_T => {
            crank_shout_t(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_SHOUT_GKR => {
            crank_shout_gkr(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_PUB_AND_INNER => {
            crank_pub_and_inner(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_WPRG_WEIGHTS => {
            if tailed {
                crank_wprg_weights_bucketed(vk, stage, proof_len, row_chunk)?;
            } else {
                crank_wprg_weights(vk, stage, proof_len, row_chunk)?;
            }
            Ok(false)
        }
        STEP_OUTER_EQ if tailed => {
            crank_outer_eq(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_OUTER_CONST if tailed => {
            crank_outer_const(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_INNER_EQ if tailed => {
            crank_inner_eq(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_WEIGHT_FOLD if tailed => {
            crank_weight_fold(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_SLIR_CONST if vk.n_blocks() > 0 => {
            crank_slir_const(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_SLIR_WEIGHTS if vk.n_blocks() > 0 => {
            crank_slir_weights(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_INNER_FINAL => {
            crank_inner_final(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_RING_SWITCH => {
            crank_ring_switch(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_BF_SUMCHECK => {
            crank_bf_sumcheck(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_BF_WFINAL => {
            crank_bf_wfinal_and_pow(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_TREE0_LEAVES => {
            crank_tree0_leaves(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_TREE0_MERKLE => {
            crank_tree0_merkle(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_INNER_TREES => {
            crank_inner_tree(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_FINAL_CHECK => {
            crank_final_check(vk, stage, proof_len)?;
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

/// `(header, state, fixed scratch, proof, scratch tail)`.
#[inline(always)]
fn split_stage(
    stage: &mut [u8],
    proof_len: usize,
) -> (&mut [u8], &mut [u8], &mut [u8], &[u8], &mut [u8]) {
    let (head_state_scr, proof_full) = stage.split_at_mut(STAGE_PAYLOAD_OFF);
    let (head_state, scratch) = head_state_scr.split_at_mut(STAGE_SCRATCH_OFF);
    let (header, state_buf) = head_state.split_at_mut(STAGE_STATE_OFF);
    let (proof, tail) = proof_full.split_at_mut(proof_len);
    (header, state_buf, scratch, &*proof, tail)
}

/// Split layout-A scratch into the part holding the two 64-entry tables and the table region.
#[inline(always)]
fn split_tables<'a>(
    vk: &VkView<'_>,
    scratch: &'a mut [u8],
    tail: &'a mut [u8],
) -> Result<(&'a mut [u8], &'a mut [u8]), u32> {
    if vk.wprg.needs_scratch_tail() {
        if tail.len() < vk.wprg.scratch_tail_bytes() {
            return Err(ERR_PROOF_FORMAT);
        }
        Ok((scratch, tail))
    } else {
        Ok(scratch.split_at_mut(SCR_SMALL_BYTES))
    }
}

/// `sum_{i in lo..next} eq_r_i[i] * (mle(ca_i) + gamma * mle(cb_i) + gamma^2 * mle(cc_i))`, where
/// `next <= hi` is the first row not reached within `budget` work units (a row costs `2`, a
/// non-empty sparse side `8`, the row's `Ext3` multiplication `14`). Returns `(sum, next)`.
///
/// The 64 entries of `eq(r_j, .)` sum to one, so a constant with more than 32 set bits is
/// evaluated through its complement, and an all-ones constant costs no multiplication.
#[inline(never)]
fn const_sum_rows(
    vk: &VkView<'_>,
    small: &[u8],
    tbl: &[u8],
    lo: usize,
    hi: usize,
    gamma_word: Ext3,
    budget: usize,
) -> (Ext3, usize) {
    let pre_gamma = PreMulExt3::new(gamma_word);
    let pre_g2 = PreMulExt3::new(gamma_word * gamma_word);
    // `dense[side]` collects `eq_r_i[i]` of the rows whose side constant went through its
    // complement; `sum` collects `eq_r_i[i] * (sparse parts)`.
    let mut dense = [Ext3::ZERO; 3];
    let mut sum = Ext3::ZERO;
    let mut spent = 0usize;
    let mut i = lo;
    while i < hi && spent < budget {
        spent += 2;
        let c = vk.wprg.row_consts(i);
        if (c[0] | c[1] | c[2]) != 0 {
            let ei = rd_ext3(tbl, TBL_EQ_R_I + i * EXT3_BYTES);
            let mut row_acc = Ext3::ZERO;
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
                let m = mle_u64_from_scratch(word, small, SCR_EQ_R_J);
                row_acc ^= match side {
                    0 => m,
                    1 => pre_gamma.mul(m),
                    _ => pre_g2.mul(m),
                };
                any = true;
                spent += 8;
            }
            if any {
                sum ^= ei * row_acc;
                spent += 14;
            }
        }
        i += 1;
    }
    (sum ^ dense[0] ^ pre_gamma.mul(dense[1]) ^ pre_g2.mul(dense[2]), i)
}

#[inline(never)]
fn crank_outer<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let vk_digest: Digest = stage[STAGE_VK_DIGEST..STAGE_VK_DIGEST + 32].try_into().unwrap();
    let statements_root: Digest = stage[STAGE_STATEMENTS_ROOT..STAGE_STATEMENTS_ROOT + 32].try_into().unwrap();
    let tier = stage[STAGE_TIER];
    let batch_count = rd_u16(stage, STAGE_BATCH_COUNT);
    let log_b = stage_log_b(stage)?;
    let (header, state_buf, scratch, proof, tail) = split_stage(stage, proof_len);
    let (small, tbl) = split_tables(vk, scratch, tail)?;
    validate_proof_prefix(h, vk, tier, batch_count, &statements_root, proof)?;

    let wv_s = vk.wprg.word_vars();
    let rv_s = vk.row_vars();
    let wv_total = wv_s + log_b;
    let params = BaseFoldParams::everyday80(wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let root0: Digest = proof[12..44].try_into().unwrap();
    let (_, pub_blocks) = parse_batched_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let mut cur = PROOF_HEADER_BYTES + pub_blocks.len();

    let mut t = KeccakTranscript::new(h, b"solana-keccak-slab");
    t.absorb_digest(h, TAG_VK, &vk_digest);
    t.absorb_digest(h, TAG_PUB_IO, &statements_root);
    t.absorb_u64(h, TAG_BATCH, batch_count as u64);
    t.absorb(h, TAG_PARAMS, &params.descriptor());
    t.absorb_digest(h, TAG_ROOT0, &root0);

    // 1. WPRG Outer Zerocheck (`6 + rv_s + log_b + 1` degree-3 rounds).
    let mut tau_j = [Ext3::ZERO; 6];
    let mut tau_i = [Ext3::ZERO; MAX_ROW_VARS];
    let mut tau_b = [Ext3::ZERO; MAX_LOG_BATCH];
    t.fill_challenges(h, &mut tau_j);
    t.fill_challenges(h, &mut tau_i[..rv_s]);
    t.fill_challenges(h, &mut tau_b[..log_b]);

    let outer_vars = 6 + rv_s + log_b + 1;
    let mut r_outer = [Ext3::ZERO; 6 + MAX_ROW_VARS_TOTAL + 1];
    let mut outer_claim = Ext3::ZERO;
    for r_slot in r_outer.iter_mut().take(outer_vars) {
        let g0 = read_proof_ext3(proof, &mut cur)?;
        let g2 = read_proof_ext3(proof, &mut cur)?;
        let g3 = read_proof_ext3(proof, &mut cur)?;
        t.absorb_ext3(h, TAG_OUTER_RD, &[g0, g2, g3]);
        let r = t.challenge_ext3(h);
        outer_claim = deg3_next_claim(outer_claim, g0, g2, g3, r);
        *r_slot = r;
    }

    let va = read_proof_ext3(proof, &mut cur)?;
    let vb = read_proof_ext3(proof, &mut cur)?;
    let vc = read_proof_ext3(proof, &mut cur)?;
    t.absorb_ext3(h, TAG_OUTER_FIN, &[va, vb, vc]);
    let gamma_word = t.challenge_nonzero_ext3(h);

    let r_j: [Ext3; 6] = r_outer[0..6].try_into().unwrap();
    let r_i = &r_outer[6..6 + rv_s];
    let r_b = &r_outer[6 + rv_s..6 + rv_s + log_b];
    let r_rb = r_outer[6 + rv_s + log_b];
    if r_rb.is_zero() || r_rb == Ext3::ONE {
        return Err(ERR_OUTER_SUMCHECK);
    }
    let scale_data = Ext3::ONE ^ r_rb;
    let i_dot = prefix_eq_dot(&tau_i[..rv_s], r_i, vk.row_span());
    let b_dot = eq_eval(&tau_b[..log_b], r_b);
    let e_eval = scale_data * eq_eval(&tau_j, &r_j) * i_dot * b_dot;
    if outer_claim != e_eval * ((va * vb) ^ vc) {
        return Err(ERR_OUTER_SUMCHECK);
    }

    // 2. Populate `eq_r_j` & `eq_r_i` directly in scratch and compute `const_sum`
    //    (identical across all `B` instances since `sum_{inst} eq(r_b, inst) == 1` in char 2!).
    //    A circuit with a scratch tail defers both to `STEP_OUTER_EQ` / `STEP_OUTER_CONST`.
    fill_eq_in_scratch(small, SCR_EQ_R_J, &r_j);
    let g2 = gamma_word * gamma_word;
    let word_claim = va ^ (gamma_word * vb) ^ (g2 * vc);
    let tailed = vk.wprg.needs_scratch_tail();
    let word_target = if tailed {
        wr_ext3(state_buf, ST_CONST_ACC, Ext3::ZERO);
        word_claim
    } else {
        let (_, fv) = vk.flat_region();
        fill_eq_in_scratch(tbl, TBL_EQ_R_I, &r_i[..fv]);
        let (const_sum, _) =
            const_sum_rows(vk, small, tbl, 0, vk.wprg.num_and_rows, gamma_word, usize::MAX);
        word_claim ^ (scale_data * flat_scale(vk, r_i) * const_sum)
    };

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_GAMMA_WORD, gamma_word);
    wr_ext3(state_buf, ST_SCALE_DATA, scale_data);
    wr_ext3(state_buf, ST_R_RB, r_rb);
    // Stash `word_target` in `ST_W_DATA_ACC` until `STEP_PUB_AND_INNER` consumes it.
    wr_ext3(state_buf, ST_W_DATA_ACC, word_target);
    for k in 0..6 {
        wr_ext3(state_buf, ST_R_J + k * EXT3_BYTES, r_j[k]);
    }
    for k in 0..rv_s {
        wr_ext3(state_buf, ST_R_I + k * EXT3_BYTES, r_i[k]);
    }
    for k in 0..log_b {
        wr_ext3(state_buf, ST_R_B + k * EXT3_BYTES, r_b[k]);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    wr_u32(state_buf, ST_SLIR_BLK, 0);
    wr_u32(state_buf, ST_SLIR_PHASE, 0);
    wr_u32(state_buf, ST_SLIR_FLAG, 0);
    header[STAGE_CRANK_STEP] = if tailed {
        STEP_OUTER_EQ
    } else if vk.n_blocks() > 0 {
        STEP_SLIR_CONST
    } else {
        step_after_consts(vk)
    };
    Ok(())
}

/// `STEP_OUTER_EQ`: build `eq(r_i, .)` in the scratch tail, [`EQ_FILL_CHUNK`] entries per step.
#[inline(never)]
fn crank_outer_eq(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let (_, fv) = vk.flat_region();
    let cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage(stage, proof_len);
    let (_small, tbl) = split_tables(vk, scratch, tail)?;
    let r_i = load_r_i(state_buf, fv);
    let cursor = fill_eq_resumable(tbl, TBL_EQ_R_I, &r_i[..fv], cursor, EQ_FILL_CHUNK);
    if cursor + 1 >= (1usize << fv) {
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = STEP_OUTER_CONST;
    } else {
        wr_u32(header, STAGE_ROW_CURSOR, cursor as u32);
    }
    Ok(())
}

/// `STEP_OUTER_CONST`: accumulate the row-constant sum, [`CONST_STEP_BUDGET`] work units per step,
/// then fold it into the word target left in `ST_W_DATA_ACC` by `STEP_OUTER`.
#[inline(never)]
fn crank_outer_const(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let lo = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage(stage, proof_len);
    let (small, tbl) = split_tables(vk, scratch, tail)?;
    let gamma_word = rd_ext3(state_buf, ST_GAMMA_WORD);
    let (part, hi) =
        const_sum_rows(vk, small, tbl, lo, vk.wprg.num_and_rows, gamma_word, CONST_STEP_BUDGET);
    let acc = rd_ext3(state_buf, ST_CONST_ACC) ^ part;
    if hi >= vk.wprg.num_and_rows {
        let scale_data = rd_ext3(state_buf, ST_SCALE_DATA);
        let r_i = load_r_i(state_buf, vk.row_vars());
        let scale = scale_data * flat_scale(vk, &r_i[..vk.row_vars()]);
        let word_target = rd_ext3(state_buf, ST_W_DATA_ACC) ^ (scale * acc);
        wr_ext3(state_buf, ST_W_DATA_ACC, word_target);
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] =
            if vk.n_blocks() > 0 { STEP_SLIR_CONST } else { step_after_consts(vk) };
    } else {
        wr_ext3(state_buf, ST_CONST_ACC, acc);
        wr_u32(header, STAGE_ROW_CURSOR, hi as u32);
    }
    Ok(())
}

#[inline(never)]
fn crank_shout_t<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, tail) = split_stage(stage, proof_len);
    let (small, tbl) = split_tables(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w(vk);
    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );

    let rvars_total = vk.shout.read_vars() + log_b;
    let log_t = vk.shout.log_table;
    let mut tau_k_shout = [Ext3::ZERO; MAX_SHOUT_RVARS_TOTAL];
    let mut tau_j_shout = [Ext3::ZERO; 6];
    t.fill_challenges(h, &mut tau_k_shout[..rvars_total]);
    t.fill_challenges(h, &mut tau_j_shout);

    let shout_v_read = read_proof_ext3(proof, &mut cur)?;
    t.absorb_ext3(h, TAG_SHOUT_VREAD, &[shout_v_read]);

    let mut r_t = [Ext3::ZERO; 8];
    let mut t_claim = shout_v_read;
    for slot in r_t.iter_mut().take(log_t) {
        let c0 = read_proof_ext3(proof, &mut cur)?;
        let c2 = read_proof_ext3(proof, &mut cur)?;
        t.absorb_ext3(h, TAG_SHOUT_T_RD, &[c0, c2]);
        let r = t.challenge_ext3(h);
        t_claim = quad_next_claim(t_claim, c0, c2, r);
        *slot = r;
    }
    let ek_val = read_proof_ext3(proof, &mut cur)?;
    t.absorb_ext3(h, TAG_SHOUT_EK, &[ek_val]);

    // Single-pass bit-transposed `T~(r_t, tau_j_shout)` using stack-resident `[Ext3; 64]`
    // accumulators (zero bounds checks on inner bit loop -> saves ~155k CU on dense S-box tables!).
    fill_eq_in_scratch(small, SCR_EQ_RHO_J, &tau_j_shout);
    fill_eq_in_scratch(tbl, rho_w_off, &r_t[..log_t]);
    let t_mle = eval_shout_table_mle_from_scratch(vk, small, tbl, rho_w_off);
    if t_claim != t_mle * ek_val {
        return Err(ERR_SHOUT_SUMCHECK);
    }

    for b in 0..log_t {
        wr_ext3(tbl, rho_w_off + (TBL_SHOUT_R_T_ENTRY + b) * EXT3_BYTES, r_t[b]);
    }
    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_SHOUT_VREAD, shout_v_read);
    wr_ext3(state_buf, ST_SHOUT_EK, ek_val);
    for k in 0..6 {
        wr_ext3(state_buf, ST_TAU_J_SHOUT + k * EXT3_BYTES, tau_j_shout[k]);
    }
    for k in 0..rvars_total {
        wr_ext3(state_buf, ST_TAU_K_SHOUT + k * EXT3_BYTES, tau_k_shout[k]);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_SHOUT_GKR;
    Ok(())
}

#[inline(never)]
fn crank_shout_gkr<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, tail) = split_stage(stage, proof_len);
    let (_small, tbl) = split_tables(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w(vk);
    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );

    let rvars_total = vk.shout.read_vars() + log_b;
    let log_t = vk.shout.log_table;
    let depth = vk.shout.gkr_depth();
    let ek_val = rd_ext3(state_buf, ST_SHOUT_EK);

    let mut cur_z = [Ext3::ZERO; MAX_SHOUT_RVARS_TOTAL + 3];
    for k in 0..rvars_total {
        cur_z[k] = rd_ext3(state_buf, ST_TAU_K_SHOUT + k * EXT3_BYTES);
    }
    let mut cur_z_len = rvars_total;
    let mut cur_claim = ek_val;
    for _layer in 0..depth {
        let mut r_layer = [Ext3::ZERO; MAX_SHOUT_RVARS_TOTAL + 3];
        let mut sc = cur_claim;
        for slot in r_layer.iter_mut().take(cur_z_len) {
            let g0 = read_proof_ext3(proof, &mut cur)?;
            let g2 = read_proof_ext3(proof, &mut cur)?;
            let g3 = read_proof_ext3(proof, &mut cur)?;
            t.absorb_ext3(h, TAG_SHOUT_GKR_RD, &[g0, g2, g3]);
            let r = t.challenge_ext3(h);
            sc = deg3_next_claim(sc, g0, g2, g3, r);
            *slot = r;
        }
        let left = read_proof_ext3(proof, &mut cur)?;
        let right = read_proof_ext3(proof, &mut cur)?;
        t.absorb_ext3(h, TAG_SHOUT_GKR_LR, &[left, right]);
        if sc != eq_eval(&cur_z[..cur_z_len], &r_layer[..cur_z_len]) * left * right {
            return Err(ERR_SHOUT_SUMCHECK);
        }
        let chal = t.challenge_ext3(h);
        cur_claim = left ^ (chal * (left ^ right));
        for pos in (0..cur_z_len).rev() {
            cur_z[pos + 1] = r_layer[pos];
        }
        cur_z[0] = chal;
        cur_z_len += 1;
    }

    let mut const_leaf = Ext3::ZERO;
    for b in 0..log_t {
        let r_tb = rd_ext3(tbl, rho_w_off + (TBL_SHOUT_R_T_ENTRY + b) * EXT3_BYTES);
        const_leaf ^= eq_at_index(&cur_z[..depth], b) * (Ext3::ONE ^ r_tb);
    }
    let shout_addr_target = cur_claim ^ const_leaf;

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_SHOUT_ADDR, shout_addr_target);
    for k in 0..depth {
        wr_ext3(state_buf, ST_R_GKR_B + k * EXT3_BYTES, cur_z[k]);
    }
    for k in 0..rvars_total {
        wr_ext3(state_buf, ST_R_GKR_K + k * EXT3_BYTES, cur_z[depth + k]);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_PUB_AND_INNER;
    Ok(())
}

#[inline(never)]
fn crank_pub_and_inner<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let wv_s = vk.wprg.word_vars();
    let log_b = stage_log_b(stage)?;
    let batch_count = 1usize << log_b;
    let wv_total = wv_s + log_b;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, tail) = split_stage(stage, proof_len);
    let (small, tbl) = split_tables(vk, scratch, tail)?;
    let (_, pub_blocks) = parse_batched_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );
    let word_target = rd_ext3(state_buf, ST_W_DATA_ACC);
    let shout_v_read = if vk.shout.enabled() { rd_ext3(state_buf, ST_SHOUT_VREAD) } else { Ext3::ZERO };
    let shout_addr_target = if vk.shout.enabled() { rd_ext3(state_buf, ST_SHOUT_ADDR) } else { Ext3::ZERO };

    // Batched Public I/O target across `B = 2^{log_b}` instances using scratch slot `SCR_EQ_RHO_J`.
    let mut tau_j_pub = [Ext3::ZERO; 6];
    t.fill_challenges(h, &mut tau_j_pub);
    let eta_pub = t.challenge_nonzero_ext3(h);
    let eta_batch = t.challenge_nonzero_ext3(h);
    fill_eq_in_scratch(small, SCR_EQ_RHO_J, &tau_j_pub);

    let pre_eta_pub = PreMulExt3::new(eta_pub);
    let pre_eta_batch = PreMulExt3::new(eta_batch);
    let mut pub_target = Ext3::ZERO;
    let mut eta_b_pow = Ext3::ONE;
    let mut pos = 0usize;
    for _inst in 0..batch_count {
        let num_pub = rd_u16(pub_blocks, pos) as usize;
        let blk = &pub_blocks[pos..pos + 2 + 10 * num_pub];
        let mut inst_acc = Ext3::ZERO;
        let mut eta_p_pow = Ext3::ONE;
        for p in 0..num_pub {
            let val = rd_u64(blk, 2 + 10 * p + 2);
            if val != 0 {
                inst_acc ^= eta_p_pow * mle_u64_from_scratch(val, small, SCR_EQ_RHO_J);
            }
            eta_p_pow = pre_eta_pub.mul(eta_p_pow);
        }
        pub_target ^= eta_b_pow * inst_acc;
        eta_b_pow = pre_eta_batch.mul(eta_b_pow);
        pos += 2 + 10 * num_pub;
    }

    // Unified Inner Sumcheck (`6 + wv_total + 1` degree-2 rounds on `M`).
    let beta_sv = t.challenge_nonzero_ext3(h);
    let beta_sa = t.challenge_nonzero_ext3(h);
    let beta_shi = t.challenge_nonzero_ext3(h);
    let beta_pub = t.challenge_nonzero_ext3(h);

    let mut inner_claim = word_target ^ (beta_pub * pub_target);
    if vk.shout.enabled() {
        inner_claim ^= (beta_sv * shout_v_read) ^ (beta_sa * shout_addr_target);
    }

    // HVZK mask: the committed mask's hypercube sum `G`, then `lambda`.
    let mask_sum = read_proof_ext3(proof, &mut cur)?;
    t.absorb_ext3(h, TAG_ZK_MASK_SUM, &[mask_sum]);
    let zk_lambda = t.challenge_nonzero_ext3(h);
    inner_claim ^= zk_lambda * mask_sum;

    let inner_vars = 6 + wv_total + 1;
    let mut rho = [Ext3::ZERO; 6 + MAX_WORD_VARS_TOTAL + 1];
    for slot in rho.iter_mut().take(inner_vars) {
        let c0 = read_proof_ext3(proof, &mut cur)?;
        let c2 = read_proof_ext3(proof, &mut cur)?;
        t.absorb_ext3(h, TAG_INNER_RD, &[c0, c2]);
        let r = t.challenge_ext3(h);
        inner_claim = quad_next_claim(inner_claim, c0, c2, r);
        *slot = r;
    }
    let seg_val = read_proof_ext3(proof, &mut cur)?;
    t.absorb_ext3(h, TAG_SEG_VAL, &[seg_val]);
    let mask_eval = read_proof_ext3(proof, &mut cur)?;
    t.absorb_ext3(h, TAG_ZK_MASK_EVAL, &[mask_eval]);
    let rho_b = rho[6 + wv_total];
    if rho_b.is_zero() || rho_b == Ext3::ONE {
        return Err(ERR_INNER_SUMCHECK);
    }

    // Precompute `eq_rho_j` (`64`) and `eq_rho_w` (`1 << wv_s`, rank-1 collapsed across `B`!).
    // A circuit with a scratch tail builds `eq_rho_w` in `STEP_INNER_EQ`.
    let tailed = vk.wprg.needs_scratch_tail();
    fill_eq_in_scratch(small, SCR_EQ_RHO_J, &rho[0..6]);
    if !tailed {
        fill_eq_in_scratch(tbl, tbl_eq_rho_w(vk), &rho[6..6 + wv_s]);
    }

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_BETA_SV, beta_sv);
    wr_ext3(state_buf, ST_BETA_SA, beta_sa);
    wr_ext3(state_buf, ST_BETA_SHI, beta_shi);
    wr_ext3(state_buf, ST_BETA_PUB, beta_pub);
    wr_ext3(state_buf, ST_ETA_PUB, eta_pub);
    wr_ext3(state_buf, ST_ETA_BATCH, eta_batch);
    wr_ext3(state_buf, ST_SEG_VAL, seg_val);
    wr_ext3(state_buf, ST_INNER_CLAIM, inner_claim);
    wr_ext3(state_buf, ST_W_DATA_ACC, Ext3::ZERO);
    wr_ext3(state_buf, ST_RHO_B, rho_b);
    wr_ext3(state_buf, ST_ZK_LAMBDA, zk_lambda);
    wr_ext3(state_buf, ST_ZK_G_EVAL, mask_eval);
    for k in 0..6 {
        wr_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES, rho[k]);
        wr_ext3(state_buf, ST_TAU_J_PUB + k * EXT3_BYTES, tau_j_pub[k]);
    }
    for k in 0..wv_total {
        wr_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES, rho[6 + k]);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    header[STAGE_CRANK_STEP] = if tailed { STEP_INNER_EQ } else { STEP_WPRG_WEIGHTS };
    Ok(())
}

/// `STEP_INNER_EQ`: build `eq(rho_w, .)` in the scratch tail, [`EQ_FILL_CHUNK`] entries per step,
/// then clear the weight buckets.
#[inline(never)]
fn crank_inner_eq(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let wv_s = vk.wprg.word_vars();
    let cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage(stage, proof_len);
    let (_small, tbl) = split_tables(vk, scratch, tail)?;
    let mut rho_w = [Ext3::ZERO; MAX_WORD_VARS_TOTAL];
    for k in 0..wv_s {
        rho_w[k] = rd_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES);
    }
    let cursor = fill_eq_resumable(tbl, tbl_eq_rho_w(vk), &rho_w[..wv_s], cursor, EQ_FILL_CHUNK);
    if cursor + 1 >= (1usize << wv_s) {
        let bk = tbl_buckets(vk);
        tbl[bk..bk + WEIGHT_BUCKETS * EXT3_BYTES].fill(0);
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = STEP_WPRG_WEIGHTS;
    } else {
        wr_u32(header, STAGE_ROW_CURSOR, cursor as u32);
    }
    Ok(())
}

/// `STEP_WPRG_WEIGHTS` for a circuit with a scratch tail: add `eq_r_i[i] * sum eq_rho_w[w]` of
/// every `(row, side, shift op)` group into that `(side, op)`'s bucket. The shift bilinears and
/// the side powers of `gamma` are applied once per bucket by `STEP_WEIGHT_FOLD`.
#[inline(never)]
fn crank_wprg_weights_bucketed(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    row_chunk: usize,
) -> Result<(), u32> {
    let row_cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, _state_buf, scratch, _proof, tail) = split_stage(stage, proof_len);
    let (_small, tbl) = split_tables(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w(vk);
    let bk_off = tbl_buckets(vk);
    let row_end = (row_cursor + row_chunk).min(vk.wprg.num_and_rows);

    for i in row_cursor..row_end {
        let ei = rd_ext3(tbl, TBL_EQ_R_I + i * EXT3_BYTES);
        let mut keys = [0u16; 8];
        let mut xors = [Ext3::ZERO; 8];
        let mut n = 0usize;
        for side in 0..3 {
            for t in vk.wprg.side_terms(i, side).chunks_exact(6) {
                let w = u32::from_le_bytes([t[0], t[1], t[2], t[3]]) as usize;
                let Some(amt) = bucket_amount(t[4], t[5]) else {
                    continue;
                };
                let slot = (side * 512 + (t[4] as usize) * 64 + amt as usize) as u16;
                let eq_w = rd_ext3(tbl, rho_w_off + w * EXT3_BYTES);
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
                    let off = bk_off + (slot as usize) * EXT3_BYTES;
                    let cur = rd_ext3(tbl, off);
                    wr_ext3(tbl, off, cur ^ (ei * eq_w));
                }
            }
        }
        if n >= 3 {
            let pre_ei = PreMulExt3::new(ei);
            for k in 0..n {
                let off = bk_off + (keys[k] as usize) * EXT3_BYTES;
                let cur = rd_ext3(tbl, off);
                wr_ext3(tbl, off, cur ^ pre_ei.mul(xors[k]));
            }
        } else {
            for k in 0..n {
                let off = bk_off + (keys[k] as usize) * EXT3_BYTES;
                let cur = rd_ext3(tbl, off);
                wr_ext3(tbl, off, cur ^ (ei * xors[k]));
            }
        }
    }

    if row_end >= vk.wprg.num_and_rows {
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = STEP_WEIGHT_FOLD;
    } else {
        wr_u32(header, STAGE_ROW_CURSOR, row_end as u32);
    }
    Ok(())
}

/// `STEP_WEIGHT_FOLD`: for each shift op with a non-empty bucket, add
/// `shift_bilinear(op) * (b_A + gamma * b_B + gamma^2 * b_C)` to the data weight,
/// [`FOLD_OPS_PER_STEP`] ops per step, then scale the total by `scale_data`.
#[inline(never)]
fn crank_weight_fold(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let mut slot = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage(stage, proof_len);
    let (small, tbl) = split_tables(vk, scratch, tail)?;
    let bk_off = tbl_buckets(vk);

    let gamma_word = rd_ext3(state_buf, ST_GAMMA_WORD);
    let pre_gamma = PreMulExt3::new(gamma_word);
    let pre_g2 = PreMulExt3::new(gamma_word * gamma_word);
    let mut r_j = [Ext3::ZERO; 6];
    let mut rho_j = [Ext3::ZERO; 6];
    for k in 0..6 {
        r_j[k] = rd_ext3(state_buf, ST_R_J + k * EXT3_BYTES);
        rho_j[k] = rd_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES);
    }

    let mut acc = Ext3::ZERO;
    let mut folded = 0usize;
    while slot < 512 && folded < FOLD_OPS_PER_STEP {
        let va = rd_ext3(tbl, bk_off + slot * EXT3_BYTES);
        let vb = rd_ext3(tbl, bk_off + (512 + slot) * EXT3_BYTES);
        let vc = rd_ext3(tbl, bk_off + (1024 + slot) * EXT3_BYTES);
        if !(va.is_zero() && vb.is_zero() && vc.is_zero()) {
            let op = LeanShiftOp::decode((slot >> 6) as u8, (slot & 63) as u8)
                .ok_or(ERR_PROOF_FORMAT)?;
            let sides = va ^ pre_gamma.mul(vb) ^ pre_g2.mul(vc);
            acc ^= sides * shift_bilinear_scratch(op, &r_j, &rho_j, small);
            folded += 1;
        }
        slot += 1;
    }

    let mut w_data_acc = rd_ext3(state_buf, ST_W_DATA_ACC) ^ acc;
    if slot >= 512 {
        let r_i = load_r_i(state_buf, vk.row_vars());
        let scale = rd_ext3(state_buf, ST_SCALE_DATA) * flat_scale(vk, &r_i[..vk.row_vars()]);
        w_data_acc = scale * w_data_acc;
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = step_after_flat_weights(vk);
    } else {
        wr_u32(header, STAGE_ROW_CURSOR, slot as u32);
    }
    wr_ext3(state_buf, ST_W_DATA_ACC, w_data_acc);
    Ok(())
}

#[inline(never)]
fn crank_wprg_weights(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    row_chunk: usize,
) -> Result<(), u32> {
    let row_cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage(stage, proof_len);
    let (small, tbl) = split_tables(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w(vk);

    let gamma_word = rd_ext3(state_buf, ST_GAMMA_WORD);
    let scale_data = rd_ext3(state_buf, ST_SCALE_DATA);
    let mut r_j = [Ext3::ZERO; 6];
    let mut rho_j = [Ext3::ZERO; 6];
    for k in 0..6 {
        r_j[k] = rd_ext3(state_buf, ST_R_J + k * EXT3_BYTES);
        rho_j[k] = rd_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES);
    }

    // Outer-factored `(side, op)` buckets eliminate ALL per-row `gamma` and `shift_bilinear` muls:
    // only 1 `Ext3` mul per non-empty `(row, side, op)` pair across the entire chunk (independent of `B`!).
    let row_end = (row_cursor + row_chunk).min(vk.wprg.num_and_rows);
    let mut cache = SmallShiftCache::new();
    let g2 = gamma_word * gamma_word;
    let side_coeffs = [Ext3::ONE, gamma_word, g2];
    let mut chunk_acc = Ext3::ZERO;

    let mut b_keys = [0u16; 12];
    let mut b_vals = [Ext3::ZERO; 12];
    let mut b_len = 0usize;

    for i in row_cursor..row_end {
        let ei = rd_ext3(tbl, TBL_EQ_R_I + i * EXT3_BYTES);
        // Collect all distinct `(side, op)` XOR sums for row `i` first so when a row has >= 3
        // `(side, op)` pairs (typical on Lean `Add64Eq`/`Borrow64Eq`), we pre-log `ei` ONCE!
        let mut r_keys = [0u16; 12];
        let mut r_xors = [Ext3::ZERO; 12];
        let mut r_len = 0usize;
        for side in 0..3 {
            let (lo, hi) = vk.wprg.row_term_range(i, side);
            if lo == hi {
                continue;
            }
            for idx in lo..hi {
                let (w, op) = vk.wprg.term(idx);
                let eq_w = rd_ext3(tbl, rho_w_off + w * EXT3_BYTES);
                let bucket_key = ((side as u16) << 4) | op.pack_u16();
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
                        chunk_acc ^= ei * sc * cache.get(op, &r_j, &rho_j, small);
                    }
                }
            }
        }
        let pre_ei = if r_len >= 3 { Some(PreMulExt3::new(ei)) } else { None };
        for k in 0..r_len {
            let prod = match &pre_ei {
                Some(pre) => pre.mul(r_xors[k]),
                None => ei * r_xors[k],
            };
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
                    let side = ((bucket_key >> 4) & 3) as usize;
                    let op = LeanShiftOp::decode((bucket_key & 0x0F) as u8, (bucket_key >> 8) as u8).unwrap();
                    let sc = if side == 0 { prod } else { side_coeffs[side] * prod };
                    chunk_acc ^= sc * cache.get(op, &r_j, &rho_j, small);
                }
            }
        }
    }
    for b in 0..b_len {
        let bk = b_keys[b];
        let side = ((bk >> 4) & 3) as usize;
        let op = LeanShiftOp::decode((bk & 0x0F) as u8, (bk >> 8) as u8).unwrap();
        let sc = if side == 0 { b_vals[b] } else { side_coeffs[side] * b_vals[b] };
        chunk_acc ^= sc * cache.get(op, &r_j, &rho_j, small);
    }

    let scale = if vk.slbc.is_some() {
        let r_i = load_r_i(state_buf, vk.row_vars());
        scale_data * flat_scale(vk, &r_i[..vk.row_vars()])
    } else {
        scale_data
    };
    let mut w_data_acc = rd_ext3(state_buf, ST_W_DATA_ACC);
    w_data_acc ^= scale * chunk_acc;
    wr_ext3(state_buf, ST_W_DATA_ACC, w_data_acc);
    wr_u32(header, STAGE_ROW_CURSOR, row_end as u32);
    if row_end >= vk.wprg.num_and_rows {
        wr_u32(header, STAGE_ROW_CURSOR, 0);
        header[STAGE_CRANK_STEP] = step_after_flat_weights(vk);
    }
    Ok(())
}

/// `STEP_SLIR_CONST`: add block `ST_SLIR_BLK`'s constant sum
/// `sum_{r < count, t} eq(r_i, row_base | r << tpl_vars | t) * (c_A + gamma c_B + gamma^2 c_C)(r, t)`
/// to the word target. Sub-phase `0` scans up to [`SLIR_TPL_ROWS_PER_STEP`] template rows and
/// [`crate::slbc::SLIR_STEP_WORK`] work units per step,
/// summing the static constants and folding every `Index`-ref term into 64 per-bit weights (kept
/// in the free `SCR_EQ_RHO_J` slot); sub-phase `1` runs the instance-index carry automaton.
#[inline(never)]
fn crank_slir_const(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let s = vk.slbc.as_ref().ok_or(ERR_PROOF_FORMAT)?;
    let rv_s = vk.row_vars();
    let t_cur = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage(stage, proof_len);
    let (small, _tbl) = split_tables(vk, scratch, tail)?;
    let b = rd_u32(state_buf, ST_SLIR_BLK) as usize;
    let blk = s.block(b).ok_or(ERR_PROOF_FORMAT)?;
    let r_i = load_r_i(state_buf, rv_s);
    let (tv, cv) = (blk.tpl_vars, blk.tpl_vars + blk.inst_vars);
    let r_r = &r_i[tv..cv];

    let block_const = if rd_u32(state_buf, ST_SLIR_PHASE) == 0 {
        let gamma = rd_ext3(state_buf, ST_GAMMA_WORD);
        let g2 = gamma * gamma;
        let (mut stat, mut flag) = if t_cur == 0 {
            small[SCR_EQ_RHO_J..SCR_EQ_RHO_J + 64 * EXT3_BYTES].fill(0);
            (Ext3::ZERO, 0u32)
        } else {
            (rd_ext3(state_buf, ST_SLIR_ACC), rd_u32(state_buf, ST_SLIR_FLAG))
        };
        let end = blk.row_run_end(t_cur, SLIR_TPL_ROWS_PER_STEP, 0);
        for t in t_cur..end {
            let et = eq_at_index(&r_i[..tv], t);
            let coeffs = [et, et * gamma, et * g2];
            let c = blk.row_consts(t);
            for side in 0..3 {
                if c[side] != 0 {
                    stat ^= coeffs[side] * mle_u64_from_scratch(c[side], small, SCR_EQ_R_J);
                }
                for term in blk.side_terms(t, side).chunks_exact(6) {
                    let code = u32::from_le_bytes([term[0], term[1], term[2], term[3]]) as usize;
                    if blk.reference(code) != BlockRef::Index {
                        continue;
                    }
                    flag = 1;
                    let op = LeanShiftOp::decode(term[4], term[5]).ok_or(ERR_PROOF_FORMAT)?;
                    let pre = PreMulExt3::new(coeffs[side]);
                    for dst in 0..64 {
                        if let Some(src) = op.src_bit(dst) {
                            let at = SCR_EQ_RHO_J + src * EXT3_BYTES;
                            let v = rd_ext3(small, at) ^ pre.mul(rd_ext3(small, SCR_EQ_R_J + dst * EXT3_BYTES));
                            wr_ext3(small, at, v);
                        }
                    }
                }
            }
        }
        if end < blk.n_rows {
            wr_ext3(state_buf, ST_SLIR_ACC, stat);
            wr_u32(state_buf, ST_SLIR_FLAG, flag);
            wr_u32(header, STAGE_ROW_CURSOR, end as u32);
            return Ok(());
        }
        let static_part = stat * eq_prefix_sum(r_r, blk.count);
        if flag != 0 {
            wr_ext3(state_buf, ST_SLIR_ACC, static_part);
            wr_u32(state_buf, ST_SLIR_PHASE, 1);
            wr_u32(header, STAGE_ROW_CURSOR, 0);
            return Ok(());
        }
        static_part
    } else {
        rd_ext3(state_buf, ST_SLIR_ACC) ^ eval_index_bit_sum(r_r, blk.count, blk.idx_base, small, SCR_EQ_RHO_J)
    };

    let scale = rd_ext3(state_buf, ST_SCALE_DATA) * eq_at_index(&r_i[cv..rv_s], blk.row_base >> cv);
    let target = rd_ext3(state_buf, ST_W_DATA_ACC) ^ (scale * block_const);
    wr_ext3(state_buf, ST_W_DATA_ACC, target);
    slir_advance(header, state_buf, b + 1, s.n_blocks, step_after_consts(vk));
    Ok(())
}

/// `STEP_SLIR_WEIGHTS`: add block `ST_SLIR_BLK`'s data weight
/// `sum_{r, t, side, term} eq(r_i, row) gamma^side eq(rho_w, word(r)) shift_bilinear(op)` to the
/// data weight without touching its `count * template` rows. Sub-phase `0` folds the template
/// onto one coefficient per affine ref ([`SLIR_TPL_ROWS_PER_STEP`] rows per step); sub-phase `1`
/// sums, per step, either up to [`SLIR_FLAT_REFS_PER_STEP`] unstrided refs or one cluster of refs
/// sharing a stride whose offsets lie within [`CLUSTER_SPAN`] stride units, by the carry
/// automaton over the instance bits. A summed ref's coefficient is cleared, so the block is done
/// when none is left.
#[inline(never)]
fn crank_slir_weights(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let s = vk.slbc.as_ref().ok_or(ERR_PROOF_FORMAT)?;
    let rv_s = vk.row_vars();
    let wv_s = vk.wprg.word_vars();
    let t_cur = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof, tail) = split_stage(stage, proof_len);
    let (small, tbl) = split_tables(vk, scratch, tail)?;
    let b = rd_u32(state_buf, ST_SLIR_BLK) as usize;
    let blk = s.block(b).ok_or(ERR_PROOF_FORMAT)?;
    if blk.n_refs > MAX_BLOCK_REFS {
        return Err(ERR_PROOF_FORMAT);
    }
    let r_i = load_r_i(state_buf, rv_s);
    let mut rho_w = [Ext3::ZERO; MAX_WORD_VARS_TOTAL];
    for (k, slot) in rho_w.iter_mut().enumerate().take(wv_s) {
        *slot = rd_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES);
    }
    let rho_w = &rho_w[..wv_s];
    let (tv, cv) = (blk.tpl_vars, blk.tpl_vars + blk.inst_vars);
    let r_r = &r_i[tv..cv];
    let coeff_at = |code: usize| WS_REF_COEFF + code * EXT3_BYTES;

    if rd_u32(state_buf, ST_SLIR_PHASE) == 0 {
        if t_cur == 0 {
            tbl[coeff_at(0)..coeff_at(blk.n_refs)].fill(0);
            wr_ext3(state_buf, ST_SLIR_ACC, Ext3::ZERO);
        }
        let gamma = rd_ext3(state_buf, ST_GAMMA_WORD);
        let g2 = gamma * gamma;
        let mut r_j = [Ext3::ZERO; 6];
        let mut rho_j = [Ext3::ZERO; 6];
        for k in 0..6 {
            r_j[k] = rd_ext3(state_buf, ST_R_J + k * EXT3_BYTES);
            rho_j[k] = rd_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES);
        }
        let mut cache = SmallShiftCache::new();
        let end = blk.row_run_end(t_cur, SLIR_TPL_ROWS_PER_STEP, 1);
        for t in t_cur..end {
            let et = eq_at_index(&r_i[..tv], t);
            let coeffs = [et, et * gamma, et * g2];
            for side in 0..3 {
                for term in blk.side_terms(t, side).chunks_exact(6) {
                    let code = u32::from_le_bytes([term[0], term[1], term[2], term[3]]) as usize;
                    if blk.reference(code) == BlockRef::Index {
                        continue;
                    }
                    let op = LeanShiftOp::decode(term[4], term[5]).ok_or(ERR_PROOF_FORMAT)?;
                    let v = coeffs[side] * cache.get(op, &r_j, &rho_j, small);
                    wr_ext3(tbl, coeff_at(code), rd_ext3(tbl, coeff_at(code)) ^ v);
                }
            }
        }
        if end < blk.n_rows {
            wr_u32(header, STAGE_ROW_CURSOR, end as u32);
        } else {
            wr_u32(header, STAGE_ROW_CURSOR, 0);
            wr_u32(state_buf, ST_SLIR_PHASE, 1);
        }
        return Ok(());
    }

    let count = blk.count;
    // A one-instance block has every ref at its offset: sum it like an unstrided ref.
    let unstrided = |stride: u32| stride == 0 || count == 1;
    let mut lead = None;
    for code in 0..blk.n_refs {
        if let BlockRef::Affine { stride, .. } = blk.reference(code)
            && !rd_ext3(tbl, coeff_at(code)).is_zero()
        {
            lead = Some(stride);
            break;
        }
    }
    let Some(lead_stride) = lead else {
        let scale = rd_ext3(state_buf, ST_SCALE_DATA) * eq_at_index(&r_i[cv..rv_s], blk.row_base >> cv);
        let w = rd_ext3(state_buf, ST_W_DATA_ACC) ^ (scale * rd_ext3(state_buf, ST_SLIR_ACC));
        wr_ext3(state_buf, ST_W_DATA_ACC, w);
        slir_advance(header, state_buf, b + 1, s.n_blocks, STEP_INNER_FINAL);
        return Ok(());
    };

    let part = if unstrided(lead_stride) {
        let mut g = Ext3::ZERO;
        let mut taken = 0usize;
        for code in 0..blk.n_refs {
            if taken == SLIR_FLAT_REFS_PER_STEP {
                break;
            }
            let BlockRef::Affine { off, stride } = blk.reference(code) else { continue };
            let c = rd_ext3(tbl, coeff_at(code));
            if !unstrided(stride) || c.is_zero() {
                continue;
            }
            g ^= c * eq_at_index_in_range(rho_w, off as usize);
            wr_ext3(tbl, coeff_at(code), Ext3::ZERO);
            taken += 1;
        }
        g * eq_prefix_sum(r_r, count)
    } else {
        let tz = lead_stride.trailing_zeros() as usize;
        let s_odd = (lead_stride >> tz) as usize;
        if s_odd > MAX_ODD_STRIDE || tz > wv_s {
            return Err(ERR_PROOF_FORMAT);
        }
        let mut base_hi = usize::MAX;
        for code in 0..blk.n_refs {
            if let BlockRef::Affine { off, stride } = blk.reference(code)
                && stride == lead_stride
                && !rd_ext3(tbl, coeff_at(code)).is_zero()
            {
                base_hi = base_hi.min((off as usize) >> tz);
            }
        }
        tbl[WS_DP..WS_DP + (CLUSTER_SPAN + 1) * EXT3_BYTES].fill(0);
        let mut d_len = 1usize;
        for code in 0..blk.n_refs {
            let BlockRef::Affine { off, stride } = blk.reference(code) else { continue };
            let c = rd_ext3(tbl, coeff_at(code));
            let d = ((off as usize) >> tz).wrapping_sub(base_hi);
            if stride != lead_stride || c.is_zero() || d > CLUSTER_SPAN {
                continue;
            }
            let lo_mask = (1usize << tz) - 1;
            let w = if tz == 0 { c } else { c * eq_at_index(&rho_w[..tz], off as usize & lo_mask) };
            let at = WS_DP + d * EXT3_BYTES;
            wr_ext3(tbl, at, rd_ext3(tbl, at) ^ w);
            wr_ext3(tbl, coeff_at(code), Ext3::ZERO);
            d_len = d_len.max(d + 1);
        }
        affine_cluster_sum(tbl, WS_DP, r_r, count, &rho_w[tz..], base_hi, s_odd, d_len)
            .ok_or(ERR_PROOF_FORMAT)?
    };
    wr_ext3(state_buf, ST_SLIR_ACC, rd_ext3(state_buf, ST_SLIR_ACC) ^ part);
    Ok(())
}

#[inline(never)]
fn crank_inner_final(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let wv_s = vk.wprg.word_vars();
    let rv_s = vk.row_vars();
    let log_b = stage_log_b(stage)?;
    let batch_count = 1usize << log_b;
    let wv_total = wv_s + log_b;
    let rv_total = rv_s + log_b;
    let (header, state_buf, scratch, proof, tail) = split_stage(stage, proof_len);
    let (small, tbl) = split_tables(vk, scratch, tail)?;
    let rho_w_off = tbl_eq_rho_w(vk);

    let gamma_word = rd_ext3(state_buf, ST_GAMMA_WORD);
    let g2 = gamma_word * gamma_word;
    let w_data_single = rd_ext3(state_buf, ST_W_DATA_ACC);
    let r_rb = rd_ext3(state_buf, ST_R_RB);
    let rho_b = rd_ext3(state_buf, ST_RHO_B);
    let seg_val = rd_ext3(state_buf, ST_SEG_VAL);
    let inner_claim = rd_ext3(state_buf, ST_INNER_CLAIM);

    let mut r_j = [Ext3::ZERO; 6];
    let mut rho_j = [Ext3::ZERO; 6];
    let mut r_rows = [Ext3::ZERO; MAX_ROW_VARS_TOTAL];
    let mut rho_w_full = [Ext3::ZERO; MAX_WORD_VARS_TOTAL];
    for k in 0..6 {
        r_j[k] = rd_ext3(state_buf, ST_R_J + k * EXT3_BYTES);
        rho_j[k] = rd_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES);
    }
    for k in 0..rv_s {
        r_rows[k] = rd_ext3(state_buf, ST_R_I + k * EXT3_BYTES);
    }
    for k in 0..log_b {
        r_rows[rv_s + k] = rd_ext3(state_buf, ST_R_B + k * EXT3_BYTES);
    }
    for k in 0..wv_total {
        rho_w_full[k] = rd_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES);
    }
    let r_b = &r_rows[rv_s..rv_total];
    let rho_batch = &rho_w_full[wv_s..wv_total];

    // Rank-1 batch collapse for WPRG data transpose weight (`O(log B)` muls!).
    let w_data_total = eq_eval(r_b, rho_batch) * w_data_single;

    // Blinding weight on `b = 1` across unified `(r_rows[..rv_total], rho_w_full[..wv_total])`.
    let sub_total = wv_total - 2;
    let mv = rv_total.min(sub_total);
    let j_inner = eq_eval(&r_j, &rho_j);
    let i_inner = eq_eval(&r_rows[..mv], &rho_w_full[..mv]);
    let mut pad_i = Ext3::ONE;
    for k in mv..rv_total {
        pad_i *= Ext3::ONE ^ r_rows[k];
    }
    let mut pad_w = Ext3::ONE;
    for k in mv..sub_total {
        pad_w *= Ext3::ONE ^ rho_w_full[k];
    }
    let mut eq_quad = [Ext3::ZERO; 4];
    crate::field::fill_eq_table(&rho_w_full[sub_total..wv_total], &mut eq_quad);
    let quad_factor = eq_quad[0] ^ (gamma_word * eq_quad[1]) ^ (g2 * eq_quad[2]);
    let w_blind = r_rb * pad_i * pad_w * j_inner * i_inner * quad_factor;

    // ShoutRead linear weights on `b = 0` with rank-1 batch collapse!
    let mut w_shout = Ext3::ZERO;
    if vk.shout.enabled() {
        let beta_sv = rd_ext3(state_buf, ST_BETA_SV);
        let beta_sa = rd_ext3(state_buf, ST_BETA_SA);
        let beta_shi = rd_ext3(state_buf, ST_BETA_SHI);
        let rvars_s = vk.shout.read_vars();
        let rvars_total = rvars_s + log_b;
        let depth = vk.shout.gkr_depth();
        let log_t = vk.shout.log_table;

        let mut tau_j_shout = [Ext3::ZERO; 6];
        let mut tau_k_shout = [Ext3::ZERO; MAX_SHOUT_RVARS_TOTAL];
        let mut r_gkr_k = [Ext3::ZERO; MAX_SHOUT_RVARS_TOTAL];
        let mut r_gkr_b = [Ext3::ZERO; 3];
        for k in 0..6 {
            tau_j_shout[k] = rd_ext3(state_buf, ST_TAU_J_SHOUT + k * EXT3_BYTES);
        }
        for k in 0..rvars_total {
            tau_k_shout[k] = rd_ext3(state_buf, ST_TAU_K_SHOUT + k * EXT3_BYTES);
            r_gkr_k[k] = rd_ext3(state_buf, ST_R_GKR_K + k * EXT3_BYTES);
        }
        for k in 0..depth {
            r_gkr_b[k] = rd_ext3(state_buf, ST_R_GKR_B + k * EXT3_BYTES);
        }
        let eq_js_rho = eq_eval(&tau_j_shout, &rho_j);
        // Exact characteristic-2 complement identity:
        // `sum_{j=log_t..64} eq(tau_j, j) * eq(rho_j, j) = eq(tau_j, rho_j) ^ sum_{j=0..log_t} eq(tau_j, j) * eq(rho_j, j)`!
        // Saves 111 `Ext3` multiplies (no 64-entry `eq(tau_j_shout)` table build, only `log_t <= 8` terms!).
        let mut hi_bit_dot = eq_js_rho;
        let mut lo_bit_dot = Ext3::ZERO;
        // Fill small `log_t` eq-tables (`<= 8` entries) for `tau_j_shout[..depth]` and `r_gkr_b[..depth]`.
        let mut tau_j_hi_zero = Ext3::ONE;
        for bit in depth..6 {
            tau_j_hi_zero *= Ext3::ONE ^ tau_j_shout[bit];
        }
        let mut eq_tj_lo = [Ext3::ZERO; 8];
        let mut eq_gb = [Ext3::ZERO; 8];
        crate::field::fill_eq_table(&tau_j_shout[..depth], &mut eq_tj_lo);
        crate::field::fill_eq_table(&r_gkr_b[..depth], &mut eq_gb);
        let mut lo_tj_dot = Ext3::ZERO;
        for b in 0..log_t {
            let eq_rho_b = rd_ext3(small, SCR_EQ_RHO_J + b * EXT3_BYTES);
            lo_tj_dot ^= eq_tj_lo[b] * eq_rho_b;
            lo_bit_dot ^= eq_gb[b] * eq_rho_b;
        }
        hi_bit_dot ^= tau_j_hi_zero * lo_tj_dot;

        // Fill `eq(tau_k_shout[..rvars_s])` and `eq(r_gkr_k[..rvars_s])` in dead scratch slots
        // (`<= 64` entries each), replacing `2 * num_reads * rvars_s` multiplies with `2 * num_reads`!
        fill_eq_in_scratch(small, SCR_EQ_R_J, &tau_k_shout[..rvars_s]);
        fill_eq_in_scratch(tbl, TBL_EQ_R_I, &r_gkr_k[..rvars_s]);

        let mut sv_acc = Ext3::ZERO;
        let mut sa_acc = Ext3::ZERO;
        let mut shi_acc = Ext3::ZERO;
        for k in 0..vk.shout.num_reads {
            let (aw, vw) = vk.shout.read_pair(k);
            let ek_tau = rd_ext3(small, SCR_EQ_R_J + k * EXT3_BYTES);
            let ek_gkr = rd_ext3(tbl, TBL_EQ_R_I + k * EXT3_BYTES);
            let eq_vw = rd_ext3(tbl, rho_w_off + vw * EXT3_BYTES);
            let eq_aw = rd_ext3(tbl, rho_w_off + aw * EXT3_BYTES);
            sv_acc ^= ek_tau * eq_vw;
            sa_acc ^= ek_gkr * eq_aw;
            shi_acc ^= ek_tau * eq_aw;
        }
        let eq_tau_kb = eq_eval(&tau_k_shout[rvars_s..rvars_total], rho_batch);
        let eq_gkr_kb = eq_eval(&r_gkr_k[rvars_s..rvars_total], rho_batch);
        w_shout = (beta_sv * eq_js_rho * eq_tau_kb * sv_acc)
            ^ (beta_sa * lo_bit_dot * eq_gkr_kb * sa_acc)
            ^ (beta_shi * hi_bit_dot * eq_tau_kb * shi_acc);
    }

    // Batched Public I/O linear weights on `b = 0`.
    let beta_pub = rd_ext3(state_buf, ST_BETA_PUB);
    let eta_pub = rd_ext3(state_buf, ST_ETA_PUB);
    let eta_batch = rd_ext3(state_buf, ST_ETA_BATCH);
    let mut tau_j_pub = [Ext3::ZERO; 6];
    for k in 0..6 {
        tau_j_pub[k] = rd_ext3(state_buf, ST_TAU_J_PUB + k * EXT3_BYTES);
    }
    let (_, pub_blocks) = parse_batched_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let pre_eta_pub = PreMulExt3::new(eta_pub);
    let pre_eta_batch = PreMulExt3::new(eta_batch);
    let mut pub_w_acc = Ext3::ZERO;
    let mut eta_b_pow = Ext3::ONE;
    let mut pos = 0usize;
    for inst in 0..batch_count {
        let num_pub = rd_u16(pub_blocks, pos) as usize;
        let blk = &pub_blocks[pos..pos + 2 + 10 * num_pub];
        let mut inst_w = Ext3::ZERO;
        let mut eta_p_pow = Ext3::ONE;
        for p in 0..num_pub {
            let w_idx = rd_u16(blk, 2 + 10 * p) as usize;
            inst_w ^= eta_p_pow * rd_ext3(tbl, rho_w_off + w_idx * EXT3_BYTES);
            eta_p_pow = pre_eta_pub.mul(eta_p_pow);
        }
        pub_w_acc ^= (eta_b_pow * eq_at_index(rho_batch, inst)) * inst_w;
        eta_b_pow = pre_eta_batch.mul(eta_b_pow);
        pos += 2 + 10 * num_pub;
    }
    let w_pub = beta_pub * eq_eval(&tau_j_pub, &rho_j) * pub_w_acc;

    let w_total = ((Ext3::ONE ^ rho_b) * (w_data_total ^ w_shout ^ w_pub)) ^ (rho_b * w_blind);
    let mask_term = rd_ext3(state_buf, ST_ZK_LAMBDA) * rd_ext3(state_buf, ST_ZK_G_EVAL);
    if inner_claim != (w_total * seg_val) ^ mask_term {
        return Err(ERR_INNER_SUMCHECK);
    }

    header[STAGE_CRANK_STEP] = STEP_RING_SWITCH;
    Ok(())
}

#[inline(never)]
fn crank_ring_switch<H: Keccak256Oracle>(
    h: &H,
    _vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, _tail) = split_stage(stage, proof_len);
    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );
    let seg_val = rd_ext3(state_buf, ST_SEG_VAL);

    // `eq(rho_j)` ALREADY lives in `scratch[SCR_EQ_RHO_J..]` from `STEP_PUB_AND_INNER`.
    let mut s_dot = Ext3::ZERO;
    let s_start = cur;
    for u in 0..64 {
        let su = read_proof_ext3(proof, &mut cur)?;
        wr_ext3(scratch, SCR_S_WORK + u * EXT3_BYTES, su);
        s_dot ^= su * rd_ext3(scratch, SCR_EQ_RHO_J + u * EXT3_BYTES);
    }
    if s_dot != seg_val {
        return Err(ERR_RING_SWITCH);
    }
    t.absorb(h, TAG_RS_S, &proof[s_start..cur]);
    let alpha_rs = t.challenge_nonzero_ext3(h);
    // Batches the mask's `g(rho)` claim into the same BaseFold opening.
    let zk_mu = t.challenge_nonzero_ext3(h);

    // ALL 64 Frobenius steps in ONE fast `d = 4` Frobenius-2^16/2^32 pass (~400k CU!).
    let target_rs = ring_switch_lhs_d4_in_scratch(scratch, alpha_rs)
        ^ (zk_mu * rd_ext3(state_buf, ST_ZK_G_EVAL));

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_ALPHA_RS, alpha_rs);
    wr_ext3(state_buf, ST_ZK_MU, zk_mu);
    wr_ext3(state_buf, ST_W_DATA_ACC, target_rs);
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_BF_SUMCHECK;
    Ok(())
}

#[inline(never)]
fn crank_bf_sumcheck<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars() + log_b;
    let params = BaseFoldParams::everyday80(wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, _tail) = split_stage(stage, proof_len);

    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );
    let alpha_rs = rd_ext3(state_buf, ST_ALPHA_RS);
    let target_rs = rd_ext3(state_buf, ST_W_DATA_ACC);
    let rho_b = rd_ext3(state_buf, ST_RHO_B);
    // `M` occupies the first `2^(wv_total + 1)` slots of the lower half; any `P_M` variable between
    // `rho_b` and the top one (`word_vars = 8` commits at `m = 11`) is pinned to `0`.
    let z_len = params.code_word_vars - 1;
    let mut z_hi = [Ext3::ZERO; MAX_WORD_VARS_TOTAL + 1];
    for k in 0..wv_total {
        z_hi[k] = rd_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES);
    }
    z_hi[wv_total] = rho_b;

    // 2. Interleaved mask fold + lockstep BaseFold sumcheck.
    let mask_claim = read_proof_ext3(proof, &mut cur)?;
    t.absorb_ext3(h, TAG_BF_MASK, &[mask_claim]);
    let gamma_bf = t.challenge_nonzero_ext3(h);

    let mut bf_claim = target_rs ^ (gamma_bf * mask_claim);
    let root0: Digest = proof[12..44].try_into().unwrap();
    scratch[SCR_ROOTS..SCR_ROOTS + 32].copy_from_slice(&root0);

    let total_folds = params.total_folds();
    let mut r_fold = [Ext3::ZERO; MAX_TOTAL_FOLDS];
    let mut tree_idx = 0usize;
    let mut next_commit_step = params.fold_schedule[0];

    for step in 0..total_folds {
        let c0 = read_proof_ext3(proof, &mut cur)?;
        let c2 = read_proof_ext3(proof, &mut cur)?;
        t.absorb_ext3(h, TAG_BF_RD, &[c0, c2]);
        let r = t.challenge_ext3(h);
        bf_claim = quad_next_claim(bf_claim, c0, c2, r);
        r_fold[step] = r;

        if step + 1 == next_commit_step && tree_idx + 1 < params.num_trees {
            tree_idx += 1;
            let root_t = read_proof_digest(proof, &mut cur)?;
            t.absorb_digest(h, TAG_BF_ROOT, &root_t);
            scratch[SCR_ROOTS + tree_idx * 32..SCR_ROOTS + (tree_idx + 1) * 32]
                .copy_from_slice(&root_t);
            next_commit_step += params.fold_schedule[tree_idx];
        }
    }

    // 3. Read final polynomial coeffs and compute first half (`i = 0..32`) of `w_final`.
    let n_final = 1usize << params.final_vars;
    let fc_start = cur;
    for i in 0..n_final {
        let c = read_proof_ext3(proof, &mut cur)?;
        wr_ext3(scratch, SCR_FINAL_COEFFS + i * EXT3_BYTES, c);
    }
    t.absorb(h, TAG_BF_FINAL, &proof[fc_start..cur]);

    let mut w_final = [Ext3::ZERO; MAX_FINAL_COEFFS];
    let mut z0 = z_hi;
    // Compute Frobenius quadrants `q = 0 (0..16)` and `q = 2 (32..48)` via 15 squarings + `frob32`!
    let a16 = ring_switch_w_final_paired_16(
        alpha_rs,
        &r_fold[..total_folds],
        &mut z0[..z_len],
        params.final_vars,
        &mut w_final,
        None,
    );

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_ALPHA_RS, alpha_rs);
    wr_ext3(state_buf, ST_GAMMA_BF, gamma_bf);
    wr_ext3(state_buf, ST_BF_CLAIM, bf_claim);
    wr_ext3(state_buf, ST_W_DATA_ACC, a16);
    for step in 0..total_folds {
        wr_ext3(scratch, SCR_R_FOLD + step * EXT3_BYTES, r_fold[step]);
    }
    for i in 0..n_final {
        wr_ext3(scratch, SCR_FINAL_TMP + i * EXT3_BYTES, w_final[i]);
    }
    // Store `z_hi^(2^16)` for `STEP_BF_WFINAL` (`q = 1 (16..32)` and `q = 3 (48..64)`).
    for k in 0..z_len {
        wr_ext3(scratch, SCR_S_WORK + k * EXT3_BYTES, z_hi[k].frob16());
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_BF_WFINAL;
    Ok(())
}

/// Fast `frob32`-paired `ring_switch_w_final` pass: evaluates 32 Frobenius steps (`r` and `r + 32`
/// for `r in 0..16`) using ONLY 15 squarings of `z_cur` and 15 `alpha_pow` updates!
///
/// * If `scale_lo` is `None`: computes `q = 0 (0..16)` (scale `1`) + `q = 2 (32..48)` (scale `a32`)
///   and returns `a16 = alpha^16`.
/// * If `scale_lo` is `Some(a16)`: computes `q = 1 (16..32)` (scale `a16`) + `q = 3 (48..64)`
///   (scale `a48 = a32 * a16`), accumulating into `w_final`, and returns `a16`.
#[inline(never)]
fn ring_switch_w_final_paired_16(
    alpha: Ext3,
    r_fold: &[Ext3],
    z_cur: &mut [Ext3],
    final_vars: usize,
    w_final: &mut [Ext3],
    scale_lo: Option<Ext3>,
) -> Ext3 {
    let tf = r_fold.len();
    let tail_vars = final_vars - 1;
    let active_u = 1usize << tail_vars;
    let mut one_plus_r = [Ext3::ZERO; MAX_TOTAL_FOLDS];
    for t in 0..tf {
        one_plus_r[t] = Ext3::ONE ^ r_fold[t];
    }
    let pre_alpha = PreMulExt3::new(alpha);
    let mut w_lo = [Ext3::ZERO; 4];
    let mut w_hi = [Ext3::ZERO; 4];
    let mut ap = Ext3::ONE;

    #[inline(always)]
    fn accum_tail(prod: Ext3, z_tail: &[Ext3], tail_vars: usize, dst: &mut [Ext3; 4]) {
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

    for r in 0..16 {
        let mut prod0 = one_plus_r[0] ^ z_cur[0];
        for t in 1..tf {
            prod0 *= one_plus_r[t] ^ z_cur[t];
        }
        if r != 0 {
            prod0 *= ap;
        }
        accum_tail(prod0, &z_cur[tf..], tail_vars, &mut w_lo);

        let mut prod2 = one_plus_r[0] ^ z_cur[0].frob32();
        for t in 1..tf {
            prod2 *= one_plus_r[t] ^ z_cur[t].frob32();
        }
        if r != 0 {
            prod2 *= ap;
        }
        let z2_tail = if tail_vars == 1 {
            [z_cur[tf].frob32(), Ext3::ZERO]
        } else {
            [z_cur[tf].frob32(), z_cur[tf + 1].frob32()]
        };
        accum_tail(prod2, &z2_tail, tail_vars, &mut w_hi);

        if r + 1 < 16 {
            ap = pre_alpha.mul(ap);
            for zc in z_cur.iter_mut() {
                *zc = zc.square();
            }
        }
    }

    let a16 = match scale_lo {
        Some(v) => v,
        None => pre_alpha.mul(ap),
    };
    let a32 = a16 * a16;
    if let Some(s_lo) = scale_lo {
        let s_hi = a32 * s_lo;
        for u in 0..active_u {
            w_final[u] ^= (s_lo * w_lo[u]) ^ (s_hi * w_hi[u]);
        }
    } else {
        for u in 0..active_u {
            w_final[u] ^= w_lo[u] ^ (a32 * w_hi[u]);
        }
    }
    a16
}

#[inline(never)]
fn crank_bf_wfinal_and_pow<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars() + log_b;
    let params = BaseFoldParams::everyday80(wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let total_folds = params.total_folds();
    let n_final = 1usize << params.final_vars;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, _tail) = split_stage(stage, proof_len);

    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );
    let alpha_rs = rd_ext3(state_buf, ST_ALPHA_RS);
    let a16 = rd_ext3(state_buf, ST_W_DATA_ACC);
    let bf_claim = rd_ext3(state_buf, ST_BF_CLAIM);
    let mut r_fold = [Ext3::ZERO; MAX_TOTAL_FOLDS];
    for step in 0..total_folds {
        r_fold[step] = rd_ext3(scratch, SCR_R_FOLD + step * EXT3_BYTES);
    }
    let mut w_final = [Ext3::ZERO; MAX_FINAL_COEFFS];
    let mut final_hyp = [Ext3::ZERO; MAX_FINAL_COEFFS];
    for i in 0..n_final {
        w_final[i] = rd_ext3(scratch, SCR_FINAL_TMP + i * EXT3_BYTES);
        final_hyp[i] = rd_ext3(scratch, SCR_FINAL_COEFFS + i * EXT3_BYTES);
    }
    let z_len = params.code_word_vars - 1;
    let mut z1 = [Ext3::ZERO; MAX_WORD_VARS_TOTAL + 1];
    for k in 0..z_len {
        z1[k] = rd_ext3(scratch, SCR_S_WORK + k * EXT3_BYTES);
    }

    // Complete quadrants `q = 1 (16..32)` and `q = 3 (48..64)` via 15 squarings + `frob32`!
    ring_switch_w_final_paired_16(
        alpha_rs,
        &r_fold[..total_folds],
        &mut z1[..z_len],
        params.final_vars,
        &mut w_final,
        Some(a16),
    );

    // HVZK mask weight `mu * L`: its block starts at the top variable of `P_M` and spans the low
    // eight, all of them folded (`total_folds >= 9`), so it lands in the one final slot `2^(fv-1)`.
    {
        let inner_vars = 6 + wv_total + 1;
        let mut rho = [Ext3::ZERO; MAX_INNER_VARS];
        for k in 0..6 {
            rho[k] = rd_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES);
        }
        for k in 0..wv_total {
            rho[6 + k] = rd_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES);
        }
        rho[6 + wv_total] = rd_ext3(state_buf, ST_RHO_B);
        let mut tail = rd_ext3(state_buf, ST_ZK_MU);
        for &r in &r_fold[8..total_folds] {
            tail *= Ext3::ONE ^ r;
        }
        w_final[n_final / 2] ^= tail * zk_mask_weight_mle(&rho[..inner_vars], &r_fold[..8]);
    }
    xor_transform_ext3(&mut final_hyp[..n_final]);
    let mut dot_val = Ext3::ZERO;
    for i in 0..n_final {
        dot_val ^= w_final[i] * final_hyp[i];
    }
    if dot_val != bf_claim {
        return Err(ERR_BASEFOLD_SUMCHECK);
    }

    // Verify `[HKKTW26]` PoW grinding nonce and sample sorted deduplicated Stage-0 queries.
    let pow_nonce = read_proof_u64(proof, &mut cur)?;
    if !t.verify_pow(h, params.pow_bits, pow_nonce) {
        return Err(ERR_POW_FAILED);
    }
    let mut q_idx = [0u32; MAX_QUERIES];
    let unique_q = t.sample_sorted_unique_queries(h, params.stage0_leaves(), params.queries, &mut q_idx);
    for (i, &q) in q_idx[..unique_q].iter().enumerate() {
        wr_u32(scratch, SCR_ACTIVE_IDX + 4 * i, q);
    }

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_u16(header, STAGE_ACTIVE_COUNT, unique_q as u16);
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_TREE_CURSOR] = 0;
    header[STAGE_MERKLE_LVL] = 0;
    wr_u16(header, STAGE_MERKLE_COUNT, 0);
    header[STAGE_CRANK_STEP] = STEP_TREE0_LEAVES;
    Ok(())
}

#[inline(never)]
fn crank_tree0_leaves<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars() + log_b;
    let params = BaseFoldParams::everyday80(wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof, _tail) = split_stage(stage, proof_len);
    store_disjoint_dom_in_scratch(scratch, params.d0(), params.code_word_vars);

    let pre_gamma = PreMulExt3::new(rd_ext3(state_buf, ST_GAMMA_BF));
    let pre_r0 = PreFoldExt3::new(rd_ext3(scratch, SCR_R_FOLD));

    const LEAF0_BYTES: usize = 16 + 48 + STAGE0_SALT_BYTES;
    let leaves_end = cur.checked_add(count * LEAF0_BYTES).ok_or(ERR_PROOF_FORMAT)?;
    if leaves_end > proof.len() {
        return Err(ERR_PROOF_FORMAT);
    }

    for i in 0..count {
        let q = rd_u32(scratch, SCR_ACTIVE_IDX + 4 * i) as usize;
        let base = cur + i * LEAF0_BYTES;
        let m0 = GF2_64(rd_u64(proof, base));
        let m1 = GF2_64(rd_u64(proof, base + 8));
        let w0 = rd_ext3(proof, base + 16);
        let w1 = rd_ext3(proof, base + 40);
        let salt: &[u8; STAGE0_SALT_BYTES] = proof[base + 64..base + 80].try_into().unwrap();

        let leaf_hash = hash_stage0_leaf(h, m0, m1, w0, w1, salt);
        wr_u32(scratch, SCR_MERKLE_IDX + 4 * i, q as u32);
        scratch[SCR_MERKLE_HASH + i * 32..SCR_MERKLE_HASH + (i + 1) * 32].copy_from_slice(&leaf_hash);

        let tw = dom_twiddle_scratch(scratch, 0, q);
        let fold_m = pre_r0.fold_pair_gf64(m0, m1, tw);
        let fold_w = pre_r0.fold_pair(w0, w1, tw);
        let folded = fold_m ^ pre_gamma.mul(fold_w);
        wr_ext3(scratch, SCR_ACTIVE_VAL + i * EXT3_BYTES, folded);
    }
    cur = leaves_end;

    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_TREE0_MERKLE;
    Ok(())
}

/// Whether the Merkle trees of this parameter set are climbed [`MERKLE_HASH_BUDGET`] hashes per
/// step (`2^16` or more Stage-0 leaves) instead of one tree per step.
#[inline(always)]
fn merkle_chunked(params: &BaseFoldParams) -> bool {
    params.code_word_vars >= 14
}

/// Climb the tree whose current level sits in `SCR_MERKLE_IDX` / `SCR_MERKLE_HASH`, resuming from
/// the level and node count in the header. Returns `Ok(true)` once the root is reached and equals
/// `expected_root`, `Ok(false)` if the climb yielded at a level boundary.
#[inline(never)]
fn crank_merkle_climb<H: Keccak256Oracle>(
    h: &H,
    expected_root: &Digest,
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
    let done = climb_octopus_merkle_in_scratch(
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
fn crank_tree0_merkle<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars() + log_b;
    let params = BaseFoldParams::everyday80(wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let (header, _state_buf, scratch, proof, _tail) = split_stage(stage, proof_len);

    let root0: Digest = scratch[SCR_ROOTS..SCR_ROOTS + 32].try_into().unwrap();
    let height0 = params.d0() - params.fold_schedule[0];
    let budget = if merkle_chunked(&params) { MERKLE_HASH_BUDGET } else { usize::MAX };
    if crank_merkle_climb(h, &root0, height0, count, budget, header, scratch, proof)? {
        header[STAGE_TREE_CURSOR] = 1;
        header[STAGE_CRANK_STEP] = STEP_INNER_TREES;
    }
    Ok(())
}

/// Octopus-deduplicated Merkle climb over the nodes in `SCR_MERKLE_IDX` / `SCR_MERKLE_HASH`,
/// from level `*lvl` with `*count` nodes. It stops at the first level boundary reached after
/// `budget` node hashes and returns `Some(false)`; at the root it returns `Some(true)` iff the
/// root matches. `None` on a missing sibling or a wrong root.
fn climb_octopus_merkle_in_scratch<H: Keccak256Oracle>(
    h: &H,
    expected_root: &Digest,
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
    let mut hashed = 0usize;
    while *lvl < height {
        if hashed >= budget {
            return Some(false);
        }
        let mut out_len = 0usize;
        let mut i = 0usize;
        while i < *count {
            let idx = rd_u32(scratch, SCR_MERKLE_IDX + 4 * i) as usize;
            let parent = idx >> 1;
            let left_h: Digest = scratch[SCR_MERKLE_HASH + i * 32..SCR_MERKLE_HASH + (i + 1) * 32]
                .try_into()
                .unwrap();
            let h_node = if (idx & 1) == 0
                && i + 1 < *count
                && (rd_u32(scratch, SCR_MERKLE_IDX + 4 * (i + 1)) as usize) == idx + 1
            {
                let right_h: Digest =
                    scratch[SCR_MERKLE_HASH + (i + 1) * 32..SCR_MERKLE_HASH + (i + 2) * 32]
                        .try_into()
                        .unwrap();
                i += 2;
                hash_merkle_node(h, *lvl as u8, parent as u32, &left_h, &right_h)
            } else {
                let sib_slice = proof.get(*sib_cursor..*sib_cursor + 32)?;
                *sib_cursor += 32;
                let sib: &Digest = sib_slice.try_into().unwrap();
                i += 1;
                if (idx & 1) == 0 {
                    hash_merkle_node(h, *lvl as u8, parent as u32, &left_h, sib)
                } else {
                    hash_merkle_node(h, *lvl as u8, parent as u32, sib, &left_h)
                }
            };
            wr_u32(scratch, SCR_MERKLE_IDX + 4 * out_len, parent as u32);
            scratch[SCR_MERKLE_HASH + out_len * 32..SCR_MERKLE_HASH + (out_len + 1) * 32]
                .copy_from_slice(&h_node);
            out_len += 1;
        }
        hashed += out_len;
        *count = out_len;
        *lvl += 1;
    }
    let final_root: Digest = scratch[SCR_MERKLE_HASH..SCR_MERKLE_HASH + 32].try_into().unwrap();
    if *count == 1 && rd_u32(scratch, SCR_MERKLE_IDX) == 0 && final_root == *expected_root {
        Some(true)
    } else {
        None
    }
}

#[inline(never)]
fn crank_inner_tree<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars() + log_b;
    let params = BaseFoldParams::everyday80(wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let tree_idx = stage[STAGE_TREE_CURSOR] as usize;
    if tree_idx == 0 || tree_idx >= params.num_trees {
        return Err(ERR_PROOF_FORMAT);
    }
    let (header, _state_buf, scratch, proof, _tail) = split_stage(stage, proof_len);

    let mut step0 = 0usize;
    for t in 0..tree_idx {
        step0 += params.fold_schedule[t];
    }
    let k_fold = params.fold_schedule[tree_idx];
    if k_fold != 2 {
        return Err(ERR_PROOF_FORMAT);
    }
    let height = params.d0() - step0 - k_fold;
    let chunked = merkle_chunked(&params);

    // Open and fold this tree's fibers once, before its Merkle climb starts.
    if rd_u16(header, STAGE_MERKLE_COUNT) == 0 {
        let count = rd_u16(header, STAGE_ACTIVE_COUNT) as usize;
        let mut cur = rd_u32(header, STAGE_PROOF_CURSOR) as usize;
        let pre_r0 = PreFoldExt3::new(rd_ext3(scratch, SCR_R_FOLD + step0 * EXT3_BYTES));
        let pre_r1 = PreFoldExt3::new(rd_ext3(scratch, SCR_R_FOLD + (step0 + 1) * EXT3_BYTES));

        let mut next_count = 0usize;
        let mut a_pos = 0usize;
        while a_pos < count {
            let fib = (rd_u32(scratch, SCR_ACTIVE_IDX + 4 * a_pos) as usize) >> 2;
            let mut full_fiber = [Ext3::ZERO; 4];
            let mut present = [false; 4];
            while a_pos < count
                && ((rd_u32(scratch, SCR_ACTIVE_IDX + 4 * a_pos) as usize) >> 2) == fib
            {
                let slot = (rd_u32(scratch, SCR_ACTIVE_IDX + 4 * a_pos) as usize) & 3;
                full_fiber[slot] = rd_ext3(scratch, SCR_ACTIVE_VAL + a_pos * EXT3_BYTES);
                present[slot] = true;
                a_pos += 1;
            }
            for slot in 0..4 {
                if !present[slot] {
                    full_fiber[slot] = read_proof_ext3(proof, &mut cur)?;
                }
            }
            let leaf_hash = hash_inner_leaf_4(h, &full_fiber);
            wr_u32(scratch, SCR_MERKLE_IDX + 4 * next_count, fib as u32);
            scratch[SCR_MERKLE_HASH + next_count * 32..SCR_MERKLE_HASH + (next_count + 1) * 32]
                .copy_from_slice(&leaf_hash);

            let base_j = fib << 1;
            let tw0 = dom_twiddle_scratch(scratch, step0, base_j);
            let tw1 = dom_twiddle_scratch(scratch, step0, base_j + 1);
            let u0 = pre_r0.fold_pair(full_fiber[0], full_fiber[1], tw0);
            let u1 = pre_r0.fold_pair(full_fiber[2], full_fiber[3], tw1);
            let tw_hi = dom_twiddle_scratch(scratch, step0 + 1, fib);
            let folded = pre_r1.fold_pair(u0, u1, tw_hi);

            wr_u32(scratch, SCR_NEXT_IDX + 4 * next_count, fib as u32);
            wr_ext3(scratch, SCR_NEXT_VAL + next_count * EXT3_BYTES, folded);
            next_count += 1;
        }
        if next_count == 0 {
            return Err(ERR_MERKLE_FAILED);
        }
        for i in 0..next_count {
            let idx = rd_u32(scratch, SCR_NEXT_IDX + 4 * i);
            let val = rd_ext3(scratch, SCR_NEXT_VAL + i * EXT3_BYTES);
            wr_u32(scratch, SCR_ACTIVE_IDX + 4 * i, idx);
            wr_ext3(scratch, SCR_ACTIVE_VAL + i * EXT3_BYTES, val);
        }
        wr_u16(header, STAGE_ACTIVE_COUNT, next_count as u16);
        wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
        header[STAGE_MERKLE_LVL] = 0;
        wr_u16(header, STAGE_MERKLE_COUNT, next_count as u16);
        if chunked {
            return Ok(());
        }
    }

    let root_t: Digest = scratch[SCR_ROOTS + tree_idx * 32..SCR_ROOTS + (tree_idx + 1) * 32]
        .try_into()
        .unwrap();
    let budget = if chunked { MERKLE_HASH_BUDGET } else { usize::MAX };
    let start_count = rd_u16(header, STAGE_MERKLE_COUNT) as usize;
    if crank_merkle_climb(h, &root_t, height, start_count, budget, header, scratch, proof)? {
        if tree_idx + 1 < params.num_trees {
            header[STAGE_TREE_CURSOR] = (tree_idx + 1) as u8;
        } else {
            header[STAGE_CRANK_STEP] = STEP_FINAL_CHECK;
        }
    }
    Ok(())
}

#[inline(never)]
fn crank_final_check(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let log_b = stage_log_b(stage)?;
    let wv_total = vk.wprg.word_vars() + log_b;
    let params = BaseFoldParams::everyday80(wv_total).ok_or(ERR_PROOF_FORMAT)?;
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    if cur != proof_len {
        return Err(ERR_PROOF_FORMAT);
    }
    let scratch = &mut stage[STAGE_SCRATCH_OFF..STAGE_PAYLOAD_OFF];

    let n_final = 1usize << params.final_vars;
    let d_final = params.d_final();
    let code_len = 1usize << d_final;
    let mut final_coeffs = [Ext3::ZERO; MAX_FINAL_COEFFS];
    for i in 0..n_final {
        final_coeffs[i] = rd_ext3(scratch, SCR_FINAL_COEFFS + i * EXT3_BYTES);
    }

    let m = params.final_vars;
    let start_step = params.total_folds();
    for k in 0..code_len {
        let coeff = final_coeffs[bit_reverse(k >> (d_final - m), m)];
        wr_ext3(scratch, SCR_FINAL_CODE + k * EXT3_BYTES, coeff);
    }
    let mut in_code = true;
    for s in (0..m).rev() {
        let half_bits = d_final - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let block = half << 1;
        let (src_off, dst_off) = if in_code {
            (SCR_FINAL_CODE, SCR_FINAL_TMP)
        } else {
            (SCR_FINAL_TMP, SCR_FINAL_CODE)
        };
        for p in 0..(code_len / 2) {
            let group = p >> half_bits;
            let j = p & half_mask;
            let base = group * block;
            let tw = dom_twiddle_scratch(scratch, start_step + s, p);
            let o = rd_ext3(scratch, src_off + (base + half + j) * EXT3_BYTES);
            let lo = rd_ext3(scratch, src_off + (base + j) * EXT3_BYTES) ^ o.mul_gf64(tw);
            wr_ext3(scratch, dst_off + (2 * p) * EXT3_BYTES, lo);
            wr_ext3(scratch, dst_off + (2 * p + 1) * EXT3_BYTES, lo ^ o);
        }
        in_code = !in_code;
    }
    let final_off = if in_code { SCR_FINAL_CODE } else { SCR_FINAL_TMP };

    // Verification is vacuous without at least one opened codeword comparison.
    if count == 0 {
        return Err(ERR_FINAL_POLY_FAILED);
    }
    for i in 0..count {
        let pos = rd_u32(scratch, SCR_ACTIVE_IDX + 4 * i) as usize;
        if pos >= code_len {
            return Err(ERR_FINAL_POLY_FAILED);
        }
        let expected = rd_ext3(scratch, final_off + pos * EXT3_BYTES);
        let got = rd_ext3(scratch, SCR_ACTIVE_VAL + i * EXT3_BYTES);
        if got != expected {
            return Err(ERR_FINAL_POLY_FAILED);
        }
    }
    Ok(())
}

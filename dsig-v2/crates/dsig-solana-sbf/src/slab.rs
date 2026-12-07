//! Zero-alloc stateful cursor verifier for `SolanaKeccakSlab` proofs (Lean `WPRG` + `ShoutRead`
//! + `PublicIO` + Galois–Vandermonde Ring-Switching + Disjoint-Coset Interleaved ZK BaseFold).
//!
//! All working tables (`eq_r_j`, `eq_r_i`, `eq_rho_j`, `eq_rho_w`, `s_work`, `CosetDomain`,
//! `active_values`, `merkle_hashes`, `final_code`) live inside the caller-owned `StageBuffer`
//! account slice (`&mut [u8]`), keeping every Solana SBF stack frame well under 4 KiB!

use crate::field::{
    EXT3_BYTES, Ext3, GF2_64, bit_reverse, deg3_next_claim, eq_at_index, eq_eval,
    prefix_eq_dot, quad_next_claim, xor_transform_ext3,
};
use crate::keccak::{Digest, Keccak256Oracle};
use crate::pcs::{
    BaseFoldParams, MAX_FINAL_COEFFS, MAX_QUERIES, STAGE0_SALT_BYTES, TIER_EVERYDAY80,
    fold_pair, hash_inner_leaf_4, hash_merkle_node, hash_stage0_leaf, ring_switch_w_final,
};
use crate::transcript::KeccakTranscript;
use crate::wire::*;
use crate::wprg::{LeanShiftOp, MAX_ROW_VARS, MAX_WORD_VARS, VkView};

pub const PROOF_MAGIC: &[u8; 4] = b"SLAB";
pub const PROOF_VERSION: u8 = 1;

/// Crank cursor phases executed sequentially by [`verify_crank_step`].
pub const STEP_OUTER: u8 = 0;
pub const STEP_SHOUT_T: u8 = 1;
pub const STEP_SHOUT_GKR: u8 = 2;
pub const STEP_PUB_AND_INNER: u8 = 3;
pub const STEP_WPRG_WEIGHTS: u8 = 4;
pub const STEP_INNER_FINAL: u8 = 5;
pub const STEP_RING_SWITCH_0: u8 = 6;
pub const STEP_RING_SWITCH_1: u8 = 7;
pub const STEP_BF_SUMCHECK: u8 = 8;
pub const STEP_BF_WFINAL: u8 = 9;
pub const STEP_TREE0_LEAVES: u8 = 10;
pub const STEP_TREE0_MERKLE: u8 = 11;
pub const STEP_INNER_TREES: u8 = 12;
pub const STEP_FINAL_CHECK: u8 = 13;
pub const STEP_DONE: u8 = 14;

/// Default row chunk processed per `STEP_WPRG_WEIGHTS` crank.
pub const DEFAULT_ROW_CHUNK: usize = 112;

/// Transcript domain tags (shared identically between host prover and SBF verifier).
pub const TAG_VK: u8 = 0x01;
pub const TAG_PUB_IO: u8 = 0x02;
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
#[inline(always)]
fn xor_ext3_at(b: &mut [u8], off: usize, v: Ext3) {
    assert!(off + EXT3_BYTES <= b.len());
    // SAFETY: bounds checked above; single bounds check for read-xor-write.
    unsafe {
        let p = b.as_mut_ptr().add(off).cast::<u64>();
        let a0 = u64::from_le(core::ptr::read_unaligned(p)) ^ v.0[0];
        let a1 = u64::from_le(core::ptr::read_unaligned(p.add(1))) ^ v.0[1];
        let a2 = u64::from_le(core::ptr::read_unaligned(p.add(2))) ^ v.0[2];
        core::ptr::write_unaligned(p, a0.to_le());
        core::ptr::write_unaligned(p.add(1), a1.to_le());
        core::ptr::write_unaligned(p.add(2), a2.to_le());
    }
}

/// Fixed offsets inside `StageBuffer[STAGE_STATE_OFF..STAGE_SCRATCH_OFF]` (`2,048 B` persistent state).
const ST_TRANSCRIPT: usize = 0; // 36 B
const ST_GAMMA_WORD: usize = 40; // 24 B
const ST_BETA_SV: usize = 64;
const ST_BETA_SA: usize = 88;
const ST_BETA_SHI: usize = 112;
const ST_BETA_PUB: usize = 136;
const ST_ETA_PUB: usize = 160;
const ST_ALPHA_RS: usize = 184;
const ST_GAMMA_BF: usize = 208;
const ST_SCALE_DATA: usize = 232;
const ST_R_RB: usize = 256;
const ST_SEG_VAL: usize = 280;
const ST_INNER_CLAIM: usize = 304;
const ST_BF_CLAIM: usize = 328;
const ST_W_DATA_ACC: usize = 352;
const ST_RHO_B: usize = 376;
const ST_R_J: usize = 400; // 6 * 24 = 144 B
const ST_R_I: usize = 544; // 10 * 24 = 240 B
const ST_RHO_J: usize = 784; // 6 * 24 = 144 B
const ST_RHO_W: usize = 928; // 9 * 24 = 216 B
const ST_TAU_J_PUB: usize = 1144; // 6 * 24 = 144 B
const ST_TAU_J_SHOUT: usize = 1288; // 6 * 24 = 144 B
const ST_TAU_K_SHOUT: usize = 1432; // 6 * 24 = 144 B
const ST_R_GKR_K: usize = 1576; // 6 * 24 = 144 B
const ST_R_GKR_B: usize = 1720; // 3 * 24 = 72 B
const ST_R_FOLD: usize = 1792; // 9 * 24 = 216 B -> 2008
const ST_SHOUT_VREAD: usize = 1792; // reused before ST_R_FOLD (used only in STEP_SHOUT -> STEP_PUB_AND_INNER)
const ST_SHOUT_ADDR: usize = 1816; // reused before ST_R_FOLD (used only in STEP_SHOUT -> STEP_PUB_AND_INNER)
const ST_SHOUT_EK: usize = 1840; // reused before ST_R_FOLD (used only in STEP_SHOUT_T -> STEP_SHOUT_GKR)
// `r_t[0..8]` (192 B) stored in scratch tail `SCR_EQ_RHO_W + 256 * 24` between STEP_SHOUT_T and STEP_SHOUT_GKR!
const SCR_SHOUT_R_T: usize = SCR_EQ_RHO_W + 256 * EXT3_BYTES; // 21,504..21,696 <= 28,672!

/// Fixed offsets inside `StageBuffer[STAGE_SCRATCH_OFF..STAGE_PAYLOAD_OFF]` (`28,672 B`).
/// Layout A (`STEP_OUTER_AND_SHOUT` & `STEP_WPRG_WEIGHTS`):
const SCR_EQ_R_J: usize = 0; // 64 * 24 = 1,536 B
const SCR_EQ_RHO_J: usize = 1_536; // 64 * 24 = 1,536 B
const SCR_EQ_R_I: usize = 3_072; // 512 * 24 = 12,288 B
const SCR_EQ_RHO_W: usize = 15_360; // 512 * 24 = 12,288 B -> 27,648 <= 28,672

/// Layout B (`STEP_RING_AND_BF_SUMCHECK`, `STEP_TREE0`, `STEP_INNER_TREES`, `STEP_FINAL_CHECK`):
const SCR_ACTIVE_IDX: usize = 0; // 200 * 2 = 400 B
const SCR_ACTIVE_VAL: usize = 400; // 200 * 24 = 4,800 B -> 5,200
const SCR_MERKLE_IDX: usize = 5_200; // 200 * 2 = 400 B -> 5,600
const SCR_MERKLE_HASH: usize = 5_600; // 200 * 32 = 6,400 B -> 12,000
const SCR_ROOTS: usize = 12_000; // 5 * 32 = 160 B -> 12,160
const SCR_FINAL_COEFFS: usize = 12_160; // 8 * 24 = 192 B -> 12,352
const SCR_NEXT_IDX: usize = 12_352; // 200 * 2 = 400 B -> 12,752
const SCR_NEXT_VAL: usize = 12_752; // 200 * 24 = 4,800 B -> 17,552
const SCR_S_WORK: usize = 17_552; // 64 * 24 = 1,536 B -> 19,088
const SCR_FINAL_CODE: usize = 19_088; // 64 * 24 = 1,536 B -> 20,624
const SCR_FINAL_TMP: usize = 20_624; // 64 * 24 = 1,536 B -> 22,160
const SCR_DOM_TW: usize = 22_160; // 16 * 16 * 8 = 2,048 B -> 24,208
const SCR_DOM_SH: usize = 24_208; // 16 * 8 = 128 B -> 24,336 <= 28,672

/// Fixed proof header (44 bytes):
/// `magic[4]="SLAB" | version[1]=1 | tier[1]=1 | word_vars[1] | row_vars[1] | num_pub[2] | reserved[2] | root0[32]`
pub const PROOF_HEADER_BYTES: usize = 44;

/// Zero-copy public I/O view at offset `44 .. 44 + 2 + 10 * num_pub` inside the proof payload.
pub fn parse_pub_io(proof: &[u8]) -> Option<(usize, &[u8])> {
    if proof.len() < PROOF_HEADER_BYTES + 2 {
        return None;
    }
    let num_pub = rd_u16(proof, PROOF_HEADER_BYTES) as usize;
    if num_pub > 64 {
        return None;
    }
    let end = PROOF_HEADER_BYTES.checked_add(2 + 10 * num_pub)?;
    if proof.len() < end {
        return None;
    }
    Some((num_pub, &proof[PROOF_HEADER_BYTES..end]))
}

/// Validate the proof header and public I/O prefix when freezing a Stage PDA (`OP_FREEZE_STAGE`).
pub fn validate_proof_prefix<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    expected_tier: u8,
    expected_pub_digest: &Digest,
    proof: &[u8],
) -> Result<(), u32> {
    if proof.len() < PROOF_HEADER_BYTES + 2 || &proof[0..4] != PROOF_MAGIC {
        return Err(ERR_PROOF_FORMAT);
    }
    if proof[4] != PROOF_VERSION || proof[5] != expected_tier || expected_tier != TIER_EVERYDAY80 {
        return Err(ERR_PROOF_FORMAT);
    }
    let word_vars = proof[6] as usize;
    let row_vars = proof[7] as usize;
    if word_vars != vk.wprg.word_vars() || row_vars != vk.wprg.row_vars() {
        return Err(ERR_PROOF_FORMAT);
    }
    let _params = BaseFoldParams::everyday80(word_vars).ok_or(ERR_PROOF_FORMAT)?;
    let (num_pub, pub_slice) = parse_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    if rd_u16(proof, 8) as usize != num_pub || rd_u16(proof, 10) != 0 {
        return Err(ERR_PROOF_FORMAT);
    }
    for p in 0..num_pub {
        let w_idx = rd_u16(pub_slice, 2 + 10 * p) as usize;
        if w_idx >= vk.wprg.num_words {
            return Err(ERR_PROOF_FORMAT);
        }
    }
    if h.keccak256(pub_slice) != *expected_pub_digest {
        return Err(ERR_PUBLIC_IO_MISMATCH);
    }
    Ok(())
}

/// Fill `eq(r, .)` directly into `scratch[base_off .. base_off + (1 << r.len()) * 24]`
/// (LSB-first: bit `k` of index binds `r[k]`, zero stack!).
#[inline(never)]
fn fill_eq_in_scratch(scratch: &mut [u8], base_off: usize, r: &[Ext3]) {
    wr_ext3(scratch, base_off, Ext3::ONE);
    for (var, &rv) in r.iter().enumerate() {
        let half = 1usize << var;
        for idx in 0..half {
            let c = rd_ext3(scratch, base_off + idx * EXT3_BYTES);
            let hi = c * rv;
            wr_ext3(scratch, base_off + (idx + half) * EXT3_BYTES, hi);
            wr_ext3(scratch, base_off + idx * EXT3_BYTES, c ^ hi);
        }
    }
}

/// Evaluate `mle_u64(word, eq_64)` reading `eq_64` directly from `scratch[base_off..]` (zero stack!).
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

/// Compute `shift_bilinear(op)` reading `eq_r_j` and `eq_rho_j` directly from scratch,
/// with exact closed-form shortcuts for common Lean `WPRG` shifts (`Id`, `Srl(63)`, `Sar(63)`).
fn shift_bilinear_scratch(op: LeanShiftOp, r_j: &[Ext3; 6], rho_j: &[Ext3; 6], scratch: &[u8]) -> Ext3 {
    match op {
        LeanShiftOp::Id => eq_eval(r_j, rho_j),
        LeanShiftOp::Srl(63) => {
            rd_ext3(scratch, SCR_EQ_R_J) * rd_ext3(scratch, SCR_EQ_RHO_J + 63 * EXT3_BYTES)
        }
        LeanShiftOp::Sar(63) => {
            // `sum_{dst=0..63} eq_r_j[dst] == 1` in characteristic 2, so `1 * eq_rho_j[63]`.
            rd_ext3(scratch, SCR_EQ_RHO_J + 63 * EXT3_BYTES)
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

/// Tiny 12-entry memoization cache (~312 B on stack!) for `shift_bilinear_scratch`.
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

/// Build the disjoint coset domain `X^d + U^(0)` directly into `scratch[SCR_DOM_TW/SCR_DOM_SH]`
/// using only 256 B of stack (`[GF2_64; 16]`).
#[inline(never)]
fn store_disjoint_dom_in_scratch(scratch: &mut [u8], d: usize, steps: usize) {
    let mut basis = [GF2_64::ZERO; 16];
    for i in 0..d {
        basis[i] = GF2_64::new(1u64 << i);
    }
    let mut cur_shift = GF2_64::new(1u64 << d);
    let mut cur_len = d;
    for step in 0..steps {
        let g0_inv = basis[0].inverse();
        let s = cur_shift * g0_inv;
        scratch[SCR_DOM_SH + step * 8..SCR_DOM_SH + (step + 1) * 8].copy_from_slice(&s.0.to_le_bytes());
        let mut next_basis = [GF2_64::ZERO; 16];
        for i in 0..16 {
            let w_bits = if i + 1 < cur_len {
                let w = basis[i + 1] * g0_inv;
                next_basis[i] = w.square() ^ w;
                w.0
            } else {
                0
            };
            let off = SCR_DOM_TW + (step * 16 + i) * 8;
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
    let row_base = SCR_DOM_TW + step * 16 * 8;
    while j != 0 {
        let bit = j.trailing_zeros() as usize;
        acc ^= rd_u64(scratch, row_base + bit * 8);
        j &= j - 1;
    }
    GF2_64(acc)
}

/// Evaluate `iters` Frobenius steps of Galois–Vandermonde Ring-Switching LHS directly inside
/// `scratch[SCR_S_WORK..]` (zero stack array!), returning `(updated_acc, updated_alpha_pow)`.
#[inline(never)]
fn ring_switch_lhs_chunk_in_scratch(
    scratch: &mut [u8],
    alpha: Ext3,
    mut acc: Ext3,
    mut alpha_pow: Ext3,
    iters: usize,
) -> (Ext3, Ext3) {
    for _ in 0..iters {
        let mut inner = rd_ext3(scratch, SCR_S_WORK + 63 * EXT3_BYTES);
        for u in (0..63).rev() {
            inner = inner.mul_x() ^ rd_ext3(scratch, SCR_S_WORK + u * EXT3_BYTES);
        }
        acc ^= alpha_pow * inner;
        alpha_pow *= alpha;
        for u in 0..64 {
            let off = SCR_S_WORK + u * EXT3_BYTES;
            let sq = rd_ext3(scratch, off).square();
            wr_ext3(scratch, off, sq);
        }
    }
    (acc, alpha_pow)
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

/// Advance the deterministic verifier cursor inside `stage` by ONE atomic sub-step (`<= 1.4M CU`).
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
    if stage.len() < STAGE_PAYLOAD_OFF + proof_len {
        return Err(ERR_PROOF_FORMAT);
    }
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
            crank_wprg_weights(vk, stage, proof_len, row_chunk.max(1))?;
            Ok(false)
        }
        STEP_INNER_FINAL => {
            crank_inner_final(vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_RING_SWITCH_0 => {
            crank_ring_switch_0(h, vk, stage, proof_len)?;
            Ok(false)
        }
        STEP_RING_SWITCH_1 => {
            crank_ring_switch_1(stage, proof_len)?;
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

#[inline(always)]
fn split_stage(stage: &mut [u8], proof_len: usize) -> (&mut [u8], &mut [u8], &mut [u8], &[u8]) {
    let (head_state_scr, proof_full) = stage.split_at_mut(STAGE_PAYLOAD_OFF);
    let (head_state, scratch) = head_state_scr.split_at_mut(STAGE_SCRATCH_OFF);
    let (header, state_buf) = head_state.split_at_mut(STAGE_STATE_OFF);
    (header, state_buf, scratch, &proof_full[..proof_len])
}

#[inline(never)]
fn crank_outer<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let vk_digest: Digest = stage[STAGE_VK_DIGEST..STAGE_VK_DIGEST + 32].try_into().unwrap();
    let pub_digest: Digest = stage[STAGE_PUB_DIGEST..STAGE_PUB_DIGEST + 32].try_into().unwrap();
    let tier = stage[STAGE_TIER];
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);
    validate_proof_prefix(h, vk, tier, &pub_digest, proof)?;

    let wv = vk.wprg.word_vars();
    let rv = vk.wprg.row_vars();
    let params = BaseFoldParams::everyday80(wv).ok_or(ERR_PROOF_FORMAT)?;
    let root0: Digest = proof[12..44].try_into().unwrap();
    let (_, pub_slice) = parse_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let mut cur = PROOF_HEADER_BYTES + pub_slice.len();

    let mut t = KeccakTranscript::new(h, b"solana-keccak-slab");
    t.absorb_digest(h, TAG_VK, &vk_digest);
    t.absorb_digest(h, TAG_PUB_IO, &pub_digest);
    t.absorb(h, TAG_PARAMS, &params.descriptor());
    t.absorb_digest(h, TAG_ROOT0, &root0);

    // 1. WPRG Outer Zerocheck (`6 + rv + 1` degree-3 rounds).
    let mut tau_j = [Ext3::ZERO; 6];
    let mut tau_i = [Ext3::ZERO; MAX_ROW_VARS];
    t.fill_challenges(h, &mut tau_j);
    t.fill_challenges(h, &mut tau_i[..rv]);

    let outer_vars = 6 + rv + 1;
    let mut r_outer = [Ext3::ZERO; 6 + MAX_ROW_VARS + 1];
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
    let gamma_word = t.challenge_ext3(h);

    let r_j: [Ext3; 6] = r_outer[0..6].try_into().unwrap();
    let r_i = &r_outer[6..6 + rv];
    let r_rb = r_outer[6 + rv];
    if r_rb.is_zero() || r_rb == Ext3::ONE {
        return Err(ERR_OUTER_SUMCHECK);
    }
    let scale_data = Ext3::ONE ^ r_rb;
    let i_dot = prefix_eq_dot(&tau_i[..rv], r_i, vk.wprg.num_and_rows);
    let e_eval = scale_data * eq_eval(&tau_j, &r_j) * i_dot;
    if outer_claim != e_eval * ((va * vb) ^ vc) {
        return Err(ERR_OUTER_SUMCHECK);
    }

    // 2. Populate `eq_r_j` & `eq_r_i` directly in scratch and compute `const_sum`.
    if (1usize << rv) > 512 {
        return Err(ERR_PROOF_FORMAT);
    }
    fill_eq_in_scratch(scratch, SCR_EQ_R_J, &r_j);
    fill_eq_in_scratch(scratch, SCR_EQ_R_I, r_i);

    let g2 = gamma_word * gamma_word;
    let mut const_sum = Ext3::ZERO;
    for i in 0..vk.wprg.num_and_rows {
        let ca = vk.wprg.row_const(i, 0);
        let cb = vk.wprg.row_const(i, 1);
        let cc = vk.wprg.row_const(i, 2);
        if (ca | cb | cc) == 0 {
            continue;
        }
        let ei = scale_data * rd_ext3(scratch, SCR_EQ_R_I + i * EXT3_BYTES);
        let mut row_acc = Ext3::ZERO;
        if ca != 0 {
            row_acc ^= mle_u64_from_scratch(ca, scratch, SCR_EQ_R_J);
        }
        if cb != 0 {
            row_acc ^= gamma_word * mle_u64_from_scratch(cb, scratch, SCR_EQ_R_J);
        }
        if cc != 0 {
            row_acc ^= g2 * mle_u64_from_scratch(cc, scratch, SCR_EQ_R_J);
        }
        const_sum ^= ei * row_acc;
    }
    let word_target = va ^ (gamma_word * vb) ^ (g2 * vc) ^ const_sum;

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_GAMMA_WORD, gamma_word);
    wr_ext3(state_buf, ST_SCALE_DATA, scale_data);
    wr_ext3(state_buf, ST_R_RB, r_rb);
    // Stash `word_target` in `ST_W_DATA_ACC` until `STEP_SHOUT_AND_INNER` consumes it.
    wr_ext3(state_buf, ST_W_DATA_ACC, word_target);
    for k in 0..6 {
        wr_ext3(state_buf, ST_R_J + k * EXT3_BYTES, r_j[k]);
    }
    for k in 0..rv {
        wr_ext3(state_buf, ST_R_I + k * EXT3_BYTES, r_i[k]);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = if vk.shout.enabled() { STEP_SHOUT_T } else { STEP_PUB_AND_INNER };
    Ok(())
}

#[inline(never)]
fn crank_shout_t<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);
    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );

    let rvars = vk.shout.read_vars();
    let log_t = vk.shout.log_table;
    let mut tau_k_shout = [Ext3::ZERO; 6];
    let mut tau_j_shout = [Ext3::ZERO; 6];
    t.fill_challenges(h, &mut tau_k_shout[..rvars]);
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

    // Single-pass bit-transposed `T~(r_t, tau_j_shout)`: reads each table entry & `eq_t` ONCE
    // into `scratch[BIT_ACC_OFF..]` (64 Ext3 accumulators), then does at most 64 Ext3 multiplies!
    fill_eq_in_scratch(scratch, SCR_EQ_RHO_J, &tau_j_shout);
    fill_eq_in_scratch(scratch, SCR_EQ_RHO_W, &r_t[..log_t]);
    const BIT_ACC_OFF: usize = SCR_SHOUT_R_T + 8 * EXT3_BYTES; // 21,696..23,232 <= 28,672!
    for j in 0..64 {
        wr_ext3(scratch, BIT_ACC_OFF + j * EXT3_BYTES, Ext3::ZERO);
    }
    let table_len = vk.shout.table_len();
    let mut or_mask = 0u64;
    for tidx in 0..table_len {
        let entry = vk.shout.table_entry(tidx);
        if entry == 0 {
            continue;
        }
        or_mask |= entry;
        let et = rd_ext3(scratch, SCR_EQ_RHO_W + tidx * EXT3_BYTES);
        let mut x = entry;
        while x != 0 {
            let j = x.trailing_zeros() as usize;
            x &= x - 1;
            xor_ext3_at(scratch, BIT_ACC_OFF + j * EXT3_BYTES, et);
        }
    }
    let mut t_mle = Ext3::ZERO;
    while or_mask != 0 {
        let j = or_mask.trailing_zeros() as usize;
        or_mask &= or_mask - 1;
        let sum_t = rd_ext3(scratch, BIT_ACC_OFF + j * EXT3_BYTES);
        t_mle ^= rd_ext3(scratch, SCR_EQ_RHO_J + j * EXT3_BYTES) * sum_t;
    }
    if t_claim != t_mle * ek_val {
        return Err(ERR_SHOUT_SUMCHECK);
    }

    for b in 0..log_t {
        wr_ext3(scratch, SCR_SHOUT_R_T + b * EXT3_BYTES, r_t[b]);
    }
    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_SHOUT_VREAD, shout_v_read);
    wr_ext3(state_buf, ST_SHOUT_EK, ek_val);
    for k in 0..6 {
        wr_ext3(state_buf, ST_TAU_J_SHOUT + k * EXT3_BYTES, tau_j_shout[k]);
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
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);
    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );

    let rvars = vk.shout.read_vars();
    let log_t = vk.shout.log_table;
    let depth = vk.shout.gkr_depth();
    let ek_val = rd_ext3(state_buf, ST_SHOUT_EK);

    let mut cur_z = [Ext3::ZERO; 9];
    for k in 0..rvars {
        cur_z[k] = rd_ext3(state_buf, ST_TAU_K_SHOUT + k * EXT3_BYTES);
    }
    let mut cur_z_len = rvars;
    let mut cur_claim = ek_val;
    for _layer in 0..depth {
        let mut r_layer = [Ext3::ZERO; 9];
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
        let r_tb = rd_ext3(scratch, SCR_SHOUT_R_T + b * EXT3_BYTES);
        const_leaf ^= eq_at_index(&cur_z[..depth], b) * (Ext3::ONE ^ r_tb);
    }
    let shout_addr_target = cur_claim ^ const_leaf;

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_SHOUT_ADDR, shout_addr_target);
    for k in 0..depth {
        wr_ext3(state_buf, ST_R_GKR_B + k * EXT3_BYTES, cur_z[k]);
    }
    for k in 0..rvars {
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
    let wv = vk.wprg.word_vars();
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);
    let (num_pub, pub_slice) = parse_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );
    let word_target = rd_ext3(state_buf, ST_W_DATA_ACC);
    let shout_v_read = if vk.shout.enabled() { rd_ext3(state_buf, ST_SHOUT_VREAD) } else { Ext3::ZERO };
    let shout_addr_target = if vk.shout.enabled() { rd_ext3(state_buf, ST_SHOUT_ADDR) } else { Ext3::ZERO };

    // Public I/O target using scratch slot `SCR_EQ_RHO_J`.
    let mut tau_j_pub = [Ext3::ZERO; 6];
    t.fill_challenges(h, &mut tau_j_pub);
    let eta_pub = t.challenge_ext3(h);
    fill_eq_in_scratch(scratch, SCR_EQ_RHO_J, &tau_j_pub);
    let mut pub_target = Ext3::ZERO;
    let mut eta_pow = Ext3::ONE;
    for p in 0..num_pub {
        let val = rd_u64(pub_slice, 2 + 10 * p + 2);
        if val != 0 {
            pub_target ^= eta_pow * mle_u64_from_scratch(val, scratch, SCR_EQ_RHO_J);
        }
        eta_pow *= eta_pub;
    }

    // Unified Inner Sumcheck (`6 + wv + 1` degree-2 rounds on `M`).
    let beta_sv = t.challenge_ext3(h);
    let beta_sa = t.challenge_ext3(h);
    let beta_shi = t.challenge_ext3(h);
    let beta_pub = t.challenge_ext3(h);

    let mut inner_claim = word_target ^ (beta_pub * pub_target);
    if vk.shout.enabled() {
        inner_claim ^= (beta_sv * shout_v_read) ^ (beta_sa * shout_addr_target);
    }

    let inner_vars = 6 + wv + 1;
    let mut rho = [Ext3::ZERO; 6 + MAX_WORD_VARS + 1];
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
    let rho_b = rho[6 + wv];
    if rho_b.is_zero() || rho_b == Ext3::ONE {
        return Err(ERR_INNER_SUMCHECK);
    }

    // Precompute `eq_rho_j` and `eq_rho_w` into scratch right here so `STEP_WPRG_WEIGHTS` starts
    // with full 1.4M CU headroom for WPRG row evaluation!
    fill_eq_in_scratch(scratch, SCR_EQ_RHO_J, &rho[0..6]);
    fill_eq_in_scratch(scratch, SCR_EQ_RHO_W, &rho[6..6 + wv]);

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_BETA_SV, beta_sv);
    wr_ext3(state_buf, ST_BETA_SA, beta_sa);
    wr_ext3(state_buf, ST_BETA_SHI, beta_shi);
    wr_ext3(state_buf, ST_BETA_PUB, beta_pub);
    wr_ext3(state_buf, ST_ETA_PUB, eta_pub);
    wr_ext3(state_buf, ST_SEG_VAL, seg_val);
    wr_ext3(state_buf, ST_INNER_CLAIM, inner_claim);
    wr_ext3(state_buf, ST_W_DATA_ACC, Ext3::ZERO);
    wr_ext3(state_buf, ST_RHO_B, rho_b);
    for k in 0..6 {
        wr_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES, rho[k]);
        wr_ext3(state_buf, ST_TAU_J_PUB + k * EXT3_BYTES, tau_j_pub[k]);
    }
    for k in 0..wv {
        wr_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES, rho[6 + k]);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    wr_u32(header, STAGE_ROW_CURSOR, 0);
    header[STAGE_CRANK_STEP] = STEP_WPRG_WEIGHTS;
    Ok(())
}

#[inline(never)]
fn crank_wprg_weights(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
    row_chunk: usize,
) -> Result<(), u32> {
    let wv = vk.wprg.word_vars();
    let row_cursor = rd_u32(stage, STAGE_ROW_CURSOR) as usize;
    let (header, state_buf, scratch, _proof) = split_stage(stage, proof_len);

    let gamma_word = rd_ext3(state_buf, ST_GAMMA_WORD);
    let scale_data = rd_ext3(state_buf, ST_SCALE_DATA);
    let mut r_j = [Ext3::ZERO; 6];
    let mut rho_j = [Ext3::ZERO; 6];
    let mut rho_w = [Ext3::ZERO; MAX_WORD_VARS];
    for k in 0..6 {
        r_j[k] = rd_ext3(state_buf, ST_R_J + k * EXT3_BYTES);
        rho_j[k] = rd_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES);
    }
    for k in 0..wv {
        rho_w[k] = rd_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES);
    }

    // `eq_rho_j` and `eq_rho_w` were already populated in scratch by `STEP_PUB_AND_INNER`!
    // Outer-factored `(side, op)` buckets eliminate ALL per-row `gamma` and `shift_bilinear` muls:
    // only 1 `Ext3` mul per non-empty `(row, side, op)` pair across the entire chunk!
    let row_end = (row_cursor + row_chunk).min(vk.wprg.num_and_rows);
    let mut cache = SmallShiftCache::new();
    let g2 = gamma_word * gamma_word;
    let side_coeffs = [Ext3::ONE, gamma_word, g2];
    let mut chunk_acc = Ext3::ZERO;

    let mut b_keys = [0u16; 12]; // key = `(side << 14) | op.pack_u16()` (unique for side 0..3, tag 0..8, arg 0..256)
    let mut b_vals = [Ext3::ZERO; 12];
    let mut b_len = 0usize;

    for i in row_cursor..row_end {
        let ei = rd_ext3(scratch, SCR_EQ_R_I + i * EXT3_BYTES);
        for side in 0..3 {
            let (lo, hi) = vk.wprg.row_term_range(i, side);
            if lo == hi {
                continue;
            }
            let mut side_ops = [0u16; 8];
            let mut side_xors = [Ext3::ZERO; 8];
            let mut side_op_len = 0usize;
            for idx in lo..hi {
                let (w, op) = vk.wprg.term(idx);
                let eq_w = rd_ext3(scratch, SCR_EQ_RHO_W + w * EXT3_BYTES);
                let key = op.pack_u16();
                let mut found = false;
                for k in 0..side_op_len {
                    if side_ops[k] == key {
                        side_xors[k] ^= eq_w;
                        found = true;
                        break;
                    }
                }
                if !found {
                    if side_op_len < 8 {
                        side_ops[side_op_len] = key;
                        side_xors[side_op_len] = eq_w;
                        side_op_len += 1;
                    } else {
                        let sc = if side == 0 { eq_w } else { side_coeffs[side] * eq_w };
                        chunk_acc ^= ei * sc * cache.get(op, &r_j, &rho_j, scratch);
                    }
                }
            }
            for k in 0..side_op_len {
                let prod = ei * side_xors[k];
                let op_key = side_ops[k];
                // `tag < 8` occupies bits 0..3, `arg` occupies bits 8..16, so `side in 0..3` fits cleanly at bits 4..6!
                let bucket_key = ((side as u16) << 4) | op_key;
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
                        let op = LeanShiftOp::decode((op_key & 0xFF) as u8, (op_key >> 8) as u8).unwrap();
                        let sc = if side == 0 { prod } else { side_coeffs[side] * prod };
                        chunk_acc ^= sc * cache.get(op, &r_j, &rho_j, scratch);
                    }
                }
            }
        }
    }
    // Multiply each `(side, op)` bucket by `gamma^side * shift_bilinear(op)` ONCE at end of chunk!
    for b in 0..b_len {
        let bk = b_keys[b];
        let side = ((bk >> 4) & 3) as usize;
        let op = LeanShiftOp::decode((bk & 0x0F) as u8, (bk >> 8) as u8).unwrap();
        let sc = if side == 0 { b_vals[b] } else { side_coeffs[side] * b_vals[b] };
        chunk_acc ^= sc * cache.get(op, &r_j, &rho_j, scratch);
    }

    let mut w_data_acc = rd_ext3(state_buf, ST_W_DATA_ACC);
    w_data_acc ^= scale_data * chunk_acc;
    wr_ext3(state_buf, ST_W_DATA_ACC, w_data_acc);
    wr_u32(header, STAGE_ROW_CURSOR, row_end as u32);
    if row_end >= vk.wprg.num_and_rows {
        header[STAGE_CRANK_STEP] = STEP_INNER_FINAL;
    }
    Ok(())
}

#[inline(never)]
fn crank_inner_final(
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let wv = vk.wprg.word_vars();
    let rv = vk.wprg.row_vars();
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);

    let gamma_word = rd_ext3(state_buf, ST_GAMMA_WORD);
    let g2 = gamma_word * gamma_word;
    let w_data_acc = rd_ext3(state_buf, ST_W_DATA_ACC);
    let r_rb = rd_ext3(state_buf, ST_R_RB);
    let rho_b = rd_ext3(state_buf, ST_RHO_B);
    let seg_val = rd_ext3(state_buf, ST_SEG_VAL);
    let inner_claim = rd_ext3(state_buf, ST_INNER_CLAIM);

    let mut r_j = [Ext3::ZERO; 6];
    let mut rho_j = [Ext3::ZERO; 6];
    let mut r_i = [Ext3::ZERO; MAX_ROW_VARS];
    let mut rho_w = [Ext3::ZERO; MAX_WORD_VARS];
    for k in 0..6 {
        r_j[k] = rd_ext3(state_buf, ST_R_J + k * EXT3_BYTES);
        rho_j[k] = rd_ext3(state_buf, ST_RHO_J + k * EXT3_BYTES);
    }
    for k in 0..rv {
        r_i[k] = rd_ext3(state_buf, ST_R_I + k * EXT3_BYTES);
    }
    for k in 0..wv {
        rho_w[k] = rd_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES);
    }

    let sub = vk.wprg.sub_word_vars();
    let mv = vk.wprg.blind_row_vars();
    let j_inner = eq_eval(&r_j, &rho_j);
    let i_inner = eq_eval(&r_i[..mv], &rho_w[..mv]);
    let mut pad_i = Ext3::ONE;
    for k in mv..rv {
        pad_i *= Ext3::ONE ^ r_i[k];
    }
    let mut pad_w = Ext3::ONE;
    for k in mv..sub {
        pad_w *= Ext3::ONE ^ rho_w[k];
    }
    let mut eq_quad = [Ext3::ZERO; 4];
    crate::field::fill_eq_table(&rho_w[sub..wv], &mut eq_quad);
    let quad_factor = eq_quad[0] ^ (gamma_word * eq_quad[1]) ^ (g2 * eq_quad[2]);
    let w_blind = r_rb * pad_i * pad_w * j_inner * i_inner * quad_factor;

    // ShoutRead linear weights on `b = 0`.
    let mut w_shout = Ext3::ZERO;
    if vk.shout.enabled() {
        let beta_sv = rd_ext3(state_buf, ST_BETA_SV);
        let beta_sa = rd_ext3(state_buf, ST_BETA_SA);
        let beta_shi = rd_ext3(state_buf, ST_BETA_SHI);
        let rvars = vk.shout.read_vars();
        let depth = vk.shout.gkr_depth();
        let log_t = vk.shout.log_table;

        let mut tau_j_shout = [Ext3::ZERO; 6];
        let mut tau_k_shout = [Ext3::ZERO; 6];
        let mut r_gkr_k = [Ext3::ZERO; 6];
        let mut r_gkr_b = [Ext3::ZERO; 3];
        for k in 0..6 {
            tau_j_shout[k] = rd_ext3(state_buf, ST_TAU_J_SHOUT + k * EXT3_BYTES);
            tau_k_shout[k] = rd_ext3(state_buf, ST_TAU_K_SHOUT + k * EXT3_BYTES);
            r_gkr_k[k] = rd_ext3(state_buf, ST_R_GKR_K + k * EXT3_BYTES);
        }
        for k in 0..depth {
            r_gkr_b[k] = rd_ext3(state_buf, ST_R_GKR_B + k * EXT3_BYTES);
        }
        let eq_js_rho = eq_eval(&tau_j_shout, &rho_j);
        // Reuse `SCR_EQ_R_J` (now dead) for `eq_js`!
        fill_eq_in_scratch(scratch, SCR_EQ_R_J, &tau_j_shout);
        let mut hi_bit_dot = Ext3::ZERO;
        for j in log_t..64 {
            hi_bit_dot ^=
                rd_ext3(scratch, SCR_EQ_R_J + j * EXT3_BYTES) * rd_ext3(scratch, SCR_EQ_RHO_J + j * EXT3_BYTES);
        }
        let mut lo_bit_dot = Ext3::ZERO;
        for b in 0..log_t {
            lo_bit_dot ^=
                eq_at_index(&r_gkr_b[..depth], b) * rd_ext3(scratch, SCR_EQ_RHO_J + b * EXT3_BYTES);
        }

        let mut sv_acc = Ext3::ZERO;
        let mut sa_acc = Ext3::ZERO;
        let mut shi_acc = Ext3::ZERO;
        for k in 0..vk.shout.num_reads {
            let (aw, vw) = vk.shout.read_pair(k);
            let ek_tau = eq_at_index(&tau_k_shout[..rvars], k);
            let ek_gkr = eq_at_index(&r_gkr_k[..rvars], k);
            let eq_vw = rd_ext3(scratch, SCR_EQ_RHO_W + vw * EXT3_BYTES);
            let eq_aw = rd_ext3(scratch, SCR_EQ_RHO_W + aw * EXT3_BYTES);
            sv_acc ^= ek_tau * eq_vw;
            sa_acc ^= ek_gkr * eq_aw;
            shi_acc ^= ek_tau * eq_aw;
        }
        w_shout = (beta_sv * eq_js_rho * sv_acc)
            ^ (beta_sa * lo_bit_dot * sa_acc)
            ^ (beta_shi * hi_bit_dot * shi_acc);
    }

    // Public I/O linear weights on `b = 0`.
    let beta_pub = rd_ext3(state_buf, ST_BETA_PUB);
    let eta_pub = rd_ext3(state_buf, ST_ETA_PUB);
    let mut tau_j_pub = [Ext3::ZERO; 6];
    for k in 0..6 {
        tau_j_pub[k] = rd_ext3(state_buf, ST_TAU_J_PUB + k * EXT3_BYTES);
    }
    let (num_pub, pub_slice) = parse_pub_io(proof).ok_or(ERR_PROOF_FORMAT)?;
    let mut pub_w_acc = Ext3::ZERO;
    let mut eta_pow = Ext3::ONE;
    for p in 0..num_pub {
        let w_idx = rd_u16(pub_slice, 2 + 10 * p) as usize;
        pub_w_acc ^= eta_pow * rd_ext3(scratch, SCR_EQ_RHO_W + w_idx * EXT3_BYTES);
        eta_pow *= eta_pub;
    }
    let w_pub = beta_pub * eq_eval(&tau_j_pub, &rho_j) * pub_w_acc;

    let w_total = ((Ext3::ONE ^ rho_b) * (w_data_acc ^ w_shout ^ w_pub)) ^ (rho_b * w_blind);
    if inner_claim != w_total * seg_val {
        return Err(ERR_INNER_SUMCHECK);
    }

    header[STAGE_CRANK_STEP] = STEP_RING_SWITCH_0;
    Ok(())
}

#[inline(never)]
fn crank_ring_switch_0<H: Keccak256Oracle>(
    h: &H,
    _vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);
    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );
    let seg_val = rd_ext3(state_buf, ST_SEG_VAL);

    // `eq(rho_j)` ALREADY lives in `scratch[SCR_EQ_RHO_J..]` from `STEP_PUB_AND_INNER`!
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

    // First half (`i = 0..32`) of Galois–Vandermonde Ring-Switching LHS.
    let (acc_mid, alpha_mid) = ring_switch_lhs_chunk_in_scratch(scratch, alpha_rs, Ext3::ZERO, Ext3::ONE, 32);

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_ALPHA_RS, alpha_rs);
    wr_ext3(state_buf, ST_W_DATA_ACC, acc_mid);
    wr_ext3(state_buf, ST_BF_CLAIM, alpha_mid);
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_RING_SWITCH_1;
    Ok(())
}

#[inline(never)]
fn crank_ring_switch_1(stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let (header, state_buf, scratch, _proof) = split_stage(stage, proof_len);
    let alpha_rs = rd_ext3(state_buf, ST_ALPHA_RS);
    let acc_mid = rd_ext3(state_buf, ST_W_DATA_ACC);
    let alpha_mid = rd_ext3(state_buf, ST_BF_CLAIM);

    // Second half (`i = 32..64`) of Galois–Vandermonde Ring-Switching LHS.
    let (target_rs, _) = ring_switch_lhs_chunk_in_scratch(scratch, alpha_rs, acc_mid, alpha_mid, 32);
    wr_ext3(state_buf, ST_W_DATA_ACC, target_rs);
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
    let wv = vk.wprg.word_vars();
    let params = BaseFoldParams::everyday80(wv).ok_or(ERR_PROOF_FORMAT)?;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);

    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );
    let alpha_rs = rd_ext3(state_buf, ST_ALPHA_RS);
    let target_rs = rd_ext3(state_buf, ST_W_DATA_ACC);
    let rho_b = rd_ext3(state_buf, ST_RHO_B);
    let mut z_hi = [Ext3::ZERO; MAX_WORD_VARS + 1];
    for k in 0..wv {
        z_hi[k] = rd_ext3(state_buf, ST_RHO_W + k * EXT3_BYTES);
    }
    z_hi[wv] = rho_b;

    // 2. Interleaved mask fold + lockstep BaseFold sumcheck.
    let mask_claim = read_proof_ext3(proof, &mut cur)?;
    t.absorb_ext3(h, TAG_BF_MASK, &[mask_claim]);
    let gamma_bf = t.challenge_nonzero_ext3(h);

    let mut bf_claim = target_rs ^ (gamma_bf * mask_claim);
    let root0: Digest = proof[12..44].try_into().unwrap();
    scratch[SCR_ROOTS..SCR_ROOTS + 32].copy_from_slice(&root0);

    let total_folds = params.total_folds();
    let mut r_fold = [Ext3::ZERO; 9];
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
    let mut z_cur = [Ext3::ZERO; MAX_WORD_VARS + 1];
    z_cur[..wv + 1].copy_from_slice(&z_hi[..wv + 1]);
    let alpha_mid = ring_switch_w_final_chunk(
        alpha_rs,
        Ext3::ONE,
        &r_fold[..total_folds],
        &mut z_cur[..wv + 1],
        params.final_vars,
        &mut w_final,
        32,
    );

    // Save partial `w_final`, `z_cur`, `alpha_mid`, `r_fold`, `bf_claim`, `gamma_bf`, and transcript!
    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    wr_ext3(state_buf, ST_ALPHA_RS, alpha_rs);
    wr_ext3(state_buf, ST_GAMMA_BF, gamma_bf);
    wr_ext3(state_buf, ST_BF_CLAIM, bf_claim);
    wr_ext3(state_buf, ST_W_DATA_ACC, alpha_mid);
    for step in 0..total_folds {
        wr_ext3(state_buf, ST_R_FOLD + step * EXT3_BYTES, r_fold[step]);
    }
    for i in 0..n_final {
        wr_ext3(scratch, SCR_FINAL_TMP + i * EXT3_BYTES, w_final[i]);
    }
    for k in 0..wv + 1 {
        wr_ext3(scratch, SCR_S_WORK + k * EXT3_BYTES, z_cur[k]);
    }
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_BF_WFINAL;
    Ok(())
}

/// Fast binary-tree `eq`-folded chunk of `ring_switch_w_final` (`iters` Frobenius steps):
/// uses only `active_u - 1` multiplies per step (`1` for `m=11`, `3` for `m=10`).
#[inline(never)]
fn ring_switch_w_final_chunk(
    alpha: Ext3,
    mut alpha_pow: Ext3,
    r_fold: &[Ext3],
    z_cur: &mut [Ext3],
    final_vars: usize,
    w_final: &mut [Ext3],
    iters: usize,
) -> Ext3 {
    let tf = r_fold.len();
    let tail_vars = final_vars - 1; // 1 for m=11, 2 for m=10
    let mut one_plus_r = [Ext3::ZERO; 10];
    for t in 0..tf {
        one_plus_r[t] = Ext3::ONE ^ r_fold[t];
    }
    for _ in 0..iters {
        let mut prod = alpha_pow;
        for t in 0..tf {
            prod *= one_plus_r[t] ^ z_cur[t];
        }
        if tail_vars == 1 {
            let t1 = prod * z_cur[tf];
            w_final[0] ^= prod ^ t1;
            w_final[1] ^= t1;
        } else {
            // tail_vars == 2 (active_u == 4): 3 multiplies!
            let p1 = prod * z_cur[tf];
            let p0 = prod ^ p1;
            let q2 = p0 * z_cur[tf + 1];
            let q3 = p1 * z_cur[tf + 1];
            w_final[0] ^= p0 ^ q2;
            w_final[1] ^= p1 ^ q3;
            w_final[2] ^= q2;
            w_final[3] ^= q3;
        }
        alpha_pow *= alpha;
        for zc in z_cur.iter_mut() {
            *zc = zc.square();
        }
    }
    alpha_pow
}

#[inline(never)]
fn crank_bf_wfinal_and_pow<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let _ = ring_switch_w_final;
    let wv = vk.wprg.word_vars();
    let params = BaseFoldParams::everyday80(wv).ok_or(ERR_PROOF_FORMAT)?;
    let total_folds = params.total_folds();
    let n_final = 1usize << params.final_vars;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);

    let mut t = KeccakTranscript::from_bytes(
        state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].try_into().unwrap(),
    );
    let alpha_rs = rd_ext3(state_buf, ST_ALPHA_RS);
    let alpha_mid = rd_ext3(state_buf, ST_W_DATA_ACC);
    let bf_claim = rd_ext3(state_buf, ST_BF_CLAIM);
    let mut r_fold = [Ext3::ZERO; 9];
    for step in 0..total_folds {
        r_fold[step] = rd_ext3(state_buf, ST_R_FOLD + step * EXT3_BYTES);
    }
    let mut w_final = [Ext3::ZERO; MAX_FINAL_COEFFS];
    let mut final_hyp = [Ext3::ZERO; MAX_FINAL_COEFFS];
    for i in 0..n_final {
        w_final[i] = rd_ext3(scratch, SCR_FINAL_TMP + i * EXT3_BYTES);
        final_hyp[i] = rd_ext3(scratch, SCR_FINAL_COEFFS + i * EXT3_BYTES);
    }
    let mut z_cur = [Ext3::ZERO; MAX_WORD_VARS + 1];
    for k in 0..wv + 1 {
        z_cur[k] = rd_ext3(scratch, SCR_S_WORK + k * EXT3_BYTES);
    }

    // Complete second half (`i = 32..64`) of `w_final` and check BaseFold sumcheck final claim!
    ring_switch_w_final_chunk(
        alpha_rs,
        alpha_mid,
        &r_fold[..total_folds],
        &mut z_cur[..wv + 1],
        params.final_vars,
        &mut w_final,
        32,
    );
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
    let mut q_idx = [0u16; MAX_QUERIES];
    let unique_q = t.sample_sorted_unique_queries(h, params.stage0_leaves(), params.queries, &mut q_idx);
    for (i, &q) in q_idx[..unique_q].iter().enumerate() {
        wr_u16(scratch, SCR_ACTIVE_IDX + 2 * i, q);
    }

    state_buf[ST_TRANSCRIPT..ST_TRANSCRIPT + 36].copy_from_slice(&t.to_bytes());
    store_disjoint_dom_in_scratch(scratch, params.d0(), params.code_word_vars);
    wr_u16(header, STAGE_ACTIVE_COUNT, unique_q as u16);
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_TREE_CURSOR] = 0;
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
    let wv = vk.wprg.word_vars();
    let _params = BaseFoldParams::everyday80(wv).ok_or(ERR_PROOF_FORMAT)?;
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);

    let gamma_bf = rd_ext3(state_buf, ST_GAMMA_BF);
    let r0 = rd_ext3(state_buf, ST_R_FOLD);

    const LEAF0_BYTES: usize = 16 + 48 + STAGE0_SALT_BYTES;
    let leaves_end = cur.checked_add(count * LEAF0_BYTES).ok_or(ERR_PROOF_FORMAT)?;
    if leaves_end > proof.len() {
        return Err(ERR_PROOF_FORMAT);
    }

    for i in 0..count {
        let q = rd_u16(scratch, SCR_ACTIVE_IDX + 2 * i) as usize;
        let base = cur + i * LEAF0_BYTES;
        let m0 = GF2_64(rd_u64(proof, base));
        let m1 = GF2_64(rd_u64(proof, base + 8));
        let w0 = rd_ext3(proof, base + 16);
        let w1 = rd_ext3(proof, base + 40);
        let salt: &[u8; STAGE0_SALT_BYTES] = proof[base + 64..base + 80].try_into().unwrap();

        let leaf_hash = hash_stage0_leaf(h, m0, m1, w0, w1, salt);
        wr_u16(scratch, SCR_MERKLE_IDX + 2 * i, q as u16);
        scratch[SCR_MERKLE_HASH + i * 32..SCR_MERKLE_HASH + (i + 1) * 32].copy_from_slice(&leaf_hash);

        // Factored blend + fold: `fold(m0 + g*w0, m1 + g*w1) = fold(m0, m1) + g * fold(w0, w1)`
        let tw = dom_twiddle_scratch(scratch, 0, q);
        let coeff = Ext3([r0.0[0] ^ tw.0, r0.0[1], r0.0[2]]);
        let fold_m = Ext3::from_gf64(m0) ^ coeff.mul_gf64(m0 ^ m1);
        let fold_w = w0 ^ (coeff * (w0 ^ w1));
        let folded = fold_m ^ (gamma_bf * fold_w);
        wr_ext3(scratch, SCR_ACTIVE_VAL + i * EXT3_BYTES, folded);
    }
    cur = leaves_end;

    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_CRANK_STEP] = STEP_TREE0_MERKLE;
    Ok(())
}

#[inline(never)]
fn crank_tree0_merkle<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let wv = vk.wprg.word_vars();
    let params = BaseFoldParams::everyday80(wv).ok_or(ERR_PROOF_FORMAT)?;
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, _state_buf, scratch, proof) = split_stage(stage, proof_len);

    let root0: Digest = scratch[SCR_ROOTS..SCR_ROOTS + 32].try_into().unwrap();
    let height0 = params.d0() - params.fold_schedule[0];
    if !verify_octopus_merkle_in_scratch(h, &root0, height0, count, scratch, proof, &mut cur) {
        return Err(ERR_MERKLE_FAILED);
    }

    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    header[STAGE_TREE_CURSOR] = 1;
    header[STAGE_CRANK_STEP] = STEP_INNER_TREES;
    Ok(())
}

fn verify_octopus_merkle_in_scratch<H: Keccak256Oracle>(
    h: &H,
    expected_root: &Digest,
    height: usize,
    mut count: usize,
    scratch: &mut [u8],
    proof: &[u8],
    sib_cursor: &mut usize,
) -> bool {
    if count == 0 {
        return false;
    }
    for lvl in 0..height {
        let mut out_len = 0usize;
        let mut i = 0usize;
        while i < count {
            let idx = rd_u16(scratch, SCR_MERKLE_IDX + 2 * i) as usize;
            let parent = idx >> 1;
            let left_h: Digest = scratch[SCR_MERKLE_HASH + i * 32..SCR_MERKLE_HASH + (i + 1) * 32]
                .try_into()
                .unwrap();
            let h_node = if (idx & 1) == 0
                && i + 1 < count
                && (rd_u16(scratch, SCR_MERKLE_IDX + 2 * (i + 1)) as usize) == idx + 1
            {
                let right_h: Digest =
                    scratch[SCR_MERKLE_HASH + (i + 1) * 32..SCR_MERKLE_HASH + (i + 2) * 32]
                        .try_into()
                        .unwrap();
                i += 2;
                hash_merkle_node(h, lvl as u8, parent as u32, &left_h, &right_h)
            } else {
                let Some(sib_slice) = proof.get(*sib_cursor..*sib_cursor + 32) else {
                    return false;
                };
                *sib_cursor += 32;
                let sib: &Digest = sib_slice.try_into().unwrap();
                i += 1;
                if (idx & 1) == 0 {
                    hash_merkle_node(h, lvl as u8, parent as u32, &left_h, sib)
                } else {
                    hash_merkle_node(h, lvl as u8, parent as u32, sib, &left_h)
                }
            };
            wr_u16(scratch, SCR_MERKLE_IDX + 2 * out_len, parent as u16);
            scratch[SCR_MERKLE_HASH + out_len * 32..SCR_MERKLE_HASH + (out_len + 1) * 32]
                .copy_from_slice(&h_node);
            out_len += 1;
        }
        count = out_len;
    }
    let final_root: Digest = scratch[SCR_MERKLE_HASH..SCR_MERKLE_HASH + 32].try_into().unwrap();
    count == 1 && rd_u16(scratch, SCR_MERKLE_IDX) == 0 && final_root == *expected_root
}

#[inline(never)]
fn crank_inner_tree<H: Keccak256Oracle>(
    h: &H,
    vk: &VkView<'_>,
    stage: &mut [u8],
    proof_len: usize,
) -> Result<(), u32> {
    let wv = vk.wprg.word_vars();
    let params = BaseFoldParams::everyday80(wv).ok_or(ERR_PROOF_FORMAT)?;
    let tree_idx = stage[STAGE_TREE_CURSOR] as usize;
    if tree_idx == 0 || tree_idx >= params.num_trees {
        return Err(ERR_PROOF_FORMAT);
    }
    let count = rd_u16(stage, STAGE_ACTIVE_COUNT) as usize;
    let mut cur = rd_u32(stage, STAGE_PROOF_CURSOR) as usize;
    let (header, state_buf, scratch, proof) = split_stage(stage, proof_len);

    let mut step0 = 0usize;
    for t in 0..tree_idx {
        step0 += params.fold_schedule[t];
    }
    let k_fold = params.fold_schedule[tree_idx];
    if k_fold != 2 {
        return Err(ERR_PROOF_FORMAT);
    }
    let height = params.d0() - step0 - k_fold;
    let r0 = rd_ext3(state_buf, ST_R_FOLD + step0 * EXT3_BYTES);
    let r1 = rd_ext3(state_buf, ST_R_FOLD + (step0 + 1) * EXT3_BYTES);

    let mut next_count = 0usize;
    let mut a_pos = 0usize;
    while a_pos < count {
        let fib = (rd_u16(scratch, SCR_ACTIVE_IDX + 2 * a_pos) as usize) >> 2;
        let mut full_fiber = [Ext3::ZERO; 4];
        let mut present = [false; 4];
        while a_pos < count && ((rd_u16(scratch, SCR_ACTIVE_IDX + 2 * a_pos) as usize) >> 2) == fib {
            let slot = (rd_u16(scratch, SCR_ACTIVE_IDX + 2 * a_pos) as usize) & 3;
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
        wr_u16(scratch, SCR_MERKLE_IDX + 2 * next_count, fib as u16);
        scratch[SCR_MERKLE_HASH + next_count * 32..SCR_MERKLE_HASH + (next_count + 1) * 32]
            .copy_from_slice(&leaf_hash);

        let base_j = fib << 1;
        let tw0 = dom_twiddle_scratch(scratch, step0, base_j);
        let tw1 = dom_twiddle_scratch(scratch, step0, base_j + 1);
        let u0 = fold_pair(full_fiber[0], full_fiber[1], tw0, r0);
        let u1 = fold_pair(full_fiber[2], full_fiber[3], tw1, r0);
        let tw_hi = dom_twiddle_scratch(scratch, step0 + 1, fib);
        let folded = fold_pair(u0, u1, tw_hi, r1);

        wr_u16(scratch, SCR_NEXT_IDX + 2 * next_count, fib as u16);
        wr_ext3(scratch, SCR_NEXT_VAL + next_count * EXT3_BYTES, folded);
        next_count += 1;
    }

    let root_t: Digest = scratch[SCR_ROOTS + tree_idx * 32..SCR_ROOTS + (tree_idx + 1) * 32]
        .try_into()
        .unwrap();
    if !verify_octopus_merkle_in_scratch(h, &root_t, height, next_count, scratch, proof, &mut cur) {
        return Err(ERR_MERKLE_FAILED);
    }

    for i in 0..next_count {
        let idx = rd_u16(scratch, SCR_NEXT_IDX + 2 * i);
        let val = rd_ext3(scratch, SCR_NEXT_VAL + i * EXT3_BYTES);
        wr_u16(scratch, SCR_ACTIVE_IDX + 2 * i, idx);
        wr_ext3(scratch, SCR_ACTIVE_VAL + i * EXT3_BYTES, val);
    }
    wr_u16(header, STAGE_ACTIVE_COUNT, next_count as u16);
    wr_u32(header, STAGE_PROOF_CURSOR, cur as u32);
    if tree_idx + 1 < params.num_trees {
        header[STAGE_TREE_CURSOR] = (tree_idx + 1) as u8;
    } else {
        header[STAGE_CRANK_STEP] = STEP_FINAL_CHECK;
    }
    Ok(())
}

#[inline(never)]
fn crank_final_check(vk: &VkView<'_>, stage: &mut [u8], proof_len: usize) -> Result<(), u32> {
    let wv = vk.wprg.word_vars();
    let params = BaseFoldParams::everyday80(wv).ok_or(ERR_PROOF_FORMAT)?;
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

    for i in 0..count {
        let pos = rd_u16(scratch, SCR_ACTIVE_IDX + 2 * i) as usize;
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

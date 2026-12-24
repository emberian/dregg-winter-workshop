// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single authoritative `#![no_std]` zero-alloc `PTQ1_0` codec and generalized `PTJ1`/`PTC1`
//! single-column inner-product dispute verifier supporting ALL Ternary-Bonsai-27B shapes:
//! - arbitrary 128-multiple `K` (`5120` = 40 tiles, `6144` = 48 tiles `ssm_out`/`attn_out`,
//!   `10240` = 80 tiles `mtp.eh_proj`, `17408` = 136 tiles `ffn_down`, up to `COL_DISPUTE_MAX_K = 32640`),
//! - arbitrary 128-multiple `N` up to `COL_DISPUTE_MAX_N = 248_320` (`lm_head`).
//!
//! ## Account layouts (`PTJ1` & `PTC1`)
//! These were accounts of an earlier build of `dreggference-col-dispute`. The program in this tree has only the
//! [`dispute58`] court and reads neither. `dark-pouw`'s receipts still write both:
//! - `PTJ1`:
//!   - `K = 5120` (`198 B`): `magic(4) || root(32) || n(4) || m(4) || row_root(32) || claimant(32) || out_root(32) || status(1) || verdict(1) || t(4) || j(4) || claimed(8) || actual(8) || source_job(32)`
//!   - `K != 5120` (`202 B`): `198 B` prefix `|| k(4)` (`k` in `u32` LE at `[198..202]`).
//! - `PTC1` (`45 + (K / 128) * 29` bytes for every `K`, e.g. `1,205 B` for `5120`, `1,437 B` for `6144`, `2,365 B` for `10240`, `3,989 B` for `17408`):
//!   - `magic(4) || root(32) || n(4) || j(4) || loaded(1) || cols[(K / 128) * 29]`
//!   Because `loaded` counts `0..=255` groups (`<= 32,640`) and `cache.len()` uniquely determines
//!   `groups = (cache.len() - 45) / 29`, every width shares the exact same `45 B` header.

use crate::fp61::BQ5;
use crate::keccak::{ds, node_hash, Digest, TurboShake256};

pub const TILE: usize = 128;
pub const PTQ1_BLOCK_BYTES: usize = 28;
pub const COL_GROUP_BYTES: usize = PTQ1_BLOCK_BYTES + 1; // 29 B
pub const TILE_BYTES: usize = TILE * COL_GROUP_BYTES; // 3,712 B

/// Magic tags of the `PTJ1` court.
pub const COL_DISPUTE_CACHE_TAG: [u8; 4] = *b"PTC1";
pub const COL_DISPUTE_JOB_TAG: [u8; 4] = *b"PTJ1";

/// Legacy `K = 5120` account sizes.
pub const COL_DISPUTE_SBF_K: usize = 5120;
pub const COL_DISPUTE_SBF_GROUPS: usize = COL_DISPUTE_SBF_K / TILE; // 40
pub const BONSAI_K5120_COL_BYTES: usize = COL_DISPUTE_SBF_GROUPS * COL_GROUP_BYTES; // 1,160 B
pub const BONSAI_K5120_CACHE_SIZE: usize = 45 + BONSAI_K5120_COL_BYTES; // 1,205 B
pub const COL_DISPUTE_JOB_SIZE: usize = 198;

/// Generalized arbitrary-`K` account header/total sizes.
pub const COL_DISPUTE_JOB_SIZE_EXT: usize = 202;
pub const COL_DISPUTE_CACHE_HEADER: usize = 45;
pub const COL_DISPUTE_WIDTHS: [usize; 4] = [5120, 6144, 10240, 17408];

/// Instruction argument lengths (legacy vs wide `k: u32 LE` at `[136..140]`).
pub const COL_DISPUTE_IX0_ARGS_LEN: usize = 136;
pub const COL_DISPUTE_IX0_ARGS_LEN_EXT: usize = 140;
pub const COL_DISPUTE_IX1_ARGS_LEN: usize = 32;
pub const COL_DISPUTE_IX2_ARGS_LEN: usize = 40;

/// Full Bonsai-27B supported bounds (`K in {5120, 6144, 10240, 17408}` up to `255 * 128 = 32,640`; `N <= 248,320` `lm_head`).
pub const COL_DISPUTE_MAX_K: usize = 255 * TILE;
pub const COL_DISPUTE_MAX_N: usize = 248_320;

/// Matrix SHA-256 Merkle domains of the `PTJ1` court.
pub const COL_DISPUTE_ROW_DOMAIN: &[u8] = b"dreggference/Bc-i40/v1";
pub const COL_DISPUTE_OUTPUT_DOMAIN: &[u8] = b"dreggference/Yq5/v1";
pub const COL_DISPUTE_NODE_DOMAIN: &[u8] = b"dreggference/matrix-node/v1";

/// Check whether `(k, n)` is a valid `PTQ1_0` column-dispute shape (`K <= 32,640`, `N <= 248,320`, both multiples of 128).
#[inline]
pub const fn valid_col_dispute_dims(k: usize, n: usize) -> bool {
    k > 0
        && k % TILE == 0
        && k <= COL_DISPUTE_MAX_K
        && n > 0
        && n % TILE == 0
        && n <= COL_DISPUTE_MAX_N
}

/// Exact `PTC1` account byte length for any `K` (`45 + (K / 128) * 29`).
#[inline]
pub const fn col_dispute_cache_size(k: usize) -> usize {
    COL_DISPUTE_CACHE_HEADER + (k / TILE) * COL_GROUP_BYTES
}

/// Alias for [`col_dispute_cache_size`].
#[inline]
pub const fn col_dispute_cache_size_ext(k: usize) -> usize {
    col_dispute_cache_size(k)
}

/// Exact binary Merkle depth for `count` leaves (`count > 0`).
#[inline]
pub const fn col_dispute_tree_depth(count: u64) -> usize {
    assert!(count > 0, "matrix tree count must be > 0");
    (u64::BITS - (count - 1).leading_zeros()) as usize
}

/// Model `PTQ1_0` block tree depth for `(k, n)`.
#[inline]
pub const fn ptq1_model_tree_depth(k: usize, n: usize) -> Option<usize> {
    if !valid_col_dispute_dims(k, n) {
        return None;
    }
    let leaves = match (k / TILE).checked_mul(n / TILE) {
        Some(v) => v,
        None => return None,
    };
    let pow2 = match leaves.checked_next_power_of_two() {
        Some(v) => v,
        None => return None,
    };
    Some(pow2.trailing_zeros() as usize)
}

/// Trit `e` (`0..128`) of a 28-byte `PTQ1_0` block, in `{-1, 0, +1}`.
#[inline(always)]
pub const fn ptq1_0_trit(blk: &[u8], e: usize) -> i8 {
    let (b, n) = if e < 80 {
        (blk[e & 15], e >> 4)
    } else if e < 120 {
        (blk[16 + ((e - 80) & 7)], (e - 80) >> 3)
    } else {
        (blk[24 + ((e - 120) & 1)], (e - 120) >> 1)
    };
    const PW: [u32; 5] = [1, 3, 9, 27, 81];
    let q = (b as u32 * PW[n]) & 255;
    ((q * 3) >> 8) as i8 - 1
}

#[inline(always)]
const fn ptq1_pack5(d0: i8, d1: i8, d2: i8, d3: i8, d4: i8) -> u8 {
    let v = ((((d0 + 1) as u16 * 3 + (d1 + 1) as u16) * 3 + (d2 + 1) as u16) * 3 + (d3 + 1) as u16)
        * 3
        + (d4 + 1) as u16;
    ((v * 256 + 242) / 243) as u8
}

/// Encode 128 trits `in {-1, 0, 1}` and an fp16 scale `d_f16` into a 28-byte `PTQ1_0` block.
pub fn ptq1_0_encode(trits: &[i8; 128], d_f16: u16) -> [u8; PTQ1_BLOCK_BYTES] {
    assert!(
        trits.iter().all(|&t| (-1..=1).contains(&t)),
        "PTQ1_0 encodes trits only"
    );
    let mut blk = [0u8; PTQ1_BLOCK_BYTES];
    for m in 0..16 {
        blk[m] = ptq1_pack5(
            trits[m],
            trits[m + 16],
            trits[m + 32],
            trits[m + 48],
            trits[m + 64],
        );
    }
    for m in 0..8 {
        blk[16 + m] = ptq1_pack5(
            trits[80 + m],
            trits[88 + m],
            trits[96 + m],
            trits[104 + m],
            trits[112 + m],
        );
    }
    for h in 0..2 {
        blk[24 + h] = ptq1_pack5(
            trits[120 + h],
            trits[122 + h],
            trits[124 + h],
            trits[126 + h],
            -1,
        );
    }
    blk[26..28].copy_from_slice(&d_f16.to_le_bytes());
    blk
}

/// Canonical zero-alloc leaf hash for `PTQ1_0` `128 x 128` block `(bl, bj)`.
pub fn ptq1_block_leaf_hash_raw(bl: u32, bj: u32, tile_3712: &[u8]) -> Digest {
    assert_eq!(tile_3712.len(), TILE_BYTES);
    let mut h = TurboShake256::new(ds::LEAF);
    h.absorb(b"P")
        .absorb_u32(bl)
        .absorb_u32(bj)
        .absorb(tile_3712);
    h.digest32()
}

/// Canonical zero-alloc leaf hash from separate `blocks` (`3,584 B`) and signed `q` (`128 B`).
pub fn ptq1_block_leaf_hash(bl: usize, bj: usize, blocks: &[u8], q: &[i8]) -> Digest {
    assert_eq!(blocks.len(), TILE * PTQ1_BLOCK_BYTES);
    assert_eq!(q.len(), TILE);
    let mut h = TurboShake256::new(ds::LEAF);
    h.absorb(b"P")
        .absorb_u32(bl as u32)
        .absorb_u32(bj as u32)
        .absorb(blocks);
    let mut qb = [0u8; TILE];
    for c in 0..TILE {
        qb[c] = q[c] as u8;
    }
    h.absorb(&qb);
    h.digest32()
}

/// Decode a 5-byte signed little-endian `i40` into `i64`.
#[inline(always)]
pub const fn decode_signed_i40(b: &[u8]) -> i64 {
    (b[0] as i64)
        | ((b[1] as i64) << 8)
        | ((b[2] as i64) << 16)
        | ((b[3] as i64) << 24)
        | ((b[4] as i8 as i64) << 32)
}

/// Fast digit-plane strip dot product for a `PTQ1_0` packed strip of width `WIDTH`.
#[inline(always)]
pub fn strip_dot<const WIDTH: usize>(rows: &[u8], packed: &[u8]) -> i64 {
    let mut sum = 0i64;
    for (values, power) in rows.chunks_exact(5 * WIDTH).zip([1u8, 3, 9, 27, 81]) {
        for (b, word) in packed.iter().zip(values.chunks_exact(5)) {
            let digit = b.wrapping_mul(power);
            let trit = ((u16::from(digit) * 3) >> 8) as i64 - 1;
            sum = sum.wrapping_add(trit * decode_signed_i40(word));
        }
    }
    sum
}

/// Exact single-column `PTQ1_0` dot product modulo `Q5` for arbitrary 128-multiple `K`.
///
/// Accumulates in `i128` (`|group_acc * scale| <= 2^53`; even `K = 1,048,576` stays `< 2^66`)
/// and reduces division-free via [`BQ5`] (`|total| < 2^80`).
pub fn dot_ptq1_column_mod_q5(row_i40: &[u8], column_bytes: &[u8]) -> u64 {
    let groups = column_bytes.len() / COL_GROUP_BYTES;
    debug_assert_eq!(column_bytes.len(), groups * COL_GROUP_BYTES);
    debug_assert_eq!(row_i40.len(), groups * TILE * 5);
    let mut total = 0i128;
    for (r, block) in row_i40
        .chunks_exact(5 * TILE)
        .zip(column_bytes.chunks_exact(COL_GROUP_BYTES))
    {
        let acc = strip_dot::<16>(&r[..400], &block[..16])
            + strip_dot::<8>(&r[400..600], &block[16..24])
            + strip_dot::<2>(&r[600..], &block[24..26]);
        total += (acc as i128) * i128::from(block[PTQ1_BLOCK_BYTES] as i8);
    }
    BQ5.reduce_i128(total)
}

/// Parsed `PTJ1` case metadata (handles both legacy `198 B` `K=5120` and generalized `202 B` `K`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ptj1Header {
    pub k: usize,
    pub n: usize,
    pub m: usize,
    pub status: u8,
    pub verdict: u8,
}

pub fn parse_ptj1_header(job: &[u8]) -> Option<Ptj1Header> {
    if job.get(..4) != Some(COL_DISPUTE_JOB_TAG.as_slice()) {
        return None;
    }
    let k = match job.len() {
        COL_DISPUTE_JOB_SIZE => COL_DISPUTE_SBF_K,
        COL_DISPUTE_JOB_SIZE_EXT => {
            let k = u32::from_le_bytes(job[198..202].try_into().ok()?) as usize;
            if k == COL_DISPUTE_SBF_K {
                return None;
            }
            k
        }
        _ => return None,
    };
    let n = u32::from_le_bytes(job[36..40].try_into().ok()?) as usize;
    let m = u32::from_le_bytes(job[40..44].try_into().ok()?) as usize;
    if m == 0 || !valid_col_dispute_dims(k, n) {
        return None;
    }
    Some(Ptj1Header {
        k,
        n,
        m,
        status: job[140],
        verdict: job[141],
    })
}

/// Parsed `PTC1` column-cache metadata (`45 + (K / 128) * 29` bytes for every valid `K`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ptc1Header {
    pub k: usize,
    pub n: usize,
    pub j: usize,
    pub groups: usize,
    pub loaded: usize,
    pub data_offset: usize,
}

pub fn parse_ptc1_header(cache: &[u8]) -> Option<Ptc1Header> {
    if cache.get(..4) != Some(COL_DISPUTE_CACHE_TAG.as_slice())
        || cache.len() <= COL_DISPUTE_CACHE_HEADER
    {
        return None;
    }
    let rem = cache.len() - COL_DISPUTE_CACHE_HEADER;
    if rem % COL_GROUP_BYTES != 0 {
        return None;
    }
    let groups = rem / COL_GROUP_BYTES;
    let k = groups.checked_mul(TILE)?;
    let n = u32::from_le_bytes(cache.get(36..40)?.try_into().ok()?) as usize;
    let j = u32::from_le_bytes(cache.get(40..44)?.try_into().ok()?) as usize;
    if !valid_col_dispute_dims(k, n) || j >= n {
        return None;
    }
    Some(Ptc1Header {
        k,
        n,
        j,
        groups,
        loaded: cache[44] as usize,
        data_offset: COL_DISPUTE_CACHE_HEADER,
    })
}

/// Zero-alloc authentication of the next `PTQ1_0` tile into a `PTC1` column cache account.
/// Returns `Ok(())` on success, `Err(0)` on malformed account/args, `Err(1)` on Merkle mismatch.
pub fn authenticate_ptc1_next(cache: &mut [u8], witness: &[u8], offset: usize) -> Result<(), u32> {
    let hdr = parse_ptc1_header(cache).ok_or(0u32)?;
    if hdr.loaded >= hdr.groups {
        return Err(0);
    }
    let bl = hdr.loaded;
    let bj = hdr.j / TILE;
    let tile_cols = hdr.n / TILE;
    let depth = ptq1_model_tree_depth(hdr.k, hdr.n).ok_or(0u32)?;
    let end = offset.checked_add(TILE_BYTES + 32 * depth).ok_or(0u32)?;
    let proof = witness.get(offset..end).ok_or(0u32)?;
    let (tile, path) = proof.split_at(TILE_BYTES);

    let mut h = ptq1_block_leaf_hash_raw(bl as u32, bj as u32, tile);
    let mut idx = bl * tile_cols + bj;
    for sibling in path.chunks_exact(32) {
        let sib: &[u8; 32] = sibling.try_into().unwrap();
        h = if idx & 1 == 0 {
            node_hash(&h, sib)
        } else {
            node_hash(sib, &h)
        };
        idx >>= 1;
    }
    if idx != 0 || h != cache[4..36] {
        return Err(1);
    }

    let col = hdr.j % TILE;
    let at = hdr.data_offset + bl * COL_GROUP_BYTES;
    cache[at..at + PTQ1_BLOCK_BYTES]
        .copy_from_slice(&tile[col * PTQ1_BLOCK_BYTES..(col + 1) * PTQ1_BLOCK_BYTES]);
    cache[at + PTQ1_BLOCK_BYTES] = tile[TILE * PTQ1_BLOCK_BYTES + col];
    cache[44] = (bl + 1) as u8;
    Ok(())
}

/// Zero-alloc matrix Merkle root folding with caller-supplied SHA-256 node hash (lets SBF use
/// native `solana_sha256_hasher::hashv` while host/WASM uses `sha2::Sha256`).
pub fn matrix_root_with(
    mut leaf: Digest,
    mut index: u64,
    path_bytes: &[u8],
    mut hash_node: impl FnMut(&Digest, &Digest) -> Digest,
) -> Digest {
    for sibling in path_bytes.chunks_exact(32) {
        let sib: &[u8; 32] = sibling.try_into().unwrap();
        leaf = if index & 1 == 0 {
            hash_node(&leaf, sib)
        } else {
            hash_node(sib, &leaf)
        };
        index >>= 1;
    }
    leaf
}

/// Zero-alloc `resolve` for both legacy (`K = 5120`) and generalized arbitrary-`K` `PTJ1`/`PTC1`.
/// Returns `Err(0)` on malformed data/dims, `Err(2)` on row Merkle failure, `Err(3)` on output Merkle failure.
pub fn resolve_ptj1_with(
    job: &mut [u8],
    cache: &[u8],
    witness: &[u8],
    t: u32,
    mut hash_row_leaf: impl FnMut(u32, &[u8]) -> Digest,
    mut hash_output_leaf: impl FnMut(u32, u32, &[u8; 8]) -> Digest,
    mut hash_node: impl FnMut(&Digest, &Digest) -> Digest,
) -> Result<(), u32> {
    let jh = parse_ptj1_header(job).ok_or(0u32)?;
    let ch = parse_ptc1_header(cache).ok_or(0u32)?;
    if jh.status != 1
        || ch.loaded != ch.groups
        || ch.k != jh.k
        || ch.n != jh.n
        || cache[4..40] != job[4..40]
        || (t as usize) >= jh.m
    {
        return Err(0);
    }
    let row_depth = col_dispute_tree_depth(jh.m as u64);
    let cells = (jh.m as u64).checked_mul(jh.n as u64).ok_or(0u32)?;
    let output_depth = col_dispute_tree_depth(cells);
    let row_bytes = 5usize.checked_mul(jh.k).ok_or(0u32)?;
    let proof_len = row_bytes
        .checked_add(8)
        .and_then(|v| v.checked_add(32 * (row_depth + output_depth)))
        .ok_or(0u32)?;
    let proof = witness.get(..proof_len).ok_or(0u32)?;
    let (row, tail) = proof.split_at(row_bytes);
    let (claimed_slice, paths) = tail.split_at(8);
    let claimed_arr: [u8; 8] = claimed_slice.try_into().unwrap();
    let (row_path, output_path) = paths.split_at(32 * row_depth);

    let row_leaf = hash_row_leaf(t, row);
    if matrix_root_with(row_leaf, u64::from(t), row_path, &mut hash_node) != job[44..76] {
        return Err(2);
    }
    let output_leaf = hash_output_leaf(t, ch.j as u32, &claimed_arr);
    let cell_idx = u64::from(t) * (jh.n as u64) + (ch.j as u64);
    if matrix_root_with(output_leaf, cell_idx, output_path, &mut hash_node) != job[108..140] {
        return Err(3);
    }
    let actual_u64 = dot_ptq1_column_mod_q5(row, &cache[ch.data_offset..]);
    let actual = actual_u64.to_le_bytes();
    job[140] = 2;
    if actual == claimed_arr {
        job[141] = 2;
    } else {
        job[141] = 3;
    }
    job[142..146].copy_from_slice(&t.to_le_bytes());
    job[146..150].copy_from_slice(&(ch.j as u32).to_le_bytes());
    job[150..158].copy_from_slice(&claimed_arr);
    job[158..166].copy_from_slice(&actual);
    Ok(())
}

/// Host/WASM SHA-256 matrix Merkle helpers (enabled whenever `alloc` / `sha2` is active).
#[cfg(feature = "alloc")]
pub mod sha256_matrix {
    use super::*;
    use alloc::vec::Vec;
    use sha2::{Digest as Sha2Digest, Sha256};

    pub fn encode_bc_row_i40(row: &[i64]) -> Option<Vec<u8>> {
        let mut out = Vec::with_capacity(row.len() * 5);
        for &v in row {
            if !(-(1i64 << 39)..(1i64 << 39)).contains(&v) {
                return None;
            }
            let le = v.to_le_bytes();
            out.extend_from_slice(&le[..5]);
        }
        Some(out)
    }

    pub fn col_dispute_row_leaf(row_t: u32, row_i40: &[u8]) -> Digest {
        let mut hasher = Sha256::new();
        hasher.update(COL_DISPUTE_ROW_DOMAIN);
        hasher.update(row_t.to_le_bytes());
        hasher.update(row_i40);
        hasher.finalize().into()
    }

    pub fn col_dispute_output_leaf(row_t: u32, col_j: u32, val_mod_q5: u64) -> Digest {
        let mut hasher = Sha256::new();
        hasher.update(COL_DISPUTE_OUTPUT_DOMAIN);
        hasher.update(row_t.to_le_bytes());
        hasher.update(col_j.to_le_bytes());
        hasher.update(val_mod_q5.to_le_bytes());
        hasher.finalize().into()
    }

    pub fn col_dispute_matrix_node(left: &Digest, right: &Digest) -> Digest {
        let mut hasher = Sha256::new();
        hasher.update(COL_DISPUTE_NODE_DOMAIN);
        hasher.update(left);
        hasher.update(right);
        hasher.finalize().into()
    }

    pub fn col_dispute_matrix_root(mut leaf: Digest, mut index: u64, path: &[Digest]) -> Digest {
        for sibling in path {
            leaf = if index & 1 == 0 {
                col_dispute_matrix_node(&leaf, sibling)
            } else {
                col_dispute_matrix_node(sibling, &leaf)
            };
            index >>= 1;
        }
        leaf
    }

    pub fn build_col_dispute_matrix_tree(
        leaves: &[Digest],
        index: usize,
    ) -> Option<(Digest, Vec<Digest>)> {
        if leaves.is_empty() || index >= leaves.len() {
            return None;
        }
        let width = leaves.len().next_power_of_two();
        let mut level = Vec::with_capacity(width);
        level.extend_from_slice(leaves);
        level.resize(width, [0u8; 32]);

        let depth = col_dispute_tree_depth(leaves.len() as u64);
        let mut path = Vec::with_capacity(depth);
        let mut cur_idx = index;
        while level.len() > 1 {
            path.push(level[cur_idx ^ 1]);
            let mut next = Vec::with_capacity(level.len() / 2);
            for pair in level.chunks_exact(2) {
                next.push(col_dispute_matrix_node(&pair[0], &pair[1]));
            }
            level = next;
            cur_idx >>= 1;
        }
        Some((level[0], path))
    }

    /// Reference `Q5` constant re-exported for callers checking `val < Q5`.
    pub const MODULUS_Q5: u64 = crate::fp61::Q5;
}

// =================================================================================================
// Canonical 58-Bit `Dispute58` Fraud Court (`S = 16`, `116 B` chunks, `0` staging buffers, `0 B` heap)
//
// 2-Round Explicit On-Chain Prefix Sums (`C[1..=M]` coarse -> `c*` -> `F[1..=32]` fine -> `s_local`):
// - Zero off-chain worker Merkle leaves (`0` data-withholding surface; every prefix accumulator is
//   posted literally on-chain and checked for canonical range, boundary, and chunk continuity).
// - Covers up to `64 * 32 = 2,048` steps (`32,768` scalars: `K <= 32,768` Case B and `Standard128`
//   `ell * n = 8 * 4,096 = 32,768` Case A) in a single transaction per round (`<= 1,194 B <= 1,232 B`
//   legacy Solana MTU including `SetComputeUnitPrice` priority fee).
// - 2-level per-row `ksk_root` (`ksk_root -> ksk_row_root[t*] -> S=16 chunks of ksk_b[t*]`) for
//   arbitrary batch row count `m_rows`.
// =================================================================================================

pub mod dispute58 {
    use super::{ptq1_0_trit, COL_DISPUTE_MAX_K, COL_DISPUTE_MAX_N, PTQ1_BLOCK_BYTES, TILE};

    /// Canonical 58-bit prime: `Q_STREAM = 2^58 - 9 * 2^28 + 1 = 288_230_373_735_792_641`.
    pub const Q_STREAM: u64 = 288_230_373_735_792_641;
    pub const Q_STREAM_BITS: u32 = 58;
    /// Fold constant `2^58 - Q_STREAM = 9 * 2^28 - 1 = 2_415_919_103`.
    pub const Q_FOLD: u64 = 2_415_919_103;

    /// Sub-chunk width `S = 16` (`(16 * 58) / 8 = 116` exact bytes, `0` wasted pad bits).
    pub const SUB_CHUNK: usize = 16;
    pub const PACKED58_SUB16_BYTES: usize = 116;
    /// Canonical subring feature width `d_feat = 32 = 2 * SUB_CHUNK` (`dispute58_chunk16_shift_exact`).
    pub const SUBRING_D_FEAT: usize = 32;
    /// Exact 16-residue chunks per subring time slot (`SUBRING_D_FEAT / SUB_CHUNK = 2`).
    pub const SUBRING_CHUNKS_PER_STEP: usize = SUBRING_D_FEAT / SUB_CHUNK;

    /// Fine steps per coarse chunk (`32` steps of `S = 16` = `512` scalars).
    pub const FINE_STEPS: usize = 32;
    /// Maximum coarse chunks per round (`64 * 8 B = 512 B` in 1 single legacy tx).
    pub const MAX_COARSE_CHUNKS: usize = 64;
    /// Steps covered by a single 2-round `(Coarse, Fine)` window (`64 * 32 = 2,048` steps = `32,768` scalars).
    pub const SUPER_CHUNK_STEPS: usize = MAX_COARSE_CHUNKS * FINE_STEPS;
    /// Maximum super-coarse chunks when `total_steps > SUPER_CHUNK_STEPS` (3-round 64-ary narrowing).
    pub const MAX_SUPER_CHUNKS: usize = MAX_COARSE_CHUNKS;
    /// Maximum Case A `SUB_CHUNK` steps (`64 * 64 * 32 = 131,072` steps = `2,097,152` scalars,
    /// covering production `Everyday80` (`221,184`) and `Standard128` (`442,368`) `8x4` BSGS epochs).
    pub const MAX_CASE_A_STEPS: usize = MAX_SUPER_CHUNKS * SUPER_CHUNK_STEPS;
    /// Maximum `case_a_len` scalars (`2,097,152`).
    pub const MAX_CASE_A_LEN: usize = MAX_CASE_A_STEPS * SUB_CHUNK;
    /// Maximum batch rows for 1-TX Case A `SELECT_CASE` at `N <= 248,320` (`d_n <= 18, d_m <= 8`).
    pub const MAX_STREAM_ROWS: usize = 256;

    /// Challenger turn deadline (`~29 min` at `400 ms/slot`), the same as the worker's. A
    /// challenger that misses it forfeits its bond and the worker is exonerated, so a worker able
    /// to congest or outbid the challenger's transactions for a shorter span cannot buy its own
    /// exoneration.
    pub const ROUND_TIMEOUT_SLOTS: u64 = WORKER_ROUND_TIMEOUT_SLOTS;
    /// Worker turn deadline (`~29 min` at `400 ms/slot`). A worker that misses it is slashed, so
    /// the deadline outlasts a restart, an RPC outage, or a leader withholding its transactions.
    pub const WORKER_ROUND_TIMEOUT_SLOTS: u64 = 4_320;
    /// Longest a case can run from open to verdict: up to four worker turns (Y, SuperCoarse,
    /// Coarse, Fine) and five challenger turns (Select, PickSuper, PickCoarse, Resolve, Close).
    pub const MAX_CASE_SLOTS: u64 = 4 * WORKER_ROUND_TIMEOUT_SLOTS + 5 * ROUND_TIMEOUT_SLOTS;
    /// Challenger anti-griefing bond (`0.01 SOL`) forfeited to honest worker on exoneration.
    pub const CHALLENGER_BOND_LAMPORTS: u64 = 10_000_000;

    /// On-chain `Dispute58State` account discriminator, closed tombstone magic, PDA seed, and length (`1,256 B`).
    pub const DISPUTE58_MAGIC: [u8; 8] = *b"DRGD5801";
    pub const DISPUTE58_CLOSED_MAGIC: [u8; 8] = *b"DRGD58CL";
    pub const DISPUTE58_TOMBSTONE_LEN: usize = 16;
    pub const SEED_DISPUTE58: &[u8] = b"dispute58";
    pub const DISPUTE58_STATE_LEN: usize = 1256;

    /// `Dispute58` program instruction opcodes.
    pub mod op {
        pub const OPEN_DISPUTE: u8 = 0;
        pub const WORKER_OPEN_Y: u8 = 1;
        pub const SELECT_CASE: u8 = 2;
        pub const WORKER_POST_COARSE: u8 = 3;
        pub const CHALLENGER_PICK_CHUNK: u8 = 4;
        pub const WORKER_POST_FINE: u8 = 5;
        pub const RESOLVE_CASE_B_STEP: u8 = 6;
        pub const RESOLVE_CASE_A_STEP: u8 = 7;
        pub const CLAIM_TIMEOUT: u8 = 8;
        pub const CLOSE_DISPUTE: u8 = 9;
        pub const OPEN_FROM_PROGRAM: u8 = 10;
        pub const OPEN_BSTAR: u8 = 11;
    }

    /// SHA-256 domain separation tags (zero-padded to `leaves.len().next_power_of_two()`).
    pub const DOM_OPEN_STMT: &[u8] = b"DRGD58OP1";
    pub const OPEN_STMT_BODY_LEN: usize = 274;
    pub const OPEN_STMT_MSG_LEN: usize = 9 + 32;
    /// Byte offset of `worker: [u8; 32]` inside a standalone `OP_OPEN_DISPUTE` instruction's data:
    /// `opcode(1) + has_b_star(1) + scale_mode(1) + scale_shift_s(1) + receipt_digest(32) = 36`.
    pub const OPEN_IX_WORKER_OFFSET: u16 = 36;
    /// Solana native `Ed25519SigVerify` precompile program ID (`Ed25519SigVerify111111111111111111111111111`).
    pub const ED25519_PROGRAM_ID: [u8; 32] = [
        3, 125, 70, 214, 124, 147, 251, 190, 18, 249, 66, 143, 131, 141, 64, 255, 5, 112, 116, 73,
        39, 244, 138, 100, 252, 202, 112, 68, 128, 0, 0, 0,
    ];
    /// Compact `Ed25519SigVerify` ix length (`pk` cross-referenced from `OP_OPEN_DISPUTE` at offset 36):
    /// `header(2) + offsets(14) + sig(64) + msg(41) = 121 B`.
    pub const ED25519_OPEN_COMPACT_IX_LEN: usize = 2 + 14 + 64 + OPEN_STMT_MSG_LEN;
    /// Self-contained `Ed25519SigVerify` ix length (`pk` inline):
    /// `header(2) + offsets(14) + sig(64) + pk(32) + msg(41) = 153 B`.
    pub const ED25519_OPEN_INLINE_IX_LEN: usize = 2 + 14 + 64 + 32 + OPEN_STMT_MSG_LEN;
    pub const DOM_HCOL_LEAF: &[u8] = b"DPW/HCOL/CHUNK/v1";
    pub const DOM_HCOL_NODE: &[u8] = b"DPW/HCOL/NODE/v1";
    pub const DOM_HMAT_LEAF: &[u8] = b"DPW/HMAT/COL/v1";
    pub const DOM_HMAT_NODE: &[u8] = b"DPW/HMAT/NODE/v1";
    pub const DOM_WCOL_LEAF: &[u8] = b"DPW/WCOL/CHUNK/v1";
    pub const DOM_WCOL_NODE: &[u8] = b"DPW/WCOL/NODE/v1";
    pub const DOM_WMAT_LEAF: &[u8] = b"DPW/WMAT/COL/v1";
    pub const DOM_WMAT_NODE: &[u8] = b"DPW/WMAT/NODE/v1";
    pub const DOM_Q_LEAF: &[u8] = b"DPW/Q58/CHUNK/v1";
    pub const DOM_Q_NODE: &[u8] = b"DPW/Q58/NODE/v1";
    pub const DOM_K_LEAF: &[u8] = b"DPW/KSK58/CHUNK/v1";
    pub const DOM_K_NODE: &[u8] = b"DPW/KSK58/NODE/v1";
    pub const DOM_KROW_LEAF: &[u8] = b"DPW/KROW/ROW/v1";
    pub const DOM_KROW_NODE: &[u8] = b"DPW/KROW/NODE/v1";
    pub const DOM_Y_LEAF: &[u8] = b"DPW/Y58/CELL/v1";
    pub const DOM_Y_NODE: &[u8] = b"DPW/Y58/NODE/v1";
    pub const DOM_B_LEAF: &[u8] = b"DPW/B58/CELL/v1";
    pub const DOM_B_NODE: &[u8] = b"DPW/B58/NODE/v1";

    pub type Hashv = fn(&[&[u8]]) -> [u8; 32];

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(u8)]
    pub enum Dispute58Status {
        Uninitialized = 0,
        WaitingBStar = 1,
        WaitingWorkerY = 2,
        WaitingSelectCase = 3,
        WaitingWorkerCoarse = 4,
        WaitingPickChunk = 5,
        WaitingWorkerFine = 6,
        FinePosted = 7,
        SlashWorker = 8,
        ExonerateWorker = 9,
    }

    impl Dispute58Status {
        #[inline]
        pub const fn from_u8(v: u8) -> Option<Self> {
            match v {
                0 => Some(Self::Uninitialized),
                1 => Some(Self::WaitingBStar),
                2 => Some(Self::WaitingWorkerY),
                3 => Some(Self::WaitingSelectCase),
                4 => Some(Self::WaitingWorkerCoarse),
                5 => Some(Self::WaitingPickChunk),
                6 => Some(Self::WaitingWorkerFine),
                7 => Some(Self::FinePosted),
                8 => Some(Self::SlashWorker),
                9 => Some(Self::ExonerateWorker),
                _ => None,
            }
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(u8)]
    pub enum FaultKind {
        None = 0,
        WorkerTimeoutY = 1,
        WorkerTimeoutCoarse = 2,
        WorkerTimeoutFine = 3,
        BoundaryFault = 4,
        ContinuityFault = 5,
        CaseBStepFault = 6,
        CaseAStepFault = 7,
        ChallengerTimeoutBStar = 8,
        ChallengerTimeoutCase = 9,
        ChallengerTimeoutPick = 10,
        ChallengerTimeoutStep = 11,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(u8)]
    pub enum CaseKind {
        Unselected = 0,
        CaseBMatmul = 1,
        CaseAPacking = 2,
    }

    impl CaseKind {
        #[inline]
        pub const fn from_u8(v: u8) -> Option<Self> {
            match v {
                0 => Some(Self::Unselected),
                1 => Some(Self::CaseBMatmul),
                2 => Some(Self::CaseAPacking),
                _ => None,
            }
        }
    }

    /// Integer block-scale decoding mode for `PTQ1_0` `28 B` column blocks.
    /// `StreamReinsPIRe` multiplies ONLY the exact integer block multiplier `m_{g,j}` inside
    /// `Y = B_in * W mod Q_STREAM`; floating-point per-column output scale `col_scale[j]: f32`
    /// is applied strictly post-decryption by the client (zero `f16` rounding mismatch).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(u8)]
    pub enum ScaleMode {
        /// Exact integer `ColMaxNorm7Int` scale stored as signed `i16` LE in `blk[26..28]`
        /// (`q in 1..=127` for `ColMaxNorm7` where `col_scale[j]: f32` is post-decrypt, plus
        /// signed `i8` `.ptq1` tiles). Zero `f16` rounding mismatch and never returns `None`.
        ColMaxNorm7Int = 0,
        /// Exact unsigned `u16` LE integer scale stored in `blk[26..28]`, covering full
        /// `ColSharedExp14` (`0..=16383`) and any `u16` (`0..=65535`) cleanly without `None` abort.
        ColSharedExp14 = 1,
        /// Pure-integer IEEE-754 binary16 `blk[26..28]` decoded via
        /// `f16_to_scaled_int(h, shift_s, u16::MAX)` (exact for integer `f16` up to `65504`, no `2047` cap).
        F16Scaled = 2,
    }

    impl ScaleMode {
        #[inline]
        pub const fn from_u8(v: u8) -> Option<Self> {
            match v {
                0 => Some(Self::ColMaxNorm7Int),
                1 => Some(Self::ColSharedExp14),
                2 => Some(Self::F16Scaled),
                _ => None,
            }
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(u32)]
    pub enum Dispute58Error {
        MalformedData = 100,
        InvalidState = 101,
        InvalidDimensions = 102,
        NonCanonicalResidue = 103,
        InvalidBStarProof = 104,
        InvalidYProof = 105,
        InvalidColumnRootProof = 106,
        InvalidKskRowRootProof = 107,
        InvalidWeightBlockProof = 108,
        InvalidQueryChunkProof = 109,
        InvalidHChunkProof = 110,
        InvalidKskChunkProof = 111,
        InvalidScale = 112,
        StepMatchesHonest = 113,
        InvalidChunkIndex = 114,
        DeadlineNotExpired = 115,
        DeadlineExpired = 116,
        MissingWorkerSignature = 117,
    }

    /// Encode the canonical `274 B` standalone `OP_OPEN_DISPUTE` statement body (`args[1..275]`)
    /// binding `scale_mode`, `scale_shift_s`, `receipt_digest`, `worker`, all 6 roots, and all 4
    /// dimensions (independent of which cell `(row_t, col_j)` the challenger later opens).
    #[allow(clippy::too_many_arguments)]
    pub fn open_statement_body(
        scale_mode: ScaleMode,
        scale_shift_s: i8,
        receipt_digest: &[u8; 32],
        worker: &[u8; 32],
        w_matrix_root: &[u8; 32],
        h_matrix_root: &[u8; 32],
        query_root: &[u8; 32],
        ksk_root: &[u8; 32],
        y_root: &[u8; 32],
        b_star_root: &[u8; 32],
        m_rows: u32,
        dim_k: u32,
        dim_n: u32,
        case_a_len: u32,
    ) -> [u8; OPEN_STMT_BODY_LEN] {
        let mut out = [0u8; OPEN_STMT_BODY_LEN];
        out[0] = scale_mode as u8;
        out[1] = scale_shift_s as u8;
        out[2..34].copy_from_slice(receipt_digest);
        out[34..66].copy_from_slice(worker);
        out[66..98].copy_from_slice(w_matrix_root);
        out[98..130].copy_from_slice(h_matrix_root);
        out[130..162].copy_from_slice(query_root);
        out[162..194].copy_from_slice(ksk_root);
        out[194..226].copy_from_slice(y_root);
        out[226..258].copy_from_slice(b_star_root);
        out[258..262].copy_from_slice(&m_rows.to_le_bytes());
        out[262..266].copy_from_slice(&dim_k.to_le_bytes());
        out[266..270].copy_from_slice(&dim_n.to_le_bytes());
        out[270..274].copy_from_slice(&case_a_len.to_le_bytes());
        out
    }

    /// Canonical `41 B` worker-signed statement message for standalone `OP_OPEN_DISPUTE`:
    /// `b"DRGD58OP1" || SHA-256(b"DRGD58OP1" || court_program_id[32 B] || open_body[274 B])`.
    /// Binding `court_program_id` prevents cross-deployment signature replay.
    pub fn open_statement_message(
        h: Hashv,
        court_program_id: &[u8; 32],
        open_body: &[u8; OPEN_STMT_BODY_LEN],
    ) -> [u8; OPEN_STMT_MSG_LEN] {
        let digest = h(&[DOM_OPEN_STMT, court_program_id, open_body]);
        let mut msg = [0u8; OPEN_STMT_MSG_LEN];
        msg[..9].copy_from_slice(DOM_OPEN_STMT);
        msg[9..41].copy_from_slice(&digest);
        msg
    }

    /// Canonical `32 B` standalone `OP_OPEN_DISPUTE` PDA + tombstone seed digest:
    /// `SHA-256(open_body[274 B])`.
    ///
    /// Seeding standalone PDAs by `(SEED_DISPUTE58, worker, sha256(open_body))` instead of a bare
    /// unconstrained `receipt_digest` prevents a worker from squatting a victim's `receipt_digest`
    /// with a dummy self-exonerating body.
    pub fn standalone_open_seed_digest(
        h: Hashv,
        open_body: &[u8; OPEN_STMT_BODY_LEN],
    ) -> [u8; 32] {
        h(&[open_body])
    }

    /// Check that an Ed25519 signature scalar `s` (little-endian 256-bit) is strictly `< L`.
    pub fn ed25519_scalar_is_canonical(s: &[u8; 32]) -> bool {
        const ORDER_L: [u64; 4] = [
            0x5812_631a_5cf5_d3ed,
            0x14de_f9de_a2f7_9cd6,
            0x0000_0000_0000_0000,
            0x1000_0000_0000_0000,
        ];
        let limbs = [
            u64::from_le_bytes(s[0..8].try_into().unwrap()),
            u64::from_le_bytes(s[8..16].try_into().unwrap()),
            u64::from_le_bytes(s[16..24].try_into().unwrap()),
            u64::from_le_bytes(s[24..32].try_into().unwrap()),
        ];
        for i in (0..4).rev() {
            if limbs[i] < ORDER_L[i] {
                return true;
            }
            if limbs[i] > ORDER_L[i] {
                return false;
            }
        }
        false
    }

    /// Check that a compressed Edwards25519 `y`-coordinate (low 255 bits) is strictly `< 2^255 - 19`.
    pub fn ed25519_y_is_canonical(bytes: &[u8; 32]) -> bool {
        const P_ED: [u64; 4] = [
            0xffff_ffff_ffff_ffed,
            0xffff_ffff_ffff_ffff,
            0xffff_ffff_ffff_ffff,
            0x7fff_ffff_ffff_ffff,
        ];
        let mut y = *bytes;
        y[31] &= 0x7f;
        let limbs = [
            u64::from_le_bytes(y[0..8].try_into().unwrap()),
            u64::from_le_bytes(y[8..16].try_into().unwrap()),
            u64::from_le_bytes(y[16..24].try_into().unwrap()),
            u64::from_le_bytes(y[24..32].try_into().unwrap()),
        ];
        for i in (0..4).rev() {
            if limbs[i] < P_ED[i] {
                return true;
            }
            if limbs[i] > P_ED[i] {
                return false;
            }
        }
        false
    }

    /// Encode the compact `121 B` `Ed25519SigVerify` instruction data that references `worker` in
    /// the companion `OP_OPEN_DISPUTE` instruction at `open_ix_index` (byte offset `36`), keeping
    /// worst-case `d_b = 15` standalone opens strictly under Solana's `1,232 B` legacy MTU.
    pub fn encode_open_ed25519_compact_ix(
        worker_sig: &[u8; 64],
        msg: &[u8; OPEN_STMT_MSG_LEN],
        open_ix_index: u16,
    ) -> [u8; ED25519_OPEN_COMPACT_IX_LEN] {
        let mut out = [0u8; ED25519_OPEN_COMPACT_IX_LEN];
        out[0] = 1; // num_signatures
        out[1] = 0; // padding
        out[2..4].copy_from_slice(&16u16.to_le_bytes()); // signature_offset
        out[4..6].copy_from_slice(&u16::MAX.to_le_bytes()); // signature_instruction_index (this ix)
        out[6..8].copy_from_slice(&OPEN_IX_WORKER_OFFSET.to_le_bytes()); // public_key_offset
        out[8..10].copy_from_slice(&open_ix_index.to_le_bytes()); // public_key_instruction_index
        out[10..12].copy_from_slice(&80u16.to_le_bytes()); // message_data_offset (16 + 64)
        out[12..14].copy_from_slice(&(OPEN_STMT_MSG_LEN as u16).to_le_bytes()); // message_data_size
        out[14..16].copy_from_slice(&u16::MAX.to_le_bytes()); // message_instruction_index (this ix)
        out[16..80].copy_from_slice(worker_sig);
        out[80..121].copy_from_slice(msg);
        out
    }

    /// Encode a self-contained `153 B` `Ed25519SigVerify` instruction data (inline pubkey + sig + msg).
    pub fn encode_open_ed25519_inline_ix(
        worker: &[u8; 32],
        worker_sig: &[u8; 64],
        msg: &[u8; OPEN_STMT_MSG_LEN],
    ) -> [u8; ED25519_OPEN_INLINE_IX_LEN] {
        let mut out = [0u8; ED25519_OPEN_INLINE_IX_LEN];
        out[0] = 1;
        out[1] = 0;
        out[2..4].copy_from_slice(&16u16.to_le_bytes()); // signature_offset
        out[4..6].copy_from_slice(&u16::MAX.to_le_bytes()); // signature_instruction_index
        out[6..8].copy_from_slice(&80u16.to_le_bytes()); // public_key_offset (16 + 64)
        out[8..10].copy_from_slice(&u16::MAX.to_le_bytes()); // public_key_instruction_index
        out[10..12].copy_from_slice(&112u16.to_le_bytes()); // message_data_offset (16 + 64 + 32)
        out[12..14].copy_from_slice(&(OPEN_STMT_MSG_LEN as u16).to_le_bytes()); // message_data_size
        out[14..16].copy_from_slice(&u16::MAX.to_le_bytes()); // message_instruction_index
        out[16..80].copy_from_slice(worker_sig);
        out[80..112].copy_from_slice(worker);
        out[112..153].copy_from_slice(msg);
        out
    }

    /// Parse and validate a single-signature `Ed25519SigVerify` precompile instruction covering
    /// `(expected_worker, expected_msg)`. Accepts either an inline worker pubkey (`pk_ix == u16::MAX`)
    /// or a cross-instruction reference to `open_ix_index` at `OPEN_IX_WORKER_OFFSET` (`36`).
    /// Enforces canonical scalar `s < L` and `check_point` on both `expected_worker` and `sig.R`.
    /// Returns the 64-byte signature slice on success.
    pub fn extract_open_ed25519_sig<'a>(
        ed25519_ix_data: &'a [u8],
        expected_worker: &[u8; 32],
        expected_msg: &[u8; OPEN_STMT_MSG_LEN],
        open_ix_index: u16,
        check_point: fn(&[u8; 32]) -> bool,
    ) -> Option<&'a [u8; 64]> {
        if ed25519_ix_data.len() < 16 || ed25519_ix_data[0] != 1 || ed25519_ix_data[1] != 0 {
            return None;
        }
        let field = |at: usize| u16::from_le_bytes([ed25519_ix_data[at], ed25519_ix_data[at + 1]]);
        let sig_off = usize::from(field(2));
        let sig_ix = field(4);
        let pk_off = field(6);
        let pk_ix = field(8);
        let msg_off = usize::from(field(10));
        let msg_len = usize::from(field(12));
        let msg_ix = field(14);
        if sig_ix != u16::MAX || msg_ix != u16::MAX || msg_len != OPEN_STMT_MSG_LEN {
            return None;
        }
        let sig_slice = ed25519_ix_data.get(sig_off..sig_off + 64)?;
        let msg_slice = ed25519_ix_data.get(msg_off..msg_off + OPEN_STMT_MSG_LEN)?;
        if msg_slice != &expected_msg[..] {
            return None;
        }
        let pk_ok = if pk_ix == u16::MAX {
            let pk_at = usize::from(pk_off);
            ed25519_ix_data.get(pk_at..pk_at + 32) == Some(&expected_worker[..])
        } else {
            pk_ix == open_ix_index && pk_off == OPEN_IX_WORKER_OFFSET
        };
        if !pk_ok {
            return None;
        }
        let sig: &[u8; 64] = sig_slice.try_into().ok()?;
        let r_pt: &[u8; 32] = sig[..32].try_into().ok()?;
        let s_sc: &[u8; 32] = sig[32..64].try_into().ok()?;
        if !ed25519_scalar_is_canonical(s_sc)
            || !check_point(expected_worker)
            || !check_point(r_pt)
        {
            return None;
        }
        Some(sig)
    }

    /// Zero-alloc predicate checking that `ed25519_ix_data` binds `(expected_worker, expected_msg)`.
    #[inline]
    pub fn ed25519_ix_verifies_open_statement_with(
        ed25519_ix_data: &[u8],
        expected_worker: &[u8; 32],
        expected_msg: &[u8; OPEN_STMT_MSG_LEN],
        open_ix_index: u16,
        check_point: fn(&[u8; 32]) -> bool,
    ) -> bool {
        extract_open_ed25519_sig(
            ed25519_ix_data,
            expected_worker,
            expected_msg,
            open_ix_index,
            check_point,
        )
        .is_some()
    }

    /// Exact zero-division reduction `x mod Q_STREAM` for any `x < 2^116` (`0` `udivti3` calls in SBFv3).
    #[inline(always)]
    pub const fn reduce_q58_u128(x: u128) -> u64 {
        const M58: u64 = (1u64 << 58) - 1;
        const QC: u128 = Q_FOLD as u128; // 2_415_919_103
        let x1 = x >> 58;
        let x0 = (x as u64) & M58;
        let y = x1 * QC;
        let y_hi = (y >> 58) as u64;
        let y_lo = (y as u64) & M58;
        let t: u64 = y_hi * Q_FOLD + y_lo + x0; // max 6.41e18 < 2^63 (zero u64 overflow!)
        let t2: u64 = (t >> 58) * Q_FOLD + (t & M58); // < 2 * Q_STREAM
        if t2 >= Q_STREAM {
            t2 - Q_STREAM
        } else {
            t2
        }
    }

    /// Exact zero-division signed reduction `v.rem_euclid(Q_STREAM)` for `|v| < 2^116`.
    #[inline(always)]
    pub const fn reduce_q58_i128(v: i128) -> u64 {
        if v >= 0 {
            reduce_q58_u128(v as u128)
        } else {
            let r = reduce_q58_u128(v.unsigned_abs());
            if r == 0 {
                0
            } else {
                Q_STREAM - r
            }
        }
    }

    #[inline(always)]
    pub const fn addq58(a: u64, b: u64) -> u64 {
        let s = a + b;
        if s >= Q_STREAM {
            s - Q_STREAM
        } else {
            s
        }
    }

    #[inline(always)]
    pub const fn subq58(a: u64, b: u64) -> u64 {
        if a >= b {
            a - b
        } else {
            a + Q_STREAM - b
        }
    }

    #[inline(always)]
    pub const fn negq58(a: u64) -> u64 {
        if a == 0 {
            0
        } else {
            Q_STREAM - a
        }
    }

    #[inline(always)]
    pub const fn mulq58(a: u64, b: u64) -> u64 {
        reduce_q58_u128((a as u128) * (b as u128))
    }

    #[inline(always)]
    pub const fn center_q58(v: u64) -> i64 {
        if v > Q_STREAM / 2 {
            v as i64 - Q_STREAM as i64
        } else {
            v as i64
        }
    }

    /// Pure-integer IEEE-754 binary16 decoder: computes `round_ties_to_even(f16(h) * 2^shift_s)`
    /// bounded by `max_scale` with zero floating-point instructions.
    #[inline]
    pub const fn f16_to_scaled_int(h: u16, shift_s: i8, max_scale: u16) -> Option<u16> {
        let sign = (h >> 15) & 1;
        let exp = ((h >> 10) & 0x1f) as i32;
        let mant = (h & 0x3ff) as u32;
        if exp == 0x1f {
            return None;
        }
        if sign != 0 {
            if exp == 0 && mant == 0 {
                return Some(0);
            }
            return None;
        }
        if exp == 0 && mant == 0 {
            return Some(0);
        }
        let (sig, e2): (u64, i32) = if exp == 0 {
            (mant as u64, -24 + shift_s as i32)
        } else {
            ((1024 + mant) as u64, exp - 25 + shift_s as i32)
        };
        let val: u64 = if e2 >= 0 {
            if e2 >= 20 {
                return None;
            }
            sig << (e2 as u32)
        } else {
            let rshift = (-e2) as u32;
            if rshift >= 63 {
                0
            } else {
                let q = sig >> rshift;
                let half = 1u64 << (rshift - 1);
                let rem = sig & ((1u64 << rshift) - 1);
                if rem > half || (rem == half && (q & 1) == 1) {
                    q + 1
                } else {
                    q
                }
            }
        };
        if val > max_scale as u64 {
            None
        } else {
            Some(val as u16)
        }
    }

    /// Exact lossless encoding of integer `q in 0..=2047` as IEEE-754 binary16 (`shift_s = 0`).
    #[inline]
    pub const fn f16_of_small_int(q: u16) -> u16 {
        if q == 0 {
            return 0;
        }
        let msb = 31 - (q as u32).leading_zeros() as i32;
        let exp = (msb + 15) as u16;
        let mant = if msb >= 10 {
            (q >> (msb - 10)) & 0x3ff
        } else {
            (q << (10 - msb)) & 0x3ff
        };
        (exp << 10) | mant
    }

    /// Tightly pack `16` canonical 58-bit residues (`< Q_STREAM`) LSB-first into `116` bytes.
    pub fn pack58_sub16(vals: &[u64; SUB_CHUNK]) -> Option<[u8; PACKED58_SUB16_BYTES]> {
        let mut out = [0u8; PACKED58_SUB16_BYTES];
        let mut bit_pos = 0usize;
        let mut i = 0usize;
        while i < SUB_CHUNK {
            let v = vals[i];
            if v >= Q_STREAM {
                return None;
            }
            let mut x = v;
            let mut rem = 58usize;
            while rem > 0 {
                let byte_idx = bit_pos >> 3;
                let bit_off = bit_pos & 7;
                let take = if rem < 8 - bit_off { rem } else { 8 - bit_off };
                let mask = (1u64 << take) - 1;
                out[byte_idx] |= ((x & mask) as u8) << bit_off;
                x >>= take;
                bit_pos += take;
                rem -= take;
            }
            i += 1;
        }
        Some(out)
    }

    /// Unpack `116` bytes LSB-first into `16` canonical 58-bit residues (`< Q_STREAM`).
    pub fn unpack58_sub16(bytes: &[u8]) -> Option<[u64; SUB_CHUNK]> {
        if bytes.len() != PACKED58_SUB16_BYTES {
            return None;
        }
        let mut out = [0u64; SUB_CHUNK];
        let mut bit_pos = 0usize;
        let mut i = 0usize;
        while i < SUB_CHUNK {
            let mut val = 0u64;
            let mut filled = 0usize;
            while filled < 58 {
                let byte_idx = bit_pos >> 3;
                let bit_off = bit_pos & 7;
                let rem = 58 - filled;
                let take = if rem < 8 - bit_off { rem } else { 8 - bit_off };
                let mask = ((1u16 << take) - 1) as u8;
                let bits = (bytes[byte_idx] >> bit_off) & mask;
                val |= (bits as u64) << filled;
                bit_pos += take;
                filled += take;
            }
            if val >= Q_STREAM {
                return None;
            }
            out[i] = val;
            i += 1;
        }
        Some(out)
    }

    /// Resolve integer block scale `m_{g,j}` for a `28 B` `PTQ1_0` block under `ScaleMode`.
    #[inline]
    pub fn decode_block_scale(
        w_block: &[u8; PTQ1_BLOCK_BYTES],
        scale_mode: ScaleMode,
        scale_shift_s: i8,
    ) -> Option<i128> {
        let raw_u16 = u16::from_le_bytes([w_block[26], w_block[27]]);
        match scale_mode {
            ScaleMode::ColMaxNorm7Int => Some(i128::from(raw_u16 as i16)),
            ScaleMode::ColSharedExp14 => Some(i128::from(raw_u16)),
            ScaleMode::F16Scaled => {
                f16_to_scaled_int(raw_u16, scale_shift_s, u16::MAX).map(i128::from)
            }
        }
    }

    /// Check that every block of a model commitment decodes to a scale under `scale_mode`. A
    /// block that does not (an `F16Scaled` scale that is negative, `NaN`, infinite, or past
    /// `u16::MAX` after the shift) makes `RESOLVE_CASE_B_STEP` fail with `InvalidScale` for every
    /// step over its column, so a worker lying about that column could never be convicted.
    /// Registrars run this before committing a model's `w_mat_root`.
    pub fn validate_block_scales<'a>(
        blocks: impl IntoIterator<Item = &'a [u8; PTQ1_BLOCK_BYTES]>,
        scale_mode: ScaleMode,
        scale_shift_s: i8,
    ) -> Result<(), Dispute58Error> {
        for block in blocks {
            if decode_block_scale(block, scale_mode, scale_shift_s).is_none() {
                return Err(Dispute58Error::InvalidScale);
            }
        }
        Ok(())
    }

    /// The on-chain form of [`validate_block_scales`] (FPASS-2-03): `Ok` exactly when `w_block`
    /// is block `g` of column `col_j` of the `dim_k x dim_n` matrix committed under `w_mat_root`
    /// (`wcol_path` to its column root, `wmat_path` from that column root to `w_mat_root`) AND
    /// its scale does not decode under `(scale_mode, scale_shift_s)`. A registration commits only
    /// roots, so the program cannot see the blocks when the model is registered; this proof lets
    /// anyone show one undecodable block afterwards, and the program then stops new tabs on the
    /// model, whose column would otherwise be unjudgeable.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_undecodable_block_scale(
        h: Hashv,
        w_mat_root: &[u8; 32],
        dim_k: usize,
        dim_n: usize,
        scale_mode: ScaleMode,
        scale_shift_s: i8,
        col_j: u32,
        g: u32,
        w_block: &[u8; PTQ1_BLOCK_BYTES],
        wcol_path: &[u8],
        wmat_path: &[u8],
    ) -> Result<(), Dispute58Error> {
        if dim_k == 0 || dim_k % TILE != 0 || dim_n == 0 || col_j as usize >= dim_n || g as usize >= dim_k / TILE {
            return Err(Dispute58Error::InvalidDimensions);
        }
        let d_w = tree_depth(dim_k / TILE);
        if wcol_path.len() != d_w * 32 {
            return Err(Dispute58Error::MalformedData);
        }
        let mut col_root = hash_wcol_leaf(h, g, w_block);
        let mut idx = g as usize;
        for sib in wcol_path.chunks_exact(32) {
            col_root = if idx & 1 == 0 { h(&[DOM_WCOL_NODE, &col_root, sib]) } else { h(&[DOM_WCOL_NODE, sib, &col_root]) };
            idx >>= 1;
        }
        let leaf = hash_wmat_leaf(h, col_j, &col_root);
        if !merkle_verify_with(h, DOM_WMAT_NODE, w_mat_root, col_j as usize, tree_depth(dim_n), leaf, wmat_path) {
            return Err(Dispute58Error::InvalidWeightBlockProof);
        }
        match decode_block_scale(w_block, scale_mode, scale_shift_s) {
            None => Ok(()),
            Some(_) => Err(Dispute58Error::StepMatchesHonest),
        }
    }

    /// [`validate_block_scales`] under [`ScaleMode::F16Scaled`].
    pub fn validate_f16_block_scales<'a>(
        blocks: impl IntoIterator<Item = &'a [u8; PTQ1_BLOCK_BYTES]>,
        scale_shift_s: i8,
    ) -> Result<(), Dispute58Error> {
        validate_block_scales(blocks, ScaleMode::F16Scaled, scale_shift_s)
    }

    /// Exact Case B 16-element ternary sub-chunk dot product mod `Q_STREAM`.
    /// Accumulates centered 58-bit residues in `i128` (`|acc| < 2^61`) and multiplies by `scale` (`<= 65535`)
    /// in `i128` (`|acc * scale| < 2^77 << 2^116`) before zero-division `reduce_q58_i128`.
    pub fn eval_case_b_sub16(
        b_sub: &[u64; SUB_CHUNK],
        w_block: &[u8; PTQ1_BLOCK_BYTES],
        sub_in_block: usize,
        scale_mode: ScaleMode,
        scale_shift_s: i8,
    ) -> Option<u64> {
        if sub_in_block >= TILE / SUB_CHUNK {
            return None;
        }
        let scale = decode_block_scale(w_block, scale_mode, scale_shift_s)?;
        let start = sub_in_block * SUB_CHUNK;
        let mut acc: i128 = 0;
        let mut i = 0usize;
        while i < SUB_CHUNK {
            let bc = center_q58(b_sub[i]) as i128;
            match ptq1_0_trit(w_block, start + i) {
                1 => acc += bc,
                -1 => acc -= bc,
                _ => {}
            }
            i += 1;
        }
        Some(reduce_q58_i128(acc * scale))
    }

    /// Exact Case A 16-element ring-packing dot product `sum_{i=0}^{15} h[i] * k[i] mod Q_STREAM`.
    #[inline]
    pub fn eval_case_a_sub16(h_sub: &[u64; SUB_CHUNK], k_sub: &[u64; SUB_CHUNK]) -> u64 {
        let mut acc = 0u64;
        let mut i = 0usize;
        while i < SUB_CHUNK {
            acc = addq58(acc, mulq58(h_sub[i], k_sub[i]));
            i += 1;
        }
        acc
    }

    /// Signed Case A 16-element dot product: `+eval_case_a_sub16(h, k)` when `!negated`,
    /// or `-eval_case_a_sub16(h, k) mod Q_STREAM` on negacyclic `U^{-t}` wraparound (`negated`).
    #[inline]
    pub fn eval_case_a_sub16_signed(
        h_sub: &[u64; SUB_CHUNK],
        k_sub: &[u64; SUB_CHUNK],
        negated: bool,
    ) -> u64 {
        let dot = eval_case_a_sub16(h_sub, k_sub);
        if negated {
            negq58(dot)
        } else {
            dot
        }
    }

    /// Subring time-slot shift geometry for single-root (`H'_0`) Case A adjudication
    /// (`Hfhss.StreamReinsPire.dispute58_chunk16_shift_exact`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct CaseASubringShift {
        /// Ring degree `n` per KSK polynomial (must be a non-zero power-of-two multiple of `d_feat`).
        pub ring_n: usize,
        /// Subring feature width `d_feat` (must be a non-zero multiple of `SUB_CHUNK = 16`, e.g. `32`).
        pub d_feat: usize,
        /// Signed slice offset `slice_offset` so absolute time slot is `t_abs = slice_offset + row_t < n / d_feat`.
        pub slice_offset: usize,
    }

    /// Pack `(active_rows, Option<CaseASubringShift>)` into a single 32-bit `m_rows` wire field
    /// with ZERO extra bytes on `StreamReceipt` / `OPEN_DISPUTE` / `OPEN_FROM_PROGRAM`:
    /// - `bits 0..10` (`10 b`): `active_rows` (`1..=MAX_STREAM_ROWS = 256`).
    /// - `bits 10..21` (`11 b`): `slice_offset` (`0..=2047`).
    /// - `bits 21..27` (`6 b`): `d_feat / 16` (`1..=63`, i.e., `d_feat in {16, 32, ..., 1008}`).
    /// - `bits 27..32` (`5 b`): `log2(ring_n)` (`0` => unshifted `None`; `4..=15` => `ring_n = 1 << log2 <= 32768`, fitting in `u16` `BSGS_RING_N`).
    ///
    /// When `shift` is `None`, the encoded value equals `active_rows` verbatim (100% wire-compatible
    /// with unshifted receipts).
    #[inline]
    pub const fn encode_packed_m_rows(
        active_rows: u32,
        shift: Option<CaseASubringShift>,
    ) -> Option<u32> {
        if active_rows == 0 || (active_rows as usize) > MAX_STREAM_ROWS {
            return None;
        }
        match shift {
            None => Some(active_rows),
            Some(sh) => {
                if sh.ring_n < SUB_CHUNK
                    || sh.ring_n > 32_768
                    || !sh.ring_n.is_power_of_two()
                    || sh.d_feat < SUB_CHUNK
                    || sh.d_feat % SUB_CHUNK != 0
                    || sh.ring_n % sh.d_feat != 0
                {
                    return None;
                }
                let log2_n = sh.ring_n.trailing_zeros();
                let d_div16 = sh.d_feat / SUB_CHUNK;
                let t_slots = sh.ring_n / sh.d_feat;
                if log2_n < 4
                    || log2_n > 15
                    || d_div16 == 0
                    || d_div16 > 63
                    || sh.slice_offset > 2047
                    || sh.slice_offset + (active_rows as usize) > t_slots
                {
                    return None;
                }
                Some(
                    (active_rows & 0x3FF)
                        | ((sh.slice_offset as u32) << 10)
                        | ((d_div16 as u32) << 21)
                        | (log2_n << 27),
                )
            }
        }
    }

    /// Decode a wire `m_rows: u32` field into `(active_rows, Option<CaseASubringShift>)`.
    #[inline]
    pub const fn decode_packed_m_rows(
        raw_m_rows: u32,
    ) -> Result<(u32, Option<CaseASubringShift>), Dispute58Error> {
        let active_rows = raw_m_rows & 0x3FF;
        if active_rows == 0 || (active_rows as usize) > MAX_STREAM_ROWS {
            return Err(Dispute58Error::InvalidDimensions);
        }
        let hi = raw_m_rows >> 10;
        if hi == 0 {
            return Ok((active_rows, None));
        }
        let slice_offset = ((raw_m_rows >> 10) & 0x7FF) as usize;
        let d_div16 = ((raw_m_rows >> 21) & 0x3F) as usize;
        let log2_n = ((raw_m_rows >> 27) & 0x1F) as usize;
        if log2_n < 4 || log2_n > 15 || d_div16 == 0 {
            return Err(Dispute58Error::InvalidDimensions);
        }
        let ring_n = 1usize << log2_n;
        let d_feat = d_div16 * SUB_CHUNK;
        if ring_n % d_feat != 0 {
            return Err(Dispute58Error::InvalidDimensions);
        }
        let t_slots = ring_n / d_feat;
        if slice_offset + (active_rows as usize) > t_slots {
            return Err(Dispute58Error::InvalidDimensions);
        }
        Ok((
            active_rows,
            Some(CaseASubringShift {
                ring_n,
                d_feat,
                slice_offset,
            }),
        ))
    }

    /// Exact 16-residue chunk-shift remap from `Hfhss.StreamReinsPire.dispute58_chunk16_shift_exact`.
    ///
    /// For step `s = p_idx * chunks_per_poly + q_blk` (`0 <= q_blk < chunks_per_poly = ring_n / 16`,
    /// `chunks_per_step = d_feat / 16 = 2` at `d_feat = 32`) at absolute packed time/MTP slot
    /// `t_abs < chunks_per_poly / chunks_per_step`:
    /// - `s_ksk = p_idx * chunks_per_poly + ((q_blk + t_abs * chunks_per_step) mod chunks_per_poly)`,
    /// - `negated = (q_blk + t_abs * chunks_per_step >= chunks_per_poly)` (`false => +1`, `true => -1`).
    ///
    /// Maps every 16-residue chunk of `U^{-t_abs} ksk` to ONE contiguous 16-residue chunk of the
    /// committed `ksk_root` with ZERO extra Merkle path bytes!
    #[inline]
    pub const fn remap_case_a_subring_chunk16(
        s: usize,
        chunks_per_poly: usize,
        chunks_per_step: usize,
        t_abs: usize,
    ) -> Option<(usize, bool)> {
        if chunks_per_poly == 0 || chunks_per_step == 0 || chunks_per_poly % chunks_per_step != 0 {
            return None;
        }
        let t_slots = chunks_per_poly / chunks_per_step;
        if t_abs >= t_slots {
            return None;
        }
        let p_idx = s / chunks_per_poly;
        let q_blk = s % chunks_per_poly;
        let shift_chunks = t_abs * chunks_per_step;
        let raw = q_blk + shift_chunks;
        if raw < chunks_per_poly {
            Some((p_idx * chunks_per_poly + raw, false))
        } else {
            Some((p_idx * chunks_per_poly + (raw - chunks_per_poly), true))
        }
    }

    /// Canonical binary Merkle depth for `leaf_count > 0` zero-padded to `next_power_of_two()`.
    #[inline]
    pub const fn tree_depth(leaf_count: usize) -> usize {
        if leaf_count <= 1 {
            0
        } else {
            (usize::BITS - (leaf_count - 1).leading_zeros()) as usize
        }
    }

    /// Zero-alloc domain-separated Merkle path verifier.
    pub fn merkle_verify_with(
        h: Hashv,
        node_dom: &[u8],
        expected_root: &[u8; 32],
        mut idx: usize,
        expected_depth: usize,
        mut cur: [u8; 32],
        path_bytes: &[u8],
    ) -> bool {
        if path_bytes.len() != expected_depth * 32 {
            return false;
        }
        if expected_depth == 0 {
            return idx == 0 && &cur == expected_root;
        }
        if expected_depth < usize::BITS as usize && idx >= (1usize << expected_depth) {
            return false;
        }
        let mut d = 0usize;
        while d < expected_depth {
            let sib: &[u8; 32] = path_bytes[d * 32..(d + 1) * 32].try_into().unwrap();
            cur = if idx & 1 == 0 {
                h(&[node_dom, &cur, sib])
            } else {
                h(&[node_dom, sib, &cur])
            };
            idx >>= 1;
            d += 1;
        }
        idx == 0 && &cur == expected_root
    }

    #[inline]
    pub fn hash_y_leaf(h: Hashv, cell_idx: u32, y_val: u64) -> [u8; 32] {
        h(&[DOM_Y_LEAF, &cell_idx.to_le_bytes(), &y_val.to_le_bytes()])
    }

    #[inline]
    pub fn hash_b_star_leaf(h: Hashv, cell_idx: u32, b_star_val: u64) -> [u8; 32] {
        h(&[DOM_B_LEAF, &cell_idx.to_le_bytes(), &b_star_val.to_le_bytes()])
    }

    #[inline]
    pub fn hash_wcol_leaf(h: Hashv, g: u32, w_block: &[u8; PTQ1_BLOCK_BYTES]) -> [u8; 32] {
        h(&[DOM_WCOL_LEAF, &g.to_le_bytes(), w_block])
    }

    #[inline]
    pub fn hash_wmat_leaf(h: Hashv, col_j: u32, w_col_root: &[u8; 32]) -> [u8; 32] {
        h(&[DOM_WMAT_LEAF, &col_j.to_le_bytes(), w_col_root])
    }

    #[inline]
    pub fn hash_hcol_leaf(h: Hashv, s: u32, h_packed: &[u8; PACKED58_SUB16_BYTES]) -> [u8; 32] {
        h(&[DOM_HCOL_LEAF, &s.to_le_bytes(), h_packed])
    }

    #[inline]
    pub fn hash_hmat_leaf(h: Hashv, col_j: u32, h_col_root: &[u8; 32]) -> [u8; 32] {
        h(&[DOM_HMAT_LEAF, &col_j.to_le_bytes(), h_col_root])
    }

    #[inline]
    pub fn hash_q_leaf(
        h: Hashv,
        row_t: u32,
        s: u32,
        b_packed: &[u8; PACKED58_SUB16_BYTES],
    ) -> [u8; 32] {
        h(&[
            DOM_Q_LEAF,
            &row_t.to_le_bytes(),
            &s.to_le_bytes(),
            b_packed,
        ])
    }

    #[inline]
    pub fn hash_ksk_leaf(
        h: Hashv,
        row_t: u32,
        s: u32,
        k_packed: &[u8; PACKED58_SUB16_BYTES],
    ) -> [u8; 32] {
        h(&[
            DOM_K_LEAF,
            &row_t.to_le_bytes(),
            &s.to_le_bytes(),
            k_packed,
        ])
    }

    #[inline]
    pub fn hash_krow_leaf(h: Hashv, row_t: u32, ksk_row_root: &[u8; 32]) -> [u8; 32] {
        h(&[DOM_KROW_LEAF, &row_t.to_le_bytes(), ksk_row_root])
    }

    // ---------------------------------------------------------------------------------------------
    // Zero-Copy Fixed-Layout `Dispute58State` (`1,248 B`, `< 256 B` stack footprint in SBFv3!)
    // ---------------------------------------------------------------------------------------------

    pub mod off {
        pub const MAGIC: usize = 0; // 8
        pub const STATUS: usize = 8; // 1
        pub const FAULT_KIND: usize = 9; // 1
        pub const CASE_KIND: usize = 10; // 1
        pub const SCALE_MODE: usize = 11; // 1
        pub const SCALE_SHIFT_S: usize = 12; // 1
        pub const BUMP: usize = 13; // 1
        pub const COARSE_COUNT: usize = 14; // 1 (`M`, 1..=64)
        pub const FINE_COUNT: usize = 15; // 1 (`chunk_steps`, 1..=32)
        pub const RECEIPT_DIGEST: usize = 16; // 32
        pub const WORKER: usize = 48; // 32
        pub const CHALLENGER: usize = 80; // 32
        pub const SOURCE_RECORD: usize = 112; // 32
        pub const W_MAT_ROOT: usize = 144; // 32
        pub const H_MAT_ROOT: usize = 176; // 32
        pub const QUERY_ROOT: usize = 208; // 32
        pub const KSK_ROOT: usize = 240; // 32
        pub const Y_ROOT: usize = 272; // 32
        pub const B_STAR_ROOT: usize = 304; // 32
        pub const COL_ROOT: usize = 336; // 32 (`W_col_root[j*]` or `H_col_root[j*]`)
        pub const KSK_ROW_ROOT: usize = 368; // 32 (`ksk_row_root[t*]` for Case A)
        pub const M_ROWS: usize = 400; // 4
        pub const DIM_K: usize = 404; // 4
        pub const DIM_N: usize = 408; // 4
        pub const CASE_A_LEN: usize = 412; // 4
        pub const ROW_T: usize = 416; // 4
        pub const COL_J: usize = 420; // 4
        pub const B_STAR_VAL: usize = 424; // 8
        pub const Y_VAL: usize = 432; // 8
        pub const TARGET_VAL: usize = 440; // 8
        pub const DEADLINE_SLOT: usize = 448; // 8
        pub const TOTAL_STEPS: usize = 456; // 4
        pub const PICKED_CHUNK: usize = 460; // 4
        pub const COARSE_SUMS: usize = 464; // 65 * 8 = 520 (`C[0..=64]`) -> 984
        pub const FINE_SUMS: usize = 984; // 33 * 8 = 264 (`F[0..=32]`) -> 1248
        pub const BSGS_RING_N: usize = 1248; // 2 (`0` => unshifted Case A; else power-of-two ring_n)
        pub const BSGS_D_FEAT: usize = 1250; // 2 (`0` => unshifted Case A; else d_feat multiple of 16)
        pub const BSGS_SLICE_OFFSET: usize = 1252; // 2 (`slice_offset`, `t_abs = slice_offset + row_t`)
        pub const COARSE_LEVEL: usize = 1254; // 1 (`0` = final coarse round -> Fine; `1` = super-coarse -> Coarse)
        pub const SUPER_CHUNK: usize = 1255; // 1 (`0..64` picked super-chunk index; `0` for 2-round cases) -> 1256
    }

    /// Global `FINE_STEPS`-chunk index across optional super-coarse narrowing (`0` super-chunk for
    /// 2-round cases, `super_chunk * MAX_COARSE_CHUNKS + picked_chunk` for 3-round BSGS cases).
    #[inline]
    pub fn global_picked_chunk(dst: &[u8]) -> usize {
        (dst[off::SUPER_CHUNK] as usize) * MAX_COARSE_CHUNKS
            + (r_u32(dst, off::PICKED_CHUNK) as usize)
    }

    #[inline]
    fn r_u16(b: &[u8], at: usize) -> u16 {
        u16::from_le_bytes(b[at..at + 2].try_into().unwrap())
    }

    #[inline]
    fn w_u16(b: &mut [u8], at: usize, v: u16) {
        b[at..at + 2].copy_from_slice(&v.to_le_bytes());
    }

    /// Read optional BSGS `CaseASubringShift` metadata stored inside a `DISPUTE58_STATE` account.
    #[inline]
    pub fn read_case_a_shift(dst: &[u8]) -> Result<Option<CaseASubringShift>, Dispute58Error> {
        if dst.len() != DISPUTE58_STATE_LEN {
            return Err(Dispute58Error::MalformedData);
        }
        let ring_n = r_u16(dst, off::BSGS_RING_N) as usize;
        let d_feat = r_u16(dst, off::BSGS_D_FEAT) as usize;
        let slice_offset = r_u16(dst, off::BSGS_SLICE_OFFSET) as usize;
        if ring_n == 0 && d_feat == 0 && slice_offset == 0 {
            return Ok(None);
        }
        if ring_n < SUB_CHUNK
            || ring_n > 32_768
            || !ring_n.is_power_of_two()
            || d_feat < SUB_CHUNK
            || d_feat % SUB_CHUNK != 0
            || ring_n % d_feat != 0
        {
            return Err(Dispute58Error::InvalidDimensions);
        }
        Ok(Some(CaseASubringShift {
            ring_n,
            d_feat,
            slice_offset,
        }))
    }

    #[inline]
    fn r_u32(b: &[u8], at: usize) -> u32 {
        u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
    }

    #[inline]
    fn w_u32(b: &mut [u8], at: usize, v: u32) {
        b[at..at + 4].copy_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn r_u64(b: &[u8], at: usize) -> u64 {
        u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
    }

    #[inline]
    fn w_u64(b: &mut [u8], at: usize, v: u64) {
        b[at..at + 8].copy_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn r_32(b: &[u8], at: usize) -> [u8; 32] {
        b[at..at + 32].try_into().unwrap()
    }

    #[inline]
    pub fn check_state_magic(dst: &[u8]) -> Result<Dispute58Status, Dispute58Error> {
        if dst.len() != DISPUTE58_STATE_LEN || dst[..8] != DISPUTE58_MAGIC {
            return Err(Dispute58Error::MalformedData);
        }
        Dispute58Status::from_u8(dst[off::STATUS]).ok_or(Dispute58Error::MalformedData)
    }

    #[inline]
    pub const fn valid_dispute58_dims(m_rows: u32, dim_k: u32, dim_n: u32, case_a_len: u32) -> bool {
        let m = m_rows as usize;
        let k = dim_k as usize;
        let n = dim_n as usize;
        let ca = case_a_len as usize;
        m > 0
            && m <= MAX_STREAM_ROWS
            && k > 0
            && k % TILE == 0
            && k <= COL_DISPUTE_MAX_K
            && n > 0
            && n % TILE == 0
            && n <= COL_DISPUTE_MAX_N
            && (ca == 0 || (ca % SUB_CHUNK == 0 && ca <= MAX_CASE_A_LEN))
    }

    #[derive(Clone, Copy, Debug)]
    pub struct OpenDisputeParams {
        pub bump: u8,
        pub scale_mode: ScaleMode,
        pub scale_shift_s: i8,
        pub receipt_digest: [u8; 32],
        pub worker: [u8; 32],
        pub challenger: [u8; 32],
        pub source_record: [u8; 32],
        pub w_matrix_root: [u8; 32],
        pub h_matrix_root: [u8; 32],
        pub query_root: [u8; 32],
        pub ksk_root: [u8; 32],
        pub y_root: [u8; 32],
        pub b_star_root: [u8; 32],
        pub m_rows: u32,
        pub dim_k: u32,
        pub dim_n: u32,
        pub case_a_len: u32,
    }

    /// Verify optional `(row_t, col_j, b_star_val, b_star_path)` BEFORE allocating the PDA (`F8` safe!).
    pub fn verify_b_star_opening(
        h: Hashv,
        b_star_root: &[u8; 32],
        m_rows: u32,
        dim_n: u32,
        row_t: u32,
        col_j: u32,
        b_star_val: u64,
        b_star_path: &[u8],
    ) -> Result<(), Dispute58Error> {
        if row_t >= m_rows || col_j >= dim_n {
            return Err(Dispute58Error::InvalidDimensions);
        }
        if b_star_val >= Q_STREAM {
            return Err(Dispute58Error::NonCanonicalResidue);
        }
        let total_cells = (m_rows as usize)
            .checked_mul(dim_n as usize)
            .ok_or(Dispute58Error::InvalidDimensions)?;
        let cell_idx = (row_t as usize) * (dim_n as usize) + (col_j as usize);
        let d_b = tree_depth(total_cells);
        let leaf = hash_b_star_leaf(h, cell_idx as u32, b_star_val);
        if !merkle_verify_with(h, DOM_B_NODE, b_star_root, cell_idx, d_b, leaf, b_star_path) {
            return Err(Dispute58Error::InvalidBStarProof);
        }
        Ok(())
    }

    /// Parameter checks of [`init_dispute_state`], callable before any account is created so a
    /// malformed open fails before the program spends CU on `CreateAccount` and the bond transfer.
    pub fn validate_open_params(p: &OpenDisputeParams) -> Result<(), Dispute58Error> {
        let (active_rows, shift) = decode_packed_m_rows(p.m_rows)?;
        if !valid_dispute58_dims(active_rows, p.dim_k, p.dim_n, p.case_a_len) {
            return Err(Dispute58Error::InvalidDimensions);
        }
        if let Some(sh) = shift {
            if p.case_a_len != 0 && (p.case_a_len as usize) % sh.ring_n != 0 {
                return Err(Dispute58Error::InvalidDimensions);
            }
        }
        if p.worker == [0u8; 32]
            || p.challenger == [0u8; 32]
            || p.worker == p.challenger
            || p.w_matrix_root == [0u8; 32]
            || p.query_root == [0u8; 32]
            || p.y_root == [0u8; 32]
            || p.b_star_root == [0u8; 32]
            || p.y_root == p.b_star_root
        {
            return Err(Dispute58Error::MalformedData);
        }
        Ok(())
    }

    /// Initialize `Dispute58State` in-place on `dst` (`1,256 B`).
    pub fn init_dispute_state(
        dst: &mut [u8],
        p: &OpenDisputeParams,
        b_star_opening: Option<(u32, u32, u64)>,
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if dst.len() != DISPUTE58_STATE_LEN || dst[..8] != [0u8; 8] {
            return Err(Dispute58Error::MalformedData);
        }
        validate_open_params(p)?;
        let (active_rows, shift) = decode_packed_m_rows(p.m_rows)?;
        dst.fill(0);
        dst[off::MAGIC..off::MAGIC + 8].copy_from_slice(&DISPUTE58_MAGIC);
        dst[off::SCALE_MODE] = p.scale_mode as u8;
        dst[off::SCALE_SHIFT_S] = p.scale_shift_s as u8;
        dst[off::BUMP] = p.bump;
        dst[off::RECEIPT_DIGEST..off::RECEIPT_DIGEST + 32].copy_from_slice(&p.receipt_digest);
        dst[off::WORKER..off::WORKER + 32].copy_from_slice(&p.worker);
        dst[off::CHALLENGER..off::CHALLENGER + 32].copy_from_slice(&p.challenger);
        dst[off::SOURCE_RECORD..off::SOURCE_RECORD + 32].copy_from_slice(&p.source_record);
        dst[off::W_MAT_ROOT..off::W_MAT_ROOT + 32].copy_from_slice(&p.w_matrix_root);
        dst[off::H_MAT_ROOT..off::H_MAT_ROOT + 32].copy_from_slice(&p.h_matrix_root);
        dst[off::QUERY_ROOT..off::QUERY_ROOT + 32].copy_from_slice(&p.query_root);
        dst[off::KSK_ROOT..off::KSK_ROOT + 32].copy_from_slice(&p.ksk_root);
        dst[off::Y_ROOT..off::Y_ROOT + 32].copy_from_slice(&p.y_root);
        dst[off::B_STAR_ROOT..off::B_STAR_ROOT + 32].copy_from_slice(&p.b_star_root);
        w_u32(dst, off::M_ROWS, active_rows);
        w_u32(dst, off::DIM_K, p.dim_k);
        w_u32(dst, off::DIM_N, p.dim_n);
        w_u32(dst, off::CASE_A_LEN, p.case_a_len);
        if let Some(sh) = shift {
            let ring_n_u16 = u16::try_from(sh.ring_n).map_err(|_| Dispute58Error::InvalidDimensions)?;
            let d_feat_u16 = u16::try_from(sh.d_feat).map_err(|_| Dispute58Error::InvalidDimensions)?;
            let slice_off_u16 =
                u16::try_from(sh.slice_offset).map_err(|_| Dispute58Error::InvalidDimensions)?;
            w_u16(dst, off::BSGS_RING_N, ring_n_u16);
            w_u16(dst, off::BSGS_D_FEAT, d_feat_u16);
            w_u16(dst, off::BSGS_SLICE_OFFSET, slice_off_u16);
        }
        let turn_slots = if let Some((row_t, col_j, b_star_val)) = b_star_opening {
            w_u32(dst, off::ROW_T, row_t);
            w_u32(dst, off::COL_J, col_j);
            w_u64(dst, off::B_STAR_VAL, b_star_val);
            dst[off::STATUS] = Dispute58Status::WaitingWorkerY as u8;
            WORKER_ROUND_TIMEOUT_SLOTS
        } else {
            dst[off::STATUS] = Dispute58Status::WaitingBStar as u8;
            ROUND_TIMEOUT_SLOTS
        };
        w_u64(dst, off::DEADLINE_SLOT, now_slot.saturating_add(turn_slots));
        Ok(())
    }

    /// Deferred cell opening (`OP_OPEN_BSTAR`) when `status == WaitingBStar`.
    pub fn apply_open_b_star(
        h: Hashv,
        dst: &mut [u8],
        args: &[u8],
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if check_state_magic(dst)? != Dispute58Status::WaitingBStar {
            return Err(Dispute58Error::InvalidState);
        }
        if now_slot > r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineExpired);
        }
        if args.len() < 16 {
            return Err(Dispute58Error::MalformedData);
        }
        let row_t = r_u32(args, 0);
        let col_j = r_u32(args, 4);
        let b_star_val = r_u64(args, 8);
        let b_star_root = r_32(dst, off::B_STAR_ROOT);
        verify_b_star_opening(
            h,
            &b_star_root,
            r_u32(dst, off::M_ROWS),
            r_u32(dst, off::DIM_N),
            row_t,
            col_j,
            b_star_val,
            &args[16..],
        )?;
        w_u32(dst, off::ROW_T, row_t);
        w_u32(dst, off::COL_J, col_j);
        w_u64(dst, off::B_STAR_VAL, b_star_val);
        dst[off::STATUS] = Dispute58Status::WaitingWorkerY as u8;
        w_u64(
            dst,
            off::DEADLINE_SLOT,
            now_slot.saturating_add(WORKER_ROUND_TIMEOUT_SLOTS),
        );
        Ok(())
    }

    /// Round 1 (`OP_WORKER_OPEN_Y`): `args = y_val(8) || y_path(d_y * 32)`.
    pub fn apply_worker_open_y(
        h: Hashv,
        dst: &mut [u8],
        args: &[u8],
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if check_state_magic(dst)? != Dispute58Status::WaitingWorkerY {
            return Err(Dispute58Error::InvalidState);
        }
        if now_slot > r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineExpired);
        }
        if args.len() < 8 {
            return Err(Dispute58Error::MalformedData);
        }
        let y_val = r_u64(args, 0);
        if y_val >= Q_STREAM {
            return Err(Dispute58Error::NonCanonicalResidue);
        }
        let m_rows = r_u32(dst, off::M_ROWS) as usize;
        let dim_n = r_u32(dst, off::DIM_N) as usize;
        let row_t = r_u32(dst, off::ROW_T) as usize;
        let col_j = r_u32(dst, off::COL_J) as usize;
        let cell_idx = row_t * dim_n + col_j;
        let d_y = tree_depth(m_rows * dim_n);
        let y_root = r_32(dst, off::Y_ROOT);
        let leaf = hash_y_leaf(h, cell_idx as u32, y_val);
        if !merkle_verify_with(h, DOM_Y_NODE, &y_root, cell_idx, d_y, leaf, &args[8..]) {
            return Err(Dispute58Error::InvalidYProof);
        }
        w_u64(dst, off::Y_VAL, y_val);
        dst[off::STATUS] = Dispute58Status::WaitingSelectCase as u8;
        w_u64(
            dst,
            off::DEADLINE_SLOT,
            now_slot.saturating_add(ROUND_TIMEOUT_SLOTS),
        );
        Ok(())
    }

    /// Round 2 (`OP_SELECT_CASE`):
    /// - Case B (`case_kind = 1`): `1(case) || w_col_root(32) || w_col_path(d_n * 32)`.
    /// - Case A (`case_kind = 2`): `1(case) || h_col_root(32) || ksk_row_root(32) || h_col_path(d_n * 32) || ksk_row_path(d_m * 32)`.
    pub fn apply_select_case(
        h: Hashv,
        dst: &mut [u8],
        args: &[u8],
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if check_state_magic(dst)? != Dispute58Status::WaitingSelectCase {
            return Err(Dispute58Error::InvalidState);
        }
        if now_slot > r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineExpired);
        }
        if args.len() < 33 {
            return Err(Dispute58Error::MalformedData);
        }
        let case_kind = CaseKind::from_u8(args[0]).ok_or(Dispute58Error::MalformedData)?;
        if case_kind == CaseKind::Unselected {
            return Err(Dispute58Error::MalformedData);
        }
        let m_rows = r_u32(dst, off::M_ROWS) as usize;
        let dim_n = r_u32(dst, off::DIM_N) as usize;
        let row_t = r_u32(dst, off::ROW_T);
        let col_j = r_u32(dst, off::COL_J);
        let d_n = tree_depth(dim_n);
        let d_m = tree_depth(m_rows);
        let y_val = r_u64(dst, off::Y_VAL);
        let b_star_val = r_u64(dst, off::B_STAR_VAL);

        let (col_root, ksk_row_root, total_steps, target_val) = match case_kind {
            CaseKind::CaseBMatmul => {
                if args.len() != 33 + d_n * 32 {
                    return Err(Dispute58Error::MalformedData);
                }
                let w_col_root = r_32(args, 1);
                let w_col_path = &args[33..];
                let w_mat_root = r_32(dst, off::W_MAT_ROOT);
                let leaf = hash_wmat_leaf(h, col_j, &w_col_root);
                if !merkle_verify_with(
                    h,
                    DOM_WMAT_NODE,
                    &w_mat_root,
                    col_j as usize,
                    d_n,
                    leaf,
                    w_col_path,
                ) {
                    return Err(Dispute58Error::InvalidColumnRootProof);
                }
                (
                    w_col_root,
                    [0u8; 32],
                    r_u32(dst, off::DIM_K) / (SUB_CHUNK as u32),
                    y_val,
                )
            }
            CaseKind::CaseAPacking => {
                let h_mat_root = r_32(dst, off::H_MAT_ROOT);
                let ksk_root = r_32(dst, off::KSK_ROOT);
                let case_a_len = r_u32(dst, off::CASE_A_LEN);
                if h_mat_root == [0u8; 32]
                    || ksk_root == [0u8; 32]
                    || case_a_len == 0
                    || case_a_len % (SUB_CHUNK as u32) != 0
                {
                    return Err(Dispute58Error::InvalidDimensions);
                }
                // The receipt's `ksk_root` is either a per-row tree (`m_rows` leaves, depth `d_m`)
                // or, for a packed batch receipt whose rows share one key-switch upload, a
                // one-row tree (depth 0) whose single row `0` serves every row (RFV-1.7-01). The
                // shape is fixed by the root: a one-row root is a `DOM_KROW_LEAF` hash and a
                // deeper root a `DOM_KROW_NODE` hash, so no opening passes as the other shape.
                let shared = d_m > 0 && args.len() == 65 + d_n * 32;
                let (k_depth, k_row) = if shared { (0, 0u32) } else { (d_m, row_t) };
                if args.len() != 65 + (d_n + k_depth) * 32 {
                    return Err(Dispute58Error::MalformedData);
                }
                let h_col_root = r_32(args, 1);
                let k_row_root = r_32(args, 33);
                let h_col_path = &args[65..65 + d_n * 32];
                let k_row_path = &args[65 + d_n * 32..];
                let h_leaf = hash_hmat_leaf(h, col_j, &h_col_root);
                if !merkle_verify_with(
                    h,
                    DOM_HMAT_NODE,
                    &h_mat_root,
                    col_j as usize,
                    d_n,
                    h_leaf,
                    h_col_path,
                ) {
                    return Err(Dispute58Error::InvalidColumnRootProof);
                }
                let k_leaf = hash_krow_leaf(h, k_row, &k_row_root);
                if !merkle_verify_with(
                    h,
                    DOM_KROW_NODE,
                    &ksk_root,
                    k_row as usize,
                    k_depth,
                    k_leaf,
                    k_row_path,
                ) {
                    return Err(Dispute58Error::InvalidKskRowRootProof);
                }
                (
                    h_col_root,
                    k_row_root,
                    case_a_len / (SUB_CHUNK as u32),
                    subq58(b_star_val, y_val),
                )
            }
            CaseKind::Unselected => unreachable!(),
        };

        let (coarse_level, coarse_count) = if (total_steps as usize) <= SUPER_CHUNK_STEPS {
            (0u8, (total_steps as usize).div_ceil(FINE_STEPS))
        } else {
            (1u8, (total_steps as usize).div_ceil(SUPER_CHUNK_STEPS))
        };
        if coarse_count == 0 || coarse_count > MAX_COARSE_CHUNKS {
            return Err(Dispute58Error::InvalidDimensions);
        }
        dst[off::CASE_KIND] = case_kind as u8;
        dst[off::COARSE_COUNT] = coarse_count as u8;
        dst[off::FINE_COUNT] = 0;
        dst[off::COARSE_LEVEL] = coarse_level;
        dst[off::SUPER_CHUNK] = 0;
        dst[off::COL_ROOT..off::COL_ROOT + 32].copy_from_slice(&col_root);
        dst[off::KSK_ROW_ROOT..off::KSK_ROW_ROOT + 32].copy_from_slice(&ksk_row_root);
        w_u32(dst, off::TOTAL_STEPS, total_steps);
        w_u32(dst, off::PICKED_CHUNK, 0);
        w_u64(dst, off::TARGET_VAL, target_val);
        w_u64(dst, off::COARSE_SUMS, 0);
        dst[off::STATUS] = Dispute58Status::WaitingWorkerCoarse as u8;
        w_u64(
            dst,
            off::DEADLINE_SLOT,
            now_slot.saturating_add(WORKER_ROUND_TIMEOUT_SLOTS),
        );
        Ok(())
    }

    /// Round 3 (`OP_WORKER_POST_COARSE`):
    /// Worker posts `M = COARSE_COUNT` (`1..=64`) literal `u64` cumulative sums `C[1..=M]` (`<= 512 B`).
    /// `C[0]` is initialized to `0` by `SELECT_CASE` (or `C_super[s*]` by super-chunk narrowing);
    /// if `C[M] != TARGET_VAL`, slashes worker immediately (`BoundaryFault`).
    pub fn apply_worker_post_coarse(
        dst: &mut [u8],
        args: &[u8],
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if check_state_magic(dst)? != Dispute58Status::WaitingWorkerCoarse {
            return Err(Dispute58Error::InvalidState);
        }
        if now_slot > r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineExpired);
        }
        let m = dst[off::COARSE_COUNT] as usize;
        if m == 0 || m > MAX_COARSE_CHUNKS || args.len() != m * 8 {
            return Err(Dispute58Error::MalformedData);
        }
        let mut i = 0usize;
        while i < m {
            let v = r_u64(args, i * 8);
            if v >= Q_STREAM {
                return Err(Dispute58Error::NonCanonicalResidue);
            }
            i += 1;
        }
        dst[off::COARSE_SUMS + 8..off::COARSE_SUMS + 8 + m * 8].copy_from_slice(args);
        let c_last = r_u64(dst, off::COARSE_SUMS + m * 8);
        let target_val = r_u64(dst, off::TARGET_VAL);
        if c_last != target_val {
            dst[off::STATUS] = Dispute58Status::SlashWorker as u8;
            dst[off::FAULT_KIND] = FaultKind::BoundaryFault as u8;
            return Ok(());
        }
        dst[off::STATUS] = Dispute58Status::WaitingPickChunk as u8;
        w_u64(
            dst,
            off::DEADLINE_SLOT,
            now_slot.saturating_add(ROUND_TIMEOUT_SLOTS),
        );
        Ok(())
    }

    /// Round 4 (`OP_CHALLENGER_PICK_CHUNK`):
    /// Challenger selects coarse chunk `c_star < COARSE_COUNT` (`args = c_star: u32`, `4 B`).
    /// When `COARSE_LEVEL == 1` (`total_steps > 2,048`), narrows into super-chunk `c_star` and
    /// transitions back to `WaitingWorkerCoarse` with `COARSE_LEVEL = 0`; otherwise transitions
    /// directly to `WaitingWorkerFine`.
    pub fn apply_challenger_pick_chunk(
        dst: &mut [u8],
        args: &[u8],
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if check_state_magic(dst)? != Dispute58Status::WaitingPickChunk {
            return Err(Dispute58Error::InvalidState);
        }
        if now_slot > r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineExpired);
        }
        if args.len() != 4 {
            return Err(Dispute58Error::MalformedData);
        }
        let c_star = r_u32(args, 0) as usize;
        let m = dst[off::COARSE_COUNT] as usize;
        if c_star >= m {
            return Err(Dispute58Error::InvalidChunkIndex);
        }
        let total_steps = r_u32(dst, off::TOTAL_STEPS) as usize;
        if dst[off::COARSE_LEVEL] == 1 {
            let win_lo = c_star * SUPER_CHUNK_STEPS;
            let rem = total_steps.saturating_sub(win_lo);
            let win_steps = if rem > SUPER_CHUNK_STEPS { SUPER_CHUNK_STEPS } else { rem };
            let next_coarse = win_steps.div_ceil(FINE_STEPS);
            if next_coarse == 0 || next_coarse > MAX_COARSE_CHUNKS {
                return Err(Dispute58Error::InvalidDimensions);
            }
            let c_lo = r_u64(dst, off::COARSE_SUMS + c_star * 8);
            let c_hi = r_u64(dst, off::COARSE_SUMS + (c_star + 1) * 8);
            w_u64(dst, off::COARSE_SUMS, c_lo);
            w_u64(dst, off::TARGET_VAL, c_hi);
            dst[off::COARSE_LEVEL] = 0;
            dst[off::SUPER_CHUNK] = c_star as u8;
            dst[off::COARSE_COUNT] = next_coarse as u8;
            w_u32(dst, off::PICKED_CHUNK, 0);
            dst[off::STATUS] = Dispute58Status::WaitingWorkerCoarse as u8;
            w_u64(
                dst,
                off::DEADLINE_SLOT,
                now_slot.saturating_add(WORKER_ROUND_TIMEOUT_SLOTS),
            );
            return Ok(());
        }
        let global_chunk = (dst[off::SUPER_CHUNK] as usize) * MAX_COARSE_CHUNKS + c_star;
        let rem = total_steps.saturating_sub(global_chunk * FINE_STEPS);
        let fine_count = if rem > FINE_STEPS { FINE_STEPS } else { rem };
        if fine_count == 0 {
            return Err(Dispute58Error::InvalidDimensions);
        }
        w_u32(dst, off::PICKED_CHUNK, c_star as u32);
        dst[off::FINE_COUNT] = fine_count as u8;
        dst[off::STATUS] = Dispute58Status::WaitingWorkerFine as u8;
        w_u64(
            dst,
            off::DEADLINE_SLOT,
            now_slot.saturating_add(WORKER_ROUND_TIMEOUT_SLOTS),
        );
        Ok(())
    }

    /// Round 5 (`OP_WORKER_POST_FINE`):
    /// Worker posts `K_f = FINE_COUNT` (`1..=32`) literal `u64` step sums `F[1..=K_f]` (`<= 256 B`).
    /// `F[0] = C[c_star]` is read from `COARSE_SUMS`; if `F[K_f] != C[c_star + 1]`, slashes worker
    /// immediately (`ContinuityFault`).
    pub fn apply_worker_post_fine(
        dst: &mut [u8],
        args: &[u8],
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if check_state_magic(dst)? != Dispute58Status::WaitingWorkerFine {
            return Err(Dispute58Error::InvalidState);
        }
        if now_slot > r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineExpired);
        }
        let fine_count = dst[off::FINE_COUNT] as usize;
        let c_star = r_u32(dst, off::PICKED_CHUNK) as usize;
        if fine_count == 0 || fine_count > FINE_STEPS || args.len() != fine_count * 8 {
            return Err(Dispute58Error::MalformedData);
        }
        let mut i = 0usize;
        while i < fine_count {
            let v = r_u64(args, i * 8);
            if v >= Q_STREAM {
                return Err(Dispute58Error::NonCanonicalResidue);
            }
            i += 1;
        }
        let c_lo = r_u64(dst, off::COARSE_SUMS + c_star * 8);
        let c_hi = r_u64(dst, off::COARSE_SUMS + (c_star + 1) * 8);
        w_u64(dst, off::FINE_SUMS, c_lo);
        dst[off::FINE_SUMS + 8..off::FINE_SUMS + 8 + fine_count * 8].copy_from_slice(args);
        let f_last = r_u64(dst, off::FINE_SUMS + fine_count * 8);
        if f_last != c_hi {
            dst[off::STATUS] = Dispute58Status::SlashWorker as u8;
            dst[off::FAULT_KIND] = FaultKind::ContinuityFault as u8;
            return Ok(());
        }
        dst[off::STATUS] = Dispute58Status::FinePosted as u8;
        w_u64(
            dst,
            off::DEADLINE_SLOT,
            now_slot.saturating_add(ROUND_TIMEOUT_SLOTS),
        );
        Ok(())
    }

    /// Round 6b (`OP_RESOLVE_CASE_B_STEP` — `754 B` ix / `958 B` plain / `1,002 B` w/ prio at `K=17,408`):
    /// `args = s_local(1) || b_packed(116) || w_block(28) || w_path(d_w*32) || q_path(d_q*32)`.
    /// Reads `a_s = F[s_local]` and `b_s = F[s_local + 1]` directly from `Dispute58State`!
    pub fn apply_resolve_case_b_step(
        h: Hashv,
        dst: &mut [u8],
        args: &[u8],
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if check_state_magic(dst)? != Dispute58Status::FinePosted
            || CaseKind::from_u8(dst[off::CASE_KIND]) != Some(CaseKind::CaseBMatmul)
        {
            return Err(Dispute58Error::InvalidState);
        }
        if now_slot > r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineExpired);
        }
        let fixed_end = 1 + PACKED58_SUB16_BYTES + PTQ1_BLOCK_BYTES;
        if args.len() < fixed_end {
            return Err(Dispute58Error::MalformedData);
        }
        let s_local = args[0] as usize;
        let fine_count = dst[off::FINE_COUNT] as usize;
        if s_local >= fine_count {
            return Err(Dispute58Error::InvalidDimensions);
        }
        let c_star = global_picked_chunk(dst);
        let s = c_star * FINE_STEPS + s_local;
        let a_s = r_u64(dst, off::FINE_SUMS + s_local * 8);
        let b_s = r_u64(dst, off::FINE_SUMS + (s_local + 1) * 8);

        let dim_k = r_u32(dst, off::DIM_K) as usize;
        let m_rows = r_u32(dst, off::M_ROWS) as usize;
        let row_t = r_u32(dst, off::ROW_T);
        let d_w = tree_depth(dim_k / TILE);
        let steps_per_row = dim_k / SUB_CHUNK;
        let d_q = tree_depth(m_rows * steps_per_row);
        if args.len() != fixed_end + (d_w + d_q) * 32 {
            return Err(Dispute58Error::MalformedData);
        }
        let b_packed: &[u8; PACKED58_SUB16_BYTES] =
            args[1..1 + PACKED58_SUB16_BYTES].try_into().unwrap();
        let w_block: &[u8; PTQ1_BLOCK_BYTES] = args[1 + PACKED58_SUB16_BYTES..fixed_end]
            .try_into()
            .unwrap();
        let w_path = &args[fixed_end..fixed_end + d_w * 32];
        let q_path = &args[fixed_end + d_w * 32..];

        // 1. Verify 28B PTQ1_0 block against pinned W_col_root[j*].
        let g = s / (TILE / SUB_CHUNK);
        let sub_in_block = s % (TILE / SUB_CHUNK);
        let col_root = r_32(dst, off::COL_ROOT);
        let w_leaf = hash_wcol_leaf(h, g as u32, w_block);
        if !merkle_verify_with(h, DOM_WCOL_NODE, &col_root, g, d_w, w_leaf, w_path) {
            return Err(Dispute58Error::InvalidWeightBlockProof);
        }

        // 2. Verify 116B 58-bit query chunk against signed query_root (blocks query-tamper framing!).
        let q_idx = (row_t as usize) * steps_per_row + s;
        let query_root = r_32(dst, off::QUERY_ROOT);
        let q_leaf = hash_q_leaf(h, row_t, s as u32, b_packed);
        if !merkle_verify_with(h, DOM_Q_NODE, &query_root, q_idx, d_q, q_leaf, q_path) {
            return Err(Dispute58Error::InvalidQueryChunkProof);
        }

        // 3. Unpack canonical 58-bit residues and evaluate exact integer dot product mod Q_STREAM.
        let b_vals = unpack58_sub16(b_packed).ok_or(Dispute58Error::NonCanonicalResidue)?;
        let scale_mode =
            ScaleMode::from_u8(dst[off::SCALE_MODE]).ok_or(Dispute58Error::MalformedData)?;
        let scale_shift_s = dst[off::SCALE_SHIFT_S] as i8;
        let expected_dot =
            eval_case_b_sub16(&b_vals, w_block, sub_in_block, scale_mode, scale_shift_s)
                .ok_or(Dispute58Error::InvalidScale)?;

        if subq58(b_s, a_s) != expected_dot {
            dst[off::STATUS] = Dispute58Status::SlashWorker as u8;
            dst[off::FAULT_KIND] = FaultKind::CaseBStepFault as u8;
            Ok(())
        } else {
            Err(Dispute58Error::StepMatchesHonest)
        }
    }

    /// Round 6a (`OP_RESOLVE_CASE_A_STEP` — `938 B` ix / `1,142 B` plain / `1,186 B` w/ prio at `Standard128`!):
    /// `args = s_local(1) || h_packed(116) || k_packed(116) || h_path(d_h*32) || k_path(d_k*32)`.
    /// Reads `a_s = F[s_local]`, `b_s = F[s_local + 1]`, and optional BSGS [`CaseASubringShift`]
    /// directly from `Dispute58State` and delegates to [`apply_resolve_case_a_step_shifted`].
    pub fn apply_resolve_case_a_step(
        h: Hashv,
        dst: &mut [u8],
        args: &[u8],
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        let shift = read_case_a_shift(dst)?;
        apply_resolve_case_a_step_shifted(h, dst, args, shift, now_slot)
    }

    /// Shift-aware Round 6a (`OP_RESOLVE_CASE_A_STEP`) supporting single-root (`H'_0`) subring
    /// time-slot adjudication (`dispute58_chunk16_shift_exact`) with ZERO extra Merkle path bytes.
    ///
    /// When `shift == Some(sh)`, `h_packed` is verified at step `s` under the single row-0
    /// `h_mat_root` (`H'_0`), while `k_packed` is verified at remapped chunk index `s_ksk` under
    /// `ksk_row_root` with chunk-wide sign `±1` from [`remap_case_a_subring_chunk16`].
    /// When `shift == None`, behaves identically to unshifted `Dispute58` Case A (`s_ksk = s`, `+1`).
    pub fn apply_resolve_case_a_step_shifted(
        h: Hashv,
        dst: &mut [u8],
        args: &[u8],
        shift: Option<CaseASubringShift>,
        now_slot: u64,
    ) -> Result<(), Dispute58Error> {
        if check_state_magic(dst)? != Dispute58Status::FinePosted
            || CaseKind::from_u8(dst[off::CASE_KIND]) != Some(CaseKind::CaseAPacking)
        {
            return Err(Dispute58Error::InvalidState);
        }
        if now_slot > r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineExpired);
        }
        let fixed_end = 1 + 2 * PACKED58_SUB16_BYTES;
        if args.len() < fixed_end {
            return Err(Dispute58Error::MalformedData);
        }
        let s_local = args[0] as usize;
        let fine_count = dst[off::FINE_COUNT] as usize;
        if s_local >= fine_count {
            return Err(Dispute58Error::InvalidDimensions);
        }
        let c_star = global_picked_chunk(dst);
        let s = c_star * FINE_STEPS + s_local;
        let a_s = r_u64(dst, off::FINE_SUMS + s_local * 8);
        let b_s = r_u64(dst, off::FINE_SUMS + (s_local + 1) * 8);

        let total_steps = r_u32(dst, off::TOTAL_STEPS) as usize;
        if s >= total_steps {
            return Err(Dispute58Error::InvalidDimensions);
        }
        let row_t = r_u32(dst, off::ROW_T);
        let (s_ksk, negated) = match shift {
            None => (s, false),
            Some(sh) => {
                if sh.ring_n == 0
                    || sh.ring_n > 32_768
                    || sh.d_feat == 0
                    || sh.d_feat % SUB_CHUNK != 0
                    || sh.ring_n % sh.d_feat != 0
                {
                    return Err(Dispute58Error::InvalidDimensions);
                }
                let chunks_per_poly = sh.ring_n / SUB_CHUNK;
                let chunks_per_step = sh.d_feat / SUB_CHUNK;
                if total_steps % chunks_per_poly != 0 {
                    return Err(Dispute58Error::InvalidDimensions);
                }
                let t_abs = sh
                    .slice_offset
                    .checked_add(row_t as usize)
                    .ok_or(Dispute58Error::InvalidDimensions)?;
                remap_case_a_subring_chunk16(s, chunks_per_poly, chunks_per_step, t_abs)
                    .ok_or(Dispute58Error::InvalidDimensions)?
            }
        };

        let d_hk = tree_depth(total_steps);
        if args.len() != fixed_end + 2 * d_hk * 32 {
            return Err(Dispute58Error::MalformedData);
        }
        let h_packed: &[u8; PACKED58_SUB16_BYTES] =
            args[1..1 + PACKED58_SUB16_BYTES].try_into().unwrap();
        let k_packed: &[u8; PACKED58_SUB16_BYTES] = args[1 + PACKED58_SUB16_BYTES..fixed_end]
            .try_into()
            .unwrap();
        let h_path = &args[fixed_end..fixed_end + d_hk * 32];
        let k_path = &args[fixed_end + d_hk * 32..];

        // 1. Verify 116B H_col chunk against pinned row-0 H_col_root[j*].
        let col_root = r_32(dst, off::COL_ROOT);
        let h_leaf = hash_hcol_leaf(h, s as u32, h_packed);
        if !merkle_verify_with(h, DOM_HCOL_NODE, &col_root, s, d_hk, h_leaf, h_path) {
            return Err(Dispute58Error::InvalidHChunkProof);
        }

        // 2. Verify 116B ksk_b chunk at remapped index `s_ksk` against pinned `ksk_row_root`. A
        // shared one-row `ksk_root` (the pinned row root is its only leaf, row `0`) labels its
        // chunks row `0`.
        let ksk_row_root = r_32(dst, off::KSK_ROW_ROOT);
        let ksk_row = if hash_krow_leaf(h, 0, &ksk_row_root) == r_32(dst, off::KSK_ROOT) { 0 } else { row_t };
        let k_leaf = hash_ksk_leaf(h, ksk_row, s_ksk as u32, k_packed);
        if !merkle_verify_with(h, DOM_K_NODE, &ksk_row_root, s_ksk, d_hk, k_leaf, k_path) {
            return Err(Dispute58Error::InvalidKskChunkProof);
        }

        // 3. Unpack canonical 58-bit residues and evaluate signed Case A dot product mod Q_STREAM.
        let h_vals = unpack58_sub16(h_packed).ok_or(Dispute58Error::NonCanonicalResidue)?;
        let k_vals = unpack58_sub16(k_packed).ok_or(Dispute58Error::NonCanonicalResidue)?;
        let expected_dot = eval_case_a_sub16_signed(&h_vals, &k_vals, negated);

        if subq58(b_s, a_s) != expected_dot {
            dst[off::STATUS] = Dispute58Status::SlashWorker as u8;
            dst[off::FAULT_KIND] = FaultKind::CaseAStepFault as u8;
            Ok(())
        } else {
            Err(Dispute58Error::StepMatchesHonest)
        }
    }

    /// Timeout adjudication (`OP_CLAIM_TIMEOUT`): slashes stalled worker or exonerates honest worker.
    pub fn apply_claim_timeout(dst: &mut [u8], now_slot: u64) -> Result<(), Dispute58Error> {
        let status = check_state_magic(dst)?;
        if now_slot <= r_u64(dst, off::DEADLINE_SLOT) {
            return Err(Dispute58Error::DeadlineNotExpired);
        }
        match status {
            Dispute58Status::WaitingBStar => {
                dst[off::STATUS] = Dispute58Status::ExonerateWorker as u8;
                dst[off::FAULT_KIND] = FaultKind::ChallengerTimeoutBStar as u8;
            }
            Dispute58Status::WaitingWorkerY => {
                dst[off::STATUS] = Dispute58Status::SlashWorker as u8;
                dst[off::FAULT_KIND] = FaultKind::WorkerTimeoutY as u8;
            }
            Dispute58Status::WaitingSelectCase => {
                dst[off::STATUS] = Dispute58Status::ExonerateWorker as u8;
                dst[off::FAULT_KIND] = FaultKind::ChallengerTimeoutCase as u8;
            }
            Dispute58Status::WaitingWorkerCoarse => {
                dst[off::STATUS] = Dispute58Status::SlashWorker as u8;
                dst[off::FAULT_KIND] = FaultKind::WorkerTimeoutCoarse as u8;
            }
            Dispute58Status::WaitingPickChunk => {
                dst[off::STATUS] = Dispute58Status::ExonerateWorker as u8;
                dst[off::FAULT_KIND] = FaultKind::ChallengerTimeoutPick as u8;
            }
            Dispute58Status::WaitingWorkerFine => {
                dst[off::STATUS] = Dispute58Status::SlashWorker as u8;
                dst[off::FAULT_KIND] = FaultKind::WorkerTimeoutFine as u8;
            }
            Dispute58Status::FinePosted => {
                dst[off::STATUS] = Dispute58Status::ExonerateWorker as u8;
                dst[off::FAULT_KIND] = FaultKind::ChallengerTimeoutStep as u8;
            }
            _ => return Err(Dispute58Error::InvalidState),
        }
        Ok(())
    }

    // ---------------------------------------------------------------------------------------------
    // Host/WASM SHA-256 Merkle Tree Builders & Simply-Transitive NTT `H'_W` Extractors (`alloc`)
    // ---------------------------------------------------------------------------------------------
    #[cfg(feature = "alloc")]
    pub mod host {
        use super::*;
        use alloc::vec;
        use alloc::vec::Vec;
        use sha2::{Digest as Sha2Digest, Sha256};

        pub fn sha256v(parts: &[&[u8]]) -> [u8; 32] {
            let mut h = Sha256::new();
            for p in parts {
                h.update(p);
            }
            h.finalize().into()
        }

        #[derive(Clone, Debug)]
        pub struct MerkleTree58 {
            pub depth: usize,
            pub node_dom: &'static [u8],
            pub layers: Vec<Vec<[u8; 32]>>,
        }

        impl MerkleTree58 {
            pub fn build(node_dom: &'static [u8], mut leaves: Vec<[u8; 32]>) -> Self {
                assert!(!leaves.is_empty(), "MerkleTree58 requires >= 1 leaf");
                let pow2 = leaves.len().next_power_of_two();
                leaves.resize(pow2, [0u8; 32]);
                let depth = if pow2 == 1 {
                    0
                } else {
                    pow2.trailing_zeros() as usize
                };
                let mut layers = Vec::with_capacity(depth + 1);
                layers.push(leaves);
                for _ in 0..depth {
                    let prev = layers.last().unwrap();
                    let mut next = Vec::with_capacity(prev.len() / 2);
                    for pair in prev.chunks_exact(2) {
                        next.push(sha256v(&[node_dom, &pair[0], &pair[1]]));
                    }
                    layers.push(next);
                }
                Self {
                    depth,
                    node_dom,
                    layers,
                }
            }

            #[inline]
            pub fn root(&self) -> [u8; 32] {
                self.layers[self.depth][0]
            }

            pub fn prove_bytes(&self, mut idx: usize) -> Vec<u8> {
                let mut out = Vec::with_capacity(self.depth * 32);
                for lvl in 0..self.depth {
                    out.extend_from_slice(&self.layers[lvl][idx ^ 1]);
                    idx >>= 1;
                }
                out
            }
        }

        /// Build `Dispute58` `Y` cell tree (`DOM_Y_LEAF` / `DOM_Y_NODE`).
        pub fn build_y58_tree(y: &[u64]) -> Option<MerkleTree58> {
            if y.is_empty() || y.iter().any(|&v| v >= Q_STREAM) {
                return None;
            }
            let leaves: Vec<[u8; 32]> = y
                .iter()
                .enumerate()
                .map(|(i, &v)| hash_y_leaf(sha256v, i as u32, v))
                .collect();
            Some(MerkleTree58::build(DOM_Y_NODE, leaves))
        }

        /// Build `Dispute58` `b*` cell tree (`DOM_B_LEAF` / `DOM_B_NODE`).
        pub fn build_b58_tree(b_star: &[u64]) -> Option<MerkleTree58> {
            if b_star.is_empty() || b_star.iter().any(|&v| v >= Q_STREAM) {
                return None;
            }
            let leaves: Vec<[u8; 32]> = b_star
                .iter()
                .enumerate()
                .map(|(i, &v)| hash_b_star_leaf(sha256v, i as u32, v))
                .collect();
            Some(MerkleTree58::build(DOM_B_NODE, leaves))
        }

        /// Build `Dispute58` query chunk tree (`DOM_Q_LEAF` / `DOM_Q_NODE`) from centered signed residues `B_in`.
        pub fn build_q58_tree(
            centered_b: &[i64],
            m_rows: usize,
            dim_k: usize,
        ) -> Option<(MerkleTree58, Vec<[u8; PACKED58_SUB16_BYTES]>)> {
            if m_rows == 0
                || dim_k == 0
                || dim_k % SUB_CHUNK != 0
                || centered_b.len() != m_rows * dim_k
            {
                return None;
            }
            let steps_per_row = dim_k / SUB_CHUNK;
            let mut packed_chunks = Vec::with_capacity(m_rows * steps_per_row);
            let mut leaves = Vec::with_capacity(m_rows * steps_per_row);
            for t in 0..m_rows {
                for s in 0..steps_per_row {
                    let base = t * dim_k + s * SUB_CHUNK;
                    let mut vals = [0u64; SUB_CHUNK];
                    for i in 0..SUB_CHUNK {
                        vals[i] = reduce_q58_i128(centered_b[base + i] as i128);
                    }
                    let packed = pack58_sub16(&vals)?;
                    leaves.push(hash_q_leaf(sha256v, t as u32, s as u32, &packed));
                    packed_chunks.push(packed);
                }
            }
            Some((MerkleTree58::build(DOM_Q_NODE, leaves), packed_chunks))
        }

        /// Build 2-level per-row `Dispute58` `ksk_b` tree (`ksk_root -> ksk_row_root[t] -> S=16 chunks`).
        pub fn build_ksk58_tree(
            ksk_rows: &[Vec<u64>],
        ) -> Option<(
            MerkleTree58,
            Vec<MerkleTree58>,
            Vec<Vec<[u8; PACKED58_SUB16_BYTES]>>,
        )> {
            if ksk_rows.is_empty() {
                return None;
            }
            let row_len = ksk_rows[0].len();
            if row_len == 0
                || row_len % SUB_CHUNK != 0
                || ksk_rows.iter().any(|r| r.len() != row_len)
            {
                return None;
            }
            let steps = row_len / SUB_CHUNK;
            let mut row_trees = Vec::with_capacity(ksk_rows.len());
            let mut row_chunks = Vec::with_capacity(ksk_rows.len());
            let mut top_leaves = Vec::with_capacity(ksk_rows.len());
            for (t, row) in ksk_rows.iter().enumerate() {
                let mut chunks = Vec::with_capacity(steps);
                let mut leaves = Vec::with_capacity(steps);
                for s in 0..steps {
                    let vals: [u64; SUB_CHUNK] =
                        row[s * SUB_CHUNK..(s + 1) * SUB_CHUNK].try_into().ok()?;
                    let packed = pack58_sub16(&vals)?;
                    leaves.push(hash_ksk_leaf(sha256v, t as u32, s as u32, &packed));
                    chunks.push(packed);
                }
                let rtree = MerkleTree58::build(DOM_K_NODE, leaves);
                top_leaves.push(hash_krow_leaf(sha256v, t as u32, &rtree.root()));
                row_trees.push(rtree);
                row_chunks.push(chunks);
            }
            let top_tree = MerkleTree58::build(DOM_KROW_NODE, top_leaves);
            Some((top_tree, row_trees, row_chunks))
        }

        /// Build 2-level `Dispute58` `W` matrix tree (`w_mat_root -> w_col_root[j] -> 28B blocks`).
        pub fn build_w_mat_tree(
            col_blocks: &[Vec<[u8; PTQ1_BLOCK_BYTES]>],
        ) -> Option<(MerkleTree58, Vec<MerkleTree58>)> {
            if col_blocks.is_empty() || col_blocks[0].is_empty() {
                return None;
            }
            let groups = col_blocks[0].len();
            if col_blocks.iter().any(|c| c.len() != groups) {
                return None;
            }
            let mut col_trees = Vec::with_capacity(col_blocks.len());
            let mut mat_leaves = Vec::with_capacity(col_blocks.len());
            for (j, blocks) in col_blocks.iter().enumerate() {
                let leaves: Vec<[u8; 32]> = blocks
                    .iter()
                    .enumerate()
                    .map(|(g, blk)| hash_wcol_leaf(sha256v, g as u32, blk))
                    .collect();
                let ctree = MerkleTree58::build(DOM_WCOL_NODE, leaves);
                mat_leaves.push(hash_wmat_leaf(sha256v, j as u32, &ctree.root()));
                col_trees.push(ctree);
            }
            Some((MerkleTree58::build(DOM_WMAT_NODE, mat_leaves), col_trees))
        }

        /// Build 2-level `Dispute58` `W` matrix tree directly from `.ptq1` `3,712 B` tiles (`128x128`).
        /// When `rewrite_i16_scales` is true, copies each tile's signed `i8` scale `tile[3584 + c]` into
        /// `blk[26..28]` as `i16` LE so `ScaleMode::ColMaxNorm7Int` matches `Ptq1MatrixWorker` bit-for-bit.
        pub fn build_w_mat_tree_from_ptq1_tiles(
            tiles: &[u8],
            dim_k: usize,
            dim_n: usize,
            rewrite_i16_scales: bool,
        ) -> Option<(
            MerkleTree58,
            Vec<MerkleTree58>,
            Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>>,
        )> {
            const TILE_BYTES: usize = TILE * (PTQ1_BLOCK_BYTES + 1);
            if dim_k == 0
                || dim_n == 0
                || dim_k % TILE != 0
                || dim_n % TILE != 0
                || tiles.len() != (dim_k / TILE) * (dim_n / TILE) * TILE_BYTES
            {
                return None;
            }
            let groups = dim_k / TILE;
            let tile_cols = dim_n / TILE;
            let mut col_blocks = vec![vec![[0u8; PTQ1_BLOCK_BYTES]; groups]; dim_n];
            for bl in 0..groups {
                for bj in 0..tile_cols {
                    let tile = &tiles[(bl * tile_cols + bj) * TILE_BYTES..][..TILE_BYTES];
                    for c in 0..TILE {
                        let col = bj * TILE + c;
                        let mut blk: [u8; PTQ1_BLOCK_BYTES] = tile
                            [c * PTQ1_BLOCK_BYTES..(c + 1) * PTQ1_BLOCK_BYTES]
                            .try_into()
                            .ok()?;
                        if rewrite_i16_scales {
                            let q_i16 = i16::from(tile[TILE * PTQ1_BLOCK_BYTES + c] as i8);
                            blk[26..28].copy_from_slice(&q_i16.to_le_bytes());
                        }
                        col_blocks[col][bl] = blk;
                    }
                }
            }
            let (mat_tree, col_trees) = build_w_mat_tree(&col_blocks)?;
            Some((mat_tree, col_trees, col_blocks))
        }

        /// Build Level-1 `H_col` tree (`DOM_HCOL_LEAF` / `DOM_HCOL_NODE`), byte-identical to `dark_pouw::h_col_root`.
        pub fn build_h_col_tree(
            h_row: &[u64],
        ) -> Option<(MerkleTree58, Vec<[u8; PACKED58_SUB16_BYTES]>)> {
            if h_row.is_empty() || h_row.len() % SUB_CHUNK != 0 {
                return None;
            }
            let steps = h_row.len() / SUB_CHUNK;
            let mut chunks = Vec::with_capacity(steps);
            let mut leaves = Vec::with_capacity(steps);
            for s in 0..steps {
                let vals: [u64; SUB_CHUNK] =
                    h_row[s * SUB_CHUNK..(s + 1) * SUB_CHUNK].try_into().ok()?;
                let packed = pack58_sub16(&vals)?;
                leaves.push(hash_hcol_leaf(sha256v, s as u32, &packed));
                chunks.push(packed);
            }
            Some((MerkleTree58::build(DOM_HCOL_NODE, leaves), chunks))
        }

        /// Build 2-level `H_mat` tree (`DOM_HMAT_LEAF` / `DOM_HMAT_NODE`), byte-identical to `dark_pouw::h_matrix_root`.
        pub fn build_h_mat_tree(
            h_cols: &[Vec<u64>],
        ) -> Option<(
            MerkleTree58,
            Vec<MerkleTree58>,
            Vec<Vec<[u8; PACKED58_SUB16_BYTES]>>,
        )> {
            if h_cols.is_empty() {
                return None;
            }
            let mut col_trees = Vec::with_capacity(h_cols.len());
            let mut col_chunks = Vec::with_capacity(h_cols.len());
            let mut mat_leaves = Vec::with_capacity(h_cols.len());
            for (j, h_row) in h_cols.iter().enumerate() {
                let (ctree, chunks) = build_h_col_tree(h_row)?;
                mat_leaves.push(hash_hmat_leaf(sha256v, j as u32, &ctree.root()));
                col_trees.push(ctree);
                col_chunks.push(chunks);
            }
            Some((
                MerkleTree58::build(DOM_HMAT_NODE, mat_leaves),
                col_trees,
                col_chunks,
            ))
        }

        /// Compute all per-step 16-residue Case A dot products `±<H'_0[s], ksk[s_ksk]> mod Q_STREAM`
        /// for single-root (`H'_0`) subring slot `t_abs < ring_n / d_feat`.
        pub fn case_a_shifted_step_dots(
            h0_col: &[u64],
            ksk: &[u64],
            ring_n: usize,
            d_feat: usize,
            t_abs: usize,
        ) -> Option<Vec<u64>> {
            if h0_col.is_empty()
                || h0_col.len() != ksk.len()
                || ring_n == 0
                || d_feat == 0
                || d_feat % SUB_CHUNK != 0
                || ring_n % d_feat != 0
                || h0_col.len() % ring_n != 0
            {
                return None;
            }
            let total_steps = h0_col.len() / SUB_CHUNK;
            let chunks_per_poly = ring_n / SUB_CHUNK;
            let chunks_per_step = d_feat / SUB_CHUNK;
            let mut dots = Vec::with_capacity(total_steps);
            for s in 0..total_steps {
                let (s_ksk, negated) =
                    remap_case_a_subring_chunk16(s, chunks_per_poly, chunks_per_step, t_abs)?;
                let h_sub: [u64; SUB_CHUNK] =
                    h0_col[s * SUB_CHUNK..(s + 1) * SUB_CHUNK].try_into().ok()?;
                let k_sub: [u64; SUB_CHUNK] =
                    ksk[s_ksk * SUB_CHUNK..(s_ksk + 1) * SUB_CHUNK].try_into().ok()?;
                dots.push(eval_case_a_sub16_signed(&h_sub, &k_sub, negated));
            }
            Some(dots)
        }

        /// Compute full cumulative prefix sums `P[0..=L]` (`P[0] = 0`) and coarse sums `C[1..=M]` (`FINE_STEPS = 32`).
        pub fn build_prefix_coarse_q58(dots: &[u64]) -> (Vec<u64>, Vec<u64>) {
            build_prefix_coarse_window_q58(dots, 0, 0)
        }

        /// Compute full cumulative prefix sums `P[0..=L]` and the active coarse-round sums `C[1..=M]`
        /// for `(coarse_level, super_chunk)` (`coarse_level = 1` emits super-coarse sums at stride
        /// `SUPER_CHUNK_STEPS = 2,048`; `coarse_level = 0` emits `FINE_STEPS = 32` sums inside
        /// super-chunk `super_chunk`).
        pub fn build_prefix_coarse_window_q58(
            dots: &[u64],
            coarse_level: u8,
            super_chunk: u8,
        ) -> (Vec<u64>, Vec<u64>) {
            let mut prefix = Vec::with_capacity(dots.len() + 1);
            prefix.push(0u64);
            let mut running = 0u64;
            for &d in dots {
                running = addq58(running, d);
                prefix.push(running);
            }
            let coarse = if coarse_level == 1 {
                let m = dots.len().div_ceil(SUPER_CHUNK_STEPS);
                (0..m)
                    .map(|c| prefix[((c + 1) * SUPER_CHUNK_STEPS).min(dots.len())])
                    .collect()
            } else {
                let win_lo = (super_chunk as usize) * SUPER_CHUNK_STEPS;
                let win_hi = (win_lo + SUPER_CHUNK_STEPS).min(dots.len());
                let win_steps = win_hi.saturating_sub(win_lo);
                let m = win_steps.div_ceil(FINE_STEPS);
                (0..m)
                    .map(|c| prefix[(win_lo + (c + 1) * FINE_STEPS).min(win_hi)])
                    .collect()
            };
            (prefix, coarse)
        }

        /// Extract the `1..=32` fine step accumulators `F[1..=K_f]` for coarse chunk `c_star`.
        pub fn extract_fine_slice_q58(prefix: &[u64], total_steps: usize, c_star: usize) -> Vec<u64> {
            let lo = c_star * FINE_STEPS;
            let hi = (lo + FINE_STEPS).min(total_steps);
            prefix[lo + 1..=hi].to_vec()
        }

        /// Encode `u64` slice as little-endian bytes (`len * 8 B`).
        pub fn encode_u64_le_vec(vals: &[u64]) -> Vec<u8> {
            let mut out = Vec::with_capacity(vals.len() * 8);
            for &v in vals {
                out.extend_from_slice(&v.to_le_bytes());
            }
            out
        }

        /// Read posted coarse sums `C[1..=M]` directly from an on-chain `Dispute58State` buffer.
        pub fn read_onchain_coarse_sums(state: &[u8]) -> Option<Vec<u64>> {
            let _ = check_state_magic(state).ok()?;
            let m = state[off::COARSE_COUNT] as usize;
            if m == 0 || m > MAX_COARSE_CHUNKS {
                return None;
            }
            let mut out = Vec::with_capacity(m);
            for c in 1..=m {
                out.push(r_u64(state, off::COARSE_SUMS + c * 8));
            }
            Some(out)
        }

        /// Read posted fine sums `F[1..=K_f]` directly from an on-chain `Dispute58State` buffer.
        pub fn read_onchain_fine_sums(state: &[u8]) -> Option<Vec<u64>> {
            let _ = check_state_magic(state).ok()?;
            let kf = state[off::FINE_COUNT] as usize;
            if kf == 0 || kf > FINE_STEPS {
                return None;
            }
            let mut out = Vec::with_capacity(kf);
            for k in 1..=kf {
                out.push(r_u64(state, off::FINE_SUMS + k * 8));
            }
            Some(out)
        }

        /// Find the first coarse interval `c_star in 0..M` where the worker's on-chain `C[c_star + 1]`
        /// diverges from the challenger's honest `honest_coarse[c_star]`. Since `C[0] == 0 == honest_C[0]`
        /// and `C[M] == claimed_total != honest_total`, this ALWAYS returns `Some(c_star)` for any lying total!
        pub fn find_first_bad_coarse_chunk(
            onchain_coarse: &[u64],
            honest_coarse: &[u64],
        ) -> Option<usize> {
            if onchain_coarse.len() != honest_coarse.len() {
                return None;
            }
            onchain_coarse
                .iter()
                .zip(honest_coarse.iter())
                .position(|(&w, &h)| w != h)
        }

        /// Find the first fine step `s_local in 0..K_f` where the worker's on-chain `F[s_local + 1]`
        /// diverges from the challenger's honest `honest_fine[s_local]`. Since `F[0] == C[c_star] == honest_F[0]`
        /// and `F[K_f] == C[c_star + 1] != honest_F[K_f]`, this ALWAYS returns `Some(s_local)`!
        pub fn find_first_bad_fine_step(
            onchain_fine: &[u64],
            honest_fine: &[u64],
        ) -> Option<usize> {
            if onchain_fine.len() != honest_fine.len() {
                return None;
            }
            onchain_fine
                .iter()
                .zip(honest_fine.iter())
                .position(|(&w, &h)| w != h)
        }

        pub fn powq58(mut b: u64, mut e: u64) -> u64 {
            let mut r = 1u64;
            while e > 0 {
                if e & 1 == 1 {
                    r = mulq58(r, b);
                }
                b = mulq58(b, b);
                e >>= 1;
            }
            r
        }

        /// Exact negacyclic NTT over `Z_{Q_STREAM}[X] / (X^n + 1)` (`n <= 2^27` power of two).
        pub struct NttQ58 {
            pub n: usize,
            pub psi_pow: Vec<u64>,
            pub n_inv: u64,
            pub inv5_pows: Vec<usize>,
        }

        impl NttQ58 {
            pub fn new(n: usize) -> Self {
                assert!(n >= 2 && n.is_power_of_two());
                let two_n = 2 * n;
                assert_eq!((Q_STREAM - 1) % (two_n as u64), 0);
                let exp = (Q_STREAM - 1) / (two_n as u64);
                let mut psi = 0u64;
                for g in 2u64..1000 {
                    let cand = powq58(g, exp);
                    if powq58(cand, n as u64) == Q_STREAM - 1 {
                        psi = cand;
                        break;
                    }
                }
                assert_ne!(psi, 0, "failed to find 2n-th root of unity mod Q_STREAM");
                let mut psi_pow = Vec::with_capacity(two_n);
                let mut cur = 1u64;
                for _ in 0..two_n {
                    psi_pow.push(cur);
                    cur = mulq58(cur, psi);
                }
                let n_inv = powq58(n as u64, Q_STREAM - 2);
                // Modular inverse of 5 mod 2n (`5 * inv5 = 1 mod 2n`).
                let mut inv5 = 1usize;
                for _ in 0..two_n.trailing_zeros() {
                    inv5 = inv5.wrapping_mul(2usize.wrapping_sub(5usize.wrapping_mul(inv5))) & (two_n - 1);
                }
                debug_assert_eq!((5 * inv5) % two_n, 1);
                let mut inv5_pows = Vec::with_capacity(n / 2);
                let mut p = 1usize;
                for _ in 0..(n / 2) {
                    inv5_pows.push(p);
                    p = (p * inv5) % two_n;
                }
                Self {
                    n,
                    psi_pow,
                    n_inv,
                    inv5_pows,
                }
            }

            fn cyc(&self, a: &mut [u64], inverse: bool) {
                let l = a.len();
                let two_n = 2 * self.n;
                let bits = l.trailing_zeros();
                for i in 0..l {
                    let j = i.reverse_bits() >> (usize::BITS - bits);
                    if i < j {
                        a.swap(i, j);
                    }
                }
                let mut len = 2;
                while len <= l {
                    let (stride, half) = (two_n / len, len / 2);
                    for start in (0..l).step_by(len) {
                        for j in 0..half {
                            let idx = j * stride;
                            let w = if inverse {
                                self.psi_pow[(two_n - idx) % two_n]
                            } else {
                                self.psi_pow[idx]
                            };
                            let u = a[start + j];
                            let v = mulq58(a[start + j + half], w);
                            a[start + j] = addq58(u, v);
                            a[start + j + half] = subq58(u, v);
                        }
                    }
                    len <<= 1;
                }
            }

            pub fn fwd(&self, a: &mut [u64]) {
                for (x, &t) in a.iter_mut().zip(&self.psi_pow) {
                    *x = mulq58(*x, t);
                }
                self.cyc(a, false);
            }

            pub fn inv(&self, a: &mut [u64]) {
                self.cyc(a, true);
                let two_n = 2 * self.n;
                for (i, x) in a.iter_mut().enumerate() {
                    *x = mulq58(mulq58(*x, self.n_inv), self.psi_pow[(two_n - i) % two_n]);
                }
            }

            pub fn fwd_transpose(&self, y: &mut [u64]) {
                self.cyc(y, false);
                for (c, x) in y.iter_mut().enumerate() {
                    *x = mulq58(*x, self.psi_pow[c]);
                }
            }
        }

        pub fn tau_q58(g: usize, p: &[u64]) -> Vec<u64> {
            let n = p.len();
            let two_n = 2 * n;
            let mut out = vec![0u64; n];
            for (i, &v) in p.iter().enumerate() {
                let idx = (i * g) % two_n;
                if idx < n {
                    out[idx] = v;
                } else {
                    out[idx - n] = negq58(v);
                }
            }
            out
        }

        pub fn decompose_poly_q58(p: &[u64], z_bits: u32, ell: usize) -> Vec<Vec<u64>> {
            let (half, modulus) = (1i64 << (z_bits - 1), 1i64 << z_bits);
            let mut out = vec![vec![0u64; p.len()]; ell];
            for (c, &raw) in p.iter().enumerate() {
                let mut v = center_q58(raw);
                for l in 0..ell {
                    let d = if l + 1 == ell {
                        v
                    } else {
                        let d = (v + half).rem_euclid(modulus) - half;
                        v = (v - d) >> z_bits;
                        d
                    };
                    out[l][c] = if d >= 0 {
                        d as u64
                    } else {
                        Q_STREAM - d.unsigned_abs()
                    };
                }
            }
            out
        }

        /// Reference `StreamReinsPIRe` two-KSK Horner chain over 58-bit `Q_STREAM`, returning
        /// `(c0_total, d_plus_hat, d_minus_hat)`.
        pub fn run_stream_block_and_digits_q58(
            ntt: &NttQ58,
            z_bits: u32,
            ell: usize,
            wp: &[Vec<u64>],
            wm: &[Vec<u64>],
            ksk_a: &[Vec<u64>],
            ksk_b: &[Vec<u64>],
        ) -> (Vec<u64>, Vec<Vec<Vec<u64>>>, Vec<Vec<Vec<u64>>>) {
            let n = ntt.n;
            let m = n / 2;
            let ksk_a_minus: Vec<Vec<u64>> = ksk_a.iter().map(|p| tau_q58(2 * n - 1, p)).collect();
            let ksk_b_minus: Vec<Vec<u64>> = ksk_b.iter().map(|p| tau_q58(2 * n - 1, p)).collect();

            let mut c0_total = vec![0u64; n];
            let mut d_plus_hat = vec![vec![vec![0u64; n]; ell]; m];
            let mut d_minus_hat = vec![vec![vec![0u64; n]; ell]; m];

            for ch in 0..2 {
                let w_k = if ch == 0 { wp } else { wm };
                let a_polys = if ch == 0 { ksk_a } else { &ksk_a_minus };
                let b_polys = if ch == 0 { ksk_b } else { &ksk_b_minus };

                let a_hats: Vec<Vec<u64>> = a_polys
                    .iter()
                    .map(|p| {
                        let mut h = p.clone();
                        ntt.fwd(&mut h);
                        h
                    })
                    .collect();
                let b_hats: Vec<Vec<u64>> = b_polys
                    .iter()
                    .map(|p| {
                        let mut h = p.clone();
                        ntt.fwd(&mut h);
                        h
                    })
                    .collect();

                let mut c1 = vec![0u64; n];
                let mut c0 = vec![0u64; n];
                for k in (0..m).rev() {
                    let c1p = tau_q58(5, &c1);
                    let digits = decompose_poly_q58(&c1p, z_bits, ell);
                    let mut d_hats = Vec::with_capacity(ell);
                    for l in 0..ell {
                        let mut dh = digits[l].clone();
                        ntt.fwd(&mut dh);
                        d_hats.push(dh);
                    }
                    let mut next_c1 = vec![0u64; n];
                    for l in 0..ell {
                        for r in 0..n {
                            next_c1[r] = addq58(next_c1[r], mulq58(a_hats[l][r], d_hats[l][r]));
                        }
                    }
                    ntt.inv(&mut next_c1);
                    for i in 0..n {
                        next_c1[i] = addq58(next_c1[i], w_k[k][i]);
                    }
                    c1 = next_c1;

                    let moved = tau_q58(5, &c0);
                    let mut next_c0 = vec![0u64; n];
                    for l in 0..ell {
                        for r in 0..n {
                            next_c0[r] = addq58(next_c0[r], mulq58(b_hats[l][r], d_hats[l][r]));
                        }
                    }
                    ntt.inv(&mut next_c0);
                    for i in 0..n {
                        next_c0[i] = addq58(next_c0[i], moved[i]);
                    }
                    c0 = next_c0;

                    if ch == 0 {
                        d_plus_hat[k] = d_hats;
                    } else {
                        d_minus_hat[k] = d_hats;
                    }
                }
                for i in 0..n {
                    c0_total[i] = addq58(c0_total[i], c0[i]);
                }
            }
            (c0_total, d_plus_hat, d_minus_hat)
        }

        /// Simply-Transitive NTT-Domain `H'_W` Full-Block Extractor over 58-bit `Q_STREAM` (`2*ell*n` 1D NTTs).
        pub fn extract_h_prime_full_block_q58(
            ntt: &NttQ58,
            ell: usize,
            d_plus_hat: &[Vec<Vec<u64>>],
            d_minus_hat: &[Vec<Vec<u64>>],
        ) -> Vec<Vec<u64>> {
            let n = ntt.n;
            let m = n / 2;
            let two_n = 2 * n;
            let mut h_rows = vec![vec![0u64; ell * n]; n];

            let mut p5 = 1usize;
            let mut pi_plus = vec![vec![0usize; n]; m];
            for k in 0..m {
                for r in 0..n {
                    let v = ((2 * r + 1) * p5) % two_n;
                    pi_plus[k][r] = (v - 1) / 2;
                }
                p5 = (p5 * 5) % two_n;
            }

            let mut col_buf = vec![0u64; n];
            let mut mat_b = vec![0u64; n * n];
            for l in 0..ell {
                let mut a_col = vec![0u64; n * n];
                for k in 0..m {
                    let dp = &d_plus_hat[k][l];
                    let dm = &d_minus_hat[k][l];
                    let pi = &pi_plus[k];
                    for r in 0..n {
                        let sp = pi[r];
                        let sm = n - 1 - sp;
                        a_col[sp * n + r] = dp[sp];
                        a_col[sm * n + r] = dm[sp];
                    }
                }
                for s in 0..n {
                    col_buf.copy_from_slice(&a_col[s * n..(s + 1) * n]);
                    ntt.inv(&mut col_buf);
                    for j in 0..n {
                        mat_b[j * n + s] = col_buf[j];
                    }
                }
                for j in 0..n {
                    col_buf.copy_from_slice(&mat_b[j * n..(j + 1) * n]);
                    ntt.fwd_transpose(&mut col_buf);
                    h_rows[j][l * n..(l + 1) * n].copy_from_slice(&col_buf);
                }
            }
            h_rows
        }

        /// On-demand single-row `H'_W` watcher extractor for Case A column `j_star` (`O(ell * n^2 / 2)`).
        pub fn extract_h_prime_single_row_q58(
            ntt: &NttQ58,
            ell: usize,
            j_star: usize,
            d_plus_hat: &[Vec<Vec<u64>>],
            d_minus_hat: &[Vec<Vec<u64>>],
        ) -> Vec<u64> {
            let n = ntt.n;
            let m = n / 2;
            let two_n = 2 * n;
            let mut row_out = vec![0u64; ell * n];
            let mut b_row = vec![0u64; n];
            for l in 0..ell {
                b_row.fill(0);
                for k in 0..m {
                    let inv5k = ntt.inv5_pows[k];
                    let dp = &d_plus_hat[k][l];
                    let dm = &d_minus_hat[k][l];
                    for s in 0..n {
                        let u = ((2 * s + 1) * inv5k) % two_n;
                        let e_pos = (u * j_star) % two_n;
                        let w_minus = ntt.psi_pow[(two_n - e_pos) % two_n];
                        let w_plus = ntt.psi_pow[e_pos];
                        let term_p = mulq58(w_minus, dp[s]);
                        let term_m = mulq58(w_plus, dm[n - 1 - s]);
                        b_row[s] = addq58(b_row[s], addq58(term_p, term_m));
                    }
                }
                for x in &mut b_row {
                    *x = mulq58(*x, ntt.n_inv);
                }
                ntt.fwd_transpose(&mut b_row);
                row_out[l * n..(l + 1) * n].copy_from_slice(&b_row);
            }
            row_out
        }
    }

    #[cfg(all(test, feature = "std"))]
    mod tests {
        use super::host::*;
        use super::*;

        #[test]
        fn q58_zero_div_reduction_and_i128_dot_exact() {
            assert_eq!(Q_STREAM, (1u64 << 58) - 9 * (1u64 << 28) + 1);
            assert_eq!(Q_FOLD, (1u64 << 58) - Q_STREAM);
            let edges: [u128; 10] = [
                0,
                1,
                Q_STREAM as u128 - 1,
                Q_STREAM as u128,
                Q_STREAM as u128 + 1,
                (1u128 << 58) - 1,
                1u128 << 58,
                (Q_STREAM as u128 - 1) * (Q_STREAM as u128 - 1),
                (1u128 << 115) - 1,
                (1u128 << 116) - 1,
            ];
            for &x in &edges {
                assert_eq!(reduce_q58_u128(x), (x % Q_STREAM as u128) as u64);
            }
            let mut state = 0x5858_1337_cafe_babe_u64;
            let mut next = || {
                state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = state;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^ (z >> 31)
            };
            for _ in 0..200_000 {
                let lo = next() as u128;
                let hi = (next() & ((1u64 << 52) - 1)) as u128;
                let x = (hi << 64) | lo;
                assert_eq!(reduce_q58_u128(x), (x % Q_STREAM as u128) as u64);
                let signed = if next() & 1 == 0 {
                    x as i128
                } else {
                    -(x as i128)
                };
                assert_eq!(
                    reduce_q58_i128(signed),
                    signed.rem_euclid(Q_STREAM as i128) as u64
                );
            }
            // Confirm 16 * (Q_STREAM / 2) * 255 overflows i64 and succeeds in i128!
            let half_q = (Q_STREAM / 2) as i64;
            let acc16 = 16i64.checked_mul(half_q).unwrap();
            assert!(acc16.checked_mul(255).is_none());
            let exact = reduce_q58_i128(acc16 as i128 * 255);
            assert_eq!(
                exact,
                (acc16 as i128 * 255).rem_euclid(Q_STREAM as i128) as u64
            );
        }

        #[test]
        fn f16_block_scale_validation_refuses_every_unjudgeable_scale() {
            let block = |scale: u16| {
                let mut b = [0u8; PTQ1_BLOCK_BYTES];
                b[26..28].copy_from_slice(&scale.to_le_bytes());
                b
            };
            let good = [block(f16_of_small_int(1)), block(f16_of_small_int(2047)), block(0x8000)];
            assert_eq!(validate_f16_block_scales(good.iter(), 0), Ok(()));
            // -1.0, +Inf, NaN, and 65504.0 * 2^4 (past u16::MAX).
            for bad in [0xBC00u16, 0x7C00, 0x7E00, 0x7BFF] {
                let blocks = [block(f16_of_small_int(3)), block(bad)];
                let shift = if bad == 0x7BFF { 4 } else { 0 };
                assert_eq!(
                    validate_f16_block_scales(blocks.iter(), shift),
                    Err(Dispute58Error::InvalidScale),
                    "scale {bad:#06x} must be refused"
                );
            }
            // Integer scale modes accept any stored value.
            assert_eq!(validate_block_scales([&block(0xFFFF)], ScaleMode::ColMaxNorm7Int, 0), Ok(()));
        }

        /// FPASS-2-03: an undecodable `F16Scaled` block proven inside a committed matrix is
        /// shown on-chain; a decodable one, a block outside the matrix, or a wrong position is not.
        #[test]
        fn an_undecodable_committed_scale_is_provable_and_nothing_else_is() {
            let (dim_k, dim_n) = (256usize, 256usize);
            let groups = dim_k / TILE;
            let mut cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>> = (0..dim_n)
                .map(|j| {
                    (0..groups)
                        .map(|g| {
                            let mut b = [(j * 7 + g) as u8; PTQ1_BLOCK_BYTES];
                            b[26..28].copy_from_slice(&f16_of_small_int(1 + (j % 100) as u16).to_le_bytes());
                            b
                        })
                        .collect()
                })
                .collect();
            let (bad_j, bad_g) = (77usize, 1usize);
            cols[bad_j][bad_g][26..28].copy_from_slice(&0xBC00u16.to_le_bytes()); // -1.0
            let (mat, col_trees) = build_w_mat_tree(&cols).unwrap();
            let prove = |j: usize, g: usize| (col_trees[j].prove_bytes(g), mat.prove_bytes(j));
            let (wp, mp) = prove(bad_j, bad_g);
            let run = |j: usize, g: usize, blk: &[u8; PTQ1_BLOCK_BYTES], wp: &[u8], mp: &[u8], shift: i8| {
                verify_undecodable_block_scale(
                    sha256v, &mat.root(), dim_k, dim_n, ScaleMode::F16Scaled, shift,
                    j as u32, g as u32, blk, wp, mp,
                )
            };
            assert_eq!(run(bad_j, bad_g, &cols[bad_j][bad_g], &wp, &mp, 0), Ok(()));
            // Under an integer mode the same bytes decode: nothing to prove.
            assert!(verify_undecodable_block_scale(
                sha256v, &mat.root(), dim_k, dim_n, ScaleMode::ColSharedExp14, 0,
                bad_j as u32, bad_g as u32, &cols[bad_j][bad_g], &wp, &mp,
            )
            .is_err());
            // A good block of the matrix is not undecodable.
            let (wp2, mp2) = prove(3, 0);
            assert_eq!(run(3, 0, &cols[3][0], &wp2, &mp2, 0), Err(Dispute58Error::StepMatchesHonest));
            // ...unless the shift pushes it past u16::MAX (65504 * 2^4 here would; 100 * 2^10 does).
            assert_eq!(run(99, 0, &cols[99][0], &col_trees[99].prove_bytes(0), &mat.prove_bytes(99), 10), Ok(()));
            // A forged undecodable block, or the real one at another position, is not in the tree.
            let mut forged = cols[3][0];
            forged[26..28].copy_from_slice(&0x7C00u16.to_le_bytes());
            assert_eq!(run(3, 0, &forged, &wp2, &mp2, 0), Err(Dispute58Error::InvalidWeightBlockProof));
            assert_eq!(run(bad_j, 0, &cols[bad_j][bad_g], &wp, &mp, 0), Err(Dispute58Error::InvalidWeightBlockProof));
            assert_eq!(run(bad_j, bad_g, &cols[bad_j][bad_g], &wp[32..], &mp, 0), Err(Dispute58Error::MalformedData));
            assert_eq!(run(dim_n, 0, &cols[bad_j][bad_g], &wp, &mp, 0), Err(Dispute58Error::InvalidDimensions));
        }

        #[test]
        fn f16_integer_decoder_exhaustive_65536_and_pack58_roundtrip() {
            for h in 0..=u16::MAX {
                let sign = (h >> 15) & 1;
                let exp = (h >> 10) & 0x1f;
                let mant = h & 0x3ff;
                let ref_opt = if exp == 0x1f || (sign != 0 && (exp != 0 || mant != 0)) {
                    None
                } else if exp == 0 {
                    Some((mant as f64) * 2.0f64.powi(-24))
                } else {
                    Some(((1024 + mant) as f64) * 2.0f64.powi(exp as i32 - 25))
                };
                let got = f16_to_scaled_int(h, 0, 2047);
                match ref_opt {
                    None => assert!(got.is_none()),
                    Some(f) => {
                        let r = f.round_ties_even();
                        if r > 2047.0 {
                            assert!(got.is_none());
                        } else {
                            assert_eq!(got, Some(r as u16));
                        }
                    }
                }
            }
            for q in 0..=2047u16 {
                assert_eq!(f16_to_scaled_int(f16_of_small_int(q), 0, 2047), Some(q));
            }
            let mut vals = [0u64; 16];
            for i in 0..16 {
                vals[i] = Q_STREAM - 1 - (i as u64 * 1_000_003);
            }
            let packed = pack58_sub16(&vals).unwrap();
            assert_eq!(packed.len(), 116);
            assert_eq!(unpack58_sub16(&packed), Some(vals));
            let non_canon = [u8::MAX; 116];
            assert!(unpack58_sub16(&non_canon).is_none());
        }

        #[test]
        fn simply_transitive_ntt_h_prime_extractor_bit_exact_over_q58() {
            let mut seed = 0x1234_5678_9abc_def0_u64;
            let mut rnd = || {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                seed % Q_STREAM
            };
            for &n in &[16usize, 64] {
                let ell = 8usize;
                let z_bits = 8u32;
                let m = n / 2;
                let ntt = NttQ58::new(n);
                let wp: Vec<Vec<u64>> =
                    (0..m).map(|_| (0..n).map(|_| rnd()).collect()).collect();
                let wm: Vec<Vec<u64>> =
                    (0..m).map(|_| (0..n).map(|_| rnd()).collect()).collect();
                let ksk_a: Vec<Vec<u64>> =
                    (0..ell).map(|_| (0..n).map(|_| rnd()).collect()).collect();
                let ksk_b: Vec<Vec<u64>> =
                    (0..ell).map(|_| (0..n).map(|_| rnd()).collect()).collect();
                let (c0_ref, dp, dm) =
                    run_stream_block_and_digits_q58(&ntt, z_bits, ell, &wp, &wm, &ksk_a, &ksk_b);
                let h_rows = extract_h_prime_full_block_q58(&ntt, ell, &dp, &dm);
                let ksk_flat: Vec<u64> = ksk_b.iter().flatten().copied().collect();
                for j in 0..n {
                    let mut dot = 0u64;
                    for (&hv, &kv) in h_rows[j].iter().zip(&ksk_flat) {
                        dot = addq58(dot, mulq58(hv, kv));
                    }
                    assert_eq!(dot, c0_ref[j]);
                }
                for &j_star in &[0, 1, n / 2, n - 1] {
                    assert_eq!(
                        extract_h_prime_single_row_q58(&ntt, ell, j_star, &dp, &dm),
                        h_rows[j_star]
                    );
                }
            }
        }

        fn make_test_w_blocks(
            dim_k: usize,
            dim_n: usize,
            scale_mode: ScaleMode,
            seed_init: u64,
        ) -> Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>> {
            let mut st = seed_init;
            let mut next = || {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                st
            };
            let groups = dim_k / TILE;
            let mut cols = Vec::with_capacity(dim_n);
            for j in 0..dim_n {
                let mut col = Vec::with_capacity(groups);
                for g in 0..groups {
                    let mut trits = [0i8; 128];
                    for t in &mut trits {
                        *t = ((next() % 3) as i8) - 1;
                    }
                    let raw_scale: u16 = match scale_mode {
                        ScaleMode::ColMaxNorm7Int => {
                            let q: i16 = if (j + g) % 5 == 0 {
                                -(((next() % 127) as i16) + 1)
                            } else {
                                ((next() % 127) as i16) + 1
                            };
                            q as u16
                        }
                        ScaleMode::ColSharedExp14 => {
                            // Explicitly exercise > 2047 up to 16383 and u16::MAX!
                            match (j + g) % 4 {
                                0 => 16_383,
                                1 => 12_345,
                                2 => 2_048,
                                _ => u16::MAX,
                            }
                        }
                        ScaleMode::F16Scaled => f16_of_small_int(((next() % 2047) as u16) + 1),
                    };
                    col.push(crate::col_dispute::ptq1_0_encode(&trits, raw_scale));
                }
                cols.push(col);
            }
            cols
        }

        fn eval_case_b_dots(
            centered_b: &[i64],
            dim_k: usize,
            row_t: usize,
            w_col: &[[u8; PTQ1_BLOCK_BYTES]],
            scale_mode: ScaleMode,
            shift: i8,
        ) -> Vec<u64> {
            let steps = dim_k / SUB_CHUNK;
            let mut dots = Vec::with_capacity(steps);
            for s in 0..steps {
                let mut b_sub = [0u64; SUB_CHUNK];
                for i in 0..SUB_CHUNK {
                    b_sub[i] = reduce_q58_i128(centered_b[row_t * dim_k + s * SUB_CHUNK + i] as i128);
                }
                let g = s / (TILE / SUB_CHUNK);
                let sub_in_block = s % (TILE / SUB_CHUNK);
                dots.push(
                    eval_case_b_sub16(&b_sub, &w_col[g], sub_in_block, scale_mode, shift).unwrap(),
                );
            }
            dots
        }

        #[test]
        fn f9_data_withholding_worker_slashed() {
            // Proves a cheating worker that withholds transcripts OR posts arbitrary random
            // internal coarse/fine prefix sums is 100% slashed (never exonerated)!
            let (m_rows, dim_k, dim_n) = (2usize, 1024usize, 128usize); // 64 steps -> 2 coarse chunks of 32
            let scale_mode = ScaleMode::ColMaxNorm7Int;
            let w_cols = make_test_w_blocks(dim_k, dim_n, scale_mode, 0xF901);
            let (w_mat_tree, w_col_trees) = build_w_mat_tree(&w_cols).unwrap();

            let mut rng = 0xF902_u64;
            let mut rnd_b = || {
                rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
                center_q58(rng % Q_STREAM)
            };
            let centered_b: Vec<i64> = (0..m_rows * dim_k).map(|_| rnd_b()).collect();
            let (q_tree, q_chunks) = build_q58_tree(&centered_b, m_rows, dim_k).unwrap();

            let mut y = vec![0u64; m_rows * dim_n];
            for t in 0..m_rows {
                for j in 0..dim_n {
                    let dots = eval_case_b_dots(&centered_b, dim_k, t, &w_cols[j], scale_mode, 0);
                    let (_, coarse) = build_prefix_coarse_q58(&dots);
                    y[t * dim_n + j] = *coarse.last().unwrap();
                }
            }
            let (bad_row, bad_col) = (1usize, 19usize);
            let bad_cell = bad_row * dim_n + bad_col;
            let honest_y = y[bad_cell];
            y[bad_cell] = addq58(honest_y, 7); // Cheating worker corrupts Y[1, 19]
            let b_star = y.clone(); // zero mask => b* == Y

            let y_tree = build_y58_tree(&y).unwrap();
            let b_tree = build_b58_tree(&b_star).unwrap();

            let open_case = |slot: u64| -> Vec<u8> {
                let mut state = vec![0u8; DISPUTE58_STATE_LEN];
                let params = OpenDisputeParams {
                    bump: 254,
                    scale_mode,
                    scale_shift_s: 0,
                    receipt_digest: [0xA1; 32],
                    worker: [0x11; 32],
                    challenger: [0x22; 32],
                    source_record: [0u8; 32],
                    w_matrix_root: w_mat_tree.root(),
                    h_matrix_root: [0u8; 32],
                    query_root: q_tree.root(),
                    ksk_root: [0u8; 32],
                    y_root: y_tree.root(),
                    b_star_root: b_tree.root(),
                    m_rows: m_rows as u32,
                    dim_k: dim_k as u32,
                    dim_n: dim_n as u32,
                    case_a_len: 0,
                };
                verify_b_star_opening(
                    sha256v,
                    &b_tree.root(),
                    m_rows as u32,
                    dim_n as u32,
                    bad_row as u32,
                    bad_col as u32,
                    b_star[bad_cell],
                    &b_tree.prove_bytes(bad_cell),
                )
                .unwrap();
                init_dispute_state(
                    &mut state,
                    &params,
                    Some((bad_row as u32, bad_col as u32, b_star[bad_cell])),
                    slot,
                )
                .unwrap();
                let mut open_y_args = y[bad_cell].to_le_bytes().to_vec();
                open_y_args.extend_from_slice(&y_tree.prove_bytes(bad_cell));
                apply_worker_open_y(sha256v, &mut state, &open_y_args, slot + 1).unwrap();
                let mut sel_args = vec![CaseKind::CaseBMatmul as u8];
                sel_args.extend_from_slice(&w_col_trees[bad_col].root());
                sel_args.extend_from_slice(&w_mat_tree.prove_bytes(bad_col));
                apply_select_case(sha256v, &mut state, &sel_args, slot + 2).unwrap();
                state
            };

            // Attack 1: Worker withholds coarse prefix sums -> times out -> SLASHED (`WorkerTimeoutCoarse`).
            {
                let mut st = open_case(100);
                assert_eq!(st[off::STATUS], Dispute58Status::WaitingWorkerCoarse as u8);
                apply_claim_timeout(&mut st, 102 + WORKER_ROUND_TIMEOUT_SLOTS + 1).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::WorkerTimeoutCoarse as u8);
            }

            // Attack 2: Worker posts coarse sums whose final entry disagrees with claimed Y -> instant BoundaryFault SLASH.
            {
                let mut st = open_case(100);
                let bad_coarse = encode_u64_le_vec(&[12345, honest_y]); // honest_y != y[bad_cell]
                apply_worker_post_coarse(&mut st, &bad_coarse, 105).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::BoundaryFault as u8);
            }

            // Attack 3: Worker posts valid boundary + random internal coarse sums, then withholds fine sums -> WorkerTimeoutFine SLASH.
            {
                let mut st = open_case(100);
                let random_coarse = encode_u64_le_vec(&[0xDEAD_BEEF_1234, y[bad_cell]]);
                apply_worker_post_coarse(&mut st, &random_coarse, 105).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::WaitingPickChunk as u8);
                apply_challenger_pick_chunk(&mut st, &0u32.to_le_bytes(), 106).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::WaitingWorkerFine as u8);
                apply_claim_timeout(&mut st, 106 + WORKER_ROUND_TIMEOUT_SLOTS + 1).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::WorkerTimeoutFine as u8);
            }

            // Attack 4: Worker posts random internal coarse AND random internal fine sums matching boundaries
            // -> Challenger uses ONLY public (W, query_root) to pinpoint exact bad step and SLASHES via CaseBStepFault!
            {
                let mut st = open_case(100);
                let dots = eval_case_b_dots(&centered_b, dim_k, bad_row, &w_cols[bad_col], scale_mode, 0);
                let (honest_prefix, honest_coarse) = build_prefix_coarse_q58(&dots);
                // Cheater crafts arbitrary internal coarse[0] and valid boundary coarse[1] == y[bad_cell].
                let fake_c0 = addq58(honest_coarse[0], 0x1337_cafe);
                let fake_coarse = vec![fake_c0, y[bad_cell]];
                apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&fake_coarse), 105).unwrap();

                let posted_c = read_onchain_coarse_sums(&st).unwrap();
                let c_star = find_first_bad_coarse_chunk(&posted_c, &honest_coarse).unwrap();
                assert_eq!(c_star, 0);
                apply_challenger_pick_chunk(&mut st, &(c_star as u32).to_le_bytes(), 106).unwrap();

                // Cheater fills internal fine steps with private random garbage, ending at C[c_star + 1] = fake_c0.
                let mut fake_fine: Vec<u64> = (1..=FINE_STEPS)
                    .map(|k| ((k as u64) * 0x5555_1234 + 99) % Q_STREAM)
                    .collect();
                fake_fine[FINE_STEPS - 1] = fake_c0;
                apply_worker_post_fine(&mut st, &encode_u64_le_vec(&fake_fine), 107).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::FinePosted as u8);

                let posted_f = read_onchain_fine_sums(&st).unwrap();
                let honest_f = extract_fine_slice_q58(&honest_prefix, dots.len(), c_star);
                let s_local = find_first_bad_fine_step(&posted_f, &honest_f).unwrap();
                let s_global = c_star * FINE_STEPS + s_local;
                let g = s_global / (TILE / SUB_CHUNK);
                let q_idx = bad_row * (dim_k / SUB_CHUNK) + s_global;
                let mut res_args = vec![s_local as u8];
                res_args.extend_from_slice(&q_chunks[q_idx]);
                res_args.extend_from_slice(&w_cols[bad_col][g]);
                res_args.extend_from_slice(&w_col_trees[bad_col].prove_bytes(g));
                res_args.extend_from_slice(&q_tree.prove_bytes(q_idx));
                apply_resolve_case_b_step(sha256v, &mut st, &res_args, 108).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::CaseBStepFault as u8);
            }
        }

        /// RFV-1.7-01: a packed batch receipt (`m_rows = 4`) whose rows share ONE key-switch
        /// upload commits a one-row `ksk_root` (depth 0). Case A packing fraud on row 3 is
        /// adjudicated on it (the shared row `0` opens for every row), an honest batch worker is
        /// exonerated, and the shared shape never opens against a per-row `ksk_root`.
        #[test]
        fn case_a_batch_receipt_with_one_shared_ksk_row_is_adjudicable() {
            let (m_rows, dim_k, dim_n, case_a_len) = (4usize, 128usize, 128usize, 512usize);
            let mut seed = 0xBA7C_A5E1_u64;
            let mut rnd = || {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                seed % Q_STREAM
            };
            let h_cols: Vec<Vec<u64>> = (0..dim_n).map(|_| (0..case_a_len).map(|_| rnd()).collect()).collect();
            let shared_ksk: Vec<u64> = (0..case_a_len).map(|_| rnd()).collect();
            let (h_mat_tree, h_col_trees, h_col_chunks) = build_h_mat_tree(&h_cols).unwrap();
            // What the packed path signs: `ksk_upload_dispute58_root([upload])`, a one-row tree.
            let (ksk_top, ksk_row_trees, ksk_row_chunks) = build_ksk58_tree(core::slice::from_ref(&shared_ksk)).unwrap();
            assert_eq!(ksk_top.root(), hash_krow_leaf(sha256v, 0, &ksk_row_trees[0].root()));

            let w_cols = make_test_w_blocks(dim_k, dim_n, ScaleMode::ColMaxNorm7Int, 0xBA7D);
            let (w_mat_tree, _) = build_w_mat_tree(&w_cols).unwrap();
            let (q_tree, _) = build_q58_tree(&vec![1i64; m_rows * dim_k], m_rows, dim_k).unwrap();
            let y: Vec<u64> = (0..m_rows * dim_n).map(|_| rnd()).collect();
            let mut b_star = vec![0u64; m_rows * dim_n];
            for t in 0..m_rows {
                for j in 0..dim_n {
                    let mut pack = 0u64;
                    for i in 0..case_a_len {
                        pack = addq58(pack, mulq58(h_cols[j][i], shared_ksk[i]));
                    }
                    b_star[t * dim_n + j] = addq58(y[t * dim_n + j], pack);
                }
            }
            let (row, col) = (3usize, 77usize);
            let cell = row * dim_n + col;
            let steps = case_a_len / SUB_CHUNK;
            let dots: Vec<u64> = (0..steps)
                .map(|s| {
                    let h_sub: [u64; SUB_CHUNK] = h_cols[col][s * SUB_CHUNK..(s + 1) * SUB_CHUNK].try_into().unwrap();
                    let k_sub: [u64; SUB_CHUNK] = shared_ksk[s * SUB_CHUNK..(s + 1) * SUB_CHUNK].try_into().unwrap();
                    eval_case_a_sub16(&h_sub, &k_sub)
                })
                .collect();
            let (honest_prefix, honest_coarse) = build_prefix_coarse_q58(&dots);
            let open = |b: &[u64], ksk_root: [u8; 32], digest: u8, now: u64| {
                let y_tree = build_y58_tree(&y).unwrap();
                let b_tree = build_b58_tree(b).unwrap();
                let mut st = vec![0u8; DISPUTE58_STATE_LEN];
                let params = OpenDisputeParams {
                    bump: 251,
                    scale_mode: ScaleMode::ColMaxNorm7Int,
                    scale_shift_s: 0,
                    receipt_digest: [digest; 32],
                    worker: [0x11; 32],
                    challenger: [0x22; 32],
                    source_record: [0u8; 32],
                    w_matrix_root: w_mat_tree.root(),
                    h_matrix_root: h_mat_tree.root(),
                    query_root: q_tree.root(),
                    ksk_root,
                    y_root: y_tree.root(),
                    b_star_root: b_tree.root(),
                    m_rows: m_rows as u32,
                    dim_k: dim_k as u32,
                    dim_n: dim_n as u32,
                    case_a_len: case_a_len as u32,
                };
                init_dispute_state(&mut st, &params, Some((row as u32, col as u32, b[cell])), now).unwrap();
                let mut open_y = y[cell].to_le_bytes().to_vec();
                open_y.extend_from_slice(&y_tree.prove_bytes(cell));
                apply_worker_open_y(sha256v, &mut st, &open_y, now + 1).unwrap();
                st
            };
            let shared_sel = || {
                let mut sel = vec![CaseKind::CaseAPacking as u8];
                sel.extend_from_slice(&h_col_trees[col].root());
                sel.extend_from_slice(&ksk_row_trees[0].root());
                sel.extend_from_slice(&h_mat_tree.prove_bytes(col));
                sel
            };
            let step_args = |s_local: usize, s: usize| {
                let mut a = vec![s_local as u8];
                a.extend_from_slice(&h_col_chunks[col][s]);
                a.extend_from_slice(&ksk_row_chunks[0][s]);
                a.extend_from_slice(&h_col_trees[col].prove_bytes(s));
                a.extend_from_slice(&ksk_row_trees[0].prove_bytes(s));
                a
            };

            // Fraud: b*[3, 77] is off by one while Y is honest -> the batch receipt is convicted.
            {
                let mut b_bad = b_star.clone();
                b_bad[cell] = addq58(b_bad[cell], 1);
                let mut st = open(&b_bad, ksk_top.root(), 0xC1, 500);
                // The per-row shape (a depth-2 path at index 3) has no opening in a one-row root.
                let mut per_row = shared_sel();
                per_row.extend_from_slice(&[0u8; 64]);
                assert_eq!(
                    apply_select_case(sha256v, &mut st, &per_row, 502),
                    Err(Dispute58Error::InvalidKskRowRootProof)
                );
                apply_select_case(sha256v, &mut st, &shared_sel(), 502).unwrap();
                let mut fake = dots.clone();
                fake[21] = addq58(fake[21], 1);
                let (fake_prefix, fake_coarse) = build_prefix_coarse_q58(&fake);
                apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&fake_coarse), 503).unwrap();
                let c_star = find_first_bad_coarse_chunk(&read_onchain_coarse_sums(&st).unwrap(), &honest_coarse).unwrap();
                apply_challenger_pick_chunk(&mut st, &(c_star as u32).to_le_bytes(), 504).unwrap();
                apply_worker_post_fine(&mut st, &encode_u64_le_vec(&extract_fine_slice_q58(&fake_prefix, steps, c_star)), 505).unwrap();
                let s_local = find_first_bad_fine_step(
                    &read_onchain_fine_sums(&st).unwrap(),
                    &extract_fine_slice_q58(&honest_prefix, steps, c_star),
                )
                .unwrap();
                let s = c_star * FINE_STEPS + s_local;
                assert_eq!(s, 21);
                apply_resolve_case_a_step(sha256v, &mut st, &step_args(s_local, s), 506).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::CaseAStepFault as u8);
            }

            // Honest batch worker: every step matches, the challenger cannot convict.
            {
                let mut st = open(&b_star, ksk_top.root(), 0xC2, 600);
                apply_select_case(sha256v, &mut st, &shared_sel(), 602).unwrap();
                apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&honest_coarse), 603).unwrap();
                apply_challenger_pick_chunk(&mut st, &0u32.to_le_bytes(), 604).unwrap();
                apply_worker_post_fine(&mut st, &encode_u64_le_vec(&extract_fine_slice_q58(&honest_prefix, steps, 0)), 605).unwrap();
                for s_local in 0..steps.min(FINE_STEPS) {
                    assert_eq!(
                        apply_resolve_case_a_step(sha256v, &mut st, &step_args(s_local, s_local), 606),
                        Err(Dispute58Error::StepMatchesHonest)
                    );
                }
                apply_claim_timeout(&mut st, 605 + ROUND_TIMEOUT_SLOTS + 1).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::ExonerateWorker as u8);
            }

            // The shared shape never opens a per-row (`m_rows`-leaf) root: a per-row receipt's
            // root is a node hash, not a one-row leaf hash.
            {
                let rows: Vec<Vec<u64>> = (0..m_rows).map(|_| shared_ksk.clone()).collect();
                let (per_row_top, per_row_trees, _) = build_ksk58_tree(&rows).unwrap();
                let mut st = open(&b_star, per_row_top.root(), 0xC3, 700);
                let mut sel = vec![CaseKind::CaseAPacking as u8];
                sel.extend_from_slice(&h_col_trees[col].root());
                sel.extend_from_slice(&per_row_trees[0].root());
                sel.extend_from_slice(&h_mat_tree.prove_bytes(col));
                assert_eq!(
                    apply_select_case(sha256v, &mut st, &sel, 702),
                    Err(Dispute58Error::InvalidKskRowRootProof)
                );
            }
        }

        #[test]
        fn case_a_multi_row_3_conviction_and_honest_defense() {
            // `P0-6`: 4-row batch (`m_rows = 4`) where every row has a distinct `ksk_b[t]`,
            // testing Case A conviction AND honest exoneration specifically on `row = 3`, plus
            // verifying that submitting `row = 0`'s KSK chunk/row-root for `row = 3` is rejected!
            let (m_rows, dim_k, dim_n, case_a_len) = (4usize, 128usize, 128usize, 512usize); // 32 steps
            let mut seed = 0xCA03_1234_u64;
            let mut rnd = || {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                seed % Q_STREAM
            };
            let h_cols: Vec<Vec<u64>> = (0..dim_n)
                .map(|_| (0..case_a_len).map(|_| rnd()).collect())
                .collect();
            let ksk_rows: Vec<Vec<u64>> = (0..m_rows)
                .map(|_| (0..case_a_len).map(|_| rnd()).collect())
                .collect();
            let (h_mat_tree, h_col_trees, h_col_chunks) = build_h_mat_tree(&h_cols).unwrap();
            let (ksk_top_tree, ksk_row_trees, ksk_row_chunks) = build_ksk58_tree(&ksk_rows).unwrap();

            let w_cols = make_test_w_blocks(dim_k, dim_n, ScaleMode::ColMaxNorm7Int, 0xCA04);
            let (w_mat_tree, _) = build_w_mat_tree(&w_cols).unwrap();
            let centered_b = vec![1i64; m_rows * dim_k];
            let (q_tree, _) = build_q58_tree(&centered_b, m_rows, dim_k).unwrap();

            let mut y = vec![0u64; m_rows * dim_n];
            let mut b_star_honest = vec![0u64; m_rows * dim_n];
            for t in 0..m_rows {
                for j in 0..dim_n {
                    y[t * dim_n + j] = (t as u64 * 997 + j as u64 * 31) % Q_STREAM;
                    let mut pack = 0u64;
                    for i in 0..case_a_len {
                        pack = addq58(pack, mulq58(h_cols[j][i], ksk_rows[t][i]));
                    }
                    b_star_honest[t * dim_n + j] = addq58(y[t * dim_n + j], pack);
                }
            }

            let target_row = 3usize;
            let target_col = 42usize;
            let cell = target_row * dim_n + target_col;
            let steps = case_a_len / SUB_CHUNK;
            let honest_dots: Vec<u64> = (0..steps)
                .map(|s| {
                    let h_sub: [u64; SUB_CHUNK] = h_cols[target_col]
                        [s * SUB_CHUNK..(s + 1) * SUB_CHUNK]
                        .try_into()
                        .unwrap();
                    let k_sub: [u64; SUB_CHUNK] = ksk_rows[target_row]
                        [s * SUB_CHUNK..(s + 1) * SUB_CHUNK]
                        .try_into()
                        .unwrap();
                    eval_case_a_sub16(&h_sub, &k_sub)
                })
                .collect();
            let (honest_prefix, honest_coarse) = build_prefix_coarse_q58(&honest_dots);

            // --- Part 1: Cheating worker corrupts b*[row=3, col=42] while Y is honest -> Case A SLASH ---
            {
                let mut b_bad = b_star_honest.clone();
                b_bad[cell] = addq58(b_bad[cell], 1);
                let y_tree = build_y58_tree(&y).unwrap();
                let b_tree = build_b58_tree(&b_bad).unwrap();
                let mut st = vec![0u8; DISPUTE58_STATE_LEN];
                let params = OpenDisputeParams {
                    bump: 253,
                    scale_mode: ScaleMode::ColMaxNorm7Int,
                    scale_shift_s: 0,
                    receipt_digest: [0xB3; 32],
                    worker: [0x11; 32],
                    challenger: [0x22; 32],
                    source_record: [0u8; 32],
                    w_matrix_root: w_mat_tree.root(),
                    h_matrix_root: h_mat_tree.root(),
                    query_root: q_tree.root(),
                    ksk_root: ksk_top_tree.root(),
                    y_root: y_tree.root(),
                    b_star_root: b_tree.root(),
                    m_rows: m_rows as u32,
                    dim_k: dim_k as u32,
                    dim_n: dim_n as u32,
                    case_a_len: case_a_len as u32,
                };
                init_dispute_state(&mut st, &params, Some((3, target_col as u32, b_bad[cell])), 500)
                    .unwrap();
                let mut open_y = y[cell].to_le_bytes().to_vec();
                open_y.extend_from_slice(&y_tree.prove_bytes(cell));
                apply_worker_open_y(sha256v, &mut st, &open_y, 501).unwrap();

                // Negative check: trying to pass row 0's ksk_row_root for row 3 MUST fail!
                let mut wrong_row_sel = vec![CaseKind::CaseAPacking as u8];
                wrong_row_sel.extend_from_slice(&h_col_trees[target_col].root());
                wrong_row_sel.extend_from_slice(&ksk_row_trees[0].root());
                wrong_row_sel.extend_from_slice(&h_mat_tree.prove_bytes(target_col));
                wrong_row_sel.extend_from_slice(&ksk_top_tree.prove_bytes(0));
                assert_eq!(
                    apply_select_case(sha256v, &mut st, &wrong_row_sel, 502),
                    Err(Dispute58Error::InvalidKskRowRootProof)
                );

                // Honest Case A selection with row 3's ksk_row_root!
                let mut sel = vec![CaseKind::CaseAPacking as u8];
                sel.extend_from_slice(&h_col_trees[target_col].root());
                sel.extend_from_slice(&ksk_row_trees[3].root());
                sel.extend_from_slice(&h_mat_tree.prove_bytes(target_col));
                sel.extend_from_slice(&ksk_top_tree.prove_bytes(3));
                apply_select_case(sha256v, &mut st, &sel, 502).unwrap();

                // Cheater lies at step 17 in coarse/fine to hit b_bad - Y.
                let mut fake_dots = honest_dots.clone();
                fake_dots[17] = addq58(fake_dots[17], 1);
                let (fake_prefix, fake_coarse) = build_prefix_coarse_q58(&fake_dots);
                apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&fake_coarse), 503).unwrap();

                let c_star =
                    find_first_bad_coarse_chunk(&read_onchain_coarse_sums(&st).unwrap(), &honest_coarse)
                        .unwrap();
                apply_challenger_pick_chunk(&mut st, &(c_star as u32).to_le_bytes(), 504).unwrap();
                let fake_fine = extract_fine_slice_q58(&fake_prefix, steps, c_star);
                apply_worker_post_fine(&mut st, &encode_u64_le_vec(&fake_fine), 505).unwrap();

                let honest_fine = extract_fine_slice_q58(&honest_prefix, steps, c_star);
                let s_local =
                    find_first_bad_fine_step(&read_onchain_fine_sums(&st).unwrap(), &honest_fine)
                        .unwrap();
                assert_eq!(c_star * FINE_STEPS + s_local, 17);

                // Negative check: passing row 0's ksk chunk for row 3 MUST fail!
                let mut bad_k_args = vec![s_local as u8];
                bad_k_args.extend_from_slice(&h_col_chunks[target_col][17]);
                bad_k_args.extend_from_slice(&ksk_row_chunks[0][17]);
                bad_k_args.extend_from_slice(&h_col_trees[target_col].prove_bytes(17));
                bad_k_args.extend_from_slice(&ksk_row_trees[0].prove_bytes(17));
                assert_eq!(
                    apply_resolve_case_a_step(sha256v, &mut st, &bad_k_args, 506),
                    Err(Dispute58Error::InvalidKskChunkProof)
                );

                // Valid row 3 proof convicts worker!
                let mut res_args = vec![s_local as u8];
                res_args.extend_from_slice(&h_col_chunks[target_col][17]);
                res_args.extend_from_slice(&ksk_row_chunks[3][17]);
                res_args.extend_from_slice(&h_col_trees[target_col].prove_bytes(17));
                res_args.extend_from_slice(&ksk_row_trees[3].prove_bytes(17));
                apply_resolve_case_a_step(sha256v, &mut st, &res_args, 506).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::CaseAStepFault as u8);
            }

            // --- Part 2: Honest worker on `row = 3` cannot be framed; challenger fails every step -> EXONERATED ---
            {
                let y_tree = build_y58_tree(&y).unwrap();
                let b_tree = build_b58_tree(&b_star_honest).unwrap();
                let mut st = vec![0u8; DISPUTE58_STATE_LEN];
                let params = OpenDisputeParams {
                    bump: 252,
                    scale_mode: ScaleMode::ColMaxNorm7Int,
                    scale_shift_s: 0,
                    receipt_digest: [0xB4; 32],
                    worker: [0x11; 32],
                    challenger: [0x22; 32],
                    source_record: [0u8; 32],
                    w_matrix_root: w_mat_tree.root(),
                    h_matrix_root: h_mat_tree.root(),
                    query_root: q_tree.root(),
                    ksk_root: ksk_top_tree.root(),
                    y_root: y_tree.root(),
                    b_star_root: b_tree.root(),
                    m_rows: m_rows as u32,
                    dim_k: dim_k as u32,
                    dim_n: dim_n as u32,
                    case_a_len: case_a_len as u32,
                };
                init_dispute_state(
                    &mut st,
                    &params,
                    Some((3, target_col as u32, b_star_honest[cell])),
                    600,
                )
                .unwrap();
                let mut open_y = y[cell].to_le_bytes().to_vec();
                open_y.extend_from_slice(&y_tree.prove_bytes(cell));
                apply_worker_open_y(sha256v, &mut st, &open_y, 601).unwrap();
                let mut sel = vec![CaseKind::CaseAPacking as u8];
                sel.extend_from_slice(&h_col_trees[target_col].root());
                sel.extend_from_slice(&ksk_row_trees[3].root());
                sel.extend_from_slice(&h_mat_tree.prove_bytes(target_col));
                sel.extend_from_slice(&ksk_top_tree.prove_bytes(3));
                apply_select_case(sha256v, &mut st, &sel, 602).unwrap();
                apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&honest_coarse), 603).unwrap();
                apply_challenger_pick_chunk(&mut st, &0u32.to_le_bytes(), 604).unwrap();
                let honest_fine = extract_fine_slice_q58(&honest_prefix, steps, 0);
                apply_worker_post_fine(&mut st, &encode_u64_le_vec(&honest_fine), 605).unwrap();

                // Every single step matches honest -> StepMatchesHonest!
                for s_local in 0..steps {
                    let mut res_args = vec![s_local as u8];
                    res_args.extend_from_slice(&h_col_chunks[target_col][s_local]);
                    res_args.extend_from_slice(&ksk_row_chunks[3][s_local]);
                    res_args.extend_from_slice(&h_col_trees[target_col].prove_bytes(s_local));
                    res_args.extend_from_slice(&ksk_row_trees[3].prove_bytes(s_local));
                    assert_eq!(
                        apply_resolve_case_a_step(sha256v, &mut st, &res_args, 606),
                        Err(Dispute58Error::StepMatchesHonest)
                    );
                }
                // After deadline, worker claims exoneration!
                apply_claim_timeout(&mut st, 605 + ROUND_TIMEOUT_SLOTS + 1).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::ExonerateWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::ChallengerTimeoutStep as u8);
            }
        }

        #[test]
        fn scale_mode_col_max_norm7_and_col_shared_exp14_above_2047() {
            // `P1-4`: verify `ColMaxNorm7Int` (exact integer q in 1..=127 & signed i8) and
            // `ColSharedExp14` (`m in 0..=16383` and full `u16` up to `65535`) decode cleanly
            // with zero `None` abort and zero `f16` rounding mismatch!
            let trits = [1i8; 128];
            let b_sub = [Q_STREAM - 1; SUB_CHUNK]; // centered = -1 => sum = -16
            for q in [1i16, 42, 127, -1, -127, -128, i16::MAX, i16::MIN] {
                let blk = crate::col_dispute::ptq1_0_encode(&trits, q as u16);
                let got =
                    eval_case_b_sub16(&b_sub, &blk, 0, ScaleMode::ColMaxNorm7Int, 0).unwrap();
                let want = reduce_q58_i128(-16i128 * (q as i128));
                assert_eq!(got, want);
            }
            for m in [0u16, 1, 2047, 2048, 4096, 16_383, 32_768, u16::MAX] {
                let blk = crate::col_dispute::ptq1_0_encode(&trits, m);
                let got =
                    eval_case_b_sub16(&b_sub, &blk, 0, ScaleMode::ColSharedExp14, 0).unwrap();
                let want = reduce_q58_i128(-16i128 * (m as i128));
                assert_eq!(got, want, "ColSharedExp14 failed for m={m}");
            }
            // Worst-case magnitude check: 16 * (Q_STREAM/2) * 65535 < 2^77 << 2^116.
            let half_sub = [Q_STREAM / 2; SUB_CHUNK];
            let max_blk = crate::col_dispute::ptq1_0_encode(&trits, u16::MAX);
            let got_max =
                eval_case_b_sub16(&half_sub, &max_blk, 0, ScaleMode::ColSharedExp14, 0).unwrap();
            let want_max = reduce_q58_i128(16i128 * (Q_STREAM / 2) as i128 * u16::MAX as i128);
            assert_eq!(got_max, want_max);
        }

        #[test]
        fn worst_case_solana_mtu_byte_budget() {
            // Confirm every Dispute58 round instruction fits comfortably inside 1,232 B Solana legacy MTU
            // (reserving ~248 B for tx header, signatures, account metas, and SetComputeUnitPrice).
            const MAX_IX_DATA: usize = 984;
            // Standard128 Case A: 32,768 scalars -> 2,048 steps -> 64 coarse chunks, d_hk = 11, N = 248,320 (d_n = 18), m_rows = 256 (d_m = 8).
            let d_n = tree_depth(COL_DISPUTE_MAX_N); // 18
            let d_m = tree_depth(MAX_STREAM_ROWS); // 8
            let d_hk = tree_depth(MAX_COARSE_CHUNKS * FINE_STEPS); // 11
            let d_w = tree_depth(COL_DISPUTE_MAX_K / TILE); // 8
            let d_q = tree_depth(MAX_STREAM_ROWS * (COL_DISPUTE_MAX_K / SUB_CHUNK)); // 19
            let d_y = tree_depth(MAX_STREAM_ROWS * COL_DISPUTE_MAX_N); // 26

            let open_bstar_ix = 1 + 16 + d_y * 32; // 849 B
            let open_y_ix = 1 + 8 + d_y * 32; // 841 B
            let select_case_a_ix = 1 + 65 + (d_n + d_m) * 32; // 898 B
            let post_coarse_ix = 1 + MAX_COARSE_CHUNKS * 8; // 513 B
            let pick_chunk_ix = 1 + 4; // 5 B
            let post_fine_ix = 1 + FINE_STEPS * 8; // 257 B
            let resolve_case_a_ix = 1 + 1 + 2 * PACKED58_SUB16_BYTES + 2 * d_hk * 32; // 938 B
            let resolve_case_b_ix = 1 + 1 + PACKED58_SUB16_BYTES + PTQ1_BLOCK_BYTES + (d_w + d_q) * 32; // 1010 B (at K=32640, m=256; 946 B at K=17408, m=256)

            for (name, sz) in [
                ("OPEN_BSTAR", open_bstar_ix),
                ("WORKER_OPEN_Y", open_y_ix),
                ("SELECT_CASE_A", select_case_a_ix),
                ("WORKER_POST_COARSE", post_coarse_ix),
                ("CHALLENGER_PICK_CHUNK", pick_chunk_ix),
                ("WORKER_POST_FINE", post_fine_ix),
                ("RESOLVE_CASE_A_STEP", resolve_case_a_ix),
            ] {
                assert!(sz <= MAX_IX_DATA, "{name} ix data {sz} > {MAX_IX_DATA}");
            }
            // At K=17408, m=256: d_w=8, d_q=18 -> 978 B <= 984 B; at K=32640, m=256 -> 1010 B + 204 B plain tx = 1214 B <= 1232 B!
            assert!(resolve_case_b_ix + 204 <= 1232);
        }

        #[test]
        fn ptj1_honest_exoneration_is_final_and_blocks_re_resolution() {
            use crate::col_dispute::sha256_matrix::{
                build_col_dispute_matrix_tree, col_dispute_matrix_node, col_dispute_output_leaf,
                col_dispute_row_leaf, encode_bc_row_i40,
            };
            use crate::col_dispute::{
                col_dispute_cache_size, dot_ptq1_column_mod_q5, ptq1_0_encode, resolve_ptj1_with,
                COL_DISPUTE_CACHE_TAG, COL_DISPUTE_JOB_SIZE_EXT, COL_DISPUTE_JOB_TAG,
                COL_GROUP_BYTES, PTQ1_BLOCK_BYTES, TILE,
            };

            let (k, n, m) = (256usize, 128usize, 2usize);
            let groups = k / TILE;
            let row_vals: Vec<i64> = (0..k).map(|i| (i as i64 % 7) - 3).collect();
            let row_i40 = encode_bc_row_i40(&row_vals).unwrap();
            let col_j = 5u32;
            let row_t = 1u32;

            // Build PTC1 column cache for col_j with 2 groups.
            let mut cache = vec![0u8; col_dispute_cache_size(k)];
            cache[0..4].copy_from_slice(&COL_DISPUTE_CACHE_TAG);
            cache[4..36].copy_from_slice(&[0x77; 32]); // model root
            cache[36..40].copy_from_slice(&(n as u32).to_le_bytes());
            cache[40..44].copy_from_slice(&col_j.to_le_bytes());
            cache[44] = groups as u8;
            for g in 0..groups {
                let mut trits = [0i8; TILE];
                for (i, t) in trits.iter_mut().enumerate() {
                    *t = ((i + g) % 3) as i8 - 1;
                }
                let blk = ptq1_0_encode(&trits, 1);
                let at = 45 + g * COL_GROUP_BYTES;
                cache[at..at + PTQ1_BLOCK_BYTES].copy_from_slice(&blk);
                cache[at + PTQ1_BLOCK_BYTES] = 3; // scale = +3
            }

            let actual = dot_ptq1_column_mod_q5(&row_i40, &cache[45..]);

            // Row Merkle tree (m = 2) and output Merkle tree (m * n = 256).
            let row_leaves = vec![
                col_dispute_row_leaf(0, &vec![0u8; 5 * k]),
                col_dispute_row_leaf(1, &row_i40),
            ];
            let (row_root, row_path) = build_col_dispute_matrix_tree(&row_leaves, row_t as usize).unwrap();
            let mut out_leaves = vec![[0u8; 32]; m * n];
            let cell_idx = (row_t as usize) * n + (col_j as usize);
            out_leaves[cell_idx] = col_dispute_output_leaf(row_t, col_j, actual);
            let (out_root, out_path) = build_col_dispute_matrix_tree(&out_leaves, cell_idx).unwrap();

            // Active PTJ1 job (status = 1).
            let mut job = [0u8; COL_DISPUTE_JOB_SIZE_EXT];
            job[0..4].copy_from_slice(&COL_DISPUTE_JOB_TAG);
            job[4..36].copy_from_slice(&[0x77; 32]);
            job[36..40].copy_from_slice(&(n as u32).to_le_bytes());
            job[40..44].copy_from_slice(&(m as u32).to_le_bytes());
            job[44..76].copy_from_slice(&row_root);
            job[76..108].copy_from_slice(&[0x22; 32]);
            job[108..140].copy_from_slice(&out_root);
            job[140] = 1; // ACTIVE
            job[141] = 0;
            job[198..202].copy_from_slice(&(k as u32).to_le_bytes());

            let mut witness = Vec::new();
            witness.extend_from_slice(&row_i40);
            witness.extend_from_slice(&actual.to_le_bytes());
            for sib in &row_path {
                witness.extend_from_slice(sib);
            }
            for sib in &out_path {
                witness.extend_from_slice(sib);
            }

            resolve_ptj1_with(
                &mut job,
                &cache,
                &witness,
                row_t,
                col_dispute_row_leaf,
                |t, j, c| col_dispute_output_leaf(t, j, u64::from_le_bytes(*c)),
                col_dispute_matrix_node,
            )
            .expect("honest PTJ1 job resolves");
            assert_eq!(job[140], 2, "honest exoneration MUST mark PTJ1 status = 2 (RESOLVED)");
            assert_eq!(job[141], 2, "honest exoneration MUST record verdict = 2");

            // Negative check: any second resolution attempt on the exonerated job MUST fail closed
            // and leave the resolved account bytes completely untouched!
            let snapshot = job;
            let err = resolve_ptj1_with(
                &mut job,
                &cache,
                &witness,
                row_t,
                col_dispute_row_leaf,
                |t, j, c| col_dispute_output_leaf(t, j, u64::from_le_bytes(*c)),
                col_dispute_matrix_node,
            );
            assert_eq!(err, Err(0));
            assert_eq!(job, snapshot);
        }

        #[test]
        fn open_statement_ed25519_verifies_compact_and_inline_and_rejects_tamper() {
            let worker = [0x11; 32];
            let sig = {
                let mut s = [0x22; 64];
                s[63] = 0x01; // strictly < L
                s
            };
            let body = open_statement_body(
                ScaleMode::ColMaxNorm7Int,
                0,
                &[0xA1; 32],
                &worker,
                &[0xB2; 32],
                &[0xC3; 32],
                &[0xD4; 32],
                &[0xE5; 32],
                &[0xF6; 32],
                &[0x07; 32],
                4,
                256,
                128,
                1024,
            );
            let court = [0xD5; 32];
            let other_court = [0xD6; 32];
            let msg = open_statement_message(sha256v, &court, &body);
            assert_eq!(&msg[..9], DOM_OPEN_STMT);
            assert_ne!(
                msg,
                open_statement_message(sha256v, &other_court, &body),
                "open_statement_message must bind court_program_id against cross-deployment replay"
            );

            let check_pt = |b: &[u8; 32]| ed25519_y_is_canonical(b) && *b != [0u8; 32];

            // Compact (cross-ix pubkey) and inline (self-contained pubkey) both verify.
            let compact = encode_open_ed25519_compact_ix(&sig, &msg, 1);
            assert_eq!(compact.len(), ED25519_OPEN_COMPACT_IX_LEN);
            assert!(ed25519_ix_verifies_open_statement_with(&compact, &worker, &msg, 1, check_pt));
            let inline = encode_open_ed25519_inline_ix(&worker, &sig, &msg);
            assert_eq!(inline.len(), ED25519_OPEN_INLINE_IX_LEN);
            assert!(ed25519_ix_verifies_open_statement_with(&inline, &worker, &msg, 1, check_pt));

            // Tampering y_root, scale_mode, or court_program_id changes open_statement_message -> rejected!
            let mut bad_y_body = body;
            bad_y_body[194] ^= 1;
            let bad_y_msg = open_statement_message(sha256v, &court, &bad_y_body);
            assert!(!ed25519_ix_verifies_open_statement_with(&compact, &worker, &bad_y_msg, 1, check_pt));
            assert_ne!(
                standalone_open_seed_digest(sha256v, &body),
                standalone_open_seed_digest(sha256v, &bad_y_body),
                "distinct open bodies sharing receipt_digest must derive distinct standalone PDA seeds"
            );

            let mut bad_scale_body = body;
            bad_scale_body[0] = ScaleMode::F16Scaled as u8;
            let bad_scale_msg = open_statement_message(sha256v, &court, &bad_scale_body);
            assert!(!ed25519_ix_verifies_open_statement_with(&compact, &worker, &bad_scale_msg, 1, check_pt));

            let other_court_msg = open_statement_message(sha256v, &other_court, &body);
            assert!(!ed25519_ix_verifies_open_statement_with(&compact, &worker, &other_court_msg, 1, check_pt));

            // Wrong open_ix_index on compact, wrong worker on inline, non-canonical scalar -> rejected!
            assert!(!ed25519_ix_verifies_open_statement_with(&compact, &worker, &msg, 2, check_pt));
            let mut other_worker = worker;
            other_worker[0] ^= 1;
            assert!(!ed25519_ix_verifies_open_statement_with(&inline, &other_worker, &msg, 1, check_pt));
            let mut bad_scalar_sig = sig;
            bad_scalar_sig[63] = 0xFF;
            let bad_scalar_ix = encode_open_ed25519_compact_ix(&bad_scalar_sig, &msg, 1);
            assert!(!ed25519_ix_verifies_open_statement_with(&bad_scalar_ix, &worker, &msg, 1, check_pt));
        }

        #[test]
        fn case_a_subring_chunk16_shift_matches_u_inv_poly_mul() {
            // Production Everyday80 geometry: n = 2048, d_feat = 32, T = 64, 2 polys (256 chunks).
            let (ring_n, d_feat, num_polys) = (2048usize, SUBRING_D_FEAT, 2usize);
            let t_slots = ring_n / d_feat; // 64
            let chunks_per_poly = ring_n / SUB_CHUNK; // 128
            let chunks_per_step = d_feat / SUB_CHUNK; // 2
            assert_eq!(chunks_per_step, SUBRING_CHUNKS_PER_STEP);

            let mut seed = 0xD58_16_32u64;
            let mut rnd = || {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                seed % Q_STREAM
            };
            let h0_col: Vec<u64> = (0..num_polys * ring_n).map(|_| rnd()).collect();
            let ksk: Vec<u64> = (0..num_polys * ring_n).map(|_| rnd()).collect();

            // Check exact chunk-by-chunk agreement with U^{-t} * ksk across all T = 64 slots!
            for t in 0..t_slots {
                let dots = case_a_shifted_step_dots(&h0_col, &ksk, ring_n, d_feat, t).unwrap();
                assert_eq!(dots.len(), num_polys * chunks_per_poly);
                let mut sum_chunked = 0u64;
                for &d in &dots {
                    sum_chunked = addq58(sum_chunked, d);
                }
                let mut sum_direct = 0u64;
                let shift = t * d_feat;
                let split = ring_n - shift;
                for p in 0..num_polys {
                    let h_p = &h0_col[p * ring_n..(p + 1) * ring_n];
                    let k_p = &ksk[p * ring_n..(p + 1) * ring_n];
                    for c in 0..ring_n {
                        let shifted_k = if shift == 0 {
                            k_p[c]
                        } else if c < split {
                            k_p[c + shift]
                        } else {
                            negq58(k_p[c - split])
                        };
                        sum_direct = addq58(sum_direct, mulq58(h_p[c], shifted_k));
                    }
                }
                assert_eq!(sum_chunked, sum_direct, "chunk-shift dot sum mismatch at t={t}");
            }
            assert_eq!(remap_case_a_subring_chunk16(0, chunks_per_poly, chunks_per_step, t_slots), None);
        }

        #[test]
        fn case_a_single_root_chunk_shift_t0_t7_nowrap_wraparound_and_tamper() {
            // Single `h_mat_root` (`H'_0`) + single shared `ksk_root` with `0` extra Merkle path bytes!
            // Production n = 2048, d_feat = 32 (T = 64), 2 polynomials => case_a_len = 4096 (256 steps).
            let (m_rows, dim_k, dim_n) = (4usize, 128usize, 128usize);
            let (ring_n, d_feat, num_polys) = (2048usize, SUBRING_D_FEAT, 2usize);
            let case_a_len = num_polys * ring_n; // 4096 scalars = 256 steps (<= 2048)
            let steps = case_a_len / SUB_CHUNK; // 256
            let chunks_per_poly = ring_n / SUB_CHUNK; // 128
            let chunks_per_step = d_feat / SUB_CHUNK; // 2

            let mut seed = 0xC58_501Au64;
            let mut rnd = || {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                seed % Q_STREAM
            };
            let h0_cols: Vec<Vec<u64>> = (0..dim_n)
                .map(|_| (0..case_a_len).map(|_| rnd()).collect())
                .collect();
            let shared_ksk: Vec<u64> = (0..case_a_len).map(|_| rnd()).collect();

            // Commit ONE `h_mat_root` (H'_0) and ONE one-row `ksk_root`!
            let (h_mat_tree, h_col_trees, h_col_chunks) = build_h_mat_tree(&h0_cols).unwrap();
            let (ksk_top, ksk_row_trees, ksk_row_chunks) =
                build_ksk58_tree(core::slice::from_ref(&shared_ksk)).unwrap();
            let w_cols = make_test_w_blocks(dim_k, dim_n, ScaleMode::ColMaxNorm7Int, 0x51F7);
            let (w_mat_tree, _) = build_w_mat_tree(&w_cols).unwrap();
            let (q_tree, _) = build_q58_tree(&vec![1i64; m_rows * dim_k], m_rows, dim_k).unwrap();

            let target_col = 42usize;
            let d_hk = tree_depth(steps); // 8
            let expected_resolve_args_len = 1 + 2 * PACKED58_SUB16_BYTES + 2 * d_hk * 32;

            // Test 3 exact regimes from the specification:
            // (a) t_abs = 0 (slice_offset = 0, row_t = 0): step s = 5 -> s_ksk = 5, sign = +1
            // (b) t_abs = 7, NO wrap (slice_offset = 4, row_t = 3): step s = 10 -> s_ksk = 24, sign = +1
            // (c) t_abs = 7, WRAPAROUND (slice_offset = 4, row_t = 3): step s = 128 + 120 = 248 -> s_ksk = 128 + 6 = 134, sign = -1
            let scenarios: &[(usize, usize, usize, usize, bool, u8)] = &[
                (0, 0, 5, 5, false, 0xE0),
                (4, 3, 10, 24, false, 0xE1),
                (4, 3, 128 + 120, 128 + 6, true, 0xE2),
            ];

            for &(slice_offset, row_t, target_step, want_s_ksk, want_negated, digest_tag) in scenarios {
                let t_abs = slice_offset + row_t;
                assert_eq!(
                    remap_case_a_subring_chunk16(target_step, chunks_per_poly, chunks_per_step, t_abs),
                    Some((want_s_ksk, want_negated))
                );
                let shift = CaseASubringShift { ring_n, d_feat, slice_offset };

                // Build honest b* across all `m_rows` in this slice from the SINGLE H'_0!
                let y: Vec<u64> = (0..m_rows * dim_n).map(|_| rnd()).collect();
                let mut b_star = vec![0u64; m_rows * dim_n];
                for r in 0..m_rows {
                    let r_abs = slice_offset + r;
                    for j in 0..dim_n {
                        let dots_rj = case_a_shifted_step_dots(&h0_cols[j], &shared_ksk, ring_n, d_feat, r_abs).unwrap();
                        let pack = dots_rj.into_iter().fold(0u64, addq58);
                        b_star[r * dim_n + j] = addq58(y[r * dim_n + j], pack);
                    }
                }
                let honest_dots =
                    case_a_shifted_step_dots(&h0_cols[target_col], &shared_ksk, ring_n, d_feat, t_abs).unwrap();
                let (honest_prefix, honest_coarse) = build_prefix_coarse_q58(&honest_dots);
                let cell = row_t * dim_n + target_col;

                let open_and_select = |b_vals: &[u64], dtag: u8, now: u64| {
                    let y_tree = build_y58_tree(&y).unwrap();
                    let b_tree = build_b58_tree(b_vals).unwrap();
                    let mut st = vec![0u8; DISPUTE58_STATE_LEN];
                    let params = OpenDisputeParams {
                        bump: 250,
                        scale_mode: ScaleMode::ColMaxNorm7Int,
                        scale_shift_s: 0,
                        receipt_digest: [dtag; 32],
                        worker: [0x11; 32],
                        challenger: [0x22; 32],
                        source_record: [0u8; 32],
                        w_matrix_root: w_mat_tree.root(),
                        h_matrix_root: h_mat_tree.root(),
                        query_root: q_tree.root(),
                        ksk_root: ksk_top.root(),
                        y_root: y_tree.root(),
                        b_star_root: b_tree.root(),
                        m_rows: m_rows as u32,
                        dim_k: dim_k as u32,
                        dim_n: dim_n as u32,
                        case_a_len: case_a_len as u32,
                    };
                    init_dispute_state(&mut st, &params, Some((row_t as u32, target_col as u32, b_vals[cell])), now).unwrap();
                    let mut open_y = y[cell].to_le_bytes().to_vec();
                    open_y.extend_from_slice(&y_tree.prove_bytes(cell));
                    apply_worker_open_y(sha256v, &mut st, &open_y, now + 1).unwrap();
                    let mut sel = vec![CaseKind::CaseAPacking as u8];
                    sel.extend_from_slice(&h_col_trees[target_col].root());
                    sel.extend_from_slice(&ksk_row_trees[0].root());
                    sel.extend_from_slice(&h_mat_tree.prove_bytes(target_col));
                    apply_select_case(sha256v, &mut st, &sel, now + 2).unwrap();
                    st
                };

                let build_step_args = |s_local: usize, s: usize, s_ksk: usize| {
                    let mut a = vec![s_local as u8];
                    a.extend_from_slice(&h_col_chunks[target_col][s]);
                    a.extend_from_slice(&ksk_row_chunks[0][s_ksk]);
                    a.extend_from_slice(&h_col_trees[target_col].prove_bytes(s));
                    a.extend_from_slice(&ksk_row_trees[0].prove_bytes(s_ksk));
                    assert_eq!(a.len(), expected_resolve_args_len, "ZERO extra Merkle path bytes!");
                    a
                };

                // 1. Fraudulent worker lies on `target_step`: convicted at `s = target_step` using remapped `s_ksk`!
                {
                    let mut b_bad = b_star.clone();
                    b_bad[cell] = addq58(b_bad[cell], 1);
                    let mut st = open_and_select(&b_bad, digest_tag, 1_000);
                    let mut fake_dots = honest_dots.clone();
                    fake_dots[target_step] = addq58(fake_dots[target_step], 1);
                    let (fake_prefix, fake_coarse) = build_prefix_coarse_q58(&fake_dots);
                    apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&fake_coarse), 1_003).unwrap();
                    let c_star =
                        find_first_bad_coarse_chunk(&read_onchain_coarse_sums(&st).unwrap(), &honest_coarse).unwrap();
                    apply_challenger_pick_chunk(&mut st, &(c_star as u32).to_le_bytes(), 1_004).unwrap();
                    apply_worker_post_fine(
                        &mut st,
                        &encode_u64_le_vec(&extract_fine_slice_q58(&fake_prefix, steps, c_star)),
                        1_005,
                    )
                    .unwrap();
                    let s_local = find_first_bad_fine_step(
                        &read_onchain_fine_sums(&st).unwrap(),
                        &extract_fine_slice_q58(&honest_prefix, steps, c_star),
                    )
                    .unwrap();
                    assert_eq!(c_star * FINE_STEPS + s_local, target_step);

                    // Tampered k_packed chunk MUST be rejected!
                    let mut tampered_k = build_step_args(s_local, target_step, want_s_ksk);
                    tampered_k[1 + PACKED58_SUB16_BYTES] ^= 0x01;
                    assert_eq!(
                        apply_resolve_case_a_step_shifted(sha256v, &mut st, &tampered_k, Some(shift), 1_006),
                        Err(Dispute58Error::InvalidKskChunkProof)
                    );
                    // Tampered h_packed chunk MUST be rejected!
                    let mut tampered_h = build_step_args(s_local, target_step, want_s_ksk);
                    tampered_h[1] ^= 0x01;
                    assert_eq!(
                        apply_resolve_case_a_step_shifted(sha256v, &mut st, &tampered_h, Some(shift), 1_006),
                        Err(Dispute58Error::InvalidHChunkProof)
                    );
                    // Unshifted KSK chunk (when t_abs > 0) MUST be rejected!
                    if t_abs > 0 {
                        let unshifted = build_step_args(s_local, target_step, target_step);
                        assert_eq!(
                            apply_resolve_case_a_step_shifted(sha256v, &mut st, &unshifted, Some(shift), 1_006),
                            Err(Dispute58Error::InvalidKskChunkProof)
                        );
                    }
                    // Out-of-range slice_offset MUST be rejected!
                    let oob_shift = CaseASubringShift { ring_n, d_feat, slice_offset: 64 };
                    assert_eq!(
                        apply_resolve_case_a_step_shifted(
                            sha256v,
                            &mut st,
                            &build_step_args(s_local, target_step, want_s_ksk),
                            Some(oob_shift),
                            1_006
                        ),
                        Err(Dispute58Error::InvalidDimensions)
                    );

                    // Valid remapped step resolves and slashes the fraudulent worker!
                    apply_resolve_case_a_step_shifted(
                        sha256v,
                        &mut st,
                        &build_step_args(s_local, target_step, want_s_ksk),
                        Some(shift),
                        1_006,
                    )
                    .unwrap();
                    assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                    assert_eq!(st[off::FAULT_KIND], FaultKind::CaseAStepFault as u8);
                }

                // 2. Honest worker: `target_step` (and every step in its coarse chunk) returns StepMatchesHonest!
                {
                    let mut st = open_and_select(&b_star, digest_tag ^ 0x10, 2_000);
                    apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&honest_coarse), 2_003).unwrap();
                    let c_star = target_step / FINE_STEPS;
                    apply_challenger_pick_chunk(&mut st, &(c_star as u32).to_le_bytes(), 2_004).unwrap();
                    apply_worker_post_fine(
                        &mut st,
                        &encode_u64_le_vec(&extract_fine_slice_q58(&honest_prefix, steps, c_star)),
                        2_005,
                    )
                    .unwrap();
                    let s_local = target_step % FINE_STEPS;
                    assert_eq!(
                        apply_resolve_case_a_step_shifted(
                            sha256v,
                            &mut st,
                            &build_step_args(s_local, target_step, want_s_ksk),
                            Some(shift),
                            2_006,
                        ),
                        Err(Dispute58Error::StepMatchesHonest),
                        "honest worker must not be slashed at t_abs={t_abs}, step={target_step}, negated={want_negated}"
                    );
                }
            }
        }

        #[test]
        fn packed_m_rows_rejects_ring_n_above_32768() {
            // 32768 (log2_n = 15) is the largest power-of-two ring_n fitting in u16 BSGS_RING_N.
            let max_shift = CaseASubringShift {
                ring_n: 32_768,
                d_feat: 32,
                slice_offset: 0,
            };
            let ok_wire = encode_packed_m_rows(4, Some(max_shift)).expect("ring_n=32768 must pack");
            assert_eq!(decode_packed_m_rows(ok_wire), Ok((4, Some(max_shift))));

            // ring_n = 65536 (log2_n = 16) would truncate to 0 in u16 BSGS_RING_N and MUST be refused.
            let too_big = CaseASubringShift {
                ring_n: 65_536,
                d_feat: 32,
                slice_offset: 0,
            };
            assert_eq!(encode_packed_m_rows(4, Some(too_big)), None);

            // Raw wire m_rows with log2_n = 16 (and 17..=31) MUST fail decode_packed_m_rows and validate_open_params.
            for log2_n in 16u32..=31 {
                let raw_bad = 4u32 | (2u32 << 21) | (log2_n << 27);
                assert_eq!(
                    decode_packed_m_rows(raw_bad),
                    Err(Dispute58Error::InvalidDimensions),
                    "log2_n={log2_n} (ring_n > 32768) must be rejected at decode"
                );
                let mut st = vec![0u8; DISPUTE58_STATE_LEN];
                let params = OpenDisputeParams {
                    bump: 250,
                    scale_mode: ScaleMode::ColMaxNorm7Int,
                    scale_shift_s: 0,
                    receipt_digest: [0x11; 32],
                    worker: [0x22; 32],
                    challenger: [0x33; 32],
                    source_record: [0u8; 32],
                    w_matrix_root: [0x44; 32],
                    h_matrix_root: [0x55; 32],
                    query_root: [0x66; 32],
                    ksk_root: [0x77; 32],
                    y_root: [0x88; 32],
                    b_star_root: [0x99; 32],
                    m_rows: raw_bad,
                    dim_k: 128,
                    dim_n: 128,
                    case_a_len: 65_536,
                };
                assert_eq!(validate_open_params(&params), Err(Dispute58Error::InvalidDimensions));
                assert_eq!(init_dispute_state(&mut st, &params, None, 100), Err(Dispute58Error::InvalidDimensions));
            }
        }
    }
}

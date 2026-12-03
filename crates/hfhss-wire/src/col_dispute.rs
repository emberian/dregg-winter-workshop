// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single authoritative `#![no_std]` zero-alloc `PTQ1_0` codec and generalized `PTJ1`/`PTC1`
//! single-column inner-product dispute verifier supporting ALL Ternary-Bonsai-27B shapes:
//! - arbitrary 128-multiple `K` (`5120` = 40 tiles, `6144` = 48 tiles `ssm_out`/`attn_out`,
//!   `10240` = 80 tiles `mtp.eh_proj`, `17408` = 136 tiles `ffn_down`, up to `COL_DISPUTE_MAX_K = 32640`),
//! - arbitrary 128-multiple `N` up to `COL_DISPUTE_MAX_N = 248_320` (`lm_head`).
//!
//! ## Account Layout Compatibility (`PTJ1` & `PTC1`)
//! Byte-exact with `dreggference-col-dispute`:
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

/// Magic tags matching `dreggference-col-dispute`.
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

/// Matrix SHA-256 Merkle domains matching `dreggference-col-dispute`.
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
    if actual == claimed_arr {
        job[141] = 2;
    } else {
        job[140] = 2;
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

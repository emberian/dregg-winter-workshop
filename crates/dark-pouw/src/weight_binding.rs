// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Unified `PTQ1_0`-native weight binding and structural admissibility checks.
//!
//! A ticket is valid only if its winning tile's `B` strip is decoded from an opened block of a registered weight,
//! AND that opened `r x r` block passes full-block rank, off-diagonal sub-block rank, and Kronecker unfolding
//! rank checks (`block_admissible`).
//!
//! Rather than multiplying `PTQ1_0` ternary weights by dense `GL_128(GF(p_t))` matrices `S_{t,j}` (which would blow
//! a 5.9 GB ternary model into ~189 GB of dense per-plane bytes and break direct `PTQ1_0` GPU mining), `Ptq1WeightTree`
//! commits `128 x 128` `PTQ1_0` blocks directly (128 x 28 B blocks + 128 B group scales = 3.625 KiB per block,
//! plane-independent, 5x-7x smaller Merkle tree, 0 extra runtime VRAM, 0 extra miner MACs).
//!
//! `block_admissible` enforces three mathematical invariants over `GF(p_t)` on the opened `r x r` block (`r = 128`):
//! 1. Full block rank `>= r - RANK_SLACK` (`>= 127`), rejecting zero and low-rank blocks (where stacked-H cheats apply).
//! 2. Every one of the 12 off-diagonal `(r/4) x (r/4)` sub-blocks (`32 x 32` at `r = 128`) has rank `>= 3*(r/4)/4`
//!    (`>= 24`), mathematically rejecting ALL `r!` permutation matrices (by pigeonhole, sum of off-diagonal ranks <= r,
//!    so min <= floor(r/12) = 10 < 24), all diagonal/banded matrices (rank 0), and all low-rank shifts `D + U V^T`
//!    (rank < 24).
//! 3. The full Kronecker unfolding and both disjoint halves of its columns have projected rank `>= 12`, rejecting Walsh-Hadamard
//!    `H_128` (`rank = 1`), all `A_4 (x) B_32` (`rank = 1`), and all `A_2 (x) B_64` (`rank <= 4`).
//! Real Hadamard-rotated Ternary Bonsai 2.5 27B blocks measure `full >= 127`, `off32 >= 31`, `kron16 >= 15` (100% pass).

use crate::field::Prime;
use crate::pouw::{extract_b_strip, strip_leaf_hash, DigestMode, Dims, Header, SUB_R};
use crate::proof_freivalds::{verify_winning_tile, WinningTileProof};
use crate::vulkan_miner::{ptq1_0_trit, Ptq1Weight, PTQ1_BLOCK_BYTES, TILE};
use crate::xof::{ds, merkle_verify, Digest, Merkle, Ts};

/// Registry record of one residue-plane weight.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredWeight {
    pub k: usize,
    pub n: usize,
    pub r: usize,
    pub primes: Vec<u32>,
    pub root: Digest,
}

/// Plane-independent registry record of one `PTQ1_0` weight (`r = 128`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredPtq1Weight {
    pub k: usize,
    pub n: usize,
    pub root: Digest,
}

/// Allowed rank deficit on the full `r x r` winning block (`>= 127` at `r = 128`).
pub const RANK_SLACK: usize = 1;
/// Minimum rank for each of the 12 off-diagonal `32 x 32` sub-blocks at `r = 128`.
pub const OFF_DIAG_SUB_MIN_RANK_128: usize = 24;
/// Minimum rank of the `16 x 16` Kronecker unfolding matrix `K[4a+b, 4c+d]`.
pub const KRON_UNFOLD_MIN_RANK: usize = 12;

/// Minimum off-diagonal `(r/4) x (r/4)` sub-block rank threshold: `3 * (r/4) / 4` (`24` at `r = 128`, `6` at `r = 32`).
#[inline]
pub fn off_diag_min_rank(r: usize) -> usize {
    debug_assert!(r >= 16 && r % 4 == 0);
    (3 * (r / 4)) / 4
}

/// Rank of an `r x r` matrix (row-major bytes, reduced mod `p` first) over `GF(p)`.
pub fn rank_mod_p(m: &[u8], r: usize, f: &Prime) -> usize {
    let mut a: Vec<u32> = m.iter().map(|&v| f.red(v as u32)).collect();
    let mut rank = 0;
    for col in 0..r {
        let Some(piv) = (rank..r).find(|&row| a[row * r + col] != 0) else { continue };
        for k in 0..r {
            a.swap(piv * r + k, rank * r + k);
        }
        let inv = f.inv(a[rank * r + col]);
        for row in rank + 1..r {
            if a[row * r + col] != 0 {
                let c = f.mul(a[row * r + col], inv);
                for k in col..r {
                    a[row * r + k] = f.sub(a[row * r + k], f.mul(c, a[rank * r + k]));
                }
            }
        }
        rank += 1;
    }
    rank
}

/// Minimum rank over all 12 off-diagonal `(r/4) x (r/4)` sub-blocks of an `r x r` block.
pub fn min_off_diag_sub_rank(block: &[u8], r: usize, f: &Prime) -> usize {
    assert!(r >= 16 && r % 4 == 0 && block.len() == r * r);
    let sub = r / 4;
    let mut sub_buf = vec![0u8; sub * sub];
    let mut min_rk = sub;
    for a in 0..4 {
        for b in 0..4 {
            if a == b {
                continue;
            }
            for row in 0..sub {
                let src = (a * sub + row) * r + b * sub;
                sub_buf[row * sub..(row + 1) * sub].copy_from_slice(&block[src..src + sub]);
            }
            min_rk = min_rk.min(rank_mod_p(&sub_buf, sub, f));
        }
    }
    min_rk
}

/// Sketch the full 16 × (r/4)^2 unfolding. Each inner coordinate gets an
/// independent row of the right projection, shared across the 16 sub-blocks.
/// The two disjoint halves also test whether rank comes from a few edits.
/// For a rank-one unfolding with at most 13 edits, one half has rank at most 7.
pub(crate) fn unfolded_ranks<T: Copy>(
    block: &[T], r: usize, mut draw: impl FnMut() -> u32,
    value: impl Fn(T) -> u32, add: impl Fn(u32, u32) -> u32,
    mul: impl Fn(u32, u32) -> u32, rank: impl Fn(&[u32]) -> usize,
) -> (usize, usize) {
    let sub = r / 4;
    let mut halves = [[0; 256]; 2];
    for c in 0..sub {
        for d in 0..sub {
            let row: [u32; 16] = std::array::from_fn(|_| draw());
            let half = &mut halves[(c * sub + d) % 2];
            for a in 0..4 {
                for b in 0..4 {
                    let w = value(block[(a * sub + c) * r + b * sub + d]);
                    let offset = (a * 4 + b) * 16;
                    for j in 0..16 { half[offset + j] = add(half[offset + j], mul(w, row[j])); }
                }
            }
        }
    }
    let full: [u32; 256] = std::array::from_fn(|i| add(halves[0][i], halves[1][i]));
    let projected = rank(&full);
    let supported = if sub * sub >= 32 { rank(&halves[0]).min(rank(&halves[1])) } else { projected };
    (projected, supported)
}

fn kronecker_ranks(block: &[u8], r: usize, f: &Prime) -> (usize, usize) {
    assert!(r >= 16 && r % 4 == 0 && block.len() == r * r);
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/kron-projection/v1").absorb_u32(r as u32).absorb_u32(f.p).absorb(block);
    let mut rng = h.reader();
    unfolded_ranks(block, r, || rng.next_mod(f.p), u32::from, |a,b| f.add(a,b), |a,b| f.mul(a,b),
        |m| rank_mod_p(&m.iter().map(|&x| x as u8).collect::<Vec<_>>(), 16, f))
}

pub fn kronecker_unfold_rank(block: &[u8], r: usize, f: &Prime) -> usize {
    kronecker_ranks(block, r, f).0
}

/// Structural admissibility predicate on an opened `r x r` weight block over `GF(p)`:
/// full rank `>= r - RANK_SLACK`, all 12 off-diagonal `(r/4) x (r/4)` sub-blocks `>= 3*(r/4)/4`,
/// and `16 x 16` Kronecker unfolding rank `>= 12`.
pub fn block_admissible(block: &[u8], r: usize, f: &Prime) -> bool {
    if r < 16 || !r.is_multiple_of(4) || block.len() != r * r {
        return false;
    }
    if rank_mod_p(block, r, f) < r - RANK_SLACK {
        return false;
    }
    let off_min = off_diag_min_rank(r);
    let sub = r / 4;
    let mut sub_buf = vec![0u8; sub * sub];
    for a in 0..4 {
        for b in 0..4 {
            if a == b {
                continue;
            }
            for row in 0..sub {
                let src = (a * sub + row) * r + b * sub;
                sub_buf[row * sub..(row + 1) * sub].copy_from_slice(&block[src..src + sub]);
            }
            if rank_mod_p(&sub_buf, sub, f) < off_min {
                return false;
            }
        }
    }
    let (full, half) = kronecker_ranks(block, r, f);
    full.min(half) >= KRON_UNFOLD_MIN_RANK
}

/// The `r x r` block `W_{l,j}` of a `K x N` plane, row-major.
pub fn weight_block(plane: &[u8], n: usize, r: usize, bl: usize, bj: usize) -> Vec<u8> {
    let mut block = vec![0u8; r * r];
    for row in 0..r {
        block[row * r..(row + 1) * r].copy_from_slice(&plane[(bl * r + row) * n + bj * r..(bl * r + row) * n + (bj + 1) * r]);
    }
    block
}

// ---------------------------------------------------------------------------------------------------------
// PTQ1_0-native weight tree (plane-independent: 3,584 B blocks + 128 B scales per 128 x 128 tile)
// ---------------------------------------------------------------------------------------------------------

/// Canonical leaf hash for `PTQ1_0` `128 x 128` block `(bl, bj)`.
/// Matches C++ `ptq1_block_leaf_hash` and JS `ptq1BlockLeafHash` byte-for-byte.
pub fn ptq1_block_leaf_hash(bl: usize, bj: usize, blocks: &[u8], q: &[i8]) -> Digest {
    assert_eq!(blocks.len(), TILE * PTQ1_BLOCK_BYTES);
    assert_eq!(q.len(), TILE);
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"P").absorb_u32(bl as u32).absorb_u32(bj as u32).absorb(blocks);
    let qb: [u8; TILE] = std::array::from_fn(|c| q[c] as u8);
    h.absorb(&qb);
    h.digest()
}

/// Decode a `128 x 128` `PTQ1_0` block (column-major `128` blocks of 28 B + 128 scales) into row-major residues mod `p`.
pub fn decode_ptq1_block_mod_p(blocks: &[u8], q: &[i8], f: &Prime) -> Vec<u8> {
    assert_eq!(blocks.len(), TILE * PTQ1_BLOCK_BYTES);
    assert_eq!(q.len(), TILE);
    let mut out = vec![0u8; TILE * TILE];
    for col in 0..TILE {
        let blk = &blocks[col * PTQ1_BLOCK_BYTES..(col + 1) * PTQ1_BLOCK_BYTES];
        let sc = q[col] as i64;
        for row in 0..TILE {
            let v = ptq1_0_trit(blk, row) as i64 * sc;
            out[row * TILE + col] = f.from_i64(v) as u8;
        }
    }
    out
}

/// Plane-independent Merkle tree over a `PTQ1_0` weight's `128 x 128` blocks (`(K/128) * (N/128)` leaves).
pub struct Ptq1WeightTree {
    pub record: RegisteredPtq1Weight,
    tree: Merkle,
    w: Ptq1Weight,
}

/// Opening of one winning `128 x 128` `PTQ1_0` block (`3,584 B` blocks + `128 B` scales + 1 Merkle path).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ptq1WeightOpening {
    pub blocks: Vec<u8>,
    pub q: Vec<i8>,
    pub path: Vec<Digest>,
}

impl Ptq1WeightTree {
    pub fn commit(w: &Ptq1Weight) -> Self {
        Self::try_commit(w).expect("invalid registered weight")
    }

    pub fn try_commit(w: &Ptq1Weight) -> Result<Self, &'static str> {
        if w.k == 0 || w.n == 0 || w.k % TILE != 0 || w.n % TILE != 0 {
            return Err("weight dimensions");
        }
        let (kt, nt) = (w.k / TILE, w.n / TILE);
        if kt.checked_mul(w.n) != Some(w.q.len()) ||
            w.q.len().checked_mul(PTQ1_BLOCK_BYTES) != Some(w.blocks.len()) {
            return Err("weight storage length");
        }
        let tiles = crate::par::par_map(kt * nt, |idx| {
            let (bl, bj) = (idx / nt, idx % nt);
            let (blocks, q) = extract_ptq1_block(w, bl, bj);
            let mut effective = Ts::new(ds::LEAF);
            for (col, &scale) in blocks.chunks_exact(PTQ1_BLOCK_BYTES).zip(&q) {
                // Signed PTQ1 scales include -128, so a decoded +128 needs two bytes.
                let mut decoded = [0; TILE * 2];
                for (row, dest) in decoded.chunks_exact_mut(2).enumerate() {
                    dest.copy_from_slice(&(ptq1_0_trit(col, row) as i16 * scale as i16).to_le_bytes());
                }
                effective.absorb(&decoded);
            }
            (ptq1_block_leaf_hash(bl, bj, &blocks, &q), effective.digest())
        });
        for row in tiles.chunks_exact(nt) {
            let mut seen = std::collections::HashSet::with_capacity(nt);
            if row.iter().any(|(_, digest)| !seen.insert(*digest)) {
                return Err("duplicate effective weight tile in output columns");
            }
        }
        let leaves = tiles.into_iter().map(|(leaf, _)| leaf).collect();
        let tree = Merkle::build(leaves);
        let record = RegisteredPtq1Weight { k: w.k, n: w.n, root: tree.root() };
        Ok(Self { record, tree, w: w.clone() })
    }

    /// Open one `128 x 128` `PTQ1_0` block `(bl, bj)` with its Merkle inclusion path.
    pub fn open_tile(&self, bl: usize, bj: usize) -> Ptq1WeightOpening {
        let nt = self.record.n / TILE;
        assert!(bl < self.record.k / TILE && bj < nt);
        let (blocks, q) = extract_ptq1_block(&self.w, bl, bj);
        Ptq1WeightOpening { blocks, q, path: self.tree.path(bl * nt + bj) }
    }

    pub fn open(&self, pf: &WinningTileProof) -> Ptq1WeightOpening {
        self.open_tile(pf.l as usize, pf.j as usize)
    }

    /// Extract one full column `j` in `dreggference-col-dispute` cache layout:
    /// `(K / 128) * 29` bytes (`1,160 B` at `K = 5120`), each group holding `28 B` packed trits + `1 B` scale `q`.
    pub fn extract_column_bytes(&self, j: usize) -> Vec<u8> {
        assert!(j < self.record.n);
        let kt = self.record.k / TILE;
        let mut out = Vec::with_capacity(kt * (PTQ1_BLOCK_BYTES + 1));
        for bl in 0..kt {
            let idx = j * kt + bl;
            let off = idx * PTQ1_BLOCK_BYTES;
            out.extend_from_slice(&self.w.blocks[off..off + PTQ1_BLOCK_BYTES]);
            out.push(self.w.q[idx] as u8);
        }
        out
    }

    /// Registrar check: returns true iff every `128 x 128` block is admissible modulo every prime in `primes`.
    pub fn all_blocks_admissible(&self, primes: &[Prime]) -> bool {
        let (kt, nt) = (self.record.k / TILE, self.record.n / TILE);
        crate::par::par_map(kt * nt, |idx| {
            let (bl, bj) = (idx / nt, idx % nt);
            let (blocks, q) = extract_ptq1_block(&self.w, bl, bj);
            primes.iter().all(|f| block_admissible(&decode_ptq1_block_mod_p(&blocks, &q, f), TILE, f))
        })
        .into_iter()
        .all(|ok| ok)
    }
}

fn extract_ptq1_block(w: &Ptq1Weight, bl: usize, bj: usize) -> (Vec<u8>, Vec<i8>) {
    let kt = w.kt();
    let mut blocks = Vec::with_capacity(TILE * PTQ1_BLOCK_BYTES);
    let mut q = Vec::with_capacity(TILE);
    for c in 0..TILE {
        let col = bj * TILE + c;
        let idx = col * kt + bl;
        let off = idx * PTQ1_BLOCK_BYTES;
        blocks.extend_from_slice(&w.blocks[off..off + PTQ1_BLOCK_BYTES]);
        q.push(w.q[idx]);
    }
    (blocks, q)
}

/// Verifies a winning tile proof directly against a `PTQ1_0`-native [`RegisteredPtq1Weight`]:
/// 1. Verifies the tile proof itself (`verify_winning_tile`),
/// 2. Verifies the opened `PTQ1_0` block `(l, j)` against `w.root`,
/// 3. Decodes its trits * scales mod `p_t` and requires strip `sv` to match `pf.b_strip`,
/// 4. Enforces `block_admissible` (full rank >= 127, all 12 off-diag 32x32 >= 24, Kronecker 16x16 >= 12).
#[allow(clippy::too_many_arguments)]
pub fn verify_winning_tile_ptq1(
    h: &Header, d: &Dims, primes: &[Prime], pf: &WinningTileProof, dm: DigestMode, target: u64,
    w: &RegisteredPtq1Weight, opening: &Ptq1WeightOpening,
) -> bool {
    if d.r != TILE || d.k != w.k || d.n != w.n || !verify_winning_tile(h, d, primes, pf, dm, target) {
        return false;
    }
    if opening.blocks.len() != TILE * PTQ1_BLOCK_BYTES || opening.q.len() != TILE {
        return false;
    }
    let (t, bl, bj, sv) = (pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize);
    let leaf = ptq1_block_leaf_hash(bl, bj, &opening.blocks, &opening.q);
    if !merkle_verify(&w.root, leaf, bl * (w.n / TILE) + bj, &opening.path, (w.k / TILE) * (w.n / TILE)) {
        return false;
    }
    let f = primes[t];
    let block = decode_ptq1_block_mod_p(&opening.blocks, &opening.q, &f);
    for row in 0..TILE {
        let off = row * TILE + sv * SUB_R;
        if block[off..off + SUB_R] != pf.b_strip[row * SUB_R..(row + 1) * SUB_R] {
            return false;
        }
    }
    block_admissible(&block, TILE, &f)
}

// ---------------------------------------------------------------------------------------------------------
// General residue-plane weight tree (same admissibility rules, zero dense S_{t,j} multiplication)
// ---------------------------------------------------------------------------------------------------------

/// Weight `B` strip tree and its planes (general tile size `r >= 16`, divisible by 16).
pub struct WeightTree {
    pub record: RegisteredWeight,
    tree: Merkle,
    planes: Vec<Vec<u8>>,
}

/// The winning block `W_{l,j}` of plane `t`: its `r / 16` strips (each `r x 16`, row-major) and their paths.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightOpening {
    pub strips: Vec<Vec<u8>>,
    pub paths: Vec<Vec<Digest>>,
}

fn b_leaf_index(k: usize, n: usize, r: usize, t: usize, bl: usize, bj: usize, sv: usize) -> usize {
    let subs = r / SUB_R;
    t * (k / r) * (n / SUB_R) + (bl * (n / r) + bj) * subs + sv
}

impl WeightTree {
    /// Commits the residue planes `b_planes[t]` (`K x N` bytes, values `< p_t`) of a weight.
    pub fn commit(k: usize, n: usize, r: usize, primes: &[Prime], b_planes: &[Vec<u8>]) -> Self {
        assert!(r >= SUB_R && r.is_multiple_of(SUB_R) && k.is_multiple_of(r) && n.is_multiple_of(r));
        assert_eq!(primes.len(), b_planes.len());
        let (kt, nt, subs) = (k / r, n / r, r / SUB_R);
        let mut leaves = Vec::with_capacity(primes.len() * kt * nt * subs);
        for (t, pb) in b_planes.iter().enumerate() {
            assert_eq!(pb.len(), k * n);
            leaves.extend(crate::par::par_map(kt * nt * subs, |idx| {
                let (tile, sv) = (idx / subs, idx % subs);
                let (bl, bj) = (tile / nt, tile % nt);
                strip_leaf_hash(b'B', t, bl, bj, sv, &extract_b_strip(pb, n, bl, bj, sv, r))
            }));
        }
        let tree = Merkle::build(leaves);
        let record = RegisteredWeight { k, n, r, primes: primes.iter().map(|f| f.p).collect(), root: tree.root() };
        Self { record, tree, planes: b_planes.to_vec() }
    }

    /// Smallest full-block rank of any block `W_{l,j}` modulo any plane prime.
    pub fn min_block_rank(&self, primes: &[Prime]) -> usize {
        let w = &self.record;
        let (kt, nt) = (w.k / w.r, w.n / w.r);
        let ranks = crate::par::par_map(primes.len() * kt * nt, |idx| {
            let (t, blk) = (idx / (kt * nt), idx % (kt * nt));
            rank_mod_p(&weight_block(&self.planes[t], w.n, w.r, blk / nt, blk % nt), w.r, &primes[t])
        });
        ranks.into_iter().min().unwrap_or(0)
    }

    pub fn open(&self, pf: &WinningTileProof) -> WeightOpening {
        let w = &self.record;
        let (t, l, j) = (pf.t as usize, pf.l as usize, pf.j as usize);
        let subs = w.r / SUB_R;
        WeightOpening {
            strips: (0..subs).map(|s| extract_b_strip(&self.planes[t], w.n, l, j, s, w.r)).collect(),
            paths: (0..subs).map(|s| self.tree.path(b_leaf_index(w.k, w.n, w.r, t, l, j, s))).collect(),
        }
    }
}

/// Verifies a winning tile proof directly against a registered weight's Merkle tree (no dense `W S` expansion):
/// every strip of block `W_{l,j}` opens against `w.root`, strip `sv` equals `pf.b_strip`, and the opened block passes
/// [`block_admissible`] (full rank, all 12 off-diagonal sub-blocks, and `16 x 16` Kronecker unfolding rank).
#[allow(clippy::too_many_arguments)]
pub fn verify_winning_tile_registered(
    h: &Header, d: &Dims, primes: &[Prime], pf: &WinningTileProof, dm: DigestMode, target: u64,
    w: &RegisteredWeight, opening: &WeightOpening,
) -> bool {
    if (d.k, d.n, d.r) != (w.k, w.n, w.r) || w.r < 16 || primes.len() != w.primes.len() || primes.iter().zip(&w.primes).any(|(f, &p)| f.p != p) {
        return false;
    }
    if !verify_winning_tile(h, d, primes, pf, dm, target) {
        return false;
    }
    let (t, l, j, sv) = (pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize);
    let (r, subs, f) = (w.r, w.r / SUB_R, primes[t]);
    if opening.strips.len() != subs || opening.paths.len() != subs || opening.strips[sv] != pf.b_strip {
        return false;
    }
    for (s, (strip, path)) in opening.strips.iter().zip(&opening.paths).enumerate() {
        if strip.len() != r * SUB_R || strip.iter().any(|&b| b as u32 >= f.p) {
            return false;
        }
        if !merkle_verify(&w.root, strip_leaf_hash(b'B', t, l, j, s, strip), b_leaf_index(w.k, w.n, r, t, l, j, s), path, primes.len() * d.strips_b_per_plane()) {
            return false;
        }
    }
    let mut block = vec![0u8; r * r];
    for (s, strip) in opening.strips.iter().enumerate() {
        for row in 0..r {
            block[row * r + s * SUB_R..row * r + (s + 1) * SUB_R].copy_from_slice(&strip[row * SUB_R..(row + 1) * SUB_R]);
        }
    }
    block_admissible(&block, r, &f)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pouw::{DigestMode, Header, Job, TranscriptMode};
    use crate::proof_freivalds::{prove_winning_tile, verify_winning_tile};
    use crate::vulkan_miner::{mine_plane_ptq1_cpu, prepare_plane};

    fn lcg(seed: u64, p: u32) -> impl FnMut() -> u8 {
        let mut s = seed;
        move || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) % p as u64) as u8
        }
    }

    #[test]
    fn refuses_repeated_effective_tiles() {
        let mut w = Ptq1Weight { k: TILE, n: 2 * TILE, blocks: vec![0; 2 * TILE * PTQ1_BLOCK_BYTES], q: vec![1; 2 * TILE] };
        assert!(Ptq1WeightTree::try_commit(&w).is_err());
        w.q[TILE] = 2;
        assert!(Ptq1WeightTree::try_commit(&w).is_ok());
    }

    #[test]
    fn rejects_ptq1_native_binding_matches_gpu_miner_and_rejects_tamper() {
        let d = Dims { m: 128, k: 256, n: 256, r: 128 };
        let primes = crate::primes18()[..2].to_vec();
        let mut s = 0xdead_beef_cafe_1234u64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s
        };
        let mut w_int = vec![0i8; d.k * d.n];
        for col in 0..d.n {
            for bl in 0..d.k / TILE {
                let q = ((next() >> 33) % 7 + 1) as i8;
                for e in 0..TILE {
                    let trit = ((next() >> 33) % 3) as i8 - 1;
                    w_int[(bl * TILE + e) * d.n + col] = trit * q;
                }
            }
        }
        let ptq = Ptq1Weight::from_int_weight(&w_int, d.k, d.n).unwrap();
        let ptree = Ptq1WeightTree::commit(&ptq);
        assert!(ptree.all_blocks_admissible(&primes));
        let a_planes: Vec<Vec<u8>> = primes.iter().map(|f| (0..d.m * d.k).map(|_| ((next() >> 33) % f.p as u64) as u8).collect()).collect();
        let b_planes: Vec<Vec<u8>> = primes.iter().map(|f| ptq.residue_plane(f)).collect();
        let job = Job::commit(d, primes.clone(), a_planes.clone(), b_planes);
        let h = Header { sigma: [0x42; 32], eta: 1, root: job.root() };
        let ops = prepare_plane(&a_planes[0], &h, 0, &d, &primes[0]);
        let (_, st) = mine_plane_ptq1_cpu(&ops, &ptq, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, u64::MAX, true);
        let (i, l, j, su, sv) = st.best_at;
        let pf = prove_winning_tile(&job, &h, 0, i as usize, l as usize, j as usize, su as usize, sv as usize);
        let open = ptree.open(&pf);
        assert!(verify_winning_tile_ptq1(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &ptree.record, &open));
        // #falsifier: flipping any byte in blocks or q rejects.
        let mut bad_blk = open.clone();
        bad_blk.blocks[0] ^= 1;
        assert!(!verify_winning_tile_ptq1(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &ptree.record, &bad_blk));
        let mut bad_q = open.clone();
        bad_q.q[0] = bad_q.q[0].wrapping_add(1);
        assert!(!verify_winning_tile_ptq1(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &ptree.record, &bad_q));
    }

    #[test]
    fn rejects_admissibility_rejects_zero_lowrank_diag_banded_shift_perm_and_hadamard() {
        let f = Prime::new(251);
        let r = 128usize;
        // 1. Zero block
        assert!(!block_admissible(&vec![0u8; r * r], r, &f));
        // 2. Diagonal block
        let diag: Vec<u8> = (0..r * r).map(|i| if i / r == i % r { 1 } else { 0 }).collect();
        assert!(!block_admissible(&diag, r, &f));
        // 3. Banded block (bandwidth 16)
        let banded: Vec<u8> = (0..r * r).map(|i| if (i / r).abs_diff(i % r) <= 16 { ((i % 7) + 1) as u8 } else { 0 }).collect();
        assert!(!block_admissible(&banded, r, &f));
        // 4. Low-rank shift I + u v^T (full rank 128, but off-diagonal 32x32 rank <= 1 < 24!)
        let shift: Vec<u8> = (0..r * r)
            .map(|idx| {
                let (row, col) = (idx / r, idx % r);
                let u = ((row * 13 + 5) % 250 + 1) as u32;
                let v = ((col * 17 + 3) % 250 + 1) as u32;
                ((u * v + u32::from(row == col)) % f.p) as u8
            })
            .collect();
        assert_eq!(rank_mod_p(&shift, r, &f), r);
        assert!(min_off_diag_sub_rank(&shift, r, &f) <= 1);
        assert!(!block_admissible(&shift, r, &f));
        // 5. Permutation matrix (both structured and pseudorandom permutations!)
        for seed in [1u64, 42, 9999] {
            let mut perm: Vec<usize> = (0..r).collect();
            let mut st = seed;
            for i in (1..r).rev() {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let j = ((st >> 33) as usize) % (i + 1);
                perm.swap(i, j);
            }
            let mut pmat = vec![0u8; r * r];
            for (row, &col) in perm.iter().enumerate() {
                pmat[row * r + col] = 1;
            }
            assert_eq!(rank_mod_p(&pmat, r, &f), r);
            assert!(min_off_diag_sub_rank(&pmat, r, &f) <= 10);
            assert!(!block_admissible(&pmat, r, &f));
        }
        // 6. Walsh-Hadamard H_128 (full rank 128, off-diag 32x32 rank 32, but Kronecker unfolding rank 1 < 12!)
        let mut h128 = vec![0u8; r * r];
        for row in 0..r {
            for col in 0..r {
                let parity = (row & col).count_ones() & 1;
                h128[row * r + col] = if parity == 0 { 1 } else { (f.p - 1) as u8 };
            }
        }
        assert_eq!(rank_mod_p(&h128, r, &f), r);
        assert_eq!(min_off_diag_sub_rank(&h128, r, &f), 32);
        assert_eq!(kronecker_unfold_rank(&h128, r, &f), 1);
        assert!(!block_admissible(&h128, r, &f));
        // Every distribution of 13 sparse changes leaves one half with at most six.
        for i in 0..13 { h128[(i / 4 * 32 + i % 4) * r + (i % 4 * 32 + i / 4)] = 0; }
        assert!(!block_admissible(&h128, r, &f));
        // 7. Random dense ternary block passes with wide margin.
        let mut rnd = lcg(0x777, 3);
        let dense: Vec<u8> = (0..r * r).map(|_| f.from_i64(rnd() as i64 - 1) as u8).collect();
        assert!(block_admissible(&dense, r, &f));
    }

    #[test]
    fn admissibility_gate_and_slack_pinned() {
        let (k, n, r) = (64usize, 64usize, 32usize);
        let d = Dims { m: 32, k, n, r };
        let primes = crate::primes18()[..1].to_vec();
        let mut rnd = lcg(0x1234, primes[0].p);
        let a = vec![(0..d.m * k).map(|_| rnd()).collect::<Vec<u8>>()];
        let base: Vec<u8> = (0..k * n).map(|_| rnd()).collect();
        for (deficit, want) in [(2usize, false), (1usize, true)] {
            let mut w = base.clone();
            for row in r - deficit..r {
                let src: Vec<u8> = w[..r].to_vec();
                w[row * n..row * n + r].copy_from_slice(&src);
            }
            assert_eq!(rank_mod_p(&weight_block(&w, n, r, 0, 0), r, &primes[0]), r - deficit);
            assert_eq!(rank_mod_p(&weight_block(&w, n, r, 0, 1), r, &primes[0]), r);
            let wtree = WeightTree::commit(k, n, r, &primes, std::slice::from_ref(&w));
            let job = Job::commit(d, primes.clone(), a.clone(), vec![w.clone()]);
            let h = Header { sigma: [3; 32], eta: 1, root: job.root() };
            for (bj, want_here) in [(0usize, want), (1usize, true)] {
                let pf = prove_winning_tile(&job, &h, 0, 0, 0, bj, 0, 1);
                assert!(verify_winning_tile(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX));
                let ok = verify_winning_tile_registered(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&pf));
                assert_eq!(ok, want_here, "deficit {deficit} block (0, {bj})");
            }
        }
    }

    #[test]
    fn opening_must_be_the_winning_block() {
        let d = Dims { m: 32, k: 64, n: 64, r: 32 };
        let primes = crate::primes18()[..1].to_vec();
        let mut rnd = lcg(0x99, primes[0].p);
        let a = vec![(0..d.m * d.k).map(|_| rnd()).collect::<Vec<u8>>()];
        let w = vec![(0..d.k * d.n).map(|_| rnd()).collect::<Vec<u8>>()];
        let wtree = WeightTree::commit(d.k, d.n, d.r, &primes, &w);
        let job = Job::commit(d, primes.clone(), a, w);
        let h = Header { sigma: [4; 32], eta: 1, root: job.root() };
        let pf = prove_winning_tile(&job, &h, 0, 0, 1, 1, 1, 0);
        let v = |o: &WeightOpening| verify_winning_tile_registered(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &wtree.record, o);
        let good = wtree.open(&pf);
        assert!(v(&good));
        let mut swapped = good.clone();
        swapped.strips.swap(0, 1);
        assert!(!v(&swapped));
        let other = wtree.open(&prove_winning_tile(&job, &h, 0, 0, 1, 0, 1, 0));
        assert!(!v(&other));
        let mut short = good.clone();
        short.strips.pop();
        short.paths.pop();
        assert!(!v(&short));
        let mut pf_bad = pf.clone();
        pf_bad.b_strip[0] = (pf_bad.b_strip[0] + 1) % primes[0].p as u8;
        assert!(!verify_winning_tile_registered(&h, &d, &primes, &pf_bad, DigestMode::TurboShake256, u64::MAX, &wtree.record, &good));
    }

    #[test]
    fn rank_mod_p_small_cases() {
        let f = Prime::new(251);
        let r = 16;
        let id: Vec<u8> = (0..r * r).map(|i| (i / r == i % r) as u8).collect();
        assert_eq!(rank_mod_p(&id, r, &f), r);
        assert_eq!(rank_mod_p(&vec![0u8; r * r], r, &f), 0);
        let outer: Vec<u8> = (0..r * r).map(|i| (((i / r + 1) * (i % r + 2)) % 251) as u8).collect();
        assert_eq!(rank_mod_p(&outer, r, &f), 1);
        let mut dup = id.clone();
        dup[r..2 * r].copy_from_slice(&id[..r].to_vec());
        assert_eq!(rank_mod_p(&dup, r, &f), r - 1);
        assert_eq!(rank_mod_p(&[1, 0, 0, 0, 1, 0, 0, 0, 251], 3, &f), 2);
    }
}

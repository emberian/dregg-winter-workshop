// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single-Plane Exact `LPN-PoUW`: fuses three-custodian LPN masking over Mersenne `M31 = 2^31 - 1`
//! (`crate::lpn_mask`) with K-slab `GL_128(GF(M31))` Useful PoUW Mining over native `PTQ1_0` ternary
//! weights (`crate::weight_binding`), in ONE single exact integer plane (`0` Garner CRT, `0` quotient
//! lift, `0` 3PC rounding, `0` Arora-Ge sample-cap cliff).
//!
//! ## Protocol Flow
//! 1. **Custodian Masking**: Keeps all 4 invariants of `crate::lpn_mask` verbatim — three custodians
//!    draw fresh `M_c = H_c L^T + S_c` (`C_c = H_c (L^T W) + S_c W`), mask additive shares of `X`,
//!    and send `x_c + M_c mod M31` carrying a strictly distinct monotone `call` digest.
//! 2. **Job Commitment**: Miner sums `X' = sum_c (x_c + M_c) mod M31` (padding `T` active rows to a
//!    multiple `M` of `SUB_R = 16`), commits `16 x 128` `A`-strips of `X'` (`u32` mod `M31`) into a
//!    Merkle tree `a_root`, and binds `root = H(a_root || w_root || dims)` against the registered
//!    plane-independent `PTQ1_0` weight root (`Ptq1WeightTree`).
//! 3. **Single-Plane Slab Mining**: Header `(sigma, eta, root)` expands low-rank `GL_128(GF(M31))`
//!    slab masks `(E_L, E_R, F_L, F_R)` with `E_{R,l}, F_{L,l} in GL_128(GF(M31))`. Per K-slab `l`,
//!    the miner evaluates `M_{i,l,j} = A'_{i,l} W_{l,j} + P_{i,l} F_{R,j} mod M31` (where
//!    `A' = X'_pad + E_L E_R`, `P_l = A'_l F_{L,l}`), extracts `16 x 16` `M31` sub-tile tickets
//!    (`TurboSHAKE256` consensus default or `NH + TurboSHAKE` fast mode), and accumulates `C'`.
//! 4. **Denoising & Proof**: Once a winning nonce is found, the miner denoises
//!    `C = C' - (A' - A) W - (sum_l P_l) F_R = C' - (A F_L) F_R - E_L (E_R B') mod M31` to recover
//!    `Y = X' W mod M31`, proves the winning sub-tile (`LpnWinningTileProof`), and opens the winning
//!    `128 x 128` `PTQ1_0` block (enforcing full rank >= 127, all 12 off-diagonal `32 x 32` ranks >= 24,
//!    and `16 x 16` Kronecker unfolding rank >= 12 over `GF(M31)`).
//! 5. **Pre-Decrypt Pair-Coheld Settlement**: Custodians run `LpnSettleKey::settle` across all three
//!    pair-coheld probe sets before Custodian 0 ever receives masked `Y + m_{12} mod M31` (`SettledLpn`),
//!    unmask into exact shares of `X W mod M31`, and lift via centered `reconstruct`.

use crate::limb_gemm::gemm_at_w;
use crate::lpn_mask::{red31, red31_i64, LpnReject, MaskedMsg, P31};
use crate::par::{par_chunks_mut, par_map};
use crate::pouw::{pack_nh_tail, DigestMode, Dims, Header, Kind, MineStats, TranscriptMode, NH_ROUNDS, SUB_R};
use crate::vulkan_ffi::{GpuBuffer, PipeId, VkCompute};
use crate::vulkan_miner::{ptq1_0_trit, Ptq1Weight, PTQ1_BLOCK_BYTES, TILE};
use crate::weight_binding::{
    off_diag_min_rank, ptq1_block_leaf_hash, Ptq1WeightOpening, Ptq1WeightTree, RegisteredPtq1Weight,
    KRON_UNFOLD_MIN_RANK, RANK_SLACK,
};
use crate::xof::{ds, keccak_p12, merkle_verify, ticket_value, Digest, Merkle, Ts, RATE};

pub const M31_U32: u32 = ((1u64 << 31) - 1) as u32;
pub const LPN_SUBTILE_BYTES: usize = SUB_R * SUB_R * 4; // 1024 bytes (256 u32s)
pub const LPN_TICKET_TAIL_LEN: usize = 10 + LPN_SUBTILE_BYTES; // 1034 bytes
pub const LPN_NH_MSG_WORDS: usize = SUB_R * SUB_R; // 256 u32 words
pub const LPN_NH_KEY_WORDS: usize = LPN_NH_MSG_WORDS + 4 * (NH_ROUNDS - 1); // 268 u32 words
const LPN_PREFIX_TAG: &[u8] = b"LPN-POUW-V1";

const BINDINGS: u32 = 8;
const PUSH_BYTES: usize = 48;

/// GLSL source of the single-plane `LPN-PoUW` compute kernel. The C++ worker compiles this same file, so both
/// miners run one kernel; build its SPIR-V with `-DTM={16,32,64}` (and `-DDPW_DOT4` for the int8 dot variant).
pub const LPN_POUW_COMP_SRC: &str = include_str!("../../../../dark-pouw/lpn_pouw.comp");

/// Supported row-tile heights for `dark-pouw/lpn_pouw.comp` (all `NT = 256` / 4 Wave64s).
/// Matrices with `M > 64` use multi-tile `TM = 64` dispatch rather than `TM = 128` (`NT = 512`),
/// avoiding the 8-Wave64 ACO VGPR spill cliff on RDNA3/3.5.
pub const LPN_TM_VARIANTS: [usize; 3] = [16, 32, 64];
pub const LPN_MAX_TM: usize = 64;
/// Upper bound on `64 x 128 x 128`-equivalent tile-slabs per `vkQueueSubmit` so large dispatches
/// split into bounded submissions (~150-300 ms on RDNA3.5) and never trigger GPU watchdog resets.
const LPN_MAX_TILE_SLABS_PER_SUBMIT: usize = 16_384;

const F_HASH: u32 = 1;
const F_RUNSUM: u32 = 2;
const F_Q: u32 = 4;
const F_NH: u32 = 8;
const F_WONLY: u32 = 16;

// ---------------------------------------------------------------------------------------------------------
// Mersenne M31 field arithmetic & GF(M31) linear algebra / admissibility
// ---------------------------------------------------------------------------------------------------------

#[inline(always)]
pub fn add31(a: u32, b: u32) -> u32 {
    let s = a as u64 + b as u64;
    if s >= P31 { (s - P31) as u32 } else { s as u32 }
}

#[inline(always)]
pub fn sub31(a: u32, b: u32) -> u32 {
    if a >= b { a - b } else { (a as u64 + P31 - b as u64) as u32 }
}

#[inline(always)]
pub fn mul31(a: u32, b: u32) -> u32 {
    red31(a as u64 * b as u64) as u32
}

#[inline]
pub fn pow31(mut base: u32, mut exp: u64) -> u32 {
    let mut acc = 1u32;
    while exp > 0 {
        if exp & 1 != 0 {
            acc = mul31(acc, base);
        }
        base = mul31(base, base);
        exp >>= 1;
    }
    acc
}

/// Multiplicative inverse in `GF(M31)^*` via Fermat's little theorem (`a^(M31 - 2) mod M31`).
#[inline]
pub fn inv31(a: u32) -> u32 {
    debug_assert!(a > 0 && a < M31_U32);
    pow31(a, P31 - 2)
}

/// Exact rank of an `r x r` matrix (row-major `u32` residues mod `M31`) over `GF(M31)`.
pub fn rank_m31(m: &[u32], r: usize) -> usize {
    debug_assert_eq!(m.len(), r * r);
    let mut a: Vec<u32> = m.iter().map(|&v| red31(v as u64) as u32).collect();
    let mut rank = 0usize;
    for col in 0..r {
        let Some(piv) = (rank..r).find(|&row| a[row * r + col] != 0) else { continue };
        if piv != rank {
            for k in col..r {
                a.swap(piv * r + k, rank * r + k);
            }
        }
        let inv = inv31(a[rank * r + col]);
        for row in (rank + 1)..r {
            let lead = a[row * r + col];
            if lead != 0 {
                let c = mul31(lead, inv);
                a[row * r + col] = 0;
                let piv_off = rank * r;
                let row_off = row * r;
                for k in (col + 1)..r {
                    let prod = mul31(c, a[piv_off + k]);
                    a[row_off + k] = sub31(a[row_off + k], prod);
                }
            }
        }
        rank += 1;
    }
    rank
}

/// Fast exact invertibility check (`rank == r`) over `GF(M31)` using upper-triangular elimination.
pub fn is_invertible_m31(m: &[u32], r: usize) -> bool {
    debug_assert_eq!(m.len(), r * r);
    let mut a: Vec<u32> = m.iter().map(|&v| red31(v as u64) as u32).collect();
    for col in 0..r {
        let Some(piv) = (col..r).find(|&row| a[row * r + col] != 0) else { return false };
        if piv != col {
            for k in col..r {
                a.swap(piv * r + k, col * r + k);
            }
        }
        let inv = inv31(a[col * r + col]);
        let piv_off = col * r;
        for row in (col + 1)..r {
            let lead = a[row * r + col];
            if lead != 0 {
                let c = mul31(lead, inv);
                let row_off = row * r;
                for k in (col + 1)..r {
                    let prod = mul31(c, a[piv_off + k]);
                    a[row_off + k] = sub31(a[row_off + k], prod);
                }
            }
        }
    }
    true
}

/// Decode a `128 x 128` `PTQ1_0` block (column-major 128 blocks of 28 B + 128 `i8` scales) into
/// row-major `u32` residues in `[0, M31)`.
pub fn decode_ptq1_block_m31(blocks: &[u8], q: &[i8]) -> Vec<u32> {
    assert_eq!(blocks.len(), TILE * PTQ1_BLOCK_BYTES);
    assert_eq!(q.len(), TILE);
    let mut out = vec![0u32; TILE * TILE];
    for col in 0..TILE {
        let blk = &blocks[col * PTQ1_BLOCK_BYTES..(col + 1) * PTQ1_BLOCK_BYTES];
        let sc = q[col] as i64;
        for row in 0..TILE {
            let v = ptq1_0_trit(blk, row) as i64 * sc;
            out[row * TILE + col] = red31_i64(v) as u32;
        }
    }
    out
}

/// Minimum rank over all 12 off-diagonal `(r/4) x (r/4)` sub-blocks of an `r x r` block over `GF(M31)`.
pub fn min_off_diag_sub_rank_m31(block: &[u32], r: usize) -> usize {
    assert!(r >= 16 && r % 4 == 0 && block.len() == r * r);
    let sub = r / 4;
    let mut sub_buf = vec![0u32; sub * sub];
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
            min_rk = min_rk.min(rank_m31(&sub_buf, sub));
        }
    }
    min_rk
}

/// Use the same full-unfolding and disjoint-support checks on the M31 plane.
fn kronecker_ranks_m31(block: &[u32], r: usize) -> (usize, usize) {
    assert!(r >= 16 && r % 4 == 0 && block.len() == r * r);
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/kron-projection/v1").absorb_u32(r as u32).absorb_u32(P31 as u32);
    for &v in block { h.absorb_u32(v); }
    let mut rng = h.reader();
    crate::weight_binding::unfolded_ranks(block, r, || rng.next_below(P31) as u32, |x| x, add31, mul31, |m| rank_m31(m, 16))
}

pub fn kronecker_unfold_rank_m31(block: &[u32], r: usize) -> usize {
    kronecker_ranks_m31(block, r).0
}

/// Structural admissibility predicate on an opened `r x r` weight block over `GF(M31)`:
/// full rank `>= r - RANK_SLACK` (`>= 127` at `r = 128`), all 12 off-diagonal `32 x 32` sub-blocks
/// `>= 24`, and `16 x 16` Kronecker unfolding rank `>= 12`.
pub fn block_admissible_m31(block: &[u32], r: usize) -> bool {
    if r < 16 || !r.is_multiple_of(4) || block.len() != r * r {
        return false;
    }
    if rank_m31(block, r) < r - RANK_SLACK {
        return false;
    }
    let off_min = off_diag_min_rank(r);
    let sub = r / 4;
    let mut sub_buf = vec![0u32; sub * sub];
    for a in 0..4 {
        for b in 0..4 {
            if a == b {
                continue;
            }
            for row in 0..sub {
                let src = (a * sub + row) * r + b * sub;
                sub_buf[row * sub..(row + 1) * sub].copy_from_slice(&block[src..src + sub]);
            }
            if rank_m31(&sub_buf, sub) < off_min {
                return false;
            }
        }
    }
    let (full, half) = kronecker_ranks_m31(block, r);
    full.min(half) >= KRON_UNFOLD_MIN_RANK
}

/// Registrar check over `GF(M31)`: returns true iff every `128 x 128` block of `w` is admissible over `GF(M31)`.
pub fn all_ptq1_blocks_admissible_m31(w: &Ptq1Weight) -> bool {
    let (kt, nt) = (w.kt(), w.n / TILE);
    par_map(kt * nt, |idx| {
        let (bl, bj) = (idx / nt, idx % nt);
        let mut blocks = Vec::with_capacity(TILE * PTQ1_BLOCK_BYTES);
        let mut q = Vec::with_capacity(TILE);
        for c in 0..TILE {
            let col = bj * TILE + c;
            let bidx = col * kt + bl;
            let off = bidx * PTQ1_BLOCK_BYTES;
            blocks.extend_from_slice(&w.blocks[off..off + PTQ1_BLOCK_BYTES]);
            q.push(w.q[bidx]);
        }
        block_admissible_m31(&decode_ptq1_block_m31(&blocks, &q), TILE)
    })
    .into_iter()
    .all(|ok| ok)
}

// ---------------------------------------------------------------------------------------------------------
// Fast SIMD GF(M31) matrix multiplication on CPU
// ---------------------------------------------------------------------------------------------------------

/// Fast exact `A * B mod M31` (`rows x inner` times `inner x cols`, both `u32` in `[0, M31)`).
/// Splits `A = A_lo + 2^16 A_hi` into `2 * rows` 16-bit transposed rows and runs SIMD `gemm_at_w`
/// (`inner * 2^16 * 2^31 < 2^63` for all `inner < 32768`).
pub fn matmul_m31(a: &[u32], rows: usize, b: &[u32], inner: usize, cols: usize) -> Vec<u32> {
    assert_eq!(a.len(), rows * inner);
    assert_eq!(b.len(), inner * cols);
    if rows == 0 || cols == 0 {
        return Vec::new();
    }
    assert!(inner < (1 << 15), "inner dimension {inner} exceeds 16-bit limb headroom");
    let rows2 = 2 * rows;
    let mut at = vec![0i32; inner * rows2];
    for i in 0..rows {
        for kk in 0..inner {
            let v = a[i * inner + kk];
            at[kk * rows2 + i] = (v & 0xffff) as i32;
            at[kk * rows2 + rows + i] = (v >> 16) as i32;
        }
    }
    let b_i32: Vec<i32> = b.iter().map(|&v| v as i32).collect();
    let c: Vec<i64> = gemm_at_w(&at, rows2, inner, &b_i32, cols);
    let mut out = vec![0u32; rows * cols];
    par_chunks_mut(&mut out, cols, |i, row| {
        for (j, dst) in row.iter_mut().enumerate() {
            let lo = red31(c[i * cols + j] as u64);
            let hi = red31(c[(rows + i) * cols + j] as u64);
            let s = lo + red31(hi << 16);
            *dst = if s >= P31 { (s - P31) as u32 } else { s as u32 };
        }
    });
    out
}

/// Fast exact `A * W mod M31` for `A in [0, M31)^{rows x inner}` and signed `W in [-127, 127]^{inner x cols}`:
/// single-pass SIMD `i32 x i8 -> i64` GEMM (`inner * 2^31 * 127 < 2^63` for `inner < 2^25`).
pub fn matmul_m31_i8(a: &[u32], rows: usize, w: &[i8], inner: usize, cols: usize) -> Vec<u32> {
    assert_eq!(a.len(), rows * inner);
    assert_eq!(w.len(), inner * cols);
    if rows == 0 || cols == 0 {
        return Vec::new();
    }
    assert!((inner as u128) * (P31 as u128) * 127 < 1u128 << 63);
    let mut at = vec![0i32; inner * rows];
    for i in 0..rows {
        for kk in 0..inner {
            at[kk * rows + i] = a[i * inner + kk] as i32;
        }
    }
    let c: Vec<i64> = gemm_at_w(&at, rows, inner, w, cols);
    c.into_iter().map(|v| red31_i64(v) as u32).collect()
}

// ---------------------------------------------------------------------------------------------------------
// Commitment (A-strips of X' over M31 bound to RegisteredPtq1Weight)
// ---------------------------------------------------------------------------------------------------------

pub fn extract_lpn_a_strip(a: &[u32], cols: usize, bi: usize, bl: usize, su: usize, r: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(SUB_R * r);
    let r0 = bi * r + su * SUB_R;
    for row in 0..SUB_R {
        let off = (r0 + row) * cols + bl * r;
        out.extend_from_slice(&a[off..off + r]);
    }
    out
}

pub fn lpn_a_strip_leaf_hash(bi: usize, bl: usize, su: usize, strip: &[u32]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"LA").absorb(&[su as u8]).absorb_u32(bi as u32).absorb_u32(bl as u32);
    let mut buf = Vec::with_capacity(strip.len() * 4);
    for &v in strip {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    h.absorb(&buf);
    h.digest()
}

/// Binds the `A`-strip Merkle root of `X'_pad`, the registered `PTQ1_0` weight root, and job dimensions
/// into a single `Header::root` before any challenge noise `(E_L, E_R, F_L, F_R)` is derived.
pub fn lpn_job_root(a_root: &Digest, w_root: &Digest, d: &Dims) -> Digest {
    let mut h = Ts::new(ds::NODE);
    h.absorb(b"lpn-pouw/job-root/v1")
        .absorb(a_root)
        .absorb(w_root)
        .absorb_u32(d.m as u32)
        .absorb_u32(d.k as u32)
        .absorb_u32(d.n as u32)
        .absorb_u32(d.r as u32);
    h.digest()
}

/// Committed single-plane `LPN-PoUW` job: `16 x 128` `M31` `A`-strips bound to a registered `PTQ1_0` weight.
pub struct LpnJob {
    pub dims: Dims,
    pub t_tok: usize,
    /// Row-major `M x K` (`M = ceil(t_tok / 16) * 16`), rows `0..t_tok` = `X'`, rows `t_tok..M` = 0.
    pub a_pad: Vec<u32>,
    pub a_tree: Merkle,
    pub w_root: Digest,
    pub root: Digest,
}

impl LpnJob {
    /// Sum the three custodian `MaskedMsg`s modulo `M31`, pad to a multiple of `SUB_R = 16`, and commit.
    pub fn commit_from_msgs(msgs: [&MaskedMsg; 3], t_tok: usize, w_record: &RegisteredPtq1Weight) -> Result<Self, LpnReject> {
        if msgs.iter().enumerate().any(|(c, m)| m.party != c) {
            return Err(LpnReject::Parties);
        }
        if msgs.iter().any(|m| m.call != msgs[0].call) {
            return Err(LpnReject::Call);
        }
        let k = w_record.k;
        if t_tok == 0 || msgs.iter().any(|m| m.data.len() != t_tok * k) {
            return Err(LpnReject::Shape);
        }
        if msgs.iter().any(|m| m.data.iter().any(|&v| v as u64 >= P31)) {
            return Err(LpnReject::Range);
        }
        let m = t_tok.div_ceil(SUB_R) * SUB_R;
        let d = Dims { m, k, n: w_record.n, r: TILE };
        let mut a_pad = vec![0u32; m * k];
        for idx in 0..t_tok * k {
            a_pad[idx] = add31(add31(msgs[0].data[idx], msgs[1].data[idx]), msgs[2].data[idx]);
        }
        Ok(Self::commit_raw(a_pad, t_tok, d, w_record.root))
    }

    /// Commit an already-padded `M x K` `M31` activation matrix against `w_root`.
    pub fn commit_raw(a_pad: Vec<u32>, t_tok: usize, dims: Dims, w_root: Digest) -> Self {
        dims.check();
        assert_eq!(dims.r, TILE);
        assert_eq!(a_pad.len(), dims.m * dims.k);
        assert!(t_tok <= dims.m);
        let subs = dims.r / SUB_R;
        let kt = dims.k / dims.r;
        let leaves = par_map(dims.strips_a_per_plane(), |idx| {
            let (bi, rest) = (idx / (subs * kt), idx % (subs * kt));
            let s_i = dims.strips_in_tile(bi);
            let (bl, su) = (rest / s_i, rest % s_i);
            lpn_a_strip_leaf_hash(bi, bl, su, &extract_lpn_a_strip(&a_pad, dims.k, bi, bl, su, dims.r))
        });
        let a_tree = Merkle::build(leaves);
        let root = lpn_job_root(&a_tree.root(), &w_root, &dims);
        Self { dims, t_tok, a_pad, a_tree, w_root, root }
    }

    pub fn root(&self) -> Digest {
        self.root
    }

    pub fn a_root(&self) -> Digest {
        self.a_tree.root()
    }
}

// ---------------------------------------------------------------------------------------------------------
// Header midstate, NH key, and tickets (bit-exact with dark-pouw/lpn_pouw.comp)
// ---------------------------------------------------------------------------------------------------------

#[inline]
pub fn lpn_rate_prefix(h: &Header) -> [u8; RATE] {
    let mut b = [0u8; RATE];
    b[..32].copy_from_slice(&h.sigma);
    b[32..40].copy_from_slice(&h.eta.to_le_bytes());
    b[40..72].copy_from_slice(&h.root);
    b[72..72 + LPN_PREFIX_TAG.len()].copy_from_slice(LPN_PREFIX_TAG);
    b
}

pub fn lpn_header_midstate(h: &Header) -> [u64; 25] {
    let pre = lpn_rate_prefix(h);
    let mut st = [0u64; 25];
    for (word, c) in st.iter_mut().zip(pre.chunks_exact(8)) {
        *word = u64::from_le_bytes(c.try_into().unwrap());
    }
    keccak_p12(&mut st);
    st
}

pub fn lpn_nh_key(h: &Header) -> [u32; LPN_NH_KEY_WORDS] {
    let mut x = Ts::new(ds::TICKET_NH);
    x.absorb(b"dpw/lpn-nh-key/v1").absorb(&h.sigma).absorb_u64(h.eta).absorb(&h.root);
    let mut st = x.reader();
    std::array::from_fn(|_| u32::from_le_bytes(std::array::from_fn(|_| st.next_byte())))
}

#[inline]
pub fn lpn_nh_digest(key: &[u32; LPN_NH_KEY_WORDS], sub: &[u32; 256]) -> [u64; NH_ROUNDS] {
    std::array::from_fn(|r| {
        let k = &key[4 * r..4 * r + LPN_NH_MSG_WORDS];
        let mut acc = 0u64;
        for i in 0..LPN_NH_MSG_WORDS / 2 {
            let x = sub[2 * i].wrapping_add(k[2 * i]) as u64;
            let y = sub[2 * i + 1].wrapping_add(k[2 * i + 1]) as u64;
            acc = acc.wrapping_add(x * y);
        }
        acc
    })
}

#[inline]
fn lpn_meta(i: usize, l: usize, j: usize, su: usize, sv: usize) -> [u8; 10] {
    let mut out = [0u8; 10];
    out[0..2].copy_from_slice(&0u16.to_le_bytes()); // single plane t = 0
    out[2..4].copy_from_slice(&(i as u16).to_le_bytes());
    out[4..6].copy_from_slice(&(l as u16).to_le_bytes());
    out[6..8].copy_from_slice(&(j as u16).to_le_bytes());
    out[8] = su as u8;
    out[9] = sv as u8;
    out
}

/// Ticket from precomputed header midstate and NH key (bit-exact with `dark-pouw/lpn_pouw.comp`).
#[allow(clippy::too_many_arguments)]
pub fn lpn_ticket_from_midstate(
    mid: &[u64; 25], nh_key: &[u32; LPN_NH_KEY_WORDS], dm: DigestMode,
    i: usize, l: usize, j: usize, su: usize, sv: usize, sub: &[u32; 256],
) -> u64 {
    let meta = lpn_meta(i, l, j, su, sv);
    let mut a = *mid;
    match dm {
        DigestMode::TurboShake256 => {
            // 1034 bytes = 7 * 136 + 82 bytes -> 8 Keccak-p12 permutations.
            let mut tail = [0u8; 8 * RATE];
            tail[..10].copy_from_slice(&meta);
            for (k, &v) in sub.iter().enumerate() {
                tail[10 + 4 * k..10 + 4 * k + 4].copy_from_slice(&v.to_le_bytes());
            }
            tail[LPN_TICKET_TAIL_LEN] = ds::TICKET;
            tail[8 * RATE - 1] ^= 0x80;
            for blk in tail.chunks_exact(RATE) {
                for (word, c) in a.iter_mut().zip(blk.chunks_exact(8)) {
                    *word ^= u64::from_le_bytes(c.try_into().unwrap());
                }
                keccak_p12(&mut a);
            }
            a[0]
        }
        DigestMode::NhUniversalTurboShake => {
            let nh = lpn_nh_digest(nh_key, sub);
            let packed = pack_nh_tail(&meta, &nh);
            let mut tail = [0u8; RATE];
            tail[..packed.len()].copy_from_slice(&packed);
            tail[packed.len()] = ds::TICKET_NH;
            tail[RATE - 1] ^= 0x80;
            for (word, c) in a.iter_mut().zip(tail.chunks_exact(8)) {
                *word ^= u64::from_le_bytes(c.try_into().unwrap());
            }
            keccak_p12(&mut a);
            a[0]
        }
        DigestMode::ArxFold => panic!("LPN-PoUW supports TurboShake256 and NhUniversalTurboShake"),
    }
}

/// Standalone ticket evaluation for a `16 x 16` `M31` sub-tile.
#[allow(clippy::too_many_arguments)]
pub fn lpn_single_ticket(
    h: &Header, i: usize, l: usize, j: usize, su: usize, sv: usize, sub: &[u32; 256], dm: DigestMode,
) -> u64 {
    let pre = lpn_rate_prefix(h);
    let meta = lpn_meta(i, l, j, su, sv);
    match dm {
        DigestMode::TurboShake256 => {
            let mut x = Ts::new(ds::TICKET);
            x.absorb(&pre).absorb(&meta);
            let mut raw = [0u8; LPN_SUBTILE_BYTES];
            for (k, &v) in sub.iter().enumerate() {
                raw[4 * k..4 * k + 4].copy_from_slice(&v.to_le_bytes());
            }
            x.absorb(&raw);
            ticket_value(&x.digest())
        }
        DigestMode::NhUniversalTurboShake => {
            let nh = lpn_nh_digest(&lpn_nh_key(h), sub);
            let mut x = Ts::new(ds::TICKET_NH);
            x.absorb(&pre).absorb(&pack_nh_tail(&meta, &nh));
            ticket_value(&x.digest())
        }
        DigestMode::ArxFold => panic!("LPN-PoUW supports TurboShake256 and NhUniversalTurboShake"),
    }
}

// ---------------------------------------------------------------------------------------------------------
// Header-derived GL_r(GF(M31)) low-rank noise expansion
// ---------------------------------------------------------------------------------------------------------

/// Seekable `r x r` noise block over `GF(M31)`; rejection-samples `ER` and `FL` in `GL_r(GF(M31))`
/// for exact marginal tile uniformity (`LpnPouw.lean::m31_slab_bijection_left`).
pub fn lpn_noise_block(h: &Header, kind: Kind, idx: usize, r: usize) -> Vec<u32> {
    let need_unit = matches!(kind, Kind::ER | Kind::FL);
    for attempt in 0u32.. {
        let mut x = Ts::new(ds::NOISE);
        x.absorb(b"lpn-pouw/noise/v1")
            .absorb(&h.sigma)
            .absorb_u64(h.eta)
            .absorb(&h.root)
            .absorb(&[kind as u8])
            .absorb_u32(idx as u32)
            .absorb_u32(attempt);
        let mut st = x.reader();
        let blk: Vec<u32> = (0..r * r).map(|_| st.next_below(P31) as u32).collect();
        if !need_unit || is_invertible_m31(&blk, r) {
            return blk;
        }
    }
    unreachable!()
}

pub struct LpnNoise {
    pub el: Vec<u32>,
    pub er: Vec<u32>,
    pub fl: Vec<u32>,
    pub fr: Vec<u32>,
}

pub fn sample_lpn_noise(h: &Header, d: &Dims) -> LpnNoise {
    let r = d.r;
    let vstack = |rows: usize, kind: Kind| {
        let mut v = par_map(rows.div_ceil(r), |i| lpn_noise_block(h, kind, i, r)).concat();
        v.truncate(rows * r);
        v
    };
    let hcat = |cols: usize, kind: Kind| {
        let blks = par_map(cols / r, |i| lpn_noise_block(h, kind, i, r));
        let mut out = vec![0u32; r * cols];
        for (bi, b) in blks.iter().enumerate() {
            for row in 0..r {
                out[row * cols + bi * r..row * cols + bi * r + r].copy_from_slice(&b[row * r..(row + 1) * r]);
            }
        }
        out
    };
    LpnNoise {
        el: vstack(d.m, Kind::EL),
        er: hcat(d.k, Kind::ER),
        fl: vstack(d.k, Kind::FL),
        fr: hcat(d.n, Kind::FR),
    }
}

/// Everything the single-plane `LPN-PoUW` kernel reads besides the `PTQ1_0` weight.
pub struct LpnPlaneOperands {
    /// `A' = A_pad + E_L E_R mod M31` (`M x K`, `u32` in `[0, M31)`).
    pub a1: Vec<u32>,
    /// `P = [A'_l F_{L,l}]_l mod M31` (`M x K`, `u32` in `[0, M31)`).
    pub pl: Vec<u32>,
    /// `F_R` (`128 x N`, `u32` in `[0, M31)`).
    pub fr: Vec<u32>,
    pub mid: [u64; 25],
    pub nh_key: [u32; LPN_NH_KEY_WORDS],
}

pub fn prepare_lpn_plane(a_pad: &[u32], h: &Header, d: &Dims) -> LpnPlaneOperands {
    prepare_lpn_plane_opt(Some(a_pad), h, d)
}

/// Same as [`prepare_lpn_plane`] for the legal `A = 0` zero-activation adversary on a registered weight.
pub fn prepare_lpn_plane_zero_a(h: &Header, d: &Dims) -> LpnPlaneOperands {
    prepare_lpn_plane_opt(None, h, d)
}

fn prepare_lpn_plane_opt(a_pad: Option<&[u32]>, h: &Header, d: &Dims) -> LpnPlaneOperands {
    d.check();
    assert_eq!(d.r, TILE);
    if let Some(a) = a_pad {
        assert_eq!(a.len(), d.m * d.k);
    }
    let nz = sample_lpn_noise(h, d);
    let mut a1 = matmul_m31(&nz.el, d.m, &nz.er, d.r, d.k);
    if let Some(a) = a_pad {
        for (dst, &av) in a1.iter_mut().zip(a) {
            *dst = add31(*dst, av);
        }
    }
    let kt = d.k / d.r;
    let slabs = par_map(kt, |l| {
        let mut slab = vec![0u32; d.m * d.r];
        for u in 0..d.m {
            slab[u * d.r..(u + 1) * d.r].copy_from_slice(&a1[u * d.k + l * d.r..u * d.k + (l + 1) * d.r]);
        }
        matmul_m31(&slab, d.m, &nz.fl[l * d.r * d.r..(l + 1) * d.r * d.r], d.r, d.r)
    });
    let mut pl = vec![0u32; d.m * d.k];
    for (l, s) in slabs.iter().enumerate() {
        for u in 0..d.m {
            pl[u * d.k + l * d.r..u * d.k + (l + 1) * d.r].copy_from_slice(&s[u * d.r..(u + 1) * d.r]);
        }
    }
    LpnPlaneOperands {
        a1,
        pl,
        fr: nz.fr,
        mid: lpn_header_midstate(h),
        nh_key: lpn_nh_key(h),
    }
}

// ---------------------------------------------------------------------------------------------------------
// Fast SIMD CPU Miner & Exact Associative Denoising
// ---------------------------------------------------------------------------------------------------------

#[inline]
fn record_stat(st: &mut MineStats, z: u64, target: u64, at: (u16, u16, u16, u8, u8)) {
    st.subtiles += 1;
    if z < target {
        st.winners += 1;
    }
    if z < st.best {
        st.best = z;
        st.best_at = at;
    }
}

/// Fast SIMD CPU `LPN-PoUW` miner, bit-exact with `dark-pouw/lpn_pouw.comp`.
/// Uses `limb_gemm::gemm_at_w` (AVX2 / ARM ASIMD) per `(i, j)` tile across all K-slabs `l`.
#[allow(clippy::too_many_arguments)]
pub fn mine_lpn_cpu(
    ops: &LpnPlaneOperands, w: &Ptq1Weight, d: &Dims, tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
) -> (Vec<u32>, MineStats) {
    d.check();
    assert_eq!((w.k, w.n, d.r), (d.k, d.n, TILE));
    let (r, mt, kt, nt) = (TILE, d.row_tiles(), d.k / TILE, d.n / TILE);

    let tiles = par_map(mt * nt, |ij| {
        let (i, j) = (ij / nt, ij % nt);
        let rows = d.rows_in_tile(i);
        let n_su = d.strips_in_tile(i);
        let mut csum = vec![0u32; rows * r];
        let mut tile_vals = vec![0u32; rows * r];
        let mut st = MineStats { best: u64::MAX, ..Default::default() };

        // Extract `F_{R,j}` (`128 x 128` i32) once per column tile `j`.
        let mut fr_j = vec![0i32; r * r];
        for dd in 0..r {
            for v in 0..r {
                fr_j[dd * r + v] = ops.fr[dd * d.n + j * r + v] as i32;
            }
        }
        let mut w_lj = vec![0i8; r * r];
        let mut a_t = vec![0i32; r * rows];
        let mut p_t = vec![0i32; r * (2 * rows)];

        for l in 0..kt {
            // Decode `W_{l,j}` (`128 x 128` i8) from PTQ1_0 blocks.
            for v in 0..r {
                let col = j * r + v;
                let bidx = col * kt + l;
                let off = bidx * PTQ1_BLOCK_BYTES;
                let blk = &w.blocks[off..off + PTQ1_BLOCK_BYTES];
                let q = w.q[bidx];
                for dd in 0..r {
                    w_lj[dd * r + v] = ptq1_0_trit(blk, dd) * q;
                }
            }
            // Transpose `A'_{i,l}` (`rows x 128` -> `128 x rows`) and 16-bit split `P_{i,l}` (`128 x 2*rows`).
            for u in 0..rows {
                let off = (i * r + u) * d.k + l * r;
                for dd in 0..r {
                    a_t[dd * rows + u] = ops.a1[off + dd] as i32;
                    let pv = ops.pl[off + dd];
                    p_t[dd * (2 * rows) + u] = (pv & 0xffff) as i32;
                    p_t[dd * (2 * rows) + rows + u] = (pv >> 16) as i32;
                }
            }
            let mw: Vec<i64> = gemm_at_w(&a_t, rows, r, &w_lj, r);
            let mp: Vec<i64> = gemm_at_w(&p_t, 2 * rows, r, &fr_j, r);

            for u in 0..rows {
                for v in 0..r {
                    let idx = u * r + v;
                    let w_term = red31_i64(mw[idx]) as u32;
                    let plo = red31(mp[idx] as u64);
                    let phi = red31(mp[(rows + u) * r + v] as u64);
                    let p_term = add31(plo as u32, red31(phi << 16) as u32);
                    let m_val = add31(w_term, p_term);
                    let s_val = add31(csum[idx], m_val);
                    csum[idx] = s_val;
                    tile_vals[idx] = match tm {
                        TranscriptMode::ProductTile => m_val,
                        TranscriptMode::RunningSum => s_val,
                    };
                }
            }

            if do_hash {
                for s in 0..(8 * n_su) {
                    let (su, sv) = (s / 8, s % 8);
                    let mut sub = [0u32; 256];
                    for row in 0..SUB_R {
                        let off = (su * SUB_R + row) * r + sv * SUB_R;
                        sub[row * SUB_R..(row + 1) * SUB_R].copy_from_slice(&tile_vals[off..off + SUB_R]);
                    }
                    let z = lpn_ticket_from_midstate(&ops.mid, &ops.nh_key, dm, i, l, j, su, sv, &sub);
                    record_stat(&mut st, z, target, (i as u16, l as u16, j as u16, su as u8, sv as u8));
                }
            }
        }
        (csum, st)
    });

    let mut c_out = vec![0u32; d.m * d.n];
    let mut total = MineStats { best: u64::MAX, ..Default::default() };
    for (ij, (ct, st)) in tiles.into_iter().enumerate() {
        let (i, j) = (ij / nt, ij % nt);
        let rows = d.rows_in_tile(i);
        for row in 0..rows {
            c_out[(i * r + row) * d.n + j * r..(i * r + row) * d.n + (j + 1) * r]
                .copy_from_slice(&ct[row * r..(row + 1) * r]);
        }
        total = total.merge(st);
    }
    (c_out, total)
}

/// Short-row exact associative denoising `C = C' - (A' - A) W - (sum_l P_l) F_R mod M31` on `n_out` rows.
pub fn denoise_lpn_short_cpu(
    a_pad: &[u32], ops: &LpnPlaneOperands, w_i8: &[i8], d: &Dims, c_prime: &[u32], n_out: usize,
) -> Vec<u32> {
    assert!(n_out <= d.m && c_prime.len() >= n_out * d.n && w_i8.len() == d.k * d.n);
    if n_out == 0 {
        return Vec::new();
    }
    let kt = d.k / TILE;
    let mut d_mat = vec![0u32; n_out * d.k];
    for idx in 0..n_out * d.k {
        d_mat[idx] = sub31(ops.a1[idx], a_pad[idx]);
    }
    let dw = matmul_m31_i8(&d_mat, n_out, w_i8, d.k, d.n);
    let mut s_mat = vec![0u32; n_out * TILE];
    for u in 0..n_out {
        for l in 0..kt {
            let off = u * d.k + l * TILE;
            for c in 0..TILE {
                s_mat[u * TILE + c] = add31(s_mat[u * TILE + c], ops.pl[off + c]);
            }
        }
    }
    let sfr = matmul_m31(&s_mat, n_out, &ops.fr, TILE, d.n);
    (0..n_out * d.n)
        .map(|idx| sub31(sub31(c_prime[idx], dw[idx]), sfr[idx]))
        .collect()
}

/// Rank-`2r` skinny associative denoising `C = C' - (A F_L) F_R - E_L (E_R B') mod M31` on `n_out` rows,
/// where `E_R B' = E_R W + (E_R F_L) F_R mod M31` without forming dense `B'`.
pub fn denoise_lpn_skinny_cpu(
    a_pad: &[u32], h: &Header, w_i8: &[i8], d: &Dims, c_prime: &[u32], n_out: usize,
) -> Vec<u32> {
    assert!(n_out <= d.m && c_prime.len() >= n_out * d.n && w_i8.len() == d.k * d.n);
    if n_out == 0 {
        return Vec::new();
    }
    let nz = sample_lpn_noise(h, d);
    // (A F_L) on active rows (`n_out x K` * `K x r` = `n_out x r`).
    let afl = matmul_m31(&a_pad[..n_out * d.k], n_out, &nz.fl, d.k, d.r);
    // E_R W (`r x K` * `K x N` = `r x N`).
    let erw = matmul_m31_i8(&nz.er, d.r, w_i8, d.k, d.n);
    // (E_R F_L) (`r x K` * `K x r` = `r x r`).
    let erfl = matmul_m31(&nz.er, d.r, &nz.fl, d.k, d.r);
    let erfl_fr = matmul_m31(&erfl, d.r, &nz.fr, d.r, d.n);
    let mut erb = vec![0u32; d.r * d.n];
    for idx in 0..d.r * d.n {
        erb[idx] = add31(erw[idx], erfl_fr[idx]);
    }
    // (A F_L) F_R + E_L (E_R B') on active rows.
    let term1 = matmul_m31(&afl, n_out, &nz.fr, d.r, d.n);
    let term2 = matmul_m31(&nz.el[..n_out * d.r], n_out, &erb, d.r, d.n);
    (0..n_out * d.n)
        .map(|idx| sub31(sub31(c_prime[idx], term1[idx]), term2[idx]))
        .collect()
}

// ---------------------------------------------------------------------------------------------------------
// Winning sub-tile opening & verification over GF(M31) + PTQ1_0 admissibility
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LpnWinningTileProof {
    pub i: u16,
    pub l: u16,
    pub j: u16,
    pub su: u8,
    pub sv: u8,
    pub a_root: Digest,
    pub m_sub: [u32; 256],
    pub a_strip: Vec<u32>,
    pub a_path: Vec<Digest>,
    pub w_opening: Ptq1WeightOpening,
}

impl LpnWinningTileProof {
    /// Approximate serialized size in bytes (header + m_sub + a_strip + a_path + PTQ1_0 block + w_path).
    pub fn wire_bytes(&self) -> usize {
        8 + 32
            + self.m_sub.len() * 4
            + self.a_strip.len() * 4
            + self.a_path.len() * 32
            + self.w_opening.blocks.len()
            + self.w_opening.q.len()
            + self.w_opening.path.len() * 32
    }
}

fn lpn_noise_el_subrows(h: &Header, i: usize, su: usize, r: usize) -> Vec<u32> {
    let mut x = Ts::new(ds::NOISE);
    x.absorb(b"lpn-pouw/noise/v1")
        .absorb(&h.sigma)
        .absorb_u64(h.eta)
        .absorb(&h.root)
        .absorb(&[Kind::EL as u8])
        .absorb_u32(i as u32)
        .absorb_u32(0);
    let mut st = x.reader();
    for _ in 0..(su * SUB_R * r) {
        let _ = st.next_below(P31);
    }
    (0..SUB_R * r).map(|_| st.next_below(P31) as u32).collect()
}

fn lpn_noise_fr_subcols(h: &Header, j: usize, sv: usize, r: usize) -> Vec<u32> {
    let mut x = Ts::new(ds::NOISE);
    x.absorb(b"lpn-pouw/noise/v1")
        .absorb(&h.sigma)
        .absorb_u64(h.eta)
        .absorb(&h.root)
        .absorb(&[Kind::FR as u8])
        .absorb_u32(j as u32)
        .absorb_u32(0);
    let mut st = x.reader();
    let mut out = vec![0u32; r * SUB_R];
    let c0 = sv * SUB_R;
    for row in 0..r {
        for _ in 0..c0 {
            let _ = st.next_below(P31);
        }
        for v in 0..SUB_R {
            out[row * SUB_R + v] = st.next_below(P31) as u32;
        }
        for _ in (c0 + SUB_R)..r {
            let _ = st.next_below(P31);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn lpn_noised_subtile_m31(
    h: &Header, i: usize, l: usize, j: usize, su: usize, sv: usize, r: usize,
    a_strip: &[u32], w_strip: &[u32],
) -> [u32; 256] {
    let el_sub = lpn_noise_el_subrows(h, i, su, r);
    let er_blk = lpn_noise_block(h, Kind::ER, l, r);
    let fl_blk = lpn_noise_block(h, Kind::FL, l, r);
    let fr_sub = lpn_noise_fr_subcols(h, j, sv, r);

    let mut tilde_a = vec![0u32; SUB_R * r];
    for u in 0..SUB_R {
        let el_row = &el_sub[u * r..(u + 1) * r];
        for k in 0..r {
            let mut acc = a_strip[u * r + k] as u128;
            for z in 0..r {
                acc += el_row[z] as u128 * er_blk[z * r + k] as u128;
            }
            tilde_a[u * r + k] = (acc % P31 as u128) as u32;
        }
    }
    let mut tilde_b = vec![0u32; r * SUB_R];
    for k in 0..r {
        let fl_row = &fl_blk[k * r..(k + 1) * r];
        for v in 0..SUB_R {
            let mut acc = w_strip[k * SUB_R + v] as u128;
            for z in 0..r {
                acc += fl_row[z] as u128 * fr_sub[z * SUB_R + v] as u128;
            }
            tilde_b[k * SUB_R + v] = (acc % P31 as u128) as u32;
        }
    }
    let mut out = [0u32; 256];
    for u in 0..SUB_R {
        for v in 0..SUB_R {
            let mut acc = 0u128;
            for k in 0..r {
                acc += tilde_a[u * r + k] as u128 * tilde_b[k * SUB_R + v] as u128;
            }
            out[u * SUB_R + v] = (acc % P31 as u128) as u32;
        }
    }
    out
}

/// Open a winning `16 x 16` `M31` sub-tile against `job` and the registered `Ptq1WeightTree`.
#[allow(clippy::too_many_arguments)]
pub fn prove_lpn_winning_tile(
    job: &LpnJob, wtree: &Ptq1WeightTree, h: &Header,
    i: usize, l: usize, j: usize, su: usize, sv: usize,
) -> LpnWinningTileProof {
    let d = &job.dims;
    assert_eq!(d.r, TILE);
    assert_eq!(job.w_root, wtree.record.root);
    let a_strip = extract_lpn_a_strip(&job.a_pad, d.k, i, l, su, TILE);
    // Open the PTQ1_0 block `(l, j)` via a synthetic WinningTileProof coordinate lookup.
    let dummy_pf = crate::proof_freivalds::WinningTileProof {
        t: 0, i: i as u16, l: l as u16, j: j as u16, su: su as u8, sv: sv as u8,
        m_sub: [0u8; 256], a_strip: Vec::new(), b_strip: Vec::new(), a_path: Vec::new(), b_path: Vec::new(),
    };
    let w_opening = wtree.open(&dummy_pf);
    let w_block = decode_ptq1_block_m31(&w_opening.blocks, &w_opening.q);
    let mut w_strip = vec![0u32; TILE * SUB_R];
    for row in 0..TILE {
        let off = row * TILE + sv * SUB_R;
        w_strip[row * SUB_R..(row + 1) * SUB_R].copy_from_slice(&w_block[off..off + SUB_R]);
    }
    let m_sub = lpn_noised_subtile_m31(h, i, l, j, su, sv, TILE, &a_strip, &w_strip);
    let a_path = job.a_tree.path(d.a_strip_index(i, l, su));
    LpnWinningTileProof {
        i: i as u16,
        l: l as u16,
        j: j as u16,
        su: su as u8,
        sv: sv as u8,
        a_root: job.a_root(),
        m_sub,
        a_strip,
        a_path,
        w_opening,
    }
}

/// Verifies a winning `LPN-PoUW` tile proof directly against a `PTQ1_0`-native [`RegisteredPtq1Weight`]:
/// 1. Binds `h.root == lpn_job_root(a_root, w.root, d)`,
/// 2. Checks range `< M31` and verifies the sub-tile ticket is `< target`,
/// 3. Verifies the `A`-strip Merkle proof against `a_root` and the `PTQ1_0` block `(l, j)` against `w.root`,
/// 4. Enforces `block_admissible_m31` (full rank >= 127, 12 off-diag `32 x 32` >= 24, Kronecker `16 x 16` >= 12),
/// 5. Recomputes `(A_strip + EL_sub ER_l) * (W_strip + FL_l FR_sub) mod M31` and requires equality with `m_sub`.
pub fn verify_lpn_winning_tile(
    h: &Header, d: &Dims, pf: &LpnWinningTileProof, dm: DigestMode, target: u64, w: &RegisteredPtq1Weight,
) -> bool {
    if d.r != TILE || d.m == 0 || !d.m.is_multiple_of(SUB_R) || d.k != w.k || d.n != w.n || !d.k.is_multiple_of(TILE) || !d.n.is_multiple_of(TILE) {
        return false;
    }
    let (i, l, j, su, sv) = (pf.i as usize, pf.l as usize, pf.j as usize, pf.su as usize, pf.sv as usize);
    if i >= d.row_tiles() || l >= d.k / TILE || j >= d.n / TILE || su >= d.strips_in_tile(i) || sv >= TILE / SUB_R {
        return false;
    }
    if pf.a_strip.len() != SUB_R * TILE || pf.w_opening.blocks.len() != TILE * PTQ1_BLOCK_BYTES || pf.w_opening.q.len() != TILE {
        return false;
    }
    if h.root != lpn_job_root(&pf.a_root, &w.root, d) {
        return false;
    }
    if pf.m_sub.iter().chain(&pf.a_strip).any(|&v| v as u64 >= P31) {
        return false;
    }
    if lpn_single_ticket(h, i, l, j, su, sv, &pf.m_sub, dm) >= target {
        return false;
    }
    let a_leaf = lpn_a_strip_leaf_hash(i, l, su, &pf.a_strip);
    if !merkle_verify(&pf.a_root, a_leaf, d.a_strip_index(i, l, su), &pf.a_path, d.strips_a_per_plane()) {
        return false;
    }
    let w_leaf = ptq1_block_leaf_hash(l, j, &pf.w_opening.blocks, &pf.w_opening.q);
    if !merkle_verify(&w.root, w_leaf, l * (w.n / TILE) + j, &pf.w_opening.path, (w.k / TILE) * (w.n / TILE)) {
        return false;
    }
    let w_block = decode_ptq1_block_m31(&pf.w_opening.blocks, &pf.w_opening.q);
    if !block_admissible_m31(&w_block, TILE) {
        return false;
    }
    let mut w_strip = vec![0u32; TILE * SUB_R];
    for row in 0..TILE {
        let off = row * TILE + sv * SUB_R;
        w_strip[row * SUB_R..(row + 1) * SUB_R].copy_from_slice(&w_block[off..off + SUB_R]);
    }
    let recomputed = lpn_noised_subtile_m31(h, i, l, j, su, sv, TILE, &pf.a_strip, &w_strip);
    recomputed == pf.m_sub
}

// ---------------------------------------------------------------------------------------------------------
// Vulkan Single-Plane LPN-PoUW Driver (`dark-pouw/lpn_pouw.comp`)
// ---------------------------------------------------------------------------------------------------------

/// Result of a single-plane `LPN-PoUW` GPU dispatch.
pub struct LpnGpuOut {
    /// `C'` rows `0..n_out` (`n_out x N` `u32` values in `[0, M31)`).
    pub c_prime: Vec<u32>,
    pub stats: MineStats,
    pub kernel_ms: f64,
    pub upload_ms: f64,
    pub tm_used: usize,
}

fn spv_words(spv: &[u8]) -> Result<Vec<u32>, String> {
    if spv.len() % 4 != 0 {
        return Err(format!("SPIR-V length {} is not a multiple of 4", spv.len()));
    }
    Ok(spv.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect())
}

fn u32_as_le_bytes(xs: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(xs.len() * 4);
    for &v in xs {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

/// Plans disjoint 2D `(col_tile_base, row_tile_base, gx, gy)` dispatch chunks covering `[0..nt) x [0..n_row_tiles)`
/// such that no single submission exceeds [`LPN_MAX_TILE_SLABS_PER_SUBMIT`] `64 x 128 x 128`-equivalent tile-slabs.
fn plan_lpn_chunks(nt: usize, n_row_tiles: usize, kt: usize, tm_used: usize) -> Vec<(u32, u32, u32, u32)> {
    let wg_cost = (kt * tm_used).div_ceil(LPN_MAX_TM).max(1);
    let max_wgs = (LPN_MAX_TILE_SLABS_PER_SUBMIT / wg_cost).max(1);
    let mut chunks = Vec::new();
    if max_wgs >= nt {
        let row_step = (max_wgs / nt).max(1);
        let mut r0 = 0;
        while r0 < n_row_tiles {
            let gy = (n_row_tiles - r0).min(row_step);
            chunks.push((0, r0 as u32, nt as u32, gy as u32));
            r0 += gy;
        }
    } else {
        for r0 in 0..n_row_tiles {
            let mut c0 = 0;
            while c0 < nt {
                let gx = (nt - c0).min(max_wgs);
                chunks.push((c0 as u32, r0 as u32, gx as u32, 1));
                c0 += gx;
            }
        }
    }
    chunks
}

/// Multi-`TM` Vulkan compute driver for `dark-pouw/lpn_pouw.comp` (`TM in {16, 32, 64}`, `NT = 256`).
pub struct LpnVulkanMiner {
    vk: VkCompute,
    pipes: [Option<PipeId>; 3],
    // a1, pl, wb, wq, fr, mid, cout, bout
    bufs: [Option<GpuBuffer>; 8],
    weight: Option<(usize, usize)>,
}

impl LpnVulkanMiner {
    pub fn new(spv_64: &[u8], int_dot: bool) -> Result<Self, String> {
        Self::new_with_variants(&[(LPN_MAX_TM, spv_64)], int_dot)
    }

    pub fn new_with_variants(variants: &[(usize, &[u8])], int_dot: bool) -> Result<Self, String> {
        if variants.is_empty() {
            return Err(format!("LpnVulkanMiner requires at least one SPIR-V variant from {LPN_TM_VARIANTS:?}"));
        }
        let mut vk = VkCompute::open(int_dot)?;
        let mut pipes = [None; 3];
        for &(tm, spv) in variants {
            let slot = LPN_TM_VARIANTS
                .iter()
                .position(|&x| x == tm)
                .ok_or_else(|| format!("unsupported LPN TM variant {tm}; expected one of {LPN_TM_VARIANTS:?} (multi-tile dispatch handles M > 64)"))?;
            let words = spv_words(spv)?;
            pipes[slot] = Some(vk.add_pipeline(&words, BINDINGS, PUSH_BYTES as u32)?);
        }
        Ok(Self { vk, pipes, bufs: Default::default(), weight: None })
    }

    pub fn selected_tm(&self, m: usize) -> usize {
        if m <= LPN_MAX_TM {
            for (slot, &tm) in LPN_TM_VARIANTS.iter().enumerate() {
                if m <= tm && self.pipes[slot].is_some() {
                    return tm;
                }
            }
        }
        for (slot, &tm) in LPN_TM_VARIANTS.iter().enumerate().rev() {
            if self.pipes[slot].is_some() {
                return tm;
            }
        }
        LPN_MAX_TM
    }

    fn select_pipe(&self, m: usize) -> Result<(usize, PipeId), String> {
        let tm = self.selected_tm(m);
        let slot = LPN_TM_VARIANTS.iter().position(|&x| x == tm).unwrap();
        self.pipes[slot]
            .map(|p| (tm, p))
            .ok_or_else(|| format!("TM = {tm} pipeline not loaded"))
    }

    fn dispatch_chunked(
        &mut self,
        pipe: PipeId,
        mut push: [u32; 12],
        nt: usize,
        n_row_tiles: usize,
        kt: usize,
        tm_used: usize,
    ) -> Result<f64, String> {
        let chunks = plan_lpn_chunks(nt, n_row_tiles, kt, tm_used);
        let bufs: Vec<GpuBuffer> = self.bufs.iter_mut().map(|b| b.take().unwrap()).collect();
        let refs: Vec<&GpuBuffer> = bufs.iter().collect();
        let mut total_ms = 0.0;
        let mut res = Ok(());
        for (col_base, row_base, gx, gy) in chunks {
            push[8] = col_base;
            push[9] = row_base;
            let push_bytes: Vec<u8> = push.iter().flat_map(|w| w.to_le_bytes()).collect();
            match self.vk.run(pipe, &refs, &push_bytes, [gx, gy, 1]) {
                Ok(ms) => total_ms += ms,
                Err(e) => {
                    res = Err(e);
                    break;
                }
            }
        }
        for (slot, b) in bufs.into_iter().enumerate() {
            self.bufs[slot] = Some(b);
        }
        res?;
        Ok(total_ms)
    }

    pub fn device_name(&self) -> &str {
        &self.vk.device_name
    }

    pub fn api_version(&self) -> (u32, u32, u32) {
        self.vk.api_version
    }

    fn ensure(&mut self, slot: usize, size: usize) -> Result<(), String> {
        let size = (size.max(4) as u64).div_ceil(4) * 4;
        if self.bufs[slot].as_ref().is_some_and(|b| b.size() >= size) {
            return Ok(());
        }
        if let Some(b) = self.bufs[slot].take() {
            self.vk.free(b);
        }
        self.bufs[slot] = Some(self.vk.alloc(size)?);
        Ok(())
    }

    fn upload(&mut self, slot: usize, data: &[u8]) -> Result<(), String> {
        self.ensure(slot, data.len())?;
        let b = self.bufs[slot].take().unwrap();
        let r = self.vk.upload(&b, data);
        self.bufs[slot] = Some(b);
        r
    }

    pub fn load_weight(&mut self, w: &Ptq1Weight) -> Result<(), String> {
        self.upload(2, &w.blocks)?;
        let q: Vec<u8> = w.q.iter().map(|&v| v as u8).collect();
        self.upload(3, &q)?;
        self.weight = Some((w.k, w.n));
        Ok(())
    }

    /// Mine the single exact `M31` plane on GPU (`M` any positive multiple of 16).
    #[allow(clippy::too_many_arguments)]
    pub fn mine_plane(
        &mut self, ops: &LpnPlaneOperands, d: &Dims, tm: TranscriptMode, dm: DigestMode, target: u64,
        do_hash: bool, n_out: usize,
    ) -> Result<LpnGpuOut, String> {
        if d.m == 0 || d.m % SUB_R != 0 || d.k == 0 || d.n == 0 || d.k % TILE != 0 || d.n % TILE != 0 {
            return Err("invalid LPN plane dimensions".into());
        }
        if d.r != TILE {
            return Err(format!("LPN kernel tile is {TILE}, dims ask for r = {}", d.r));
        }
        if self.weight != Some((d.k, d.n)) {
            return Err(format!("loaded weight {:?} does not match K x N = {} x {}", self.weight, d.k, d.n));
        }
        if n_out > d.m || d.m.checked_mul(d.k) != Some(ops.a1.len()) || ops.pl.len() != ops.a1.len() || d.r.checked_mul(d.n) != Some(ops.fr.len()) {
            return Err("LPN plane operand shapes do not match dims".into());
        }
        let (mt, nt, kt) = (d.row_tiles(), d.n / TILE, d.k / TILE);
        if mt > u16::MAX as usize || nt > u16::MAX as usize || kt > u16::MAX as usize {
            return Err("LPN dispatch exceeds tile coordinate limits".into());
        }
        let (tm_used, pipe) = self.select_pipe(d.m)?;
        let n_row_tiles = d.m.div_ceil(tm_used);
        let flags = (if do_hash { F_HASH } else { 0 })
            | (if tm == TranscriptMode::RunningSum { F_RUNSUM } else { 0 })
            | F_Q
            | match dm {
                DigestMode::TurboShake256 => 0,
                DigestMode::NhUniversalTurboShake => F_NH,
                DigestMode::ArxFold => return Err("ArxFold has no GPU kernel".into()),
            };

        let t0 = std::time::Instant::now();
        self.upload(0, &u32_as_le_bytes(&ops.a1))?;
        self.upload(1, &u32_as_le_bytes(&ops.pl))?;
        self.upload(4, &u32_as_le_bytes(&ops.fr))?;
        let mut mid = Vec::with_capacity(200 + 4 * LPN_NH_KEY_WORDS);
        for word in &ops.mid {
            mid.extend_from_slice(&word.to_le_bytes());
        }
        for k in &ops.nh_key {
            mid.extend_from_slice(&k.to_le_bytes());
        }
        self.upload(5, &mid)?;
        let upload_ms = t0.elapsed().as_secs_f64() * 1e3;

        self.ensure(6, (n_out * d.n * 4).max(4))?;
        self.ensure(7, n_row_tiles * nt * 6 * 4)?;

        let push: [u32; 12] = [
            d.m as u32,
            d.k as u32,
            d.n as u32,
            n_out as u32,
            flags,
            kt as u32,
            target as u32,
            (target >> 32) as u32,
            0,
            0,
            0,
            0,
        ];
        let kernel_ms = self.dispatch_chunked(pipe, push, nt, n_row_tiles, kt, tm_used)?;

        let mut c_prime = vec![0u32; n_out * d.n];
        if n_out > 0 {
            let mut raw = vec![0u8; n_out * d.n * 4];
            let cb = self.bufs[6].take().unwrap();
            let r = self.vk.download(&cb, &mut raw);
            self.bufs[6] = Some(cb);
            r?;
            for (dst, c) in c_prime.iter_mut().zip(raw.chunks_exact(4)) {
                *dst = u32::from_le_bytes(c.try_into().unwrap());
            }
        }
        let mut best_raw = vec![0u8; n_row_tiles * nt * 24];
        let bb = self.bufs[7].take().unwrap();
        let r = self.vk.download(&bb, &mut best_raw);
        self.bufs[7] = Some(bb);
        r?;
        let word = |idx: usize| u32::from_le_bytes(best_raw[4 * idx..4 * idx + 4].try_into().unwrap());
        let strips_per_tile = TILE / tm_used;
        let mut stats = MineStats { best: u64::MAX, ..Default::default() };
        for i in 0..mt {
            let wg0 = i * strips_per_tile;
            let wg1 = ((i + 1) * strips_per_tile).min(n_row_tiles);
            for j in 0..nt {
                let mut tile_subtiles = 0u64;
                let mut tile_winners = 0u64;
                let mut tile_best = u64::MAX;
                let mut tile_best_l = 0u32;
                let mut tile_best_s = 0u32;
                for wg_row in wg0..wg1 {
                    let o = (wg_row * nt + j) * 6;
                    let best = word(o) as u64 | ((word(o + 1) as u64) << 32);
                    let (winners, l, s, subtiles) = (word(o + 2) as u64, word(o + 3), word(o + 4), word(o + 5) as u64);
                    tile_subtiles += subtiles;
                    tile_winners += winners;
                    if best < tile_best || (best == tile_best && (l < tile_best_l || (l == tile_best_l && s < tile_best_s))) {
                        tile_best = best;
                        tile_best_l = l;
                        tile_best_s = s;
                    }
                }
                let tile = MineStats {
                    subtiles: tile_subtiles,
                    winners: tile_winners,
                    best: tile_best,
                    best_at: if tile_best == u64::MAX {
                        (0, 0, 0, 0, 0)
                    } else {
                        (i as u16, tile_best_l as u16, j as u16, (tile_best_s / 8) as u8, (tile_best_s % 8) as u8)
                    },
                };
                stats = stats.merge(tile);
            }
        }
        Ok(LpnGpuOut { c_prime, stats, kernel_ms, upload_ms, tm_used })
    }

    /// Plain `A * W mod M31` on GPU (`F_WONLY | F_Q` — Half 1 ONLY, 5 `v_dot4`s per 4 depths, zero hashing).
    pub fn mul_weight_only(&mut self, a_mat: &[u32], m_pad: usize, k: usize, n: usize, n_out: usize) -> Result<(Vec<u32>, f64), String> {
        if m_pad == 0 || m_pad % SUB_R != 0 || m_pad.checked_mul(k) != Some(a_mat.len()) || n_out > m_pad {
            return Err("LpnVulkanMiner::mul_weight_only: invalid shapes".into());
        }
        if self.weight != Some((k, n)) {
            return Err(format!("loaded weight {:?} does not match K x N = {} x {}", self.weight, k, n));
        }
        let mt = m_pad.div_ceil(TILE);
        let nt = n / TILE;
        let kt = k / TILE;
        if mt > u16::MAX as usize || nt > u16::MAX as usize || kt > u16::MAX as usize {
            return Err("LPN dispatch exceeds tile coordinate limits".into());
        }
        let (tm_used, pipe) = self.select_pipe(m_pad)?;
        let n_row_tiles = m_pad.div_ceil(tm_used);
        self.upload(0, &u32_as_le_bytes(a_mat))?;
        for slot in [1, 4, 5] {
            self.ensure(slot, 16)?;
        }
        self.ensure(6, (n_out * n * 4).max(4))?;
        self.ensure(7, n_row_tiles * nt * 6 * 4)?;
        let push: [u32; 12] = [
            m_pad as u32,
            k as u32,
            n as u32,
            n_out as u32,
            F_Q | F_WONLY,
            kt as u32,
            0,
            0,
            0,
            0,
            0,
            0,
        ];
        let kernel_ms = self.dispatch_chunked(pipe, push, nt, n_row_tiles, kt, tm_used)?;
        let mut out = vec![0u32; n_out * n];
        if n_out > 0 {
            let mut raw = vec![0u8; n_out * n * 4];
            let cb = self.bufs[6].take().unwrap();
            let r = self.vk.download(&cb, &mut raw);
            self.bufs[6] = Some(cb);
            r?;
            for (dst, c) in out.iter_mut().zip(raw.chunks_exact(4)) {
                *dst = u32::from_le_bytes(c.try_into().unwrap());
            }
        }
        Ok((out, kernel_ms))
    }

    /// GPU-accelerated exact associative denoising `C = C' - (A' - A) W - (sum_l P_l) F_R mod M31`
    /// on rows `0..n_out`. Dispatches `F_WONLY` on GPU (`5` `v_dot4`s) for `(A' - A) W` and one skinny
    /// SIMD CPU `n_out x 128 x N` product for `(sum_l P_l) F_R`.
    pub fn denoise_gpu(
        &mut self, a_pad: &[u32], ops: &LpnPlaneOperands, d: &Dims, c_prime: &[u32], n_out: usize,
    ) -> Result<(Vec<u32>, f64), String> {
        if n_out == 0 {
            return Ok((Vec::new(), 0.0));
        }
        if n_out > d.m || c_prime.len() < n_out * d.n || a_pad.len() < n_out * d.k {
            return Err("LpnVulkanMiner::denoise_gpu: shape mismatch".into());
        }
        let m_den = n_out.div_ceil(SUB_R) * SUB_R;
        let mut d_mat = vec![0u32; m_den * d.k];
        for idx in 0..n_out * d.k {
            d_mat[idx] = sub31(ops.a1[idx], a_pad[idx]);
        }
        let (dw, kernel_ms) = self.mul_weight_only(&d_mat, m_den, d.k, d.n, n_out)?;
        let kt = d.k / TILE;
        let mut s_mat = vec![0u32; n_out * TILE];
        for u in 0..n_out {
            for l in 0..kt {
                let off = u * d.k + l * TILE;
                for c in 0..TILE {
                    s_mat[u * TILE + c] = add31(s_mat[u * TILE + c], ops.pl[off + c]);
                }
            }
        }
        let sfr = matmul_m31(&s_mat, n_out, &ops.fr, TILE, d.n);
        let out = (0..n_out * d.n)
            .map(|idx| sub31(sub31(c_prime[idx], dw[idx]), sfr[idx]))
            .collect();
        Ok((out, kernel_ms))
    }
}

impl Drop for LpnVulkanMiner {
    fn drop(&mut self) {
        for b in self.bufs.iter_mut() {
            if let Some(b) = b.take() {
                self.vk.free(b);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// Tests (including falsifiers)
// ---------------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_ternary_pouw::IntWeight;
    use crate::lpn_mask::{
        reconstruct, share_input, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint,
    };
    use crate::xof::SeedSource;
    use std::sync::Arc;

    fn test_weight(k: usize, n: usize, seed: u64) -> (Arc<IntWeight>, Ptq1Weight) {
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * k / TILE).map(|_| 0.01 * (0.8 + 0.4 * (next() % 1000) as f32 / 1000.0)).collect();
        let iw = Arc::new(IntWeight::from_ternary("lpn_test", &codes, &scales, n, k, 12));
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
        (iw, ptq)
    }

    #[test]
    fn lpn_pouw_end_to_end_3custodian_exact_with_short_and_full_rows() {
        let (k, n) = (256usize, 256usize);
        let (iw, ptq) = test_weight(k, n, 0x1234_5678);
        assert!(all_ptq1_blocks_admissible_m31(&ptq));
        let wtree = Ptq1WeightTree::commit(&ptq);

        let seeds = SeedSource::FixedForBenchmark(b"lpn-pouw-e2e-test");
        let params = LpnParams { k, n1: 32, t: 24 };
        let pubm = LpnPublic::generate(params, &seeds.draw(b"L"));
        let hint = LpnWeightHint::precompute(&pubm, iw.clone()).unwrap();
        let settle_key = LpnSettleKey::generate(&hint, &seeds);
        let custs: [LpnCustodian; 3] = std::array::from_fn(|p| LpnCustodian::new(p, &seeds));

        for &t_tok in &[4usize, 16, 48] {
            let x: Vec<i8> = (0..t_tok * k).map(|idx| (((idx * 37 + 11) % 255) as i32 - 127) as i8).collect();
            let shared = share_input(&x, &seeds);
            let mut msgs = Vec::with_capacity(3);
            let mut corrs = Vec::with_capacity(3);
            for c in 0..3 {
                let off = custs[c].offline(&pubm, &hint, t_tok).unwrap();
                let (m, corr) = off.mask(&shared.call, &shared.shares[c]);
                msgs.push(m);
                corrs.push(corr);
            }
            let partials: [_; 3] = std::array::from_fn(|c| settle_key.partial(&msgs[c]).unwrap());
            let job = LpnJob::commit_from_msgs([&msgs[0], &msgs[1], &msgs[2]], t_tok, &wtree.record).unwrap();
            let h = Header { sigma: [0xAB; 32], eta: 3, root: job.root() };

            for dm in [DigestMode::TurboShake256, DigestMode::NhUniversalTurboShake] {
                let ops = prepare_lpn_plane(&job.a_pad, &h, &job.dims);
                let (c_prime, st) = mine_lpn_cpu(&ops, &ptq, &job.dims, TranscriptMode::ProductTile, dm, u64::MAX, true);
                assert_eq!(st.subtiles, job.dims.transcript_subtiles() as u64);
                assert_eq!(st.winners, st.subtiles);

                // Verify winning tile proof against registered PTQ1_0 weight.
                let (bi, bl, bj, su, sv) = st.best_at;
                let pf = prove_lpn_winning_tile(&job, &wtree, &h, bi as usize, bl as usize, bj as usize, su as usize, sv as usize);
                assert!(verify_lpn_winning_tile(&h, &job.dims, &pf, dm, st.best + 1, &wtree.record));
                assert!(!verify_lpn_winning_tile(&h, &job.dims, &pf, dm, st.best, &wtree.record), "strict < target");

                // Both associative denoising formulas agree bit-for-bit on active rows `0..t_tok`.
                let y_short = denoise_lpn_short_cpu(&job.a_pad, &ops, &iw.w, &job.dims, &c_prime, t_tok);
                let y_skinny = denoise_lpn_skinny_cpu(&job.a_pad, &h, &iw.w, &job.dims, &c_prime, t_tok);
                assert_eq!(y_short, y_skinny, "short and skinny M31 denoise must match");

                if dm == DigestMode::TurboShake256 {
                    // Pair-coheld settlement + unmask + exact integer reconstruction!
                    let settled = settle_key.settle([&partials[0], &partials[1], &partials[2]], y_short, t_tok).unwrap();
                    let [c0, c1, c2] = corrs.try_into().ok().unwrap();
                    let s0 = c0.unmask(&settled).unwrap();
                    let s1 = c1.unmask(&settled).unwrap();
                    let s2 = c2.unmask(&settled).unwrap();
                    let got = reconstruct([&s0, &s1, &s2]);
                    // Compare against exact cleartext integer X * W!
                    for row in 0..t_tok {
                        for col in 0..n {
                            let mut want = 0i64;
                            for kk in 0..k {
                                want += x[row * k + kk] as i64 * iw.w[kk * n + col] as i64;
                            }
                            assert_eq!(got[row * n + col], want, "t_tok={t_tok} ({row},{col})");
                        }
                    }
                    break; // corrs consumed once
                }
            }
        }
    }

    #[test]
    fn rejects_lpn_pouw_ticket_midstate_and_tamper_checks() {
        let (k, n) = (256usize, 128usize);
        let (_, ptq) = test_weight(k, n, 0x9999);
        let wtree = Ptq1WeightTree::commit(&ptq);
        let d = Dims { m: 16, k, n, r: 128 };
        let a_pad: Vec<u32> = (0..d.m * d.k).map(|idx| ((idx as u64 * 1_000_003 + 7) % P31) as u32).collect();
        let job = LpnJob::commit_raw(a_pad, 16, d, wtree.record.root);
        let h = Header { sigma: [0x55; 32], eta: 1, root: job.root() };
        let ops = prepare_lpn_plane(&job.a_pad, &h, &d);
        for dm in [DigestMode::TurboShake256, DigestMode::NhUniversalTurboShake] {
            let (_, st) = mine_lpn_cpu(&ops, &ptq, &d, TranscriptMode::ProductTile, dm, u64::MAX, true);
            let (bi, bl, bj, su, sv) = st.best_at;
            let pf = prove_lpn_winning_tile(&job, &wtree, &h, bi as usize, bl as usize, bj as usize, su as usize, sv as usize);
            assert_eq!(
                lpn_single_ticket(&h, bi as usize, bl as usize, bj as usize, su as usize, sv as usize, &pf.m_sub, dm),
                st.best,
                "midstate ticket matches standalone single_ticket ({dm:?})"
            );
            assert!(verify_lpn_winning_tile(&h, &d, &pf, dm, u64::MAX, &wtree.record));
            // Falsifier: flipping 1 entry of m_sub rejects.
            let mut bad_m = pf.clone();
            bad_m.m_sub[0] = add31(bad_m.m_sub[0], 1);
            assert!(!verify_lpn_winning_tile(&h, &d, &bad_m, dm, u64::MAX, &wtree.record));
            // Falsifier: flipping 1 entry of a_strip rejects.
            let mut bad_a = pf.clone();
            bad_a.a_strip[0] = add31(bad_a.a_strip[0], 1);
            assert!(!verify_lpn_winning_tile(&h, &d, &bad_a, dm, u64::MAX, &wtree.record));
            // Falsifier: out-of-range m_sub entry (>= M31) rejects.
            let mut bad_r = pf.clone();
            bad_r.m_sub[5] = M31_U32;
            assert!(!verify_lpn_winning_tile(&h, &d, &bad_r, dm, u64::MAX, &wtree.record));
            // Falsifier: wrong digest mode rejects.
            let other_dm = if dm == DigestMode::TurboShake256 {
                DigestMode::NhUniversalTurboShake
            } else {
                DigestMode::TurboShake256
            };
            assert!(!verify_lpn_winning_tile(&h, &d, &pf, other_dm, st.best + 1, &wtree.record));
        }
    }

    #[test]
    fn rejects_lpn_pouw_admissibility_rejects_zero_perm_and_hadamard_over_m31() {
        let r = 128usize;
        // 1. Zero block
        assert!(!block_admissible_m31(&vec![0u32; r * r], r));
        // 2. Permutation block
        let mut perm = vec![0u32; r * r];
        for row in 0..r {
            perm[row * r + ((row * 37 + 13) % r)] = 1;
        }
        assert_eq!(rank_m31(&perm, r), r);
        assert!(min_off_diag_sub_rank_m31(&perm, r) <= 10);
        assert!(!block_admissible_m31(&perm, r));
        // 3. Walsh-Hadamard H_128 over GF(M31) (full rank 128, off-diag 32, Kronecker rank 1!)
        let mut h128 = vec![0u32; r * r];
        for row in 0..r {
            for col in 0..r {
                h128[row * r + col] = if (row & col).count_ones() & 1 == 0 { 1 } else { M31_U32 - 1 };
            }
        }
        assert_eq!(rank_m31(&h128, r), r);
        assert_eq!(min_off_diag_sub_rank_m31(&h128, r), 32);
        assert_eq!(kronecker_unfold_rank_m31(&h128, r), 1);
        assert!(!block_admissible_m31(&h128, r));
        // Falsifier: even if someone registers an H_128 PTQ1_0 weight, verify_lpn_winning_tile rejects it!
        let mut h_i8 = vec![0i8; r * r];
        for row in 0..r {
            for col in 0..r {
                h_i8[row * r + col] = if (row & col).count_ones() & 1 == 0 { 1 } else { -1 };
            }
        }
        let ptq_h = Ptq1Weight::from_int_weight(&h_i8, r, r).unwrap();
        let wtree_h = Ptq1WeightTree::commit(&ptq_h);
        let d = Dims { m: 16, k: r, n: r, r };
        let job = LpnJob::commit_raw(vec![1u32; 16 * r], 16, d, wtree_h.record.root);
        let h = Header { sigma: [0x22; 32], eta: 1, root: job.root() };
        let pf = prove_lpn_winning_tile(&job, &wtree_h, &h, 0, 0, 0, 0, 0);
        assert!(!verify_lpn_winning_tile(&h, &d, &pf, DigestMode::TurboShake256, u64::MAX, &wtree_h.record));
    }

    #[test]
    fn rejects_5limb_u7_and_4limb_u8_decomposition_matches_exact_m31() {
        // Directly checks the exact GPU kernel arithmetic (5 u7 limbs x trits, 4 u8 limbs x 4 u8 limbs)
        // against 128-bit reference sums mod M31 on worst-case boundary values including M31 - 1.
        let mut s = 0xfeed_face_cafe_beefu64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s
        };
        const SH: [u32; 7] = [0, 8, 16, 24, 1, 9, 17];
        for trial in 0..64 {
            let mut a = [0u32; 128];
            let mut t = [0i8; 128];
            let mut p = [0u32; 128];
            let mut f = [0u32; 128];
            let q: i8 = if trial == 0 { 127 } else { 1 + (next() % 127) as i8 };
            for d in 0..128 {
                a[d] = if trial == 0 { M31_U32 - 1 } else { (next() % P31) as u32 };
                t[d] = if trial == 0 { -1 } else { (next() % 3) as i8 - 1 };
                p[d] = if trial == 0 { M31_U32 - 1 } else { (next() % P31) as u32 };
                f[d] = if trial == 0 { M31_U32 - 1 } else { (next() % P31) as u32 };
            }
            // Half 1: 5 u7 limbs -> w_lo, w_hi (i32) -> (w_lo + (w_hi << 21)) * q -> red31_i64.
            let mut w_lo = 0i32;
            let mut w_hi = 0i32;
            for b in 0..5u32 {
                let mut sum = 0i32;
                let mask = if b == 4 { 0x07 } else { 0x7F };
                for d in 0..128 {
                    let limb = ((a[d] >> (7 * b)) & mask) as i32;
                    sum = sum.checked_add(limb * t[d] as i32).unwrap();
                }
                match b {
                    0 => w_lo = w_lo.checked_add(sum).unwrap(),
                    1 => w_lo = w_lo.checked_add(sum << 7).unwrap(),
                    2 => w_lo = w_lo.checked_add(sum << 14).unwrap(),
                    3 => w_hi = w_hi.checked_add(sum).unwrap(),
                    _ => w_hi = w_hi.checked_add(sum << 7).unwrap(),
                }
            }
            let half1_gpu = red31_i64((w_lo as i64 + ((w_hi as i64) << 21)) * q as i64) as u32;
            let half1_ref_raw: i128 = (0..128).map(|d| a[d] as i128 * t[d] as i128 * q as i128).sum();
            let half1_ref = half1_ref_raw.rem_euclid(P31 as i128) as u32;
            assert_eq!(half1_gpu, half1_ref, "Half 1 mismatch trial {trial}");

            // Half 2: 4 u8 limbs x 4 u8 limbs -> 7 diagonals -> p_acc (u64) -> red31.
            let mut p_acc = 0u64;
            for diag in 0..7usize {
                let mut dsum = 0u32;
                let ba_lo = diag.saturating_sub(3);
                let ba_hi = diag.min(3);
                for ba in ba_lo..=ba_hi {
                    let bb = diag - ba;
                    for d in 0..128 {
                        let al = (p[d] >> (8 * ba)) & 0xFF;
                        let bl = (f[d] >> (8 * bb)) & 0xFF;
                        dsum = dsum.checked_add(al * bl).unwrap();
                    }
                }
                p_acc = p_acc.checked_add((dsum as u64) << SH[diag]).unwrap();
            }
            let half2_gpu = red31(p_acc) as u32;
            let half2_ref_raw: u128 = (0..128).map(|d| p[d] as u128 * f[d] as u128).sum();
            let half2_ref = (half2_ref_raw % P31 as u128) as u32;
            assert_eq!(half2_gpu, half2_ref, "Half 2 mismatch trial {trial}");
        }
    }

    #[test]
    fn plan_lpn_chunks_covers_grid_disjointly_with_bounded_submissions() {
        for &(nt, n_row_tiles, kt, tm_used) in &[
            (272usize, 1usize, 40usize, 64usize),   // 5120x34816 T=64 (1 submit)
            (272, 8, 40, 64),                        // 5120x34816 T=512 (8 row-chunked submits)
            (40, 8, 136, 64),                        // 17408x5120 T=512 (3 row-chunked submits)
            (272, 4, 136, 64),                       // 17408x34816 T=256 (col-chunked submits)
            (136, 2, 40, 32),                        // 5120x17408 TM=32
        ] {
            let chunks = plan_lpn_chunks(nt, n_row_tiles, kt, tm_used);
            assert!(!chunks.is_empty());
            let mut covered = vec![false; n_row_tiles * nt];
            let wg_cost = (kt * tm_used).div_ceil(LPN_MAX_TM).max(1);
            for (c0, r0, gx, gy) in chunks {
                assert!(gx > 0 && gy > 0);
                assert!((gx as usize) * (gy as usize) * wg_cost <= LPN_MAX_TILE_SLABS_PER_SUBMIT.max(wg_cost));
                for r in r0..r0 + gy {
                    for c in c0..c0 + gx {
                        let idx = (r as usize) * nt + (c as usize);
                        assert!(!covered[idx], "duplicate tile ({r}, {c})");
                        covered[idx] = true;
                    }
                }
            }
            assert!(covered.iter().all(|&b| b), "missing tile in ({nt}, {n_row_tiles}, {kt}, {tm_used})");
        }
    }

    #[test]
    fn gpu_multi_tile_and_chunked_lpn_pouw_bit_exact_when_spv_dir_set() {
        let Ok(spv_dir) = std::env::var("DPW_LPN_SPV_DIR") else {
            return;
        };
        let spvs: Vec<(usize, Vec<u8>)> = LPN_TM_VARIANTS
            .iter()
            .map(|&tm| {
                let p = std::path::Path::new(&spv_dir).join(format!("lpn_pouw_tm{tm}_dot4.spv"));
                (tm, std::fs::read(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display())))
            })
            .collect();
        let refs: Vec<(usize, &[u8])> = spvs.iter().map(|(tm, b)| (*tm, b.as_slice())).collect();
        let mut miner = LpnVulkanMiner::new_with_variants(&refs, true).expect("open LpnVulkanMiner");

        // 1) Bit-exactness across short, partial-tile (M=80), and multi-tile (M=128, 256) rows,
        //    covering both TranscriptMode and DigestMode variants.
        let (k, n) = (256usize, 256usize);
        let (_, ptq) = test_weight(k, n, 0xA11CE_CAFE);
        miner.load_weight(&ptq).unwrap();
        let h = Header { sigma: [0x5a; 32], eta: 7, root: [0x9c; 32] };
        for &m in &[16usize, 32, 64, 80, 128, 256] {
            let d = Dims { m, k, n, r: TILE };
            let a: Vec<u32> = (0..m * k).map(|idx| ((idx as u64 * 2654435761 + 17) % P31) as u32).collect();
            let ops = prepare_lpn_plane(&a, &h, &d);
            let target = u64::MAX / 4;
            for tm_mode in [TranscriptMode::ProductTile, TranscriptMode::RunningSum] {
                for dm in [DigestMode::TurboShake256, DigestMode::NhUniversalTurboShake] {
                    let g = miner.mine_plane(&ops, &d, tm_mode, dm, target, true, m).unwrap();
                    let (c_cpu, st_cpu) = mine_lpn_cpu(&ops, &ptq, &d, tm_mode, dm, target, true);
                    assert_eq!(g.tm_used, m.min(LPN_MAX_TM).next_power_of_two().clamp(16, LPN_MAX_TM));
                    assert_eq!(g.c_prime, c_cpu, "C' mismatch at M={m} {tm_mode:?} {dm:?}");
                    assert_eq!(g.stats, st_cpu, "stats mismatch at M={m} {tm_mode:?} {dm:?}");
                }
            }
        }

        // 2) Full Bonsai-27B 5120 x 17408 no-cliff / no-TDR sweep across M in {64, 128, 256, 512}.
        let (kb, nb) = (5120usize, 17408usize);
        let (_, ptq_big) = test_weight(kb, nb, 0xB045A1);
        miner.load_weight(&ptq_big).unwrap();
        for &m in &[64usize, 128, 256, 512] {
            let d = Dims { m, k: kb, n: nb, r: TILE };
            let a: Vec<u32> = (0..m * kb).map(|idx| ((idx as u64 * 1_000_003 + 11) % P31) as u32).collect();
            let ops = prepare_lpn_plane(&a, &h, &d);
            let g = miner
                .mine_plane(&ops, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, u64::MAX / 1000, true, m)
                .unwrap_or_else(|e| panic!("5120x17408 M={m} failed: {e}"));
            assert_eq!(g.tm_used, LPN_MAX_TM);
            assert_eq!(g.stats.subtiles, d.transcript_subtiles() as u64);
            eprintln!("[lpn-gpu-sweep] 5120x17408 M={m:3} TM={} kernel={:.2} ms subtiles={}", g.tm_used, g.kernel_ms, g.stats.subtiles);
        }
    }
}

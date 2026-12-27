// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host prover, circuit builder, and verifier for `SolanaLift.Decider.WiredSpec` (`SSQBWIR1`):
//! sparse-wired `2^k`-gate (`10 <= k <= 18`) `GF(2^192)` `MosaicPCS` circuits with PlonK
//! copy-constraint wiring, unconditional binary quotient-tree grand product, direct 32-word
//! `RootPublicFrame` binding, and 16-coset streaming Novel-Basis BaseFold (`O(2^k)` RAM!).

use crate::field::{Ext3 as E, GF2_64, PreMulExt3, SlabExt};
use alloc::{vec, vec::Vec};
use dsig_field::par;

pub type Digest = [u8; 32];
pub type Sha256 = fn(&[u8]) -> Digest;
pub type Frame = [u8; 256];

/// Batch-capable SHA-256 backend for `SSQBWIR1` Merkle commitments and transcript hashing.
/// Plain `Sha256` function pointers implement this automatically; callers with SIMD batch
/// SHA-256 (such as `dsig_lastproof::hash::digests`) override [`Hash256::hash_chunks`].
pub trait Hash256: Sync {
    fn hash(&self, msg: &[u8]) -> Digest;

    fn hash_chunks(&self, msgs: &[u8], msg_len: usize, out: &mut [Digest]) {
        debug_assert_eq!(msgs.len(), msg_len * out.len());
        for (chunk, dst) in msgs.chunks_exact(msg_len).zip(out.iter_mut()) {
            *dst = self.hash(chunk);
        }
    }
}

impl Hash256 for Sha256 {
    #[inline(always)]
    fn hash(&self, msg: &[u8]) -> Digest {
        (self)(msg)
    }
}

pub const MIN_K: u32 = 10;
pub const MAX_K: u32 = 18;
pub const MIN_TOTAL_QUERIES: u32 = 132;
pub const MAX_QUERY_CRANKS: u32 = 16;
pub const MAX_CRANK_QUERIES: u32 = 64;
pub const LOG_INV_RATE: u32 = 4;
pub const PROOF_PREFIX: usize = 64;
pub const STATE_ACCOUNT_BYTES: usize = 448;

pub const OFF_FRAME: usize = 0;
pub const OFF_CFG: usize = 256;
pub const OFF_MOSVK_DESC: usize = 272;
pub const MOSVK_DESC_LEN: usize = 144;
pub const OFF_STRUCT_ROOT: usize = 416;
pub const OFF_WIT_ROOT: usize = 448;
pub const OFF_QUOT_ROOT: usize = 480;
pub const OFF_P1_ROUNDS: usize = 512;

const Z: E = E::ZERO;
const U: E = E::ONE;
const PAR_MIN: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WiredConfig {
    pub k: u32,
    pub num_query_cranks: u32,
    pub crank_queries: u32,
    pub log_inv_rate: u32,
}

impl WiredConfig {
    /// Default rate-`1/16`, `>= 132`-query (`< 2^-120` unique decoding) schedule per `k`
    /// tuned to stay comfortably under Solana's `1.4M` CU per-crank limit.
    pub const fn for_k(k: u32) -> Self {
        let (num_query_cranks, crank_queries) = if k <= 12 {
            (5, 27) // 135 queries
        } else if k <= 15 {
            (6, 22) // 132 queries
        } else {
            (8, 17) // 136 queries
        };
        Self {
            k,
            num_query_cranks,
            crank_queries,
            log_inv_rate: LOG_INV_RATE,
        }
    }

    pub const fn ok(self) -> bool {
        self.k >= MIN_K
            && self.k <= MAX_K
            && self.num_query_cranks >= 1
            && self.num_query_cranks <= MAX_QUERY_CRANKS
            && self.crank_queries >= 1
            && self.crank_queries <= MAX_CRANK_QUERIES
            && (self.num_query_cranks as u64) * (self.crank_queries as u64)
                >= MIN_TOTAL_QUERIES as u64
            && self.log_inv_rate == LOG_INV_RATE
    }

    pub const fn k_usize(self) -> usize {
        self.k as usize
    }
    pub const fn m(self) -> usize {
        self.k as usize + 2
    }
    pub const fn num_rows(self) -> usize {
        1usize << self.k
    }
    pub const fn num_cells(self) -> usize {
        1usize << (self.k + 2)
    }
    pub const fn num_fold2(self) -> usize {
        self.m() / 2
    }
    pub const fn has_tail1(self) -> bool {
        self.m() % 2 == 1
    }
    pub const fn num_stages(self) -> usize {
        (self.m() + 1) / 2
    }
    pub const fn num_bf_roots(self) -> usize {
        self.num_stages() - 1
    }
    pub const fn total_queries(self) -> usize {
        self.num_query_cranks as usize * self.crank_queries as usize
    }

    pub const fn off_p1_evals(self) -> usize {
        OFF_P1_ROUNDS + 72 * self.k_usize()
    }
    pub const fn off_p2_rounds(self) -> usize {
        self.off_p1_evals() + 192
    }
    pub const fn off_p2_evals(self) -> usize {
        self.off_p2_rounds() + 96 * (self.m() - 1)
    }
    pub const fn off_p3_rounds(self) -> usize {
        self.off_p2_evals() + 192
    }
    pub const fn off_p3_evals(self) -> usize {
        self.off_p3_rounds() + 48 * self.m()
    }
    pub const fn off_p4_rounds(self) -> usize {
        self.off_p3_evals() + 96
    }
    pub const fn phase4_bytes(self) -> usize {
        48 * self.m() + 32 * self.num_bf_roots()
    }
    pub const fn off_final_h(self) -> usize {
        self.off_p4_rounds() + self.phase4_bytes()
    }
    pub const fn off_batch_hashes(self) -> usize {
        self.off_final_h() + 24
    }
    pub const fn header_bytes(self) -> usize {
        self.off_batch_hashes() + 32 * self.num_query_cranks as usize
    }

    pub const fn stage_height(self, t: usize) -> usize {
        self.m() + 2 - 2 * t
    }

    pub const fn stage0_query_bytes(self) -> usize {
        384 + 96 * (self.m() + 2)
    }

    pub const fn query_entry_bytes(self) -> usize {
        let mut acc = self.stage0_query_bytes();
        let mut t = 1;
        while t < self.num_fold2() {
            acc += 96 + 32 * self.stage_height(t);
            t += 1;
        }
        if self.has_tail1() {
            acc += 48 + 32 * 4;
        }
        acc
    }

    pub const fn crank_batch_bytes(self) -> usize {
        self.crank_queries as usize * self.query_entry_bytes()
    }

    pub const fn payload_bytes(self) -> usize {
        self.header_bytes() + self.num_query_cranks as usize * self.crank_batch_bytes()
    }

    pub fn to_bytes(self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..4].copy_from_slice(&self.k.to_le_bytes());
        out[4..8].copy_from_slice(&self.num_query_cranks.to_le_bytes());
        out[8..12].copy_from_slice(&self.crank_queries.to_le_bytes());
        out[12..16].copy_from_slice(&self.log_inv_rate.to_le_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() < 16 {
            return None;
        }
        Some(Self {
            k: u32::from_le_bytes(b[0..4].try_into().ok()?),
            num_query_cranks: u32::from_le_bytes(b[4..8].try_into().ok()?),
            crank_queries: u32::from_le_bytes(b[8..12].try_into().ok()?),
            log_inv_rate: u32::from_le_bytes(b[12..16].try_into().ok()?),
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Config,
    Layout,
    Key,
    PublicFrame(usize),
    Gate(usize),
    Wiring(usize),
    ZeroDenominator,
    Sumcheck(u8),
    Batch(usize),
    Opening,
}

/// Canonical 144-byte 8-slot `MOSDESC1` descriptor for `2^k`-row sparse-wired circuits.
pub fn descriptor(k: u32) -> [u8; MOSVK_DESC_LEN] {
    let mut d = [0u8; MOSVK_DESC_LEN];
    d[0..8].copy_from_slice(b"MOSDESC1");
    d[8..12].copy_from_slice(&(k + 3).to_le_bytes());
    d[12..16].copy_from_slice(&8u32.to_le_bytes());
    let stride = 1u64 << k;
    for i in 0..8u32 {
        let off = 16 + 16 * i as usize;
        d[off..off + 4].copy_from_slice(&i.to_le_bytes());
        d[off + 4..off + 8].copy_from_slice(&k.to_le_bytes());
        d[off + 8..off + 16].copy_from_slice(&(u64::from(i) * stride).to_le_bytes());
    }
    d
}

/// Derive the 32-byte `SSQBWIR1` `decider_key_id` pinned into `state[8..40)`.
pub fn derive_key_id(hash: Sha256, cfg_desc_root_192: &[u8]) -> Digest {
    derive_key_id_with(&hash, cfg_desc_root_192)
}

fn derive_key_id_with<H: Hash256 + ?Sized>(hasher: &H, cfg_desc_root_192: &[u8]) -> Digest {
    debug_assert_eq!(cfg_desc_root_192.len(), 192);
    let mut buf = [0u8; 32 + 192];
    buf[0..8].copy_from_slice(b"SSQBWIR1");
    buf[32..].copy_from_slice(cfg_desc_root_192);
    hasher.hash(&buf)
}

#[inline(always)]
fn elem(bytes: &[u8]) -> E {
    E::from_bytes(bytes[..24].try_into().unwrap())
}

#[inline(always)]
fn tower_word(w: u64) -> E {
    E([w, 0, 0])
}

fn frame_pub_table(frame: &Frame) -> [E; 32] {
    core::array::from_fn(|i| {
        tower_word(u64::from_le_bytes(
            frame[8 * i..8 * i + 8].try_into().unwrap(),
        ))
    })
}

fn absorb(hash: Sha256, digest: &mut Digest, msg: &[u8]) -> E {
    absorb_with(&hash, digest, msg)
}

fn absorb_with<H: Hash256 + ?Sized>(hasher: &H, digest: &mut Digest, msg: &[u8]) -> E {
    let mut buf = Vec::with_capacity(32 + msg.len());
    buf.extend_from_slice(digest);
    buf.extend_from_slice(msg);
    *digest = hasher.hash(&buf);
    elem(digest)
}

#[inline(always)]
fn step_digest(hash: Sha256, digest: &mut Digest) -> E {
    step_digest_with(&hash, digest)
}

#[inline(always)]
fn step_digest_with<H: Hash256 + ?Sized>(hasher: &H, digest: &mut Digest) -> E {
    *digest = hasher.hash(digest);
    elem(digest)
}

fn fold_vec(v: &mut Vec<E>, r: E) {
    let half = v.len() / 2;
    if half >= PAR_MIN {
        let pre = PreMulExt3::new(r);
        let mut next = vec![Z; half];
        let src: &[E] = v;
        par::for_each_chunk_mut(&mut next, PAR_MIN, |start, chunk| {
            for (k, out) in chunk.iter_mut().enumerate() {
                let i = start + k;
                let a = src[2 * i];
                *out = a ^ pre.mul(a ^ src[2 * i + 1]);
            }
        });
        *v = next;
    } else {
        for i in 0..half {
            let a = v[2 * i];
            v[i] = a + r * (a + v[2 * i + 1]);
        }
        v.truncate(half);
    }
}

fn mle_small(mut v: Vec<E>, point: &[E]) -> E {
    for &r in point {
        fold_vec(&mut v, r);
    }
    v[0]
}

#[inline(always)]
fn horner4(r: E, e0: E, e1: E, e2: E, e3: E) -> E {
    e0 + r * (e1 + r * (e2 + r * e3))
}

#[inline(always)]
fn eq_poly(a: &[E], b: &[E]) -> E {
    debug_assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b)
        .fold(U, |acc, (&x, &y)| acc * (U + x + y))
}

fn eq_pub_point(tau_gate: &[E], rg: &[E]) -> E {
    let low = eq_poly(&tau_gate[..5], &rg[..5]);
    rg[5..].iter().fold(low, |acc, &rj| acc * (U + rj))
}

fn eq_unit1(z: &[E]) -> E {
    z[1..].iter().fold(z[0], |acc, &zj| acc * (U + zj))
}

fn eval_id_even(xp: &[E]) -> E {
    xp.iter().enumerate().fold(Z, |acc, (j, &xj)| {
        acc + xj * tower_word(1u64 << (j + 1))
    })
}

fn build_eq_table(point: &[E]) -> Vec<E> {
    let mut tab = vec![U];
    // Iterate MSB-to-LSB so `point[0]` lands on bit 0 (LSB-first matching `mleEvalPoly` / `eqPolyEval`).
    for &r in point.iter().rev() {
        let len = tab.len();
        let mut next = vec![Z; 2 * len];
        let one_plus_r = U + r;
        if len >= PAR_MIN {
            let pre0 = PreMulExt3::new(one_plus_r);
            let pre1 = PreMulExt3::new(r);
            let src: &[E] = &tab;
            par::for_each_chunk_mut(&mut next, PAR_MIN * 2, |start, chunk| {
                // `start` may be odd? Align by iterating indices directly
                for (off, dst) in chunk.iter_mut().enumerate() {
                    let idx = start + off;
                    let base = src[idx >> 1];
                    *dst = if idx & 1 == 0 {
                        pre0.mul(base)
                    } else {
                        pre1.mul(base)
                    };
                }
            });
        } else {
            for (i, &val) in tab.iter().enumerate() {
                next[2 * i] = one_plus_r * val;
                next[2 * i + 1] = r * val;
            }
        }
        tab = next;
    }
    tab
}

/// Build `eq((tau[0..5], 0..0), r)` table of length `2^k`: only first `32` entries are nonzero!
fn build_eq_pub_table(tau5: &[E], k: usize) -> Vec<E> {
    let mut tab = vec![Z; 1usize << k];
    let low = build_eq_table(tau5);
    tab[..32].copy_from_slice(&low);
    tab
}

/// 20-level normalized Wiedemann subspace twiddle basis (`2^{24}` domain, all entries in `T_5 = u32`).
pub struct Domain20([[u32; 23]; 20]);

impl Domain20 {
    pub fn new() -> Self {
        let mut rows = [[0u32; 23]; 20];
        for b in 0..23 {
            rows[0][b] = 2u32 << b;
        }
        let qmap = |x: GF2_64| x.square() + x;
        for s in 1..20 {
            let inv = qmap(GF2_64(rows[s - 1][0] as u64)).inverse();
            for b in 0..23 - s {
                let v = qmap(GF2_64(rows[s - 1][b + 1] as u64)) * inv;
                debug_assert!(v.0 < (1u64 << 32));
                rows[s][b] = v.0 as u32;
            }
        }
        Self(rows)
    }

    #[inline(always)]
    pub fn twiddle_u32(&self, s: usize, mut j: usize) -> u32 {
        let mut x = 0u32;
        while j != 0 {
            x ^= self.0[s][j.trailing_zeros() as usize];
            j &= j - 1;
        }
        x
    }

    #[inline(always)]
    pub fn point(&self, s: usize, j: usize) -> E {
        E([self.twiddle_u32(s, j) as u64, 0, 0])
    }

    /// In-place multilinear-to-monomial XOR transform (`2^n` elements).
    pub fn xor_transform(tab: &mut [E]) {
        let len = tab.len();
        debug_assert!(len.is_power_of_two());
        let n = len.trailing_zeros() as usize;
        for bit in 0..n {
            let step = 1usize << bit;
            if len >= PAR_MIN * 4 && step <= len / 4 {
                par::for_each_aligned_chunk_mut(tab, 2 * step, PAR_MIN * 2, |_, chunk| {
                    for blk in chunk.chunks_exact_mut(2 * step) {
                        let (lo, hi) = blk.split_at_mut(step);
                        for (a, b) in lo.iter().zip(hi.iter_mut()) {
                            *b ^= *a;
                        }
                    }
                });
            } else {
                for blk in tab.chunks_exact_mut(2 * step) {
                    let (lo, hi) = blk.split_at_mut(step);
                    for (a, b) in lo.iter().zip(hi.iter_mut()) {
                        *b ^= *a;
                    }
                }
            }
        }
    }

    /// Compute coset `c ∈ 0..16` (slice `[c * 2^n .. (c + 1) * 2^n)`) of `basefoldEncode20(s, n, tab)`
    /// into `buf` from the ALREADY XOR-transformed table `xored` (length `2^n`)!
    /// Uses `O(2^n)` memory (`16x` less than the full codeword!).
    pub fn encode_coset_from_xored(&self, s: usize, xored: &[E], c: usize, buf: &mut [E]) {
        #[inline(always)]
        fn butterfly_slice(lo_s: &mut [E], hi_s: &mut [E], tw: u32) {
            if tw == 0 {
                for (a, d) in lo_s.iter().zip(hi_s.iter_mut()) {
                    *d ^= *a;
                }
            } else if tw == 1 {
                for (a, d) in lo_s.iter_mut().zip(hi_s.iter_mut()) {
                    let t = *a;
                    *a = t ^ *d;
                    *d = t;
                }
            } else {
                for (a, d) in lo_s.iter_mut().zip(hi_s.iter_mut()) {
                    let lo = *a ^ d.mul_twiddle(tw);
                    *a = lo;
                    *d ^= lo;
                }
            }
        }
        let len = xored.len();
        debug_assert_eq!(buf.len(), len);
        debug_assert!(len.is_power_of_two());
        let n = len.trailing_zeros() as usize;
        buf.copy_from_slice(xored);
        for step in 0..n {
            let lvl = s + n - 1 - step;
            let bit = n - 1 - step;
            let half = 1usize << bit;
            let blk_len = 2 * half;
            let num_blocks = 1usize << step;
            if num_blocks >= 8 && len >= PAR_MIN * 4 {
                par::for_each_aligned_chunk_mut(buf, blk_len, PAR_MIN * 2, |start_elem, chunk| {
                    let start_blk = start_elem / blk_len;
                    for (bi, blk) in chunk.chunks_exact_mut(blk_len).enumerate() {
                        let tw = self.twiddle_u32(lvl, (c << step) | (start_blk + bi));
                        let (lo_s, hi_s) = blk.split_at_mut(half);
                        butterfly_slice(lo_s, hi_s, tw);
                    }
                });
            } else {
                for block_idx in 0..num_blocks {
                    let tw = self.twiddle_u32(lvl, (c << step) | block_idx);
                    let base = block_idx * blk_len;
                    if half >= PAR_MIN * 2 {
                        par::for_each_block_pair_mut(
                            &mut buf[base..base + blk_len],
                            blk_len,
                            PAR_MIN,
                            |_, lo_s, hi_s| butterfly_slice(lo_s, hi_s, tw),
                        );
                    } else {
                        let (lo_s, hi_s) = buf[base..base + blk_len].split_at_mut(half);
                        butterfly_slice(lo_s, hi_s, tw);
                    }
                }
            }
        }
    }

    /// Reference recursive encoder matching `WiredSpec.basefoldEncode20` (for testing).
    #[cfg(test)]
    pub fn encode_ref(&self, s: usize, v: &[E]) -> Vec<E> {
        if v.len() == 1 {
            return vec![v[0]; 16];
        }
        let ev: Vec<E> = v.chunks_exact(2).map(|p| p[0]).collect();
        let df: Vec<E> = v.chunks_exact(2).map(|p| p[0] + p[1]).collect();
        let ce = self.encode_ref(s + 1, &ev);
        let co = self.encode_ref(s + 1, &df);
        let mut out = Vec::with_capacity(2 * ce.len());
        for (j, (a, d)) in ce.into_iter().zip(co).enumerate() {
            let lo = a + self.point(s, j) * d;
            out.extend([lo, lo + d]);
        }
        out
    }
}

/// Hash a slice of leaves (in parallel batches) and reduce to a binary Merkle tree (`levels[0]` = leaves).
fn build_subtree_levels<H: Hash256 + ?Sized>(hasher: &H, leaves: Vec<Digest>) -> Vec<Vec<Digest>> {
    let mut levels = vec![leaves];
    while levels.last().unwrap().len() > 1 {
        let prev = levels.last().unwrap();
        let half = prev.len() / 2;
        let flat = prev.as_flattened();
        let mut next = vec![[0u8; 32]; half];
        if half >= 256 {
            par::for_each_chunk_mut(&mut next, 256, |start, chunk| {
                let bytes = &flat[64 * start..64 * (start + chunk.len())];
                hasher.hash_chunks(bytes, 64, chunk);
            });
        } else {
            hasher.hash_chunks(flat, 64, &mut next);
        }
        levels.push(next);
    }
    levels
}

/// Reduce `leaves` in-place to its Merkle root using only two buffers (no full tree retained).
fn build_subtree_root<H: Hash256 + ?Sized>(hasher: &H, mut cur: Vec<Digest>, scratch: &mut Vec<Digest>) -> Digest {
    while cur.len() > 1 {
        let half = cur.len() / 2;
        scratch.resize(half, [0u8; 32]);
        let flat = cur.as_flattened();
        if half >= 256 {
            par::for_each_chunk_mut(scratch, 256, |start, chunk| {
                let bytes = &flat[64 * start..64 * (start + chunk.len())];
                hasher.hash_chunks(bytes, 64, chunk);
            });
        } else {
            hasher.hash_chunks(flat, 64, scratch);
        }
        core::mem::swap(&mut cur, scratch);
    }
    cur[0]
}

fn hash_coset_leaves<H: Hash256 + ?Sized>(
    hasher: &H,
    cw: &[E],
    leaf_elems: usize,
    leaf_hashes: &mut [Digest],
) {
    let leaf_bytes = 24 * leaf_elems;
    let leaves_per_coset = leaf_hashes.len();
    if leaves_per_coset >= 256 {
        par::for_each_chunk_mut(leaf_hashes, 256, |start, chunk| {
            let mut raw = vec![0u8; chunk.len() * leaf_bytes];
            for k in 0..chunk.len() {
                let li = start + k;
                let dst = &mut raw[k * leaf_bytes..(k + 1) * leaf_bytes];
                for j in 0..leaf_elems {
                    dst[24 * j..24 * (j + 1)]
                        .copy_from_slice(&cw[li * leaf_elems + j].to_bytes());
                }
            }
            hasher.hash_chunks(&raw, leaf_bytes, chunk);
        });
    } else {
        let mut raw = vec![0u8; leaves_per_coset * leaf_bytes];
        for li in 0..leaves_per_coset {
            let dst = &mut raw[li * leaf_bytes..(li + 1) * leaf_bytes];
            for j in 0..leaf_elems {
                dst[24 * j..24 * (j + 1)]
                    .copy_from_slice(&cw[li * leaf_elems + j].to_bytes());
            }
        }
        hasher.hash_chunks(&raw, leaf_bytes, leaf_hashes);
    }
}

fn hash_paired_leaves<H: Hash256 + ?Sized>(
    hasher: &H,
    cp: &[E],
    cg: &[E],
    leaf_hashes: &mut [Digest],
) {
    let leaves_per_coset = leaf_hashes.len();
    if leaves_per_coset >= 256 {
        par::for_each_chunk_mut(leaf_hashes, 256, |start, chunk| {
            let mut raw = vec![0u8; chunk.len() * 192];
            for k in 0..chunk.len() {
                let li = start + k;
                let dst = &mut raw[k * 192..(k + 1) * 192];
                for j in 0..4 {
                    dst[24 * j..24 * (j + 1)].copy_from_slice(&cp[4 * li + j].to_bytes());
                    dst[96 + 24 * j..96 + 24 * (j + 1)]
                        .copy_from_slice(&cg[4 * li + j].to_bytes());
                }
            }
            hasher.hash_chunks(&raw, 192, chunk);
        });
    } else {
        let mut raw = vec![0u8; leaves_per_coset * 192];
        for li in 0..leaves_per_coset {
            let dst = &mut raw[li * 192..(li + 1) * 192];
            for j in 0..4 {
                dst[24 * j..24 * (j + 1)].copy_from_slice(&cp[4 * li + j].to_bytes());
                dst[96 + 24 * j..96 + 24 * (j + 1)].copy_from_slice(&cg[4 * li + j].to_bytes());
            }
        }
        hasher.hash_chunks(&raw, 192, leaf_hashes);
    }
}

/// 16-coset streaming Merkle commitment (`~1 KB` stored instead of `268 MB`!).
/// Holds the 4 top Merkle levels (`top_levels[0]` = 16 coset roots, `top_levels[4][0]` = root)
/// plus the XOR-transformed multilinear table (`2^n` elements = `25 MB` at `k = 18`).
#[derive(Clone)]
struct CosetCommitment {
    level: usize,
    leaf_elems: usize, // 4 for fold2 stages, 2 for odd-m tail stage
    xored: Vec<E>,
    top_levels: Vec<Vec<Digest>>, // len 5: [16, 8, 4, 2, 1]
}

impl CosetCommitment {
    fn commit<H: Hash256 + ?Sized>(
        hasher: &H,
        domain: &Domain20,
        level: usize,
        leaf_elems: usize,
        table: &[E],
    ) -> Self {
        let mut xored = table.to_vec();
        Domain20::xor_transform(&mut xored);
        let n = xored.len();
        let leaves_per_coset = n / leaf_elems;
        debug_assert!(leaves_per_coset >= 1);
        let mut buf = vec![Z; n];
        let mut scratch = Vec::with_capacity(leaves_per_coset / 2);
        let mut coset_roots = vec![[0u8; 32]; 16];
        for (c, root_slot) in coset_roots.iter_mut().enumerate() {
            domain.encode_coset_from_xored(level, &xored, c, &mut buf);
            let mut leaf_hashes = vec![[0u8; 32]; leaves_per_coset];
            hash_coset_leaves(hasher, &buf, leaf_elems, &mut leaf_hashes);
            *root_slot = build_subtree_root(hasher, leaf_hashes, &mut scratch);
        }
        let top_levels = build_subtree_levels(hasher, coset_roots);
        Self {
            level,
            leaf_elems,
            xored,
            top_levels,
        }
    }

    fn root(&self) -> Digest {
        self.top_levels.last().unwrap()[0]
    }

    /// Open a batch of leaf indices `indices` (each `< 16 * leaves_per_coset`), returning one
    /// serialized `(leaf_bytes || sibling_hashes)` byte vector per query in the exact order of `indices`.
    fn open_batch<H: Hash256 + ?Sized>(
        &self,
        hasher: &H,
        domain: &Domain20,
        indices: &[usize],
    ) -> Vec<Vec<u8>> {
        let n = self.xored.len();
        let leaves_per_coset = n / self.leaf_elems;
        let local_depth = leaves_per_coset.trailing_zeros() as usize;
        let leaf_bytes = 24 * self.leaf_elems;
        let entry_len = leaf_bytes + 32 * (local_depth + 4);
        let mut by_coset: [Vec<(usize, usize)>; 16] = Default::default();
        for (qi, &idx) in indices.iter().enumerate() {
            let c = idx >> local_depth;
            let local = idx & (leaves_per_coset - 1);
            by_coset[c].push((qi, local));
        }
        let mut out = vec![Vec::new(); indices.len()];
        let mut buf = vec![Z; n];
        for c in 0..16 {
            if by_coset[c].is_empty() {
                continue;
            }
            domain.encode_coset_from_xored(self.level, &self.xored, c, &mut buf);
            let mut leaf_hashes = vec![[0u8; 32]; leaves_per_coset];
            hash_coset_leaves(hasher, &buf, self.leaf_elems, &mut leaf_hashes);
            let sub = build_subtree_levels(hasher, leaf_hashes);
            for &(qi, local) in &by_coset[c] {
                let mut bytes = Vec::with_capacity(entry_len);
                for j in 0..self.leaf_elems {
                    bytes.extend_from_slice(&buf[local * self.leaf_elems + j].to_bytes());
                }
                let mut cur = local;
                for lvl in &sub[..local_depth] {
                    bytes.extend_from_slice(&lvl[cur ^ 1]);
                    cur >>= 1;
                }
                let mut top_idx = c;
                for lvl in &self.top_levels[..4] {
                    bytes.extend_from_slice(&lvl[top_idx ^ 1]);
                    top_idx >>= 1;
                }
                out[qi] = bytes;
            }
        }
        out
    }
}

/// 16-coset streaming paired structure commitment (`192 B` leaves = `S_perm` 4-tuple || `S_gate` 4-tuple).
#[derive(Clone)]
struct PairedStructCommitment {
    xored_perm: Vec<E>,
    xored_gate: Vec<E>,
    top_levels: Vec<Vec<Digest>>,
}

impl PairedStructCommitment {
    fn commit<H: Hash256 + ?Sized>(
        hasher: &H,
        domain: &Domain20,
        s_perm: &[E],
        s_gate: &[E],
    ) -> Self {
        debug_assert_eq!(s_perm.len(), s_gate.len());
        let mut xored_perm = s_perm.to_vec();
        let mut xored_gate = s_gate.to_vec();
        Domain20::xor_transform(&mut xored_perm);
        Domain20::xor_transform(&mut xored_gate);
        let n = xored_perm.len();
        let leaves_per_coset = n / 4;
        let mut buf_p = vec![Z; n];
        let mut buf_g = vec![Z; n];
        let mut scratch = Vec::with_capacity(leaves_per_coset / 2);
        let mut coset_roots = vec![[0u8; 32]; 16];
        for (c, root_slot) in coset_roots.iter_mut().enumerate() {
            domain.encode_coset_from_xored(0, &xored_perm, c, &mut buf_p);
            domain.encode_coset_from_xored(0, &xored_gate, c, &mut buf_g);
            let mut leaf_hashes = vec![[0u8; 32]; leaves_per_coset];
            hash_paired_leaves(hasher, &buf_p, &buf_g, &mut leaf_hashes);
            *root_slot = build_subtree_root(hasher, leaf_hashes, &mut scratch);
        }
        let top_levels = build_subtree_levels(hasher, coset_roots);
        Self {
            xored_perm,
            xored_gate,
            top_levels,
        }
    }

    fn root(&self) -> Digest {
        self.top_levels.last().unwrap()[0]
    }

    fn open_batch<H: Hash256 + ?Sized>(
        &self,
        hasher: &H,
        domain: &Domain20,
        indices: &[usize],
    ) -> Vec<Vec<u8>> {
        let n = self.xored_perm.len();
        let leaves_per_coset = n / 4;
        let local_depth = leaves_per_coset.trailing_zeros() as usize;
        let entry_len = 192 + 32 * (local_depth + 4);
        let mut by_coset: [Vec<(usize, usize)>; 16] = Default::default();
        for (qi, &idx) in indices.iter().enumerate() {
            let c = idx >> local_depth;
            let local = idx & (leaves_per_coset - 1);
            by_coset[c].push((qi, local));
        }
        let mut out = vec![Vec::new(); indices.len()];
        let mut buf_p = vec![Z; n];
        let mut buf_g = vec![Z; n];
        for c in 0..16 {
            if by_coset[c].is_empty() {
                continue;
            }
            domain.encode_coset_from_xored(0, &self.xored_perm, c, &mut buf_p);
            domain.encode_coset_from_xored(0, &self.xored_gate, c, &mut buf_g);
            let mut leaf_hashes = vec![[0u8; 32]; leaves_per_coset];
            hash_paired_leaves(hasher, &buf_p, &buf_g, &mut leaf_hashes);
            let sub = build_subtree_levels(hasher, leaf_hashes);
            for &(qi, local) in &by_coset[c] {
                let mut bytes = Vec::with_capacity(entry_len);
                for j in 0..4 {
                    bytes.extend_from_slice(&buf_p[4 * local + j].to_bytes());
                }
                for j in 0..4 {
                    bytes.extend_from_slice(&buf_g[4 * local + j].to_bytes());
                }
                let mut cur = local;
                for lvl in &sub[..local_depth] {
                    bytes.extend_from_slice(&lvl[cur ^ 1]);
                    cur >>= 1;
                }
                let mut top_idx = c;
                for lvl in &self.top_levels[..4] {
                    bytes.extend_from_slice(&lvl[top_idx ^ 1]);
                    top_idx >>= 1;
                }
                out[qi] = bytes;
            }
        }
        out
    }
}

/// Sparse-wired `2^k`-gate `GF(2^192)` circuit.
#[derive(Clone)]
pub struct WiredCircuit {
    pub cfg: WiredConfig,
    /// Bijection `sigma` on `0..4N` (`4N = 2^{k+2}`).
    pub sigma: Vec<u32>,
    /// `4N` fixed gate coefficients: `K[0..N] || S_out[0..N] || q_A[0..N] || q_C[0..N]`.
    pub s_gate: Vec<E>,
}

/// Reusable keygen artifact (committed ONCE offline for a fixed circuit).
pub struct WiredProverKey {
    pub circuit: WiredCircuit,
    s_perm: Vec<E>,
    struct_commit: PairedStructCommitment,
    pub struct_root0: Digest,
    pub key_id: Digest,
}

/// Ergonomic builder for sparse-wired `2^k`-gate `GF(2^192)` circuits.
/// Wires `0..32` are bound to the 32 LE `u64` words of `RootPublicFrame`;
/// wire `32` is pinned to `0` and wire `33` is pinned to `1`.
#[derive(Clone)]
pub struct WiredCircuitBuilder {
    k: u32,
    n: usize,
    addr_a: Vec<u32>,
    addr_b: Vec<u32>,
    addr_c: Vec<u32>,
    k_const: Vec<E>,
    s_out: Vec<E>,
    q_a: Vec<E>,
    q_c: Vec<E>,
    next_row: usize,
}

impl WiredCircuitBuilder {
    pub const ZERO_WIRE: u32 = 32;
    pub const ONE_WIRE: u32 = 33;

    pub fn new(k: u32) -> Self {
        assert!((MIN_K..=MAX_K).contains(&k));
        let n = 1usize << k;
        let mut b = Self {
            k,
            n,
            addr_a: vec![Self::ZERO_WIRE; n],
            addr_b: vec![Self::ZERO_WIRE; n],
            addr_c: vec![Self::ZERO_WIRE; n],
            k_const: vec![Z; n],
            s_out: vec![Z; n],
            q_a: vec![Z; n],
            q_c: vec![Z; n],
            next_row: 34, // 0..32 public frame, 32 = ZERO, 33 = ONE
        };
        // Row 32 asserts W[32] == 0: 0*0 + 0 + 0 + 1*W[32] + 0 = 0
        b.s_out[32] = U;
        // Row 33 asserts W[33] == 1: 0*0 + 0 + 0 + 1*W[33] + 1 = 0
        b.s_out[33] = U;
        b.k_const[33] = U;
        b
    }

    pub fn next_wire(&self) -> usize {
        self.next_row
    }

    /// Add a gate row computing `W[r] = A*B + q_a*A + q_c*C + k_const` (when `s_out = 1`),
    /// or asserting `A*B + q_a*A + q_c*C + k_const = 0` (when `s_out = 0`). Returns row index `r`.
    #[allow(clippy::too_many_arguments)]
    pub fn add_row(
        &mut self,
        a: u32,
        b: u32,
        c: u32,
        k_const: E,
        s_out: E,
        q_a: E,
        q_c: E,
    ) -> u32 {
        let r = self.next_row;
        assert!(r < self.n, "circuit exceeded 2^{} rows", self.k);
        self.addr_a[r] = a;
        self.addr_b[r] = b;
        self.addr_c[r] = c;
        self.k_const[r] = k_const;
        self.s_out[r] = s_out;
        self.q_a[r] = q_a;
        self.q_c[r] = q_c;
        self.next_row += 1;
        r as u32
    }

    /// Add a fused multiply-add gate `W[r] = W[a]*W[b] + q_a*W[a] + q_c*W[c] + k_const`.
    pub fn add_fma(&mut self, a: u32, b: u32, c: u32, k_const: E, q_a: E, q_c: E) -> u32 {
        self.add_row(a, b, c, k_const, U, q_a, q_c)
    }

    /// Add a pure linear gate `W[r] = q_a*W[a] + q_c*W[c] + k_const` (wires `b` to `ZERO_WIRE`).
    pub fn add_lin(&mut self, a: u32, c: u32, k_const: E, q_a: E, q_c: E) -> u32 {
        self.add_row(a, Self::ZERO_WIRE, c, k_const, U, q_a, q_c)
    }

    /// Add an assertion row `W[a]*W[b] + q_a*W[a] + q_c*W[c] + k_const == 0` (`s_out = 0`).
    pub fn add_assert(&mut self, a: u32, b: u32, c: u32, k_const: E, q_a: E, q_c: E) -> u32 {
        self.add_row(a, b, c, k_const, Z, q_a, q_c)
    }

    /// Add an unconstrained non-deterministic advice/witness wire (returns its row index `r`).
    pub fn add_advice(&mut self) -> u32 {
        self.add_row(Self::ZERO_WIRE, Self::ZERO_WIRE, Self::ZERO_WIRE, Z, Z, Z, Z)
    }

    /// Assert that `W[wire]` is Boolean (`W[wire] * W[wire] + W[wire] == 0` in characteristic 2,
    /// forcing `W[wire] ∈ {0, 1}` inside `GF(2^192)`).
    pub fn add_bit_assert(&mut self, wire: u32) -> u32 {
        self.add_assert(wire, wire, Self::ZERO_WIRE, Z, U, Z)
    }

    /// Assert equality `W[a] == W[c]` (`W[a] + W[c] == 0` in characteristic 2).
    pub fn add_eq_assert(&mut self, a: u32, c: u32) -> u32 {
        self.add_assert(a, Self::ZERO_WIRE, c, Z, U, U)
    }

    /// Compute bitwise AND `W[r] = W[a] * W[b]` on Boolean wires.
    pub fn add_bit_and(&mut self, a: u32, b: u32) -> u32 {
        self.add_fma(a, b, Self::ZERO_WIRE, Z, Z, Z)
    }

    /// Compute bitwise XOR `W[r] = W[a] + W[b]` on Boolean wires.
    pub fn add_bit_xor(&mut self, a: u32, b: u32) -> u32 {
        self.add_lin(a, b, Z, U, U)
    }

    /// Bit-decompose a 64-bit `GF2_64` word wire `word_wire` into 64 private advice bit wires
    /// constrained by `b[i] * (b[i] + 1) == 0` and linearly packed `Σ_{i=0}^{63} (2^i) * b[i] == W[word_wire]`
    /// (in the Wiedemann tower basis `e_i = Ext3([1 << i, 0, 0])`).
    /// Returns the 64 bit wire indices `bits[0..64]` whose values must be supplied in `advice`.
    pub fn decompose_word_64(&mut self, word_wire: u32) -> [u32; 64] {
        let mut bits = [0u32; 64];
        for b in &mut bits {
            let w = self.add_advice();
            self.add_bit_assert(w);
            *b = w;
        }
        // Pack 2 bits per linear row into 32 pair sums, then sum into `word_wire`.
        let mut acc = Self::ZERO_WIRE;
        for i in 0..64usize {
            let coeff = E([1u64 << i, 0, 0]);
            acc = self.add_lin(acc, bits[i], Z, U, coeff);
        }
        self.add_eq_assert(acc, word_wire);
        bits
    }

    /// Lower a 4-input `K192` arithmetic gate `[sv] V = r0*r1 + r2 + r3 + kappa` (in Wiedemann
    /// tower basis; callers lowering polynomial-basis `Dsig.LastProof.Wired` `kappa: u64` constants
    /// must convert via `semvm::machine::to_tower` before constructing `E([tower_u64, 0, 0])`)
    /// into 1 or 2 `SSQBWIR1` rows. Returns the output wire when `sv = true`, or assertion row
    /// when `sv = false`.
    pub fn add_k192_gate(
        &mut self,
        r0: u32,
        r1: u32,
        r2: u32,
        r3: u32,
        kappa: E,
        sv: bool,
    ) -> u32 {
        if r3 == Self::ZERO_WIRE {
            self.add_row(r0, r1, r2, kappa, if sv { U } else { Z }, Z, U)
        } else {
            let sum = self.add_lin(r2, r3, kappa, U, U);
            self.add_row(r0, r1, sum, Z, if sv { U } else { Z }, Z, U)
        }
    }

    /// Helper: append the 64 Boolean advice assignments for a `u64` word returned by [`Self::decompose_word_64`].
    pub fn push_word_bits_advice(advice: &mut Vec<(u32, E)>, bits: &[u32; 64], word: u64) {
        for (i, &w) in bits.iter().enumerate() {
            advice.push((w, if (word >> i) & 1 != 0 { U } else { Z }));
        }
    }

    /// Finalize into a `WiredCircuit` with exact bijection cycle decomposition `sigma[0..4N]`.
    pub fn finish(self, cfg: WiredConfig) -> Result<WiredCircuit, Error> {
        if !cfg.ok() || cfg.k != self.k {
            return Err(Error::Config);
        }
        let n = self.n;
        let mut buckets: Vec<Vec<u32>> = (0..n).map(|w| vec![w as u32]).collect();
        for r in 0..n {
            buckets[self.addr_a[r] as usize].push((n + r) as u32);
            buckets[self.addr_b[r] as usize].push((2 * n + r) as u32);
            buckets[self.addr_c[r] as usize].push((3 * n + r) as u32);
        }
        let mut sigma = vec![0u32; 4 * n];
        for cycle in buckets {
            let len = cycle.len();
            for i in 0..len {
                sigma[cycle[i] as usize] = cycle[(i + 1) % len];
            }
        }
        let mut s_gate = Vec::with_capacity(4 * n);
        s_gate.extend_from_slice(&self.k_const);
        s_gate.extend_from_slice(&self.s_out);
        s_gate.extend_from_slice(&self.q_a);
        s_gate.extend_from_slice(&self.q_c);
        Ok(WiredCircuit { cfg, sigma, s_gate })
    }

    /// Evaluate the circuit forward on `frame` and optional advice assignments, returning full `4N` witness `V`.
    pub fn eval_witness(&self, frame: &Frame, advice: &[(u32, E)]) -> Vec<E> {
        let n = self.n;
        let pub_words = frame_pub_table(frame);
        let mut w = vec![Z; n];
        w[..32].copy_from_slice(&pub_words);
        w[32] = Z;
        w[33] = U;
        for &(wire, val) in advice {
            w[wire as usize] = val;
        }
        for r in 34..self.next_row {
            if self.s_out[r] == U {
                let a = w[self.addr_a[r] as usize];
                let b = w[self.addr_b[r] as usize];
                let c = w[self.addr_c[r] as usize];
                w[r] = a * b + self.q_a[r] * a + self.q_c[r] * c + self.k_const[r];
            }
        }
        let mut v = vec![Z; 4 * n];
        v[..n].copy_from_slice(&w);
        for r in 0..n {
            v[n + r] = w[self.addr_a[r] as usize];
            v[2 * n + r] = w[self.addr_b[r] as usize];
            v[3 * n + r] = w[self.addr_c[r] as usize];
        }
        v
    }
}

impl WiredCircuit {
    /// Build `S_perm` (`4N` elements): `S_perm[p] = towerWordElem(sigma[p])`.
    pub fn s_perm(&self) -> Vec<E> {
        self.sigma.iter().map(|&p| tower_word(p as u64)).collect()
    }

    /// Check all satisfaction predicates (public frame, all `2^k` gates, all `4*2^k` wiring edges).
    pub fn check_witness(&self, frame: &Frame, v: &[E]) -> Result<(), Error> {
        let n = self.cfg.num_rows();
        if v.len() != 4 * n {
            return Err(Error::Layout);
        }
        let pub_w = frame_pub_table(frame);
        for i in 0..32 {
            if v[i] != pub_w[i] {
                return Err(Error::PublicFrame(i));
            }
        }
        for r in 0..n {
            let w = v[r];
            let a = v[n + r];
            let b = v[2 * n + r];
            let c = v[3 * n + r];
            let k = self.s_gate[r];
            let s = self.s_gate[n + r];
            let qa = self.s_gate[2 * n + r];
            let qc = self.s_gate[3 * n + r];
            if a * b + qa * a + qc * c + s * w + k != Z {
                return Err(Error::Gate(r));
            }
        }
        for p in 0..4 * n {
            if v[p] != v[self.sigma[p] as usize] {
                return Err(Error::Wiring(p));
            }
        }
        Ok(())
    }
}

impl WiredProverKey {
    /// Keygen (run ONCE offline per circuit): commits `S_perm` and `S_gate` into `struct_root0`
    /// and derives the 32-byte `SSQBWIR1` `decider_key_id`.
    pub fn new(hash: Sha256, circuit: WiredCircuit) -> Result<Self, Error> {
        Self::new_with(&hash, circuit)
    }

    /// Keygen using a batch-capable [`Hash256`] backend (e.g. AVX-512 / SHA-NI `digests`).
    pub fn new_with<H: Hash256 + ?Sized>(hasher: &H, circuit: WiredCircuit) -> Result<Self, Error> {
        if !circuit.cfg.ok() {
            return Err(Error::Config);
        }
        let m_cells = circuit.cfg.num_cells();
        if circuit.sigma.len() != m_cells || circuit.s_gate.len() != m_cells {
            return Err(Error::Layout);
        }
        let domain = Domain20::new();
        let s_perm = circuit.s_perm();
        let struct_commit = PairedStructCommitment::commit(hasher, &domain, &s_perm, &circuit.s_gate);
        let struct_root0 = struct_commit.root();
        let mut reg = [0u8; 192];
        reg[0..16].copy_from_slice(&circuit.cfg.to_bytes());
        reg[16..160].copy_from_slice(&descriptor(circuit.cfg.k));
        reg[160..192].copy_from_slice(&struct_root0);
        let key_id = derive_key_id_with(hasher, &reg);
        Ok(Self {
            circuit,
            s_perm,
            struct_commit,
            struct_root0,
            key_id,
        })
    }

    /// Generate a complete `SSQBWIR1` proof payload (past the 64-byte upload prefix) for `(frame, V)`.
    pub fn prove(&self, hash: Sha256, frame: &Frame, witness_v: &[E]) -> Result<Vec<u8>, Error> {
        self.prove_with(&hash, frame, witness_v)
    }

    /// Generate a complete `SSQBWIR1` proof payload using a batch-capable [`Hash256`] backend.
    pub fn prove_with<H: Hash256 + ?Sized>(
        &self,
        hasher: &H,
        frame: &Frame,
        witness_v: &[E],
    ) -> Result<Vec<u8>, Error> {
        self.circuit.check_witness(frame, witness_v)?;
        let cfg = self.circuit.cfg;
        let k = cfg.k_usize();
        let m = cfg.m();
        let n = cfg.num_rows();
        let num_cells = cfg.num_cells();
        let half_cells = num_cells / 2;
        let domain = Domain20::new();

        // Phase 0a: commit V via 16-coset streaming Merkle tree
        let wit_commit = CosetCommitment::commit(hasher, &domain, 0, 4, witness_v);
        let wit_root0 = wit_commit.root();

        let mut out = Vec::with_capacity(cfg.payload_bytes());
        out.extend_from_slice(frame);
        out.extend_from_slice(&cfg.to_bytes());
        out.extend_from_slice(&descriptor(cfg.k));
        out.extend_from_slice(&self.struct_root0);
        out.extend_from_slice(&wit_root0);
        debug_assert_eq!(out.len(), OFF_QUOT_ROOT);

        let mut d = self.key_id;
        absorb_with(hasher, &mut d, &out[..OFF_QUOT_ROOT]);
        let beta = step_digest_with(hasher, &mut d);
        let gamma = step_digest_with(hasher, &mut d);

        // Build quotient product tree Q (length 2^m) using Montgomery's batch inversion (1 inv total!)
        let pre_beta = PreMulExt3::new(beta);
        let mut l_vals = vec![Z; num_cells];
        let mut r_vals = vec![Z; num_cells];
        {
            let s_perm: &[E] = &self.s_perm;
            par::for_each_chunk_mut(&mut l_vals, PAR_MIN, |start, chunk| {
                for (i, dst) in chunk.iter_mut().enumerate() {
                    let p = start + i;
                    *dst = witness_v[p] ^ pre_beta.mul(tower_word(p as u64)) ^ gamma;
                }
            });
            par::for_each_chunk_mut(&mut r_vals, PAR_MIN, |start, chunk| {
                for (i, dst) in chunk.iter_mut().enumerate() {
                    let p = start + i;
                    *dst = witness_v[p] ^ pre_beta.mul(s_perm[p]) ^ gamma;
                }
            });
        }
        let mut denoms = vec![Z; half_cells];
        let mut numers = vec![Z; half_cells];
        {
            let (lv, rv): (&[E], &[E]) = (&l_vals, &r_vals);
            par::for_each_chunk_mut(&mut denoms, PAR_MIN, |start, chunk| {
                for (i, dst) in chunk.iter_mut().enumerate() {
                    let x = start + i;
                    *dst = rv[2 * x] * rv[2 * x + 1];
                }
            });
            par::for_each_chunk_mut(&mut numers, PAR_MIN, |start, chunk| {
                for (i, dst) in chunk.iter_mut().enumerate() {
                    let x = start + i;
                    *dst = lv[2 * x] * lv[2 * x + 1];
                }
            });
        }
        // Batch-invert `denoms` (1 single Ext3::inverse)
        let mut prefix = Vec::with_capacity(half_cells);
        let mut acc = U;
        for &den in &denoms {
            if den.is_zero() {
                return Err(Error::ZeroDenominator);
            }
            prefix.push(acc);
            acc *= den;
        }
        let mut inv_acc = acc.inverse();
        let mut q_tab = vec![Z; num_cells];
        for x in (0..half_cells).rev() {
            let inv_den = inv_acc * prefix[x];
            inv_acc *= denoms[x];
            q_tab[half_cells + x] = numers[x] * inv_den;
        }
        drop(prefix);
        drop(denoms);
        drop(numers);
        // Fill internal nodes bottom-up: Q[x] = Q[2x] * Q[2x + 1] for x = half_cells-1 down to 1, Q[0] = 0
        q_tab[0] = Z;
        for x in (1..half_cells).rev() {
            q_tab[x] = q_tab[2 * x] * q_tab[2 * x + 1];
        }
        debug_assert_eq!(q_tab[1], U, "quotient tree root must equal 1");

        // Phase 0b: commit Q, absorb quot_root0, squeeze tau_gate and alpha_pub
        let quot_commit = CosetCommitment::commit(hasher, &domain, 0, 4, &q_tab);
        let quot_root0 = quot_commit.root();
        out.extend_from_slice(&quot_root0);
        absorb_with(hasher, &mut d, &quot_root0);
        let tau_gate: Vec<E> = (0..k).map(|_| step_digest_with(hasher, &mut d)).collect();
        let alpha_pub = step_digest_with(hasher, &mut d);

        // Phase 1: k-round degree-3 gate + public-frame sumcheck
        let mut eq_g = build_eq_table(&tau_gate);
        let mut eq_p = build_eq_pub_table(&tau_gate[..5], k);
        let mut p_w = witness_v[0..n].to_vec();
        let mut p_a = witness_v[n..2 * n].to_vec();
        let mut p_b = witness_v[2 * n..3 * n].to_vec();
        let mut p_c = witness_v[3 * n..4 * n].to_vec();
        let mut p_k = self.circuit.s_gate[0..n].to_vec();
        let mut p_s = self.circuit.s_gate[n..2 * n].to_vec();
        let mut p_qa = self.circuit.s_gate[2 * n..3 * n].to_vec();
        let mut p_qc = self.circuit.s_gate[3 * n..4 * n].to_vec();
        let mut rg = Vec::with_capacity(k);
        for _ in 0..k {
            let pairs = eq_g.len() / 2;
            let [g_c0, g_c2, g_c3, p_c0, p_c2] = par::fold_range(
                pairs,
                PAR_MIN,
                || [Z; 5],
                |mut c, pi| {
                    let i = 2 * pi;
                    let (e0, de) = (eq_g[i], eq_g[i] ^ eq_g[i + 1]);
                    let (ep0, dep) = (eq_p[i], eq_p[i] ^ eq_p[i + 1]);
                    let (w0, dw) = (p_w[i], p_w[i] ^ p_w[i + 1]);
                    let (a0, da) = (p_a[i], p_a[i] ^ p_a[i + 1]);
                    let (b0, db) = (p_b[i], p_b[i] ^ p_b[i + 1]);
                    let (cc0, dcc) = (p_c[i], p_c[i] ^ p_c[i + 1]);
                    let (k0, dk) = (p_k[i], p_k[i] ^ p_k[i + 1]);
                    let (s0, ds) = (p_s[i], p_s[i] ^ p_s[i + 1]);
                    let (qa0, dqa) = (p_qa[i], p_qa[i] ^ p_qa[i + 1]);
                    let (qc0, dqc) = (p_qc[i], p_qc[i] ^ p_qc[i + 1]);
                    let g0 = a0 * b0 ^ qa0 * a0 ^ qc0 * cc0 ^ s0 * w0 ^ k0;
                    let g1 = (a0 * db ^ da * b0)
                        ^ (qa0 * da ^ dqa * a0)
                        ^ (qc0 * dcc ^ dqc * cc0)
                        ^ (s0 * dw ^ ds * w0)
                        ^ dk;
                    let g2 = da * db ^ dqa * da ^ dqc * dcc ^ ds * dw;
                    c[0] ^= e0 * g0;
                    c[1] ^= e0 * g2 ^ de * g1;
                    c[2] ^= de * g2;
                    c[3] ^= ep0 * w0;
                    c[4] ^= dep * dw;
                    c
                },
                |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3], a[4] ^ b[4]],
            );
            let c0 = g_c0 ^ alpha_pub * p_c0;
            let c2 = g_c2 ^ alpha_pub * p_c2;
            let c3 = g_c3;
            let start = out.len();
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
            out.extend_from_slice(&c3.to_bytes());
            let r = absorb_with(hasher, &mut d, &out[start..]);
            rg.push(r);
            for v in [
                &mut eq_g, &mut eq_p, &mut p_w, &mut p_a, &mut p_b, &mut p_c, &mut p_k, &mut p_s,
                &mut p_qa, &mut p_qc,
            ] {
                fold_vec(v, r);
            }
        }
        debug_assert_eq!(out.len(), cfg.off_p1_evals());
        let p1_evals = [
            p_w[0], p_a[0], p_b[0], p_c[0], p_k[0], p_s[0], p_qa[0], p_qc[0],
        ];
        let p1_start = out.len();
        for &ev in &p1_evals {
            out.extend_from_slice(&ev.to_bytes());
        }
        let yg0 = absorb_with(hasher, &mut d, &out[p1_start..]);
        let yg1 = step_digest_with(hasher, &mut d);
        let yg = [yg0, yg1];
        let mut u0 = rg;
        u0.extend_from_slice(&yg);

        // Phase 2: (m - 1)-round degree-4 quotient-tree sumcheck
        let tau_tree: Vec<E> = (0..m - 1).map(|_| step_digest_with(hasher, &mut d)).collect();
        let alpha_int = step_digest_with(hasher, &mut d);
        let mut eq_t = build_eq_table(&tau_tree);
        let mut p_qlo = q_tab[..half_cells].to_vec();
        let mut p_qhi = q_tab[half_cells..].to_vec();
        let mut p_q0: Vec<E> = (0..half_cells).map(|x| q_tab[2 * x]).collect();
        let mut p_q1: Vec<E> = (0..half_cells).map(|x| q_tab[2 * x + 1]).collect();
        let mut p_v0: Vec<E> = (0..half_cells).map(|x| witness_v[2 * x]).collect();
        let mut p_v1: Vec<E> = (0..half_cells).map(|x| witness_v[2 * x + 1]).collect();
        let mut p_sp0: Vec<E> = (0..half_cells).map(|x| self.s_perm[2 * x]).collect();
        let mut p_sp1: Vec<E> = (0..half_cells).map(|x| self.s_perm[2 * x + 1]).collect();
        let mut p_l0: Vec<E> = (0..half_cells).map(|x| l_vals[2 * x]).collect();
        let mut p_l1: Vec<E> = (0..half_cells).map(|x| l_vals[2 * x + 1]).collect();
        let mut p_r0: Vec<E> = (0..half_cells).map(|x| r_vals[2 * x]).collect();
        let mut p_r1: Vec<E> = (0..half_cells).map(|x| r_vals[2 * x + 1]).collect();
        drop(l_vals);
        drop(r_vals);

        let mut xp = Vec::with_capacity(m - 1);
        for _ in 0..m - 1 {
            let pairs = eq_t.len() / 2;
            let [a0, a2, a3, a4, b0, b2, b3] = par::fold_range(
                pairs,
                PAR_MIN,
                || [Z; 7],
                |mut c, pi| {
                    let i = 2 * pi;
                    let (e0, de) = (eq_t[i], eq_t[i] ^ eq_t[i + 1]);
                    let (qhi0, dqhi) = (p_qhi[i], p_qhi[i] ^ p_qhi[i + 1]);
                    let (qlo0, dqlo) = (p_qlo[i], p_qlo[i] ^ p_qlo[i + 1]);
                    let (q00, dq0) = (p_q0[i], p_q0[i] ^ p_q0[i + 1]);
                    let (q10, dq1) = (p_q1[i], p_q1[i] ^ p_q1[i + 1]);
                    let (l00, dl0) = (p_l0[i], p_l0[i] ^ p_l0[i + 1]);
                    let (l10, dl1) = (p_l1[i], p_l1[i] ^ p_l1[i + 1]);
                    let (r00, dr0) = (p_r0[i], p_r0[i] ^ p_r0[i + 1]);
                    let (r10, dr1) = (p_r1[i], p_r1[i] ^ p_r1[i + 1]);
                    let rr0 = r00 * r10;
                    let rr1 = r00 * dr1 ^ dr0 * r10;
                    let rr2 = dr0 * dr1;
                    let t0 = qhi0 * rr0 ^ l00 * l10;
                    let t1 = qhi0 * rr1 ^ dqhi * rr0 ^ l00 * dl1 ^ dl0 * l10;
                    let t2 = qhi0 * rr2 ^ dqhi * rr1 ^ dl0 * dl1;
                    let t3 = dqhi * rr2;
                    let i0 = qlo0 ^ q00 * q10;
                    let i1 = dqlo ^ q00 * dq1 ^ dq0 * q10;
                    let i2 = dq0 * dq1;
                    c[0] ^= e0 * t0;
                    c[1] ^= e0 * t2 ^ de * t1;
                    c[2] ^= e0 * t3 ^ de * t2;
                    c[3] ^= de * t3;
                    c[4] ^= e0 * i0;
                    c[5] ^= e0 * i2 ^ de * i1;
                    c[6] ^= de * i2;
                    c
                },
                |x, y| core::array::from_fn(|j| x[j] ^ y[j]),
            );
            let c0 = a0 ^ alpha_int * b0;
            let c2 = a2 ^ alpha_int * b2;
            let c3 = a3 ^ alpha_int * b3;
            let c4 = a4;
            let start = out.len();
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
            out.extend_from_slice(&c3.to_bytes());
            out.extend_from_slice(&c4.to_bytes());
            let r = absorb_with(hasher, &mut d, &out[start..]);
            xp.push(r);
            for v in [
                &mut eq_t, &mut p_qlo, &mut p_qhi, &mut p_q0, &mut p_q1, &mut p_v0, &mut p_v1,
                &mut p_sp0, &mut p_sp1, &mut p_l0, &mut p_l1, &mut p_r0, &mut p_r1,
            ] {
                fold_vec(v, r);
            }
        }
        debug_assert_eq!(out.len(), cfg.off_p2_evals());
        let p2_evals = [
            p_qhi[0], p_qlo[0], p_q0[0], p_q1[0], p_v0[0], p_v1[0], p_sp0[0], p_sp1[0],
        ];
        let p2_start = out.len();
        for &ev in &p2_evals {
            out.extend_from_slice(&ev.to_bytes());
        }
        let bp = absorb_with(hasher, &mut d, &out[p2_start..]);
        let mut u1 = Vec::with_capacity(m);
        u1.push(bp);
        u1.extend_from_slice(&xp);
        let mut u2 = xp;
        u2.push(bp);

        // Phase 3: m-round degree-2 7-claim opening-batch sumcheck
        let mu = step_digest_with(hasher, &mut d);
        let lam = step_digest_with(hasher, &mut d);
        let eq0 = build_eq_table(&u0);
        let eq1 = build_eq_table(&u1);
        let eq2 = build_eq_table(&u2);
        let mut w_sp = eq1.clone();
        let mut w_sg = eq0.clone();
        let mut w_v = vec![Z; num_cells];
        let mut w_q = vec![Z; num_cells];
        let pre_mu = PreMulExt3::new(mu);
        {
            let (e0s, e1s, e2s): (&[E], &[E], &[E]) = (&eq0, &eq1, &eq2);
            par::for_each_chunk_mut(&mut w_v, PAR_MIN, |start, chunk| {
                for (i, dst) in chunk.iter_mut().enumerate() {
                    let p = start + i;
                    *dst = e0s[p] ^ pre_mu.mul(e1s[p]);
                }
            });
            par::for_each_chunk_mut(&mut w_q, PAR_MIN, |start, chunk| {
                for (i, dst) in chunk.iter_mut().enumerate() {
                    let p = start + i;
                    let eq3_p = if p == 1 { U } else { Z };
                    *dst = e1s[p] ^ pre_mu.mul(e2s[p] ^ pre_mu.mul(eq3_p));
                }
            });
        }
        drop(eq0);
        drop(eq1);
        drop(eq2);
        let mut t_sp = self.s_perm.clone();
        let mut t_sg = self.circuit.s_gate.clone();
        let mut t_v = witness_v.to_vec();
        let mut t_q = q_tab.clone();
        let lam2 = lam * lam;
        let lam3 = lam2 * lam;
        let mut z_star = Vec::with_capacity(m);
        for _ in 0..m {
            let pairs = w_sp.len() / 2;
            let [a0, a1, a2, a3, b0, b1, b2, b3] = par::fold_range(
                pairs,
                PAR_MIN,
                || [Z; 8],
                |mut c, pi| {
                    let i = 2 * pi;
                    c[0] ^= w_sp[i] * t_sp[i];
                    c[1] ^= w_sg[i] * t_sg[i];
                    c[2] ^= w_v[i] * t_v[i];
                    c[3] ^= w_q[i] * t_q[i];
                    c[4] ^= (w_sp[i] ^ w_sp[i + 1]) * (t_sp[i] ^ t_sp[i + 1]);
                    c[5] ^= (w_sg[i] ^ w_sg[i + 1]) * (t_sg[i] ^ t_sg[i + 1]);
                    c[6] ^= (w_v[i] ^ w_v[i + 1]) * (t_v[i] ^ t_v[i + 1]);
                    c[7] ^= (w_q[i] ^ w_q[i + 1]) * (t_q[i] ^ t_q[i + 1]);
                    c
                },
                |x, y| core::array::from_fn(|j| x[j] ^ y[j]),
            );
            let c0 = a0 ^ lam * a1 ^ lam2 * a2 ^ lam3 * a3;
            let c2 = b0 ^ lam * b1 ^ lam2 * b2 ^ lam3 * b3;
            let start = out.len();
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
            let r = absorb_with(hasher, &mut d, &out[start..]);
            z_star.push(r);
            for v in [
                &mut w_sp, &mut w_sg, &mut w_v, &mut w_q, &mut t_sp, &mut t_sg, &mut t_v, &mut t_q,
            ] {
                fold_vec(v, r);
            }
        }
        debug_assert_eq!(out.len(), cfg.off_p3_evals());
        let p3_start = out.len();
        for &ev in &[t_sp[0], t_sg[0], t_v[0], t_q[0]] {
            out.extend_from_slice(&ev.to_bytes());
        }
        let rho_pcs = absorb_with(hasher, &mut d, &out[p3_start..]);

        // Phase 4: m-round lockstep combined BaseFold opening of H = S_perm + rho*(S_gate + rho*(V + rho*Q))
        let pre_rho = PreMulExt3::new(rho_pcs);
        let mut h_tab = vec![Z; num_cells];
        {
            let (sp, sg, qt): (&[E], &[E], &[E]) = (&self.s_perm, &self.circuit.s_gate, &q_tab);
            par::for_each_chunk_mut(&mut h_tab, PAR_MIN, |start, chunk| {
                for (i, dst) in chunk.iter_mut().enumerate() {
                    let p = start + i;
                    let a = witness_v[p] ^ pre_rho.mul(qt[p]);
                    let b = sg[p] ^ pre_rho.mul(a);
                    *dst = sp[p] ^ pre_rho.mul(b);
                }
            });
        }
        drop(q_tab);
        let mut eq_z = build_eq_table(&z_star);
        let mut bf_commits: Vec<CosetCommitment> = Vec::with_capacity(cfg.num_bf_roots());
        let mut r_bf = Vec::with_capacity(m);
        for j in 0..m {
            let pairs = h_tab.len() / 2;
            let [c0, c2] = par::fold_range(
                pairs,
                PAR_MIN,
                || [Z; 2],
                |mut c, pi| {
                    let i = 2 * pi;
                    c[0] ^= eq_z[i] * h_tab[i];
                    c[1] ^= (eq_z[i] ^ eq_z[i + 1]) * (h_tab[i] ^ h_tab[i + 1]);
                    c
                },
                |a, b| [a[0] ^ b[0], a[1] ^ b[1]],
            );
            let start = out.len();
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
            let r = absorb_with(hasher, &mut d, &out[start..]);
            r_bf.push(r);
            fold_vec(&mut eq_z, r);
            fold_vec(&mut h_tab, r);
            if j % 2 == 1 && j + 1 < m {
                let stage_t = (j + 1) / 2;
                let leaf_elems = if stage_t < cfg.num_fold2() { 4 } else { 2 };
                let commit = CosetCommitment::commit(hasher, &domain, j + 1, leaf_elems, &h_tab);
                let root = commit.root();
                out.extend_from_slice(&root);
                absorb_with(hasher, &mut d, &root);
                bf_commits.push(commit);
            }
        }
        debug_assert_eq!(out.len(), cfg.off_final_h());
        let final_h = h_tab[0];
        out.extend_from_slice(&final_h.to_bytes());
        absorb_with(hasher, &mut d, &final_h.to_bytes());

        // Reserve batch hashes
        debug_assert_eq!(out.len(), cfg.off_batch_hashes());
        out.resize(cfg.header_bytes(), 0);

        // Draw all query indices first so each Merkle commitment opens its entire batch in 1 coset pass!
        let total_q = cfg.total_queries();
        let mask0 = (1usize << (m + 2)) - 1;
        let mut idx0_list = Vec::with_capacity(total_q);
        for _ in 0..total_q {
            d = hasher.hash(&d);
            let w0 = u64::from_le_bytes(d[..8].try_into().unwrap()) as usize;
            idx0_list.push(w0 & mask0);
        }

        // Open Stage 0 across all 3 initial commitments (peak RAM ~60 MB!)
        let s0_open = self.struct_commit.open_batch(hasher, &domain, &idx0_list);
        let w0_open = wit_commit.open_batch(hasher, &domain, &idx0_list);
        let q0_open = quot_commit.open_batch(hasher, &domain, &idx0_list);
        drop(wit_commit);
        drop(quot_commit);

        // Open Stages 1 .. numStages - 1
        let mut stage_opens: Vec<Vec<Vec<u8>>> = Vec::with_capacity(bf_commits.len());
        let mut cur_idx: Vec<usize> = idx0_list.iter().map(|&x| x >> 2).collect();
        for (si, commit) in bf_commits.iter().enumerate() {
            let stage_t = si + 1;
            stage_opens.push(commit.open_batch(hasher, &domain, &cur_idx));
            if stage_t + 1 < cfg.num_fold2() {
                for x in &mut cur_idx {
                    *x >>= 2;
                }
            } else {
                for x in &mut cur_idx {
                    *x >>= 1;
                }
            }
        }
        drop(bf_commits);

        // Assemble query batches and compute per-batch SHA-256 commitments
        let q_per = cfg.crank_queries as usize;
        for b in 0..cfg.num_query_cranks as usize {
            let batch_start = out.len();
            for j in 0..q_per {
                let qi = b * q_per + j;
                out.extend_from_slice(&s0_open[qi]);
                out.extend_from_slice(&w0_open[qi]);
                out.extend_from_slice(&q0_open[qi]);
                for stage in &stage_opens {
                    out.extend_from_slice(&stage[qi]);
                }
            }
            let batch_hash = hasher.hash(&out[batch_start..]);
            let h_off = cfg.off_batch_hashes() + 32 * b;
            out[h_off..h_off + 32].copy_from_slice(&batch_hash);
        }
        debug_assert_eq!(out.len(), cfg.payload_bytes());
        Ok(out)
    }
}

fn merkle_climb(hash: Sha256, mut idx: usize, depth: usize, mut cur: Digest, bytes: &mut &[u8]) -> Digest {
    let mut pair = [0u8; 64];
    for _ in 0..depth {
        let (sib, rest) = bytes.split_at(32);
        *bytes = rest;
        if idx & 1 == 0 {
            pair[..32].copy_from_slice(&cur);
            pair[32..].copy_from_slice(sib);
        } else {
            pair[..32].copy_from_slice(sib);
            pair[32..].copy_from_slice(&cur);
        }
        cur = hash(&pair);
        idx >>= 1;
    }
    cur
}

fn fold1(domain: &Domain20, s: usize, j: usize, alpha: E, lo: E, hi: E) -> E {
    lo + (domain.point(s, j) + alpha) * (lo + hi)
}

fn fold2(domain: &Domain20, t: usize, q: usize, a0: E, a1: E, e: [E; 4]) -> E {
    let u0 = fold1(domain, 2 * t, 2 * q, a0, e[0], e[1]);
    let u1 = fold1(domain, 2 * t, 2 * q + 1, a0, e[2], e[3]);
    fold1(domain, 2 * t + 1, q, a1, u0, u1)
}

/// Verified metadata extracted from an accepted `SSQBWIR1` proof payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiredVerified {
    pub cfg: WiredConfig,
    pub key_id: Digest,
    pub header_sha256: Digest,
    pub struct_root0: Digest,
    pub wit_root0: Digest,
    pub quot_root0: Digest,
}

/// Pure host verifier matching `SolanaLift.Decider.WiredSpec.wiredAcceptsPayload` byte-for-byte.
pub fn verify(hash: Sha256, pinned_key: Digest, frame: &Frame, p: &[u8]) -> Result<WiredVerified, Error> {
    if p.len() < OFF_P1_ROUNDS || p[..256] != *frame {
        return Err(Error::Layout);
    }
    let cfg = WiredConfig::from_bytes(&p[OFF_CFG..OFF_MOSVK_DESC]).ok_or(Error::Config)?;
    if !cfg.ok() {
        return Err(Error::Config);
    }
    if p.len() != cfg.payload_bytes() || p[OFF_MOSVK_DESC..OFF_STRUCT_ROOT] != descriptor(cfg.k) {
        return Err(Error::Layout);
    }
    let key_id = derive_key_id(hash, &p[OFF_CFG..OFF_WIT_ROOT]);
    if key_id != pinned_key {
        return Err(Error::Key);
    }
    let k = cfg.k_usize();
    let m = cfg.m();
    let at = |off: usize| elem(&p[off..]);

    let mut d = key_id;
    absorb(hash, &mut d, &p[..OFF_QUOT_ROOT]);
    let beta = step_digest(hash, &mut d);
    let gamma = step_digest(hash, &mut d);
    absorb(hash, &mut d, &p[OFF_QUOT_ROOT..OFF_P1_ROUNDS]);
    let tau_gate: Vec<E> = (0..k).map(|_| step_digest(hash, &mut d)).collect();
    let alpha_pub = step_digest(hash, &mut d);

    // Phase 1
    let mut claim1 = alpha_pub * mle_small(frame_pub_table(frame).to_vec(), &tau_gate[..5]);
    let mut rg = Vec::with_capacity(k);
    for i in 0..k {
        let o = OFF_P1_ROUNDS + 72 * i;
        let r = absorb(hash, &mut d, &p[o..o + 72]);
        rg.push(r);
        let (c0, c2, c3) = (at(o), at(o + 24), at(o + 48));
        claim1 = c0 + r * (claim1 + c2 + c3 + r * (c2 + r * c3));
    }
    let e1 = cfg.off_p1_evals();
    let [vw, va, vb, vc, gk, gs, gqa, gqc] = core::array::from_fn(|i| at(e1 + 24 * i));
    let gate_val = va * vb + gqa * va + gqc * vc + gs * vw + gk;
    if eq_poly(&tau_gate, &rg) * gate_val + alpha_pub * eq_pub_point(&tau_gate, &rg) * vw != claim1 {
        return Err(Error::Sumcheck(1));
    }
    let yg0 = absorb(hash, &mut d, &p[e1..e1 + 192]);
    let yg1 = step_digest(hash, &mut d);
    let yg = [yg0, yg1];
    let c_v0 = mle_small(vec![vw, va, vb, vc], &yg);
    let c_sg0 = mle_small(vec![gk, gs, gqa, gqc], &yg);
    let mut u0 = rg;
    u0.extend_from_slice(&yg);

    // Phase 2
    let tau_tree: Vec<E> = (0..m - 1).map(|_| step_digest(hash, &mut d)).collect();
    let alpha_int = step_digest(hash, &mut d);
    let mut claim2 = Z;
    let mut xp = Vec::with_capacity(m - 1);
    for i in 0..m - 1 {
        let o = cfg.off_p2_rounds() + 96 * i;
        let r = absorb(hash, &mut d, &p[o..o + 96]);
        xp.push(r);
        let (c0, c2, c3, c4) = (at(o), at(o + 24), at(o + 48), at(o + 72));
        claim2 = c0 + r * (claim2 + c2 + c3 + c4 + r * (c2 + r * (c3 + r * c4)));
    }
    let e2 = cfg.off_p2_evals();
    let [qhi, qlo, q0, q1, v0, v1, sp0, sp1] = core::array::from_fn(|i| at(e2 + 24 * i));
    let id0 = eval_id_even(&xp);
    let id1 = id0 + U;
    let l0 = v0 + beta * id0 + gamma;
    let l1 = v1 + beta * id1 + gamma;
    let r0 = v0 + beta * sp0 + gamma;
    let r1 = v1 + beta * sp1 + gamma;
    let leaf_def = qhi * r0 * r1 + l0 * l1;
    let int_def = qlo + q0 * q1;
    if eq_poly(&tau_tree, &xp) * (leaf_def + alpha_int * int_def) != claim2 {
        return Err(Error::Sumcheck(2));
    }
    let bp = absorb(hash, &mut d, &p[e2..e2 + 192]);
    let c_q1 = q0 + bp * (q0 + q1);
    let c_v1 = v0 + bp * (v0 + v1);
    let c_sp1 = sp0 + bp * (sp0 + sp1);
    let c_q2 = qlo + bp * (qlo + qhi);
    let mut u1 = Vec::with_capacity(m);
    u1.push(bp);
    u1.extend_from_slice(&xp);
    let mut u2 = xp;
    u2.push(bp);

    // Phase 3
    let mu = step_digest(hash, &mut d);
    let lam = step_digest(hash, &mut d);
    let mut claim3 = horner4(
        lam,
        c_sp1,
        c_sg0,
        c_v0 + mu * c_v1,
        c_q1 + mu * (c_q2 + mu * U),
    );
    let mut z_star = Vec::with_capacity(m);
    for i in 0..m {
        let o = cfg.off_p3_rounds() + 48 * i;
        let r = absorb(hash, &mut d, &p[o..o + 48]);
        z_star.push(r);
        let (c0, c2) = (at(o), at(o + 24));
        claim3 = c0 + r * (claim3 + c2 + r * c2);
    }
    let e3 = cfg.off_p3_evals();
    let [esp, esg, ev, eqv] = core::array::from_fn(|i| at(e3 + 24 * i));
    let eq0 = eq_poly(&u0, &z_star);
    let eq1 = eq_poly(&u1, &z_star);
    let eq2 = eq_poly(&u2, &z_star);
    let eq3 = eq_unit1(&z_star);
    let lhs3 = horner4(
        lam,
        eq1 * esp,
        eq0 * esg,
        (eq0 + mu * eq1) * ev,
        (eq1 + mu * (eq2 + mu * eq3)) * eqv,
    );
    if lhs3 != claim3 {
        return Err(Error::Sumcheck(3));
    }
    let rho_pcs = absorb(hash, &mut d, &p[e3..e3 + 96]);

    // Phase 4
    let mut claim4 = horner4(rho_pcs, esp, esg, ev, eqv);
    let mut r_bf = Vec::with_capacity(m);
    let mut bf_roots: Vec<&[u8]> = Vec::with_capacity(cfg.num_bf_roots());
    let mut cur_off = cfg.off_p4_rounds();
    for j in 0..m {
        let r = absorb(hash, &mut d, &p[cur_off..cur_off + 48]);
        r_bf.push(r);
        let (c0, c2) = (at(cur_off), at(cur_off + 24));
        claim4 = c0 + r * (claim4 + c2 + r * c2);
        cur_off += 48;
        if j % 2 == 1 && j + 1 < m {
            let rt = &p[cur_off..cur_off + 32];
            absorb(hash, &mut d, rt);
            bf_roots.push(rt);
            cur_off += 32;
        }
    }
    debug_assert_eq!(cur_off, cfg.off_final_h());
    let final_h = at(cfg.off_final_h());
    if eq_poly(&z_star, &r_bf) * final_h != claim4 {
        return Err(Error::Sumcheck(4));
    }
    absorb(hash, &mut d, &p[cfg.off_final_h()..cfg.off_final_h() + 24]);

    // Query batches
    let domain = Domain20::new();
    let h0 = m + 2;
    let mask0 = (1usize << h0) - 1;
    let batch_bytes = cfg.crank_batch_bytes();
    let q_bytes = cfg.query_entry_bytes();
    let s_root = &p[OFF_STRUCT_ROOT..OFF_STRUCT_ROOT + 32];
    let w_root = &p[OFF_WIT_ROOT..OFF_WIT_ROOT + 32];
    let q_root = &p[OFF_QUOT_ROOT..OFF_QUOT_ROOT + 32];

    for b in 0..cfg.num_query_cranks as usize {
        let b_start = cfg.header_bytes() + b * batch_bytes;
        let slice = &p[b_start..b_start + batch_bytes];
        let want_b = &p[cfg.off_batch_hashes() + 32 * b..cfg.off_batch_hashes() + 32 * (b + 1)];
        if hash(slice) != want_b {
            return Err(Error::Batch(b));
        }
        for mut qb in slice.chunks_exact(q_bytes) {
            d = hash(&d);
            let idx0 = (u64::from_le_bytes(d[..8].try_into().unwrap()) as usize) & mask0;
            // Stage 0
            let (s_leaf, rest) = qb.split_at(192);
            qb = rest;
            let sp: [E; 4] = core::array::from_fn(|i| elem(&s_leaf[24 * i..]));
            let sg: [E; 4] = core::array::from_fn(|i| elem(&s_leaf[96 + 24 * i..]));
            if merkle_climb(hash, idx0, h0, hash(s_leaf), &mut qb) != s_root {
                return Err(Error::Opening);
            }
            let (w_leaf, rest) = qb.split_at(96);
            qb = rest;
            let vv: [E; 4] = core::array::from_fn(|i| elem(&w_leaf[24 * i..]));
            if merkle_climb(hash, idx0, h0, hash(w_leaf), &mut qb) != w_root {
                return Err(Error::Opening);
            }
            let (q_leaf, rest) = qb.split_at(96);
            qb = rest;
            let qv: [E; 4] = core::array::from_fn(|i| elem(&q_leaf[24 * i..]));
            if merkle_climb(hash, idx0, h0, hash(q_leaf), &mut qb) != q_root {
                return Err(Error::Opening);
            }
            let comb: [E; 4] = core::array::from_fn(|i| horner4(rho_pcs, sp[i], sg[i], vv[i], qv[i]));
            let mut prev = fold2(&domain, 0, idx0, r_bf[0], r_bf[1], comb);
            let mut sub = idx0 & 3;
            let mut idx = idx0 >> 2;
            // Stages 1 .. num_fold2 - 1
            for t in 1..cfg.num_fold2() {
                let (leaf, rest) = qb.split_at(96);
                qb = rest;
                let es: [E; 4] = core::array::from_fn(|i| elem(&leaf[24 * i..]));
                if es[sub] != prev {
                    return Err(Error::Opening);
                }
                let ht = cfg.stage_height(t);
                if merkle_climb(hash, idx, ht, hash(leaf), &mut qb) != bf_roots[t - 1] {
                    return Err(Error::Opening);
                }
                prev = fold2(&domain, t, idx, r_bf[2 * t], r_bf[2 * t + 1], es);
                if t + 1 < cfg.num_fold2() {
                    sub = idx & 3;
                    idx >>= 2;
                } else {
                    sub = idx & 1;
                    idx >>= 1;
                }
            }
            // Optional odd-m tail stage
            if cfg.has_tail1() {
                let (leaf, rest) = qb.split_at(48);
                qb = rest;
                let lo = elem(&leaf[0..24]);
                let hi = elem(&leaf[24..48]);
                if (if sub == 0 { lo } else { hi }) != prev {
                    return Err(Error::Opening);
                }
                if merkle_climb(hash, idx, 4, hash(leaf), &mut qb)
                    != bf_roots[cfg.num_fold2() - 1]
                {
                    return Err(Error::Opening);
                }
                prev = fold1(&domain, m - 1, idx, r_bf[m - 1], lo, hi);
            }
            if prev != final_h || !qb.is_empty() {
                return Err(Error::Opening);
            }
        }
    }

    Ok(WiredVerified {
        cfg,
        key_id,
        header_sha256: hash(&p[..cfg.header_bytes()]),
        struct_root0: s_root.try_into().unwrap(),
        wit_root0: w_root.try_into().unwrap(),
        quot_root0: q_root.try_into().unwrap(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn domain20_coset_encoder_matches_recursive_reference() {
        let domain = Domain20::new();
        for n in [2usize, 3, 5, 7] {
            for s in [0usize, 2, 5] {
                let tab: Vec<E> = (0..(1 << n))
                    .map(|i| E([i as u64 * 0x12345 + 7, i as u64 ^ 0x99, 1 + (i as u64 & 15)]))
                    .collect();
                let reference = domain.encode_ref(s, &tab);
                let mut xored = tab.clone();
                Domain20::xor_transform(&mut xored);
                let mut got = Vec::with_capacity(reference.len());
                let mut buf = vec![Z; tab.len()];
                for c in 0..16 {
                    domain.encode_coset_from_xored(s, &xored, c, &mut buf);
                    got.extend_from_slice(&buf);
                }
                assert_eq!(got, reference, "mismatch at n={n}, s={s}");
            }
        }
    }

    /// Test-only non-deterministic witness-checked circuit exercising:
    /// - 64-bit word decomposition with Boolean constraints `b * (b + 1) == 0`,
    /// - private non-deterministic advice wires (`add_advice`),
    /// - `Dsig.LastProof.Wired` `K192` arithmetic gates (`add_lastproof_gate`),
    /// - final zero-output assertion binding the private witness computation to `RootPublicFrame`,
    /// so `eval_witness(&frame, &[])` (with empty advice) CANNOT satisfy the circuit!
    fn test_witness_checked_circuit(
        cfg: WiredConfig,
        frame: &Frame,
        secret: E,
    ) -> (WiredCircuitBuilder, WiredCircuit, Vec<(u32, E)>, u32) {
        let mut b = WiredCircuitBuilder::new(cfg.k);
        let n = 1usize << cfg.k;
        // 1. Decompose public frame word 0 into 64 Boolean-constrained private bit wires.
        let word0 = u64::from_le_bytes(frame[0..8].try_into().unwrap());
        let w0_bits = b.decompose_word_64(0);
        // 2. Allocate private non-deterministic witness wire `priv_w` + check a bitwise AND on word0 bits.
        let priv_w = b.add_advice();
        let bit_and = b.add_bit_and(w0_bits[0], w0_bits[1]);
        let mut state = b.add_k192_gate(priv_w, priv_w, bit_and, 1, tower_word(0x517c_c1b7_2722_0a95), true);
        // 3. Mix all 32 RootPublicFrame words with private witness across sparse-wired K192 gates.
        for i in 0..32u32 {
            let next = b.add_k192_gate(state, priv_w, i, (i + 13) % 32, tower_word(u64::from(i) + 7), true);
            state = next;
        }
        let mut prev = state;
        while b.next_wire() + 4 <= n {
            let step = b.next_wire() as u32;
            let frame_w = step & 31;
            let far_w = 34 + ((step.wrapping_mul(2654435761)) as usize % (b.next_wire() - 34)) as u32;
            let sq = b.add_k192_gate(prev, prev, frame_w, far_w, tower_word(u64::from(step) ^ 0xdead_beef), true);
            prev = sq;
        }
        // 4. Compute exact target for this honest `(frame, secret)` and pin it via an assertion row
        //    so any empty-advice or forged frame fails `add_assert` (`s_out = 0`)!
        let mut advice = Vec::with_capacity(65);
        WiredCircuitBuilder::push_word_bits_advice(&mut advice, &w0_bits, word0);
        advice.push((priv_w, secret));
        let pre_v = b.eval_witness(frame, &advice);
        let expected_final = pre_v[prev as usize];
        // Assert: prev + 0 + expected_final == 0  (i.e. W[prev] == expected_final)
        let _ = b.add_assert(prev, WiredCircuitBuilder::ZERO_WIRE, WiredCircuitBuilder::ZERO_WIRE, expected_final, U, Z);
        let circuit = b.clone().finish(cfg).unwrap();
        (b, circuit, advice, w0_bits[0])
    }

    #[test]
    fn wired_prover_and_verifier_end_to_end_even_and_odd_k() {
        let h: Sha256 = crate::keccak::host_keccak256;
        for k in [10u32, 11u32] {
            let cfg = WiredConfig::for_k(k);
            let frame: Frame = core::array::from_fn(|i| (i.wrapping_mul(19).wrapping_add(k as usize)) as u8);
            let secret = E([0x1234_5678_9abc_def1, 0xfeed_face_cafe_babe, 7 + u64::from(k)]);
            let (builder, circuit, advice, bit0_wire) = test_witness_checked_circuit(cfg, &frame, secret);
            let key = WiredProverKey::new(h, circuit).unwrap();
            let witness = builder.eval_witness(&frame, &advice);
            let payload = key.prove(h, &frame, &witness).unwrap();
            assert_eq!(payload.len(), cfg.payload_bytes());
            let ver = verify(h, key.key_id, &frame, &payload).unwrap();
            assert_eq!(ver.key_id, key.key_id);

            // Negative control 0a: empty advice (forging without private witness) MUST FAIL!
            let forged_w = builder.eval_witness(&frame, &[]);
            assert!(matches!(key.circuit.check_witness(&frame, &forged_w), Err(Error::Gate(_))));
            assert!(matches!(key.prove(h, &frame, &forged_w), Err(Error::Gate(_))));

            // Negative control 0b: non-Boolean bit value (2 != 0,1) MUST FAIL `b*(b+1)=0`!
            let mut non_bool_advice = advice.clone();
            for (w, v) in &mut non_bool_advice {
                if *w == bit0_wire {
                    *v = E([2, 0, 0]);
                }
            }
            let non_bool_w = builder.eval_witness(&frame, &non_bool_advice);
            assert!(matches!(key.circuit.check_witness(&frame, &non_bool_w), Err(Error::Gate(_))));

            // Negative controls:
            // 1. Mutated frame word
            let mut bad_frame = frame;
            bad_frame[8] ^= 1;
            assert!(verify(h, key.key_id, &bad_frame, &payload).is_err());
            let mut bad_p = payload.clone();
            bad_p[8] ^= 1;
            assert!(verify(h, key.key_id, &bad_frame, &bad_p).is_err());
            // 2. Wrong pinned key
            let mut bad_key = key.key_id;
            bad_key[0] ^= 1;
            assert_eq!(verify(h, bad_key, &frame, &payload), Err(Error::Key));
            // 3. Mutated sumcheck round
            let mut bad_sc = payload.clone();
            bad_sc[OFF_P1_ROUNDS] ^= 1;
            assert!(verify(h, key.key_id, &frame, &bad_sc).is_err());
            // 4. Mutated query leaf + refreshed batch hash
            let mut bad_q = payload.clone();
            let last = bad_q.len() - 1;
            bad_q[last] ^= 1;
            let b_idx = (cfg.num_query_cranks - 1) as usize;
            let b_start = cfg.header_bytes() + b_idx * cfg.crank_batch_bytes();
            let bh = h(&bad_q[b_start..b_start + cfg.crank_batch_bytes()]);
            let h_off = cfg.off_batch_hashes() + 32 * b_idx;
            bad_q[h_off..h_off + 32].copy_from_slice(&bh);
            assert_eq!(verify(h, key.key_id, &frame, &bad_q), Err(Error::Opening));
            // 5. Mutated wire value refused by check_witness
            let mut bad_w = witness.clone();
            bad_w[40] ^= U;
            assert!(key.circuit.check_witness(&frame, &bad_w).is_err());
            // 6. k < 10 refused
            let mut bad_cfg = cfg;
            bad_cfg.k = 2;
            assert!(!bad_cfg.ok());
        }
    }
}

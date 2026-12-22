//! Host & Browser-WASM `SolanaKeccakSlab` prover (`std` feature): builds single-instance
//! (`B = 1`) and algebraically batched (`B = 2^{log_b}`, `1 <= B <= 8`) Lean `WPRG` + `ShoutRead`
//! + `PublicIO` proofs over both:
//! * [`SolanaSecurityTier::Everyday80`] (`Ext3 = GF(2^192)`, `32 B` Keccak-256 Merkle digests,
//!   rate `1/16`, `98` or `109` queries, `16` PoW bits), and
//! * [`SolanaSecurityTier::Standard128`] (`Ext5 = GF(2^320)`, `48 B` double-Keccak-256 Merkle
//!   digests, rate `1/8`, `223` or `255` queries, `20` PoW bits).
//!
//! Uses row-local 6-bit-round outer zerocheck, op-bucketed 6-bit-round inner sumcheck, fused
//! step-0 BaseFold folding, and streaming `O(log N)`-RAM Stage-0 Merkle commitment/opening so
//! even depth-12 `DRGPOOL5` (`11,982` words, `word_vars = 14`, `m = 16`) proves in `< 35 MiB`
//! peak heap on both native hosts and `wasm32-unknown-unknown`.

extern crate std;

use std::vec;
use std::vec::Vec;

use dsig_field::rng::XofRng;

use crate::field::{
    CosetDomain, Ext3, Ext5, GF2_64, PreMulGf64, SlabExt, eq_at_index_f, fill_eq_table_f,
    mle_u64_with_eq_f, xor_transform_f,
};
use crate::keccak::{
    DIGEST32_BYTES, DIGEST48_BYTES, Digest, HostKeccak256, host_keccak256, keccak_f1600,
};
use crate::pcs::{
    BaseFoldParams, MAX_QUERIES_S128, STAGE0_SALT_BYTES, STAGE0_SALT_BYTES_S128,
    SolanaSecurityTier, affine_fold_pair, eval_phi_f, mask_join, times_y, times_y_odd, hash_inner_leaf_4, hash_inner_leaf_4_s128, hash_merkle_node,
    hash_merkle_node_s128, hash_stage0_leaf, hash_stage0_leaf_s128,
};
use crate::slab::*;
use crate::slbc::{
    BlockRef, LRow, LSide, LowerSink, SLBC_MAGIC, SLIR_MAGIC, SLIR_VERSION, SlbcError, SlbcHeader,
    SlbcVk, ceil_log2, lower_and_rows, lower_tail, slir_layout,
};
use crate::transcript::{KeccakTranscript, KeccakTranscript48, SlabTranscript};
use crate::wire::*;
use crate::wprg::{LeanShiftOp, VkView, WprgView};

/// 32 bytes of operating-system randomness (`/dev/urandom`) for the `entropy` argument of
/// [`prove_solana_slab`], [`prove_solana_slab_with_tier`], [`prove_solana_slab_batch`], and
/// [`prove_slbc_for_sbf`]. On `wasm32`, callers MUST supply 32 bytes from `crypto.getRandomValues`.
#[cfg(not(target_arch = "wasm32"))]
pub fn os_entropy() -> std::io::Result<[u8; 32]> {
    use std::io::Read;
    let mut e = [0u8; 32];
    std::fs::File::open("/dev/urandom")?.read_exact(&mut e)?;
    Ok(e)
}

/// Bound each stage by its work, available CPUs and the workshop's DSIG_THREADS
/// limit. Shared-memory wasm relies on the browser host to supply the limit.
#[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
fn scoped_threads(cap: usize) -> usize {
    #[cfg(not(target_arch = "wasm32"))]
    let n = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    #[cfg(target_arch = "wasm32")]
    let n = usize::MAX;
    let limit = std::env::var("DSIG_THREADS")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .unwrap_or(if cfg!(target_arch = "wasm32") { 1 } else { n });
    n.min(limit).clamp(1, cap.max(1))
}

#[cfg(target_arch = "wasm32")]
pub fn os_entropy() -> std::io::Result<[u8; 32]> {
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "wasm32 target has no /dev/urandom; supply 32 bytes from crypto.getRandomValues",
    ))
}

const TAPE_DOMAIN: &[u8] = b"dsig-solana-wire/prover-tape/v1";

/// The random tape of one proving attempt: TurboSHAKE256 ([`XofRng`]) keyed by
/// `keccak256(TAPE_DOMAIN | entropy | tier | vk_digest | statements_root | witness_digest | attempt)`.
pub(crate) struct ProverTape(XofRng);

impl ProverTape {
    fn derive(
        entropy: &[u8; 32],
        tier: u8,
        vk_digest: &Digest,
        statements_root: &Digest,
        witness_digest: &Digest,
        attempt: u64,
    ) -> Self {
        let mut key_in = Vec::with_capacity(TAPE_DOMAIN.len() + 1 + 4 * 32 + 8);
        key_in.extend_from_slice(TAPE_DOMAIN);
        key_in.extend_from_slice(entropy);
        if tier != crate::pcs::TIER_EVERYDAY80 {
            key_in.push(tier);
        }
        key_in.extend_from_slice(vk_digest);
        key_in.extend_from_slice(statements_root);
        key_in.extend_from_slice(witness_digest);
        key_in.extend_from_slice(&attempt.to_le_bytes());
        Self(XofRng::from_seed(host_keccak256(&key_in)))
    }

    fn next_u64(&mut self) -> u64 {
        let v = self.0.next_u64();
        #[cfg(test)]
        hvzk_tests::TAPE_TRACE.with(|t| t.borrow_mut().push(v));
        v
    }

    fn next_seed32(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.next_u64().to_le_bytes());
        }
        out
    }

    pub fn next_ext3(&mut self) -> Ext3 {
        Ext3([self.next_u64(), self.next_u64(), self.next_u64()])
    }

    pub fn next_ext5(&mut self) -> Ext5 {
        Ext5([
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
        ])
    }
}

/// Fixed-size digest buffer holding either `32 B` (`Everyday80`) or `48 B` (`Standard128`).
type DigBuf = [u8; DIGEST48_BYTES];

trait ProverTier: Sync {
    type F: SlabExt + Send + Sync;
    type T: SlabTranscript<Self::F>;

    const DIGEST_BYTES: usize;
    const SALT_BYTES: usize;

    /// Parameters of `tier` at `wv_total`, `None` unless `tier` uses this field/digest layout.
    fn params(tier: SolanaSecurityTier, wv_total: usize) -> Option<BaseFoldParams>;
    fn next_elem(tape: &mut ProverTape) -> Self::F;
    fn push_elem(elem: Self::F, out: &mut Vec<u8>);
    fn hash_stage0(m0: GF2_64, m1: GF2_64, w0: Self::F, w1: Self::F, salt: &[u8]) -> DigBuf;
    fn hash_inner4(vals: &[Self::F; 4]) -> DigBuf;
    fn hash_node(level: u8, parent_idx: u32, left: &DigBuf, right: &DigBuf) -> DigBuf;
    #[cfg(test)]
    fn record_inner_round(f: [Self::F; 2], c: [Self::F; 2], w: [Self::F; 2], m: [Self::F; 2], r: Self::F);
    #[cfg(test)]
    fn forge_mask_sum_override() -> Option<Self::F>;
    /// Tests: a value added to the outer mask's `a0` in the rounds, its sum and its evaluation
    /// but not in the committed coefficients.
    #[cfg(test)]
    fn uncommitted_outer_mask_shift() -> Option<Self::F>;
    /// Tests: the values to send for outer round `k` in place of the computed ones.
    #[cfg(test)]
    fn scripted_outer_round(k: usize) -> Option<[Self::F; 3]>;
    /// Tests: an outer round's zero-check values without the mask, what was sent, its challenge.
    #[cfg(test)]
    fn record_outer_round(g: [Self::F; 3], sent: [Self::F; 3], r: Self::F);
}

struct ProverE80;

impl ProverTier for ProverE80 {
    type F = Ext3;
    type T = KeccakTranscript;

    const DIGEST_BYTES: usize = DIGEST32_BYTES;
    const SALT_BYTES: usize = STAGE0_SALT_BYTES;

    /// Every `Ext3` / `32 B` tier: `Everyday80`, `EvmUnique80`, `EvmJohnson128`.
    #[inline]
    fn params(tier: SolanaSecurityTier, wv_total: usize) -> Option<BaseFoldParams> {
        if tier.is_ext3_layout() { BaseFoldParams::for_tier(tier, wv_total) } else { None }
    }

    #[inline]
    fn next_elem(tape: &mut ProverTape) -> Ext3 {
        tape.next_ext3()
    }

    #[inline]
    fn push_elem(elem: Ext3, out: &mut Vec<u8>) {
        out.extend_from_slice(&elem.to_bytes());
    }

    #[inline]
    fn hash_stage0(m0: GF2_64, m1: GF2_64, w0: Ext3, w1: Ext3, salt: &[u8]) -> DigBuf {
        let mut out = [0u8; DIGEST48_BYTES];
        let s: &[u8; STAGE0_SALT_BYTES] = salt[..STAGE0_SALT_BYTES].try_into().unwrap();
        out[..DIGEST32_BYTES].copy_from_slice(&hash_stage0_leaf(&HostKeccak256, m0, m1, w0, w1, s));
        out
    }

    #[inline]
    fn hash_inner4(vals: &[Ext3; 4]) -> DigBuf {
        let mut out = [0u8; DIGEST48_BYTES];
        out[..DIGEST32_BYTES].copy_from_slice(&hash_inner_leaf_4(&HostKeccak256, vals));
        out
    }

    #[inline]
    fn hash_node(level: u8, parent_idx: u32, left: &DigBuf, right: &DigBuf) -> DigBuf {
        let mut out = [0u8; DIGEST48_BYTES];
        let l: &Digest = left[..DIGEST32_BYTES].try_into().unwrap();
        let r: &Digest = right[..DIGEST32_BYTES].try_into().unwrap();
        out[..DIGEST32_BYTES].copy_from_slice(&hash_merkle_node(&HostKeccak256, level, parent_idx, l, r));
        out
    }

    #[cfg(test)]
    fn record_inner_round(f: [Ext3; 2], c: [Ext3; 2], w: [Ext3; 2], m: [Ext3; 2], r: Ext3) {
        hvzk_tests::INNER_TRACE.with(|tr| {
            tr.borrow_mut().push(hvzk_tests::RoundTrace { f, c, w, m, r });
        });
    }

    #[cfg(test)]
    fn forge_mask_sum_override() -> Option<Ext3> {
        hvzk_tests::FORGE_MASK_SUM.with(|f| f.get())
    }

    #[cfg(test)]
    fn uncommitted_outer_mask_shift() -> Option<Ext3> {
        hvzk_tests::UNCOMMITTED_OUTER_SHIFT.with(|f| f.get())
    }

    #[cfg(test)]
    fn scripted_outer_round(k: usize) -> Option<[Ext3; 3]> {
        hvzk_tests::OUTER_SCRIPT.with(|s| s.borrow().as_ref().map(|rounds| rounds[k]))
    }

    #[cfg(test)]
    fn record_outer_round(g: [Ext3; 3], sent: [Ext3; 3], r: Ext3) {
        hvzk_tests::OUTER_TRACE.with(|tr| tr.borrow_mut().push(hvzk_tests::OuterRound { g, sent, r }));
    }
}

struct ProverS128;

impl ProverTier for ProverS128 {
    type F = Ext5;
    type T = KeccakTranscript48;

    const DIGEST_BYTES: usize = DIGEST48_BYTES;
    const SALT_BYTES: usize = STAGE0_SALT_BYTES_S128;

    #[inline]
    fn params(tier: SolanaSecurityTier, wv_total: usize) -> Option<BaseFoldParams> {
        match tier {
            SolanaSecurityTier::Standard128 => BaseFoldParams::standard128(wv_total),
            _ => None,
        }
    }

    #[inline]
    fn next_elem(tape: &mut ProverTape) -> Ext5 {
        tape.next_ext5()
    }

    #[inline]
    fn push_elem(elem: Ext5, out: &mut Vec<u8>) {
        out.extend_from_slice(&elem.to_bytes());
    }

    #[inline]
    fn hash_stage0(m0: GF2_64, m1: GF2_64, w0: Ext5, w1: Ext5, salt: &[u8]) -> DigBuf {
        let s: &[u8; STAGE0_SALT_BYTES_S128] = salt[..STAGE0_SALT_BYTES_S128].try_into().unwrap();
        hash_stage0_leaf_s128(&HostKeccak256, m0, m1, w0, w1, s)
    }

    #[inline]
    fn hash_inner4(vals: &[Ext5; 4]) -> DigBuf {
        hash_inner_leaf_4_s128(&HostKeccak256, vals)
    }

    #[inline]
    fn hash_node(level: u8, parent_idx: u32, left: &DigBuf, right: &DigBuf) -> DigBuf {
        hash_merkle_node_s128(&HostKeccak256, level, parent_idx, left, right)
    }

    #[cfg(test)]
    fn record_inner_round(_f: [Ext5; 2], _c: [Ext5; 2], _w: [Ext5; 2], _m: [Ext5; 2], _r: Ext5) {}

    #[cfg(test)]
    fn forge_mask_sum_override() -> Option<Ext5> {
        None
    }

    #[cfg(test)]
    fn uncommitted_outer_mask_shift() -> Option<Ext5> {
        None
    }

    #[cfg(test)]
    fn scripted_outer_round(_k: usize) -> Option<[Ext5; 3]> {
        None
    }

    #[cfg(test)]
    fn record_outer_round(_g: [Ext5; 3], _sent: [Ext5; 3], _r: Ext5) {}
}

/// Complete Merkle tree for smaller inner BaseFold stages (`O(2^h * DIGEST_BYTES)` packed bytes).
struct MerkleTree<P: ProverTier> {
    levels: Vec<Vec<u8>>,
    _marker: core::marker::PhantomData<P>,
}

impl<P: ProverTier> MerkleTree<P> {
    fn build(leaves: Vec<u8>) -> Self {
        let d = P::DIGEST_BYTES;
        assert!(leaves.len() % d == 0);
        let n_leaves = leaves.len() / d;
        assert!(n_leaves.is_power_of_two());
        let mut levels = vec![leaves];
        let mut lvl_idx = 0u8;
        while levels.last().unwrap().len() > d {
            let prev = levels.last().unwrap();
            let pairs = prev.len() / (2 * d);
            let mut next = vec![0u8; pairs * d];
            #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
            if pairs >= 2_048 {
                let n_threads = scoped_threads(8);
                let chunk_pairs = pairs.div_ceil(n_threads);
                std::thread::scope(|s| {
                    for (tid, out_chunk) in next.chunks_mut(chunk_pairs * d).enumerate() {
                        let p_start = tid * chunk_pairs;
                        let count = out_chunk.len() / d;
                        s.spawn(move || {
                            let mut lbuf = [0u8; DIGEST48_BYTES];
                            let mut rbuf = [0u8; DIGEST48_BYTES];
                            for k in 0..count {
                                let p = p_start + k;
                                let off = p * 2 * d;
                                lbuf[..d].copy_from_slice(&prev[off..off + d]);
                                rbuf[..d].copy_from_slice(&prev[off + d..off + 2 * d]);
                                let h = P::hash_node(lvl_idx, p as u32, &lbuf, &rbuf);
                                out_chunk[k * d..(k + 1) * d].copy_from_slice(&h[..d]);
                            }
                        });
                    }
                });
                levels.push(next);
                lvl_idx += 1;
                continue;
            }
            let mut lbuf = [0u8; DIGEST48_BYTES];
            let mut rbuf = [0u8; DIGEST48_BYTES];
            for p in 0..pairs {
                let off = p * 2 * d;
                lbuf[..d].copy_from_slice(&prev[off..off + d]);
                rbuf[..d].copy_from_slice(&prev[off + d..off + 2 * d]);
                let h = P::hash_node(lvl_idx, p as u32, &lbuf, &rbuf);
                next[p * d..(p + 1) * d].copy_from_slice(&h[..d]);
            }
            levels.push(next);
            lvl_idx += 1;
        }
        Self { levels, _marker: core::marker::PhantomData }
    }

    fn root(&self) -> DigBuf {
        let d = P::DIGEST_BYTES;
        let mut out = [0u8; DIGEST48_BYTES];
        out[..d].copy_from_slice(&self.levels.last().unwrap()[..d]);
        out
    }

    fn emit_octopus_siblings(&self, sorted_unique_indices: &[usize], out: &mut Vec<u8>) {
        let d = P::DIGEST_BYTES;
        let height = self.levels.len() - 1;
        let mut cur: Vec<usize> = sorted_unique_indices.to_vec();
        for lvl in 0..height {
            let nodes = &self.levels[lvl];
            let mut next = Vec::with_capacity(cur.len());
            let mut i = 0usize;
            while i < cur.len() {
                let idx = cur[i];
                let parent = idx >> 1;
                if (idx & 1) == 0 && i + 1 < cur.len() && cur[i + 1] == idx + 1 {
                    next.push(parent);
                    i += 2;
                } else {
                    let sib = idx ^ 1;
                    out.extend_from_slice(&nodes[sib * d..(sib + 1) * d]);
                    next.push(parent);
                    i += 1;
                }
            }
            cur = next;
        }
        debug_assert_eq!(cur, vec![0]);
    }
}

#[inline]
fn next_salt_from_xof(rng: &mut XofRng, out: &mut [u8]) {
    for chunk in out.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
}

/// Stage-0 subtree cache height (`2^4 = 16` leaves per subtree -> `<= 1.0 MiB` upper tree at
/// `Everyday80` / `<= 1.5 MiB` at `Standard128` for `m = 16`, cutting Stage-0 opening hashing by
/// `~55x–86x` while eliminating 2x redundant LCH coset encoding!).
const STAGE0_SUBTREE_H: usize = 4;

#[inline]
fn subtree_salts_rng(salts_seed: [u8; 32], subtree_idx: usize) -> XofRng {
    let mut seed = salts_seed;
    let idx_bytes = (subtree_idx as u64).to_le_bytes();
    for i in 0..8 {
        seed[i] ^= idx_bytes[i];
    }
    XofRng::from_seed(seed)
}

/// Compact upper Stage-0 Merkle tree storing levels `subtree_h..=height` (`<= 1.5 MiB` at `d0 = 19`).
struct Stage0UpperTree<P: ProverTier> {
    subtree_h: usize,
    levels: Vec<Vec<u8>>,
    _marker: core::marker::PhantomData<P>,
}

impl<P: ProverTier> Stage0UpperTree<P> {
    fn root(&self) -> DigBuf {
        let d = P::DIGEST_BYTES;
        let mut out = [0u8; DIGEST48_BYTES];
        out[..d].copy_from_slice(&self.levels.last().unwrap()[..d]);
        out
    }
}

/// Hash all `16`-leaf subtrees inside one `2^m` coset block `u` into `sub_roots_u`.
#[allow(clippy::too_many_arguments)]
fn hash_stage0_block_subtrees<P: ProverTier>(
    blk_m: &[GF2_64],
    blk_w: &[P::F],
    u: usize,
    leaves_per_block: usize,
    subtree_h: usize,
    salts_seed: [u8; 32],
    sub_roots_u: &mut [u8],
) {
    let d = P::DIGEST_BYTES;
    let subtree_leaves = 1usize << subtree_h;
    let st_base = (u * leaves_per_block) >> subtree_h;
    let st_count = leaves_per_block >> subtree_h;
    let mut salt = [0u8; STAGE0_SALT_BYTES_S128];
    let mut buf = [[0u8; DIGEST48_BYTES]; 16];
    for st_local in 0..st_count {
        let st = st_base + st_local;
        let mut s_rng = subtree_salts_rng(salts_seed, st);
        for local in 0..subtree_leaves {
            let ql = (st_local << subtree_h) + local;
            next_salt_from_xof(&mut s_rng, &mut salt[..P::SALT_BYTES]);
            buf[local] = P::hash_stage0(
                blk_m[2 * ql],
                blk_m[2 * ql + 1],
                blk_w[2 * ql],
                blk_w[2 * ql + 1],
                &salt[..P::SALT_BYTES],
            );
        }
        let mut len = subtree_leaves;
        for lvl in 0..subtree_h {
            let pairs = len >> 1;
            let parent_base = st << (subtree_h - 1 - lvl);
            for k in 0..pairs {
                buf[k] = P::hash_node(lvl as u8, (parent_base + k) as u32, &buf[2 * k], &buf[2 * k + 1]);
            }
            len = pairs;
        }
        sub_roots_u[st_local * d..(st_local + 1) * d].copy_from_slice(&buf[0][..d]);
    }
}

/// Encode the Stage-0 disjoint-coset codewords and cache `code_m` (`<= 4 MiB`), optional `code_w`
/// (`<= 12 MiB` when `keep_code_w`), and the compact upper Merkle tree starting at level
/// `STAGE0_SUBTREE_H` (`<= 1.5 MiB`).
///
/// When `keep_code_w == false` (`Standard128` at `m = 16`, where `code_w` would be `20 MiB`),
/// streams `2.5 MiB` `blk_w` slices instead of allocating `code_w` so total peak heap stays
/// strictly `< 35 MiB` (well below the `45 MiB` browser WASM budget!).
fn build_stage0_cache<P: ProverTier>(
    p_m_coeffs: &[GF2_64],
    omega_coeffs: &[P::F],
    d0: usize,
    dom: &CosetDomain,
    n_leaves0: usize,
    salts_seed: [u8; 32],
    keep_code_w: bool,
) -> (Vec<GF2_64>, Option<Vec<P::F>>, Stage0UpperTree<P>) {
    let block_m = p_m_coeffs.len();
    let m = block_m.trailing_zeros() as usize;
    let n_blocks = 1usize << (d0 - m);
    let leaves_per_block = block_m >> 1;
    let height = n_leaves0.trailing_zeros() as usize;
    let subtree_h = STAGE0_SUBTREE_H.min(height);
    let subtree_leaves = 1usize << subtree_h;
    debug_assert!(leaves_per_block >= subtree_leaves && subtree_leaves <= 16);
    let n_subtrees = n_leaves0 >> subtree_h;
    let st_count = leaves_per_block >> subtree_h;
    let d = P::DIGEST_BYTES;

    let mut code_m = vec![GF2_64::ZERO; 1usize << d0];
    let mut sub_roots = vec![0u8; n_subtrees * d];

    let code_w_opt = if keep_code_w {
        let mut code_w = vec![P::F::ZERO; 1usize << d0];
        #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
        {
            // Contiguous runs of blocks per worker: one block each when there are threads to spare.
            let blocks_per_worker = n_blocks.div_ceil(scoped_threads(n_blocks));
            std::thread::scope(|s| {
                for (wid, ((cm_grp, cw_grp), sr_grp)) in code_m
                    .chunks_mut(blocks_per_worker * block_m)
                    .zip(code_w.chunks_mut(blocks_per_worker * block_m))
                    .zip(sub_roots.chunks_mut(blocks_per_worker * st_count * d))
                    .enumerate()
                {
                    s.spawn(move || {
                        for (local_u, ((cm_u, cw_u), sr_u)) in cm_grp
                            .chunks_mut(block_m)
                            .zip(cw_grp.chunks_mut(block_m))
                            .zip(sr_grp.chunks_mut(st_count * d))
                            .enumerate()
                        {
                            let u = wid * blocks_per_worker + local_u;
                            encode_coset_block_gf64(p_m_coeffs, u, dom, cm_u);
                            encode_coset_block_ext(omega_coeffs, u, dom, cw_u);
                            hash_stage0_block_subtrees::<P>(
                                cm_u,
                                cw_u,
                                u,
                                leaves_per_block,
                                subtree_h,
                                salts_seed,
                                sr_u,
                            );
                        }
                    });
                }
            });
        }
        #[cfg(all(target_arch = "wasm32", not(feature = "wasm-threads")))]
        {
            for u in 0..n_blocks {
                let off = u * block_m;
                let sr_off = u * st_count * d;
                encode_coset_block_gf64(p_m_coeffs, u, dom, &mut code_m[off..off + block_m]);
                encode_coset_block_ext(omega_coeffs, u, dom, &mut code_w[off..off + block_m]);
                hash_stage0_block_subtrees::<P>(
                    &code_m[off..off + block_m],
                    &code_w[off..off + block_m],
                    u,
                    leaves_per_block,
                    subtree_h,
                    salts_seed,
                    &mut sub_roots[sr_off..sr_off + st_count * d],
                );
            }
        }
        Some(code_w)
    } else {
        // Stream `blk_w` (`2.5 MiB` per worker, capped at 4 workers -> `<= 10 MiB` transient) so
        // `S128 m=16` never materializes the `20 MiB` `code_w` buffer!
        #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
        {
            let workers = n_blocks.min(4);
            let blocks_per_worker = n_blocks.div_ceil(workers);
            std::thread::scope(|s| {
                for (wid, (cm_grp, sr_grp)) in code_m
                    .chunks_mut(blocks_per_worker * block_m)
                    .zip(sub_roots.chunks_mut(blocks_per_worker * st_count * d))
                    .enumerate()
                {
                    let u_start = wid * blocks_per_worker;
                    s.spawn(move || {
                        let mut blk_w = vec![P::F::ZERO; block_m];
                        for (local_u, (cm_u, sr_u)) in cm_grp
                            .chunks_mut(block_m)
                            .zip(sr_grp.chunks_mut(st_count * d))
                            .enumerate()
                        {
                            let u = u_start + local_u;
                            encode_coset_block_gf64(p_m_coeffs, u, dom, cm_u);
                            encode_coset_block_ext(omega_coeffs, u, dom, &mut blk_w);
                            hash_stage0_block_subtrees::<P>(
                                cm_u,
                                &blk_w,
                                u,
                                leaves_per_block,
                                subtree_h,
                                salts_seed,
                                sr_u,
                            );
                        }
                    });
                }
            });
        }
        #[cfg(all(target_arch = "wasm32", not(feature = "wasm-threads")))]
        {
            let mut blk_w = vec![P::F::ZERO; block_m];
            for u in 0..n_blocks {
                let off = u * block_m;
                let sr_off = u * st_count * d;
                encode_coset_block_gf64(p_m_coeffs, u, dom, &mut code_m[off..off + block_m]);
                encode_coset_block_ext(omega_coeffs, u, dom, &mut blk_w);
                hash_stage0_block_subtrees::<P>(
                    &code_m[off..off + block_m],
                    &blk_w,
                    u,
                    leaves_per_block,
                    subtree_h,
                    salts_seed,
                    &mut sub_roots[sr_off..sr_off + st_count * d],
                );
            }
        }
        None
    };

    let mut levels = Vec::with_capacity(height - subtree_h + 1);
    levels.push(sub_roots);
    let mut lvl = subtree_h;
    let mut lbuf = [0u8; DIGEST48_BYTES];
    let mut rbuf = [0u8; DIGEST48_BYTES];
    while levels.last().unwrap().len() > d {
        let prev = levels.last().unwrap();
        let pairs = prev.len() / (2 * d);
        let mut next = vec![0u8; pairs * d];
        #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
        if pairs >= 2_048 {
            let n_threads = scoped_threads(8);
            let chunk_pairs = pairs.div_ceil(n_threads);
            std::thread::scope(|s| {
                for (tid, out_chunk) in next.chunks_mut(chunk_pairs * d).enumerate() {
                    let p_start = tid * chunk_pairs;
                    let count = out_chunk.len() / d;
                    s.spawn(move || {
                        let mut lb = [0u8; DIGEST48_BYTES];
                        let mut rb = [0u8; DIGEST48_BYTES];
                        for k in 0..count {
                            let p = p_start + k;
                            let off = p * 2 * d;
                            lb[..d].copy_from_slice(&prev[off..off + d]);
                            rb[..d].copy_from_slice(&prev[off + d..off + 2 * d]);
                            let h = P::hash_node(lvl as u8, p as u32, &lb, &rb);
                            out_chunk[k * d..(k + 1) * d].copy_from_slice(&h[..d]);
                        }
                    });
                }
            });
            levels.push(next);
            lvl += 1;
            continue;
        }
        for p in 0..pairs {
            let off = p * 2 * d;
            lbuf[..d].copy_from_slice(&prev[off..off + d]);
            rbuf[..d].copy_from_slice(&prev[off + d..off + 2 * d]);
            let h = P::hash_node(lvl as u8, p as u32, &lbuf, &rbuf);
            next[p * d..(p + 1) * d].copy_from_slice(&h[..d]);
        }
        levels.push(next);
        lvl += 1;
    }

    (code_m, code_w_opt, Stage0UpperTree { subtree_h, levels, _marker: core::marker::PhantomData })
}

/// Emit opened Stage-0 leaf fibers and exact Octopus-deduplicated Merkle siblings using the cached
/// `(code_m, code_w)` codewords and [`Stage0UpperTree`], re-hashing ONLY the `<= q` touched
/// `16`-leaf subtrees instead of all `262,144` leaves (`~55x–86x` fewer opening hashes!).
#[allow(clippy::too_many_arguments)]
fn emit_stage0_openings_and_octopus_cached<P: ProverTier>(
    code_m: &[GF2_64],
    code_w: Option<&[P::F]>,
    omega_coeffs: Option<&[P::F]>,
    dom: &CosetDomain,
    n_leaves0: usize,
    salts_seed: [u8; 32],
    upper: &Stage0UpperTree<P>,
    active: &[usize],
    proof: &mut Vec<u8>,
) {
    let height = n_leaves0.trailing_zeros() as usize;
    let subtree_h = upper.subtree_h;
    let subtree_leaves = 1usize << subtree_h;
    let d = P::DIGEST_BYTES;

    let mut needed: Vec<Vec<usize>> = Vec::with_capacity(height);
    let mut cur_active = active.to_vec();
    for _ in 0..height {
        let mut lvl_need = Vec::new();
        let mut next = Vec::with_capacity(cur_active.len());
        let mut i = 0usize;
        while i < cur_active.len() {
            let idx = cur_active[i];
            let parent = idx >> 1;
            if (idx & 1) == 0 && i + 1 < cur_active.len() && cur_active[i + 1] == idx + 1 {
                next.push(parent);
                i += 2;
            } else {
                lvl_need.push(idx ^ 1);
                next.push(parent);
                i += 1;
            }
        }
        needed.push(lvl_need);
        cur_active = next;
    }
    debug_assert_eq!(cur_active, vec![0]);

    let mut need_pos_lo = vec![0usize; subtree_h];
    let mut saved_lo: Vec<Vec<DigBuf>> =
        (0..subtree_h).map(|l| Vec::with_capacity(needed[l].len())).collect();

    // When `code_w` was folded in-place to cap `S128 m=16` peak heap `< 45 MiB`, lazily re-encode
    // only the touched `2^m` blocks of `omega_coeffs` into a single `2.5 MiB` scratch buffer.
    let block_m = omega_coeffs.map_or(0, |c| c.len());
    let leaves_per_block = block_m >> 1;
    let mut blk_w = if code_w.is_none() { vec![P::F::ZERO; block_m] } else { Vec::new() };
    let mut cached_u: Option<usize> = None;

    let mut salt = [0u8; STAGE0_SALT_BYTES_S128];
    let mut buf = [[0u8; DIGEST48_BYTES]; 16];
    let mut a_pos = 0usize;

    while a_pos < active.len() {
        let st = active[a_pos] >> subtree_h;
        if code_w.is_none() {
            let u = (st << subtree_h) / leaves_per_block;
            if cached_u != Some(u) {
                encode_coset_block_ext(omega_coeffs.unwrap(), u, dom, &mut blk_w);
                cached_u = Some(u);
            }
        }
        let mut s_rng = subtree_salts_rng(salts_seed, st);
        for local in 0..subtree_leaves {
            let q = (st << subtree_h) + local;
            next_salt_from_xof(&mut s_rng, &mut salt[..P::SALT_BYTES]);
            let m0 = code_m[2 * q];
            let m1 = code_m[2 * q + 1];
            let (w0, w1) = match code_w {
                Some(cw) => (cw[2 * q], cw[2 * q + 1]),
                None => {
                    let ql = q % leaves_per_block;
                    (blk_w[2 * ql], blk_w[2 * ql + 1])
                }
            };
            if a_pos < active.len() && active[a_pos] == q {
                proof.extend_from_slice(&m0.to_bytes());
                proof.extend_from_slice(&m1.to_bytes());
                P::push_elem(w0, proof);
                P::push_elem(w1, proof);
                proof.extend_from_slice(&salt[..P::SALT_BYTES]);
                a_pos += 1;
            }
            buf[local] = P::hash_stage0(m0, m1, w0, w1, &salt[..P::SALT_BYTES]);
        }
        for lvl in 0..subtree_h {
            let len = subtree_leaves >> lvl;
            let base_idx = st << (subtree_h - lvl);
            while need_pos_lo[lvl] < needed[lvl].len()
                && needed[lvl][need_pos_lo[lvl]] < base_idx + len
            {
                let sib = needed[lvl][need_pos_lo[lvl]];
                debug_assert!(sib >= base_idx);
                saved_lo[lvl].push(buf[sib - base_idx]);
                need_pos_lo[lvl] += 1;
            }
            let pairs = len >> 1;
            let parent_base = base_idx >> 1;
            for k in 0..pairs {
                buf[k] = P::hash_node(lvl as u8, (parent_base + k) as u32, &buf[2 * k], &buf[2 * k + 1]);
            }
        }
        debug_assert_eq!(&buf[0][..d], &upper.levels[0][st * d..(st + 1) * d]);
    }
    debug_assert_eq!(a_pos, active.len());

    for lvl in 0..subtree_h {
        debug_assert_eq!(saved_lo[lvl].len(), needed[lvl].len());
        for sib in &saved_lo[lvl] {
            proof.extend_from_slice(&sib[..d]);
        }
    }
    for lvl in subtree_h..height {
        let nodes = &upper.levels[lvl - subtree_h];
        for &sib in &needed[lvl] {
            proof.extend_from_slice(&nodes[sib * d..(sib + 1) * d]);
        }
    }
}

/// In-place Möbius transform on `GF(2^64)` vector of power-of-two length.
fn mobius_gf64(a: &mut [GF2_64]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut step = 1usize;
    while step < n {
        let chunk = step << 1;
        let mut base = 0usize;
        while base < n {
            for i in 0..step {
                let lo = a[base + i];
                a[base + step + i] ^= lo;
            }
            base += chunk;
        }
        step = chunk;
    }
}

/// Evaluate one independent `2^m` block `u` (`code[u*2^m .. (u+1)*2^m]`) of the disjoint-coset LCH
/// codeword in-place inside `out[..2^m]` from Möbius-transformed `GF(2^64)` coefficients `coeffs`.
fn encode_coset_block_gf64(coeffs: &[GF2_64], u: usize, dom: &CosetDomain, out: &mut [GF2_64]) {
    let block_m = coeffs.len();
    let m = block_m.trailing_zeros() as usize;
    out.copy_from_slice(coeffs);
    for s in (0..m).rev() {
        let half = 1usize << s;
        let n_local = 1usize << (m - s - 1);
        let j_base = u << (m - s - 1);
        for local_j in 0..n_local {
            let tw = dom.twiddle(s, j_base | local_j);
            let base = local_j << (s + 1);
            if half >= 4 {
                let pre = PreMulGf64::new(tw);
                for g in 0..half {
                    let o = out[base + half + g];
                    let lo = out[base + g] ^ pre.mul(o);
                    out[base + g] = lo;
                    out[base + half + g] = lo ^ o;
                }
            } else {
                for g in 0..half {
                    let o = out[base + half + g];
                    let lo = out[base + g] ^ (o * tw);
                    out[base + g] = lo;
                    out[base + half + g] = lo ^ o;
                }
            }
        }
    }
}

/// Evaluate one independent `2^m` block `u` (`code[u*2^m .. (u+1)*2^m]`) of the disjoint-coset LCH
/// codeword in-place inside `out[..2^m]` from `xor_transform_f` [`SlabExt`] coefficients `coeffs`.
fn encode_coset_block_ext<F: SlabExt>(coeffs: &[F], u: usize, dom: &CosetDomain, out: &mut [F]) {
    let block_m = coeffs.len();
    let m = block_m.trailing_zeros() as usize;
    out.copy_from_slice(coeffs);
    for s in (0..m).rev() {
        let half = 1usize << s;
        let n_local = 1usize << (m - s - 1);
        let j_base = u << (m - s - 1);
        for local_j in 0..n_local {
            let tw = dom.twiddle(s, j_base | local_j);
            let base = local_j << (s + 1);
            if half >= 4 {
                let pre = PreMulGf64::new(tw);
                for g in 0..half {
                    let o = out[base + half + g];
                    let lo = out[base + g] ^ o.mul_pre_gf64(&pre);
                    out[base + g] = lo;
                    out[base + half + g] = lo ^ o;
                }
            } else {
                for g in 0..half {
                    let o = out[base + half + g];
                    let lo = out[base + g] ^ o.mul_gf64(tw);
                    out[base + g] = lo;
                    out[base + half + g] = lo ^ o;
                }
            }
        }
    }
}

fn fold_ext_vec<F: SlabExt>(v: &[F], r: F) -> Vec<F> {
    let pre = r.pre_mul();
    v.chunks_exact(2)
        .map(|p| p[0] ^ F::pre_mul_apply(&pre, p[0] ^ p[1]))
        .collect()
}

/// The hypercube values of `low(Y p_o)` for the hypercube values `vals` of a round's polynomial
/// ([`times_y_odd`] on its novel-basis coefficients), and its top coefficient `p[2^n - 1]`, the
/// sum of all values.
fn times_y_odd_values<F: SlabExt>(vals: &[F], scales: &[GF2_64]) -> (Vec<F>, F) {
    let mut coeffs = vals.to_vec();
    xor_transform_f(&mut coeffs);
    let top = coeffs[coeffs.len() - 1];
    let mut t: Vec<F> = (0..vals.len() / 2).map(|x| times_y_odd(&coeffs, x, scales)).collect();
    drop(coeffs);
    xor_transform_f(&mut t);
    (t, top)
}

/// The hypercube values of `low(Y p)` for the hypercube values `vals` of a polynomial ([`times_y`]
/// on its novel-basis coefficients), and its top coefficient `p[2^n - 1]`.
fn times_y_values<F: SlabExt>(vals: &[F], scales: &[GF2_64]) -> (Vec<F>, F) {
    let mut coeffs = vals.to_vec();
    xor_transform_f(&mut coeffs);
    let top = coeffs[coeffs.len() - 1];
    let mut t: Vec<F> = (0..vals.len()).map(|x| times_y(&coeffs, x, scales)).collect();
    drop(coeffs);
    xor_transform_f(&mut t);
    (t, top)
}

/// A fold round's affine terms against the weight `w` (hypercube values): `e0 = <T, w_e>` and
/// `e1 = <T, w_e + w_o>`, so the folded claim is `q(r) + beta (e0 + r e1)`.
fn affine_round_terms<F: SlabExt>(t: &[F], w: &[F]) -> [F; 2] {
    let (mut e0, mut e1) = (F::ZERO, F::ZERO);
    for (&tv, q) in t.iter().zip(w.chunks_exact(2)) {
        e0 ^= tv * q[0];
        e1 ^= tv * (q[0] ^ q[1]);
    }
    [e0, e1]
}

/// The first fold of the interleaved stage-0 code at pair `j`: the committed `GF(2^64)` symbols
/// `m` and the mask's symbols `w` at the points `tw, tw + 1`, joined as
/// `m + (gamma + delta Y) w` ([`mask_join`]), then folded by [`affine_fold_pair`].
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn fold0_pair<F: SlabExt>(
    r: F,
    beta: F,
    gamma: F,
    delta: F,
    m: [GF2_64; 2],
    w: [F; 2],
    tw: GF2_64,
    y: GF2_64,
) -> F {
    let [lo, hi] = mask_join(gamma, delta, m, w, tw);
    affine_fold_pair(r, beta, lo, hi, tw, y)
}

fn quad_round_msg<F: SlabExt>(a: &[F], b: &[F]) -> [F; 2] {
    let (mut c0, mut c2) = (F::ZERO, F::ZERO);
    for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
        c0 ^= p[0] * q[0];
        c2 ^= (p[0] ^ p[1]) * (q[0] ^ q[1]);
    }
    [c0, c2]
}

/// Pre-packed single-block Keccak-256 PoW template (`state_bytes` in `{32, 48}`, `domain` in
/// `{b"POW1", b"POW2"}`). Avoids per-nonce byte copying and zero-filling in the hot PoW loop.
#[inline]
fn pow_template(state: &[u8], domain: &[u8; 4]) -> ([u64; 25], usize, u64) {
    debug_assert!(state.len() == 32 || state.len() == 48);
    let k = state.len() / 8;
    let mut base = [0u64; 25];
    for i in 0..k {
        base[i] = u64::from_le_bytes(state[8 * i..8 * i + 8].try_into().unwrap());
    }
    let dom_u32 = u32::from_le_bytes(*domain) as u64;
    base[k] = dom_u32;
    base[k + 1] = 0x01u64 << 32;
    base[16] = 0x80u64 << 56;
    (base, k, dom_u32)
}

#[inline(always)]
fn pow_template_ok(base: &[u64; 25], k: usize, dom_u32: u64, nonce: u64, pow_bits: u32) -> bool {
    let mut st = *base;
    st[k] = dom_u32 | (nonce << 32);
    st[k + 1] = (nonce >> 32) | (0x01u64 << 32);
    keccak_f1600(&mut st);
    st[0].trailing_zeros() >= pow_bits
}

/// Deterministic minimal-nonce `[HKKTW26]` Keccak-256 PoW grinder.
///
/// For `pow_bits <= 18` (`<= 2^18` hashes, `< 0.5 ms` native), runs directly on the caller thread
/// without OS thread-spawn overhead. For heavier `pow_bits > 18` (`Standard128`), searches across
/// worker threads and returns the strictly minimal winning nonce so proofs are 100% deterministic
/// given `(witness, entropy)`.
#[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
fn grind_pow_generic(state: &[u8], domain: &[u8; 4], pow_bits: u32) -> u64 {
    if pow_bits == 0 {
        return 0;
    }
    let (base, k, dom_u32) = pow_template(state, domain);
    if pow_bits <= 18 {
        let mut nonce = 0u64;
        loop {
            if pow_template_ok(&base, k, dom_u32, nonce, pow_bits) {
                return nonce;
            }
            nonce = nonce.wrapping_add(1);
        }
    }
    use std::sync::atomic::{AtomicU64, Ordering};
    let n_threads = scoped_threads(24);
    let best = AtomicU64::new(u64::MAX);
    std::thread::scope(|s| {
        for tid in 0..n_threads {
            let best_ref = &best;
            s.spawn(move || {
                let mut nonce = tid as u64;
                let stride = n_threads as u64;
                let mut iter = 0u32;
                loop {
                    if (iter & 0x1FFF) == 0 && nonce >= best_ref.load(Ordering::Relaxed) {
                        return;
                    }
                    if pow_template_ok(&base, k, dom_u32, nonce, pow_bits) {
                        best_ref.fetch_min(nonce, Ordering::SeqCst);
                        return;
                    }
                    nonce = nonce.wrapping_add(stride);
                    iter = iter.wrapping_add(1);
                }
            });
        }
    });
    best.load(Ordering::SeqCst)
}

#[cfg(all(target_arch = "wasm32", not(feature = "wasm-threads")))]
fn grind_pow_generic(state: &[u8], domain: &[u8; 4], pow_bits: u32) -> u64 {
    if pow_bits == 0 {
        return 0;
    }
    let (base, k, dom_u32) = pow_template(state, domain);
    let mut nonce = 0u64;
    loop {
        if pow_template_ok(&base, k, dom_u32, nonce, pow_bits) {
            return nonce;
        }
        nonce = nonce.wrapping_add(1);
    }
}

/// Check `GF(2)`-span of `{eq(vars, x)}_{x < 2^k}` equals `F` (`192` bits for `Ext3`, `320` for `Ext5`).
fn eq_spans_ext<F: SlabExt>(vars: &[F]) -> bool {
    let n = 1usize << vars.len();
    let mut eq = vec![F::ZERO; n];
    fill_eq_table_f(vars, &mut eq);
    let mut basis: Vec<([u64; 5], usize)> = Vec::with_capacity(F::BITS);
    for e in eq {
        let mut x = [0u64; 5];
        for l in 0..F::LIMBS {
            x[l] = e.limb(l);
        }
        for &(b, p) in &basis {
            if ((x[p / 64] >> (p % 64)) & 1) == 1 {
                for l in 0..F::LIMBS {
                    x[l] ^= b[l];
                }
            }
        }
        let mut piv = None;
        for limb in 0..F::LIMBS {
            if x[limb] != 0 {
                piv = Some(limb * 64 + x[limb].trailing_zeros() as usize);
                break;
            }
        }
        if let Some(p) = piv {
            basis.push((x, p));
            if basis.len() == F::BITS {
                return true;
            }
        }
    }
    false
}

fn outer_finals_masked<F: SlabExt>(r_j: &[F], r_rows_lo: &[F]) -> bool {
    let vars: Vec<F> = r_j.iter().chain(r_rows_lo).copied().collect();
    eq_spans_ext(&vars)
}

/// Encode public I/O word constraints `[(word_idx, value)]` into canonical bytes and return `(bytes, digest)`.
pub fn encode_public_io(pub_words: &[(u16, u64)]) -> (Vec<u8>, Digest) {
    assert!(pub_words.len() <= 64);
    let mut out = Vec::with_capacity(2 + 10 * pub_words.len());
    out.extend_from_slice(&(pub_words.len() as u16).to_le_bytes());
    for &(w, v) in pub_words {
        out.extend_from_slice(&w.to_le_bytes());
        out.extend_from_slice(&v.to_le_bytes());
    }
    let digest = host_keccak256(&out);
    (out, digest)
}

/// Encode `B = 2^{log_b}` batched public I/O statements into packed blocks and compute
/// `statements_root = keccak256(B_u16_le || pub_io_digest_0 || ... || pub_io_digest_{B-1})`.
pub fn encode_batched_statements(pub_words_batch: &[&[(u16, u64)]]) -> (Vec<u8>, Digest) {
    let b = pub_words_batch.len();
    assert!(b.is_power_of_two() && b <= MAX_BATCH_COUNT);
    let mut packed = Vec::new();
    let mut root_in = Vec::with_capacity(2 + 32 * b);
    root_in.extend_from_slice(&(b as u16).to_le_bytes());
    for pw in pub_words_batch {
        let (blk, d) = encode_public_io(pw);
        packed.extend_from_slice(&blk);
        root_in.extend_from_slice(&d);
    }
    let root = host_keccak256(&root_in);
    (packed, root)
}

/// Encode a `WprgVk` PDA payload (`[wprg_len: u32][wprg_bytes][shout_spec_bytes]`) and return `(payload, vk_digest)`.
pub fn encode_vk_payload(
    wprg_bytes: &[u8],
    shout_pairs: &[(u16, u16)],
    shout_table: &[u64],
) -> (Vec<u8>, Digest) {
    let mut out =
        Vec::with_capacity(4 + wprg_bytes.len() + 4 + 4 * shout_pairs.len() + 8 * shout_table.len());
    out.extend_from_slice(&(wprg_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(wprg_bytes);
    if shout_pairs.is_empty() {
        assert!(shout_table.is_empty());
        out.extend_from_slice(&[0u8; 4]);
    } else {
        assert!(shout_pairs.len().is_power_of_two() && shout_table.len().is_power_of_two());
        let log_t = shout_table.len().trailing_zeros() as u8;
        out.extend_from_slice(&(shout_pairs.len() as u16).to_le_bytes());
        out.push(log_t);
        out.push(0);
        for &(aw, vw) in shout_pairs {
            out.extend_from_slice(&aw.to_le_bytes());
            out.extend_from_slice(&vw.to_le_bytes());
        }
        for &entry in shout_table {
            out.extend_from_slice(&entry.to_le_bytes());
        }
    }
    assert!(VkView::parse(&out).is_some(), "encoded VK payload must parse cleanly");
    let digest = host_keccak256(&out);
    (out, digest)
}

/// The last word of a key payload whose circuit is `2^k` aligned copies of the one it carries: `"RPT" | k`.
pub const REPEATED_KEY_TAG: &[u8; 3] = b"RPT";
/// Most copies of a repeated key (`log2`).
pub const MAX_LOG_COPIES: u8 = 5;

/// The key payload of `2^log_copies` copies of one circuit, `[wprg_len: u32][WPRG][RPT | log_copies]`, for the EVM
/// verifier (`KeccakSlabFront.lean`), which reads one copy whatever their number; no Solana key account takes it.
/// Copy `c` has words `c << w ..` and rows `c << r ..`, where `2^w` and `2^r` are the least powers of two that hold one
/// copy's words and rows (`PanZk.Zkvm.SlabRepeat.repeated`).
#[derive(Clone, Debug)]
pub struct RepeatedKey {
    /// What the verifier hashes and reads.
    pub payload: Vec<u8>,
    pub vk_digest: Digest,
    /// The same circuit written out, as a plain key payload.
    pub flat: Vec<u8>,
    pub log_copies: u8,
    /// Words between the starts of two copies.
    pub word_stride: usize,
}

impl RepeatedKey {
    pub fn new(wprg_bytes: &[u8], log_copies: u8) -> Option<Self> {
        let one = WprgView::parse(wprg_bytes)?;
        let copies = 1usize << log_copies;
        let (word_stride, row_stride) = (one.num_words.next_power_of_two(), one.num_and_rows.next_power_of_two());
        if !(1..=MAX_LOG_COPIES).contains(&log_copies) || copies * row_stride < 16 {
            return None;
        }
        let mut payload = (wprg_bytes.len() as u32).to_le_bytes().to_vec();
        payload.extend_from_slice(wprg_bytes);
        payload.extend_from_slice(REPEATED_KEY_TAG);
        payload.push(log_copies);
        let mut b = LeanWprgBuilder::new(0);
        b.num_words = copies * word_stride;
        for c in 0..copies {
            for row in 0..row_stride {
                let side = |s: usize| -> Vec<(usize, LeanShiftOp)> {
                    let (lo, hi) = if row < one.num_and_rows { one.row_term_range(row, s) } else { (0, 0) };
                    (lo..hi).map(|t| one.term(t)).map(|(w, op)| (c * word_stride + w, op)).collect()
                };
                let k = if row < one.num_and_rows { one.row_consts(row) } else { [0; 3] };
                b.push_row(k[0], side(0), k[1], side(1), k[2], side(2));
            }
        }
        let wprg = b.encode();
        WprgView::parse(&wprg)?;
        let (flat, _) = encode_vk_payload(&wprg, &[], &[]);
        let vk_digest = host_keccak256(&payload);
        Some(Self { payload, vk_digest, flat, log_copies, word_stride })
    }

    /// One trace of the flat circuit from a trace of each copy.
    pub fn join_traces(&self, traces: &[Vec<u64>]) -> Vec<u64> {
        assert_eq!(traces.len(), 1 << self.log_copies);
        let mut out = vec![0; traces.len() * self.word_stride];
        for (c, t) in traces.iter().enumerate() {
            out[c * self.word_stride..][..t.len()].copy_from_slice(t);
        }
        out
    }

    /// Prove under this key's digest. The verifier reads the public words as the same list of words in every copy, copy
    /// after copy: `pub_words[c * n + j]` is word `c * word_stride + w_j`.
    pub fn prove(&self, trace: &[u64], pub_words: &[(u16, u64)], tier: SolanaSecurityTier, entropy: &[u8; 32]) -> ProvedSlab {
        let n = pub_words.len() >> self.log_copies;
        assert!(n > 0 && n << self.log_copies == pub_words.len(), "the copies have equally many public words");
        for (i, &(w, _)) in pub_words.iter().enumerate() {
            assert_eq!(w as usize, (i / n) * self.word_stride + pub_words[i % n].0 as usize, "public word {i}");
        }
        let vk = VkView::parse(&self.flat).expect("a flat key");
        prove_batch_with_digest(vk, &[trace], &[pub_words], tier, entropy, self.vk_digest).expect("a satisfying trace")
    }
}

/// Execute a `PanZk.Zkvm.WordCompile.compileWordRegion` circuit on its input words.
pub fn solve_lean_wprg_trace(wprg: &WprgView<'_>, inputs: &[u64]) -> Option<Vec<u64>> {
    if inputs.len() != wprg.input_words || wprg.num_words != wprg.input_words + wprg.num_and_rows {
        return None;
    }
    let mut w = vec![0u64; wprg.num_words];
    w[..inputs.len()].copy_from_slice(inputs);
    for row in 0..wprg.num_and_rows {
        let target = wprg.input_words + row;
        let mut val = 0u64;
        for bit in 0..64 {
            w[target] = val;
            let [a, b, c] = wprg.eval_row(row, &w);
            val |= (((a & b) ^ c) >> bit & 1) << bit;
        }
        w[target] = val;
        let [a, b, c] = wprg.eval_row(row, &w);
        if (a & b) ^ c != 0 {
            return None;
        }
    }
    Some(w)
}

/// The HVZK mask polynomial of the inner sumcheck over [`SlabExt`].
pub(crate) struct InnerMask<F: SlabExt> {
    a0: F,
    d: Vec<F>,
    c: Vec<F>,
}

impl<F: SlabExt> InnerMask<F> {
    pub(crate) fn new(coeffs: &[F], n: usize) -> Self {
        assert_eq!(coeffs.len(), zk_mask_coeff_count(n));
        Self { a0: coeffs[0], d: coeffs[1..1 + n].to_vec(), c: coeffs[1 + n..].to_vec() }
    }

    pub(crate) fn hypercube_sum(&self) -> F {
        self.c.iter().fold(self.a0, |acc, &c| acc ^ c)
    }
}

/// Run the inner sumcheck on `W M + lambda g` (used directly in tests and as reference).
#[cfg(test)]
pub(crate) fn masked_inner_sumcheck<F: SlabExt>(
    mut w_tbl: Vec<F>,
    mut m_tbl: Vec<F>,
    mask: &InnerMask<F>,
    lambda: F,
    mut round: impl FnMut(F, F) -> F,
) -> (Vec<F>, F, F) {
    let n = mask.d.len();
    assert_eq!(w_tbl.len(), 1usize << n);
    let mut rho = Vec::with_capacity(n);
    let (mut p, mut acc) = (F::ONE, F::ZERO);
    for k in 0..n {
        let [f0, f2] = quad_round_msg(&w_tbl, &m_tbl);
        let c0 = f0 ^ (lambda * p * mask.d[k]);
        let c2 = f2 ^ (lambda * p * mask.c[k]);
        let r = round(c0, c2);
        rho.push(r);
        acc = (r * acc) ^ (p * (mask.d[k] ^ (mask.c[k] * r * r)));
        p *= r;
        w_tbl = fold_ext_vec(&w_tbl, r);
        m_tbl = fold_ext_vec(&m_tbl, r);
    }
    (rho, m_tbl[0], (mask.a0 * p) ^ acc)
}

/// Output of the host prover: canonical binary proof + digests for Solana instructions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvedSlab {
    pub proof_bytes: Vec<u8>,
    pub vk_digest: Digest,
    pub statements_root: Digest,
    pub batch_count: u16,
    pub security_tier: u8,
}

impl ProvedSlab {
    /// Security tier enum of this proof.
    pub fn tier(&self) -> Option<SolanaSecurityTier> {
        SolanaSecurityTier::from_tag(self.security_tier)
    }
}

/// Verify a [`ProvedSlab`] locally using the exact `#![no_std]` cranked verifier (`verify_crank_step`)
/// that executes on Solana `SBPFv3`.
/// This reconstructs the stage with `proved.vk_digest`. Callers must also compare it
/// with their trusted pin (for Solana, [`crate::keccak::sbf_vk_digest`]).
pub fn verify_solana_slab_host(vk_payload: &[u8], proved: &ProvedSlab) -> Result<(), u32> {
    let vk = VkView::parse(vk_payload).ok_or(ERR_INVALID_VK)?;
    let tier = proved.security_tier;
    let payload_off = stage_payload_off_for_tier(tier).ok_or(ERR_PROOF_FORMAT)?;
    let tail_len = vk.wprg.scratch_tail_bytes_for_tier(tier);
    let p = &proved.proof_bytes;
    let stage_len = slab_stage_size(tier, 0, p.len(), tail_len).ok_or(ERR_PROOF_FORMAT)?;
    let mut stage = vec![0u8; stage_len];
    stage[0..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&proved.vk_digest);
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&proved.statements_root);
    stage[STAGE_TIER] = tier;
    stage[STAGE_PHASE] = PHASE_FROZEN;
    stage[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(p.len() as u32).to_le_bytes());
    stage[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&proved.batch_count.to_le_bytes());
    stage[STAGE_TAIL_LEN..STAGE_MERKLE_LVL].copy_from_slice(&(tail_len as u32).to_le_bytes());
    stage[payload_off..payload_off + p.len()].copy_from_slice(p);
    let mut cranks = 0usize;
    loop {
        if verify_crank_step(&HostKeccak256, &vk, &mut stage, 0)? {
            return Ok(());
        }
        cranks += 1;
        if cranks > 25_000 {
            return Err(ERR_PROOF_FORMAT);
        }
    }
}

/// Verify a [`ProvedSlab`] locally while enforcing a minimum [`SolanaSecurityTier`].
/// Refuses any `Everyday80 -> Standard128` downgrade with [`ERR_TIER_DOWNGRADE`] before cranking.
pub fn verify_solana_slab_host_min_tier(
    vk_payload: &[u8],
    proved: &ProvedSlab,
    min_tier: SolanaSecurityTier,
) -> Result<SolanaSecurityTier, u32> {
    let actual = SolanaSecurityTier::from_tag(proved.security_tier).ok_or(ERR_PROOF_FORMAT)?;
    if !actual.satisfies(min_tier) {
        return Err(ERR_TIER_DOWNGRADE);
    }
    verify_solana_slab_host(vk_payload, proved)?;
    Ok(actual)
}

/// Prove a single (`B = 1`) Lean `WPRG` + optional `ShoutRead` + `PublicIO` statement under `Everyday80`.
pub fn prove_solana_slab(
    vk_payload: &[u8],
    witness: &[u64],
    pub_words: &[(u16, u64)],
    entropy: &[u8; 32],
) -> ProvedSlab {
    prove_solana_slab_batch_with_tier(
        vk_payload,
        &[witness],
        &[pub_words],
        SolanaSecurityTier::Everyday80,
        entropy,
    )
}

/// Prove a single (`B = 1`) statement under an explicit [`SolanaSecurityTier`] (`Everyday80` or `Standard128`).
pub fn prove_solana_slab_with_tier(
    vk_payload: &[u8],
    witness: &[u64],
    pub_words: &[(u16, u64)],
    tier: SolanaSecurityTier,
    entropy: &[u8; 32],
) -> ProvedSlab {
    prove_solana_slab_batch_with_tier(vk_payload, &[witness], &[pub_words], tier, entropy)
}

/// Prove `B = 2^{log_b}` (`1 <= B <= 8`) independent statements under `Everyday80`.
pub fn prove_solana_slab_batch(
    vk_payload: &[u8],
    witnesses: &[&[u64]],
    pub_words_batch: &[&[(u16, u64)]],
    entropy: &[u8; 32],
) -> ProvedSlab {
    prove_solana_slab_batch_with_tier(
        vk_payload,
        witnesses,
        pub_words_batch,
        SolanaSecurityTier::Everyday80,
        entropy,
    )
}

/// Prove `B = 2^{log_b}` (`1 <= B <= 8`) independent statements under an explicit
/// [`SolanaSecurityTier`] with the flat Keccak digest, including for EVM fixtures.
/// Use [`prove_solana_slab_batch_for_sbf`] for Solana key accounts.
pub fn prove_solana_slab_batch_with_tier(
    vk_payload: &[u8],
    witnesses: &[&[u64]],
    pub_words_batch: &[&[(u16, u64)]],
    tier: SolanaSecurityTier,
    entropy: &[u8; 32],
) -> ProvedSlab {
    let vk = VkView::parse(vk_payload).expect("valid VK payload");
    prove_batch_with_digest(vk, witnesses, pub_words_batch, tier, entropy, host_keccak256(vk_payload))
        .expect("supported batch and satisfying witnesses")
}

fn checked_sbf_vk_digest(payload: &[u8]) -> Result<Digest, SlbcError> {
    if payload.len() > MAX_VK_BYTES {
        return Err(SlbcError::Unsupported);
    }
    Ok(crate::keccak::sbf_vk_digest(&HostKeccak256, payload))
}

fn check_sbf_tier(tier: SolanaSecurityTier) -> Result<(), SlbcError> {
    match tier {
        SolanaSecurityTier::Everyday80 | SolanaSecurityTier::Standard128 => Ok(()),
        _ => Err(SlbcError::Unsupported),
    }
}

/// Prove for OP_FREEZE_VK, including oversized VKs which cannot fit one
/// Solana hash syscall. Use `sbf_vk_digest` to pin the same key in a pool.
pub fn prove_solana_slab_batch_for_sbf(
    vk_payload: &[u8],
    witnesses: &[&[u64]],
    pub_words_batch: &[&[(u16, u64)]],
    tier: SolanaSecurityTier,
    entropy: &[u8; 32],
) -> ProvedSlab {
    check_sbf_tier(tier).expect("native SBF security tier");
    let digest = checked_sbf_vk_digest(vk_payload).expect("VK fits a Solana key account");
    let vk = VkView::parse(vk_payload).expect("valid VK payload");
    prove_batch_with_digest(vk, witnesses, pub_words_batch, tier, entropy, digest)
        .expect("supported batch and satisfying witnesses")
}

fn prove_batch_with_digest(
    vk: VkView<'_>,
    witnesses: &[&[u64]],
    pub_words_batch: &[&[(u16, u64)]],
    tier: SolanaSecurityTier,
    entropy: &[u8; 32],
    vk_digest: Digest,
) -> Result<ProvedSlab, SlbcProveError> {
    const CODE_W_LIMIT: usize = 16 * 1024 * 1024;
    if tier.is_ext3_layout() {
        prove_solana_slab_batch_tier::<ProverE80>(vk, witnesses, pub_words_batch, tier, entropy, vk_digest, CODE_W_LIMIT)
    } else {
        prove_solana_slab_batch_tier::<ProverS128>(vk, witnesses, pub_words_batch, tier, entropy, vk_digest, CODE_W_LIMIT)
    }
}

/// Compute `shift_bilinear(op, eq_r_j, eq_rho_j)` over [`SlabExt`].
fn shift_bilinear_f<F: SlabExt>(op: LeanShiftOp, eq_r_j: &[F; 64], eq_rho_j: &[F; 64]) -> F {
    let mut acc = F::ZERO;
    for dst in 0..64 {
        if let Some(src) = op.src_bit(dst) {
            acc ^= eq_r_j[dst] * eq_rho_j[src];
        }
    }
    acc
}

/// The HVZK mask polynomial of the outer zero-check over [`SlabExt`]:
/// `g(x) = a0 prod x_i + sum_k (d_k + c_k x_k^2 + b_k x_k^3) prod_(i != k) x_i`, its coefficients
/// in the order `a0, d, c, b` ([`zk_outer_mask_monomials_with`]).
pub(crate) struct OuterMask<F: SlabExt> {
    a0: F,
    d: Vec<F>,
    c: Vec<F>,
    b: Vec<F>,
}

impl<F: SlabExt> OuterMask<F> {
    pub(crate) fn new(coeffs: &[F], n: usize) -> Self {
        assert_eq!(coeffs.len(), zk_outer_mask_coeff_count(n));
        Self {
            a0: coeffs[0],
            d: coeffs[1..1 + n].to_vec(),
            c: coeffs[1 + n..1 + 2 * n].to_vec(),
            b: coeffs[1 + 2 * n..].to_vec(),
        }
    }

    /// `sum_x g(x)` over the hypercube: `a0 + sum_k (c_k + b_k)`.
    pub(crate) fn hypercube_sum(&self) -> F {
        self.c.iter().zip(&self.b).fold(self.a0, |acc, (&c, &b)| acc ^ c ^ b)
    }
}

/// The outer mask through the zero-check's rounds. With `p = prod_(j < k) r_j`, round `k`'s
/// polynomial of the mask is `M_k(X) = p (d_k + c_k X^2 + b_k X^3) + X L_k`,
/// `L_k = a0 p + acc_k + p sum_(j > k) (c_j + b_j)` and
/// `acc_k = sum_(j < k) (d_j + c_j r_j^2 + b_j r_j^3) prod_(i < k, i != j) r_i`.
pub(crate) struct OuterMaskRun<'a, F: SlabExt> {
    mask: &'a OuterMask<F>,
    lambda: F,
    k: usize,
    p: F,
    acc: F,
    later: F,
}

impl<'a, F: SlabExt> OuterMaskRun<'a, F> {
    pub(crate) fn new(mask: &'a OuterMask<F>, lambda: F) -> Self {
        let later = mask.c.iter().zip(&mask.b).skip(1).fold(F::ZERO, |acc, (&c, &b)| acc ^ c ^ b);
        Self { mask, lambda, k: 0, p: F::ONE, acc: F::ZERO, later }
    }

    /// `lambda M_k` at the round's three points `0, X_0, X_0 + 1` (`X_0^2 = X_0 + 1`, `X_0^3 = 1`).
    fn message(&self) -> [F; 3] {
        let (d, c, b) = (self.mask.d[self.k], self.mask.c[self.k], self.mask.b[self.k]);
        let l = (self.mask.a0 * self.p) ^ self.acc ^ (self.p * self.later);
        let (cx, lx, u) = (c.mul_x0(), l.mul_x0(), d ^ b);
        [
            self.lambda * (self.p * d),
            self.lambda * ((self.p * (u ^ cx ^ c)) ^ lx),
            self.lambda * ((self.p * (u ^ cx)) ^ lx ^ l),
        ]
    }

    fn bind(&mut self, r: F) {
        let (d, c, b) = (self.mask.d[self.k], self.mask.c[self.k], self.mask.b[self.k]);
        let r2 = r * r;
        self.acc = (r * self.acc) ^ (self.p * (d ^ (c * r2) ^ (b * r2 * r)));
        self.p *= r;
        self.k += 1;
        if self.k < self.mask.d.len() {
            self.later ^= self.mask.c[self.k] ^ self.mask.b[self.k];
        }
    }

    /// `g(r)` once every variable is bound.
    fn eval(&self) -> F {
        (self.mask.a0 * self.p) ^ self.acc
    }
}

/// Send one outer round: the zero-check's values at `0, X_0, X_0 + 1` plus the mask's, then the
/// round's challenge, at which the mask is bound.
fn send_outer_round<P: ProverTier>(
    t: &mut P::T,
    proof: &mut Vec<u8>,
    mask: &mut OuterMaskRun<'_, P::F>,
    g: [P::F; 3],
) -> P::F {
    let h = HostKeccak256;
    let m = mask.message();
    let sent = [g[0] ^ m[0], g[1] ^ m[1], g[2] ^ m[2]];
    #[cfg(test)]
    let sent = P::scripted_outer_round(mask.k).unwrap_or(sent);
    for v in sent {
        P::push_elem(v, proof);
    }
    t.absorb_elems(&h, TAG_OUTER_RD, &sent);
    let r = t.challenge(&h);
    #[cfg(test)]
    P::record_outer_round(g, sent, r);
    mask.bind(r);
    r
}

/// Row-local 6-bit-round outer zerocheck (`s = 0..6`) followed by the remaining `rv_total + 1`
/// rounds over the compact `2^{rv_total + 1}` folded table (`53x` less RAM than the `2^{6+rv+1}` table!).
/// Every round carries the outer mask ([`OuterMaskRun`]); the last value returned is the mask's
/// evaluation at the outer point.
#[allow(clippy::too_many_arguments)]
fn run_outer_zerocheck<P: ProverTier>(
    t: &mut P::T,
    proof: &mut Vec<u8>,
    mask: &OuterMask<P::F>,
    lambda: P::F,
    rows: &[HostRow],
    data_words: &[u64],
    blind_words: &[u64],
    batch_count: usize,
    wv_s: usize,
    rv_s: usize,
    rv_total: usize,
    mv: usize,
    quad_stride: usize,
) -> (Vec<P::F>, [P::F; 3], P::F) {
    let h = HostKeccak256;
    let mut mask = OuterMaskRun::new(mask, lambda);
    let single_words = 1usize << wv_s;
    let mut tau_j = [P::F::ZERO; 6];
    let mut tau_i = vec![P::F::ZERO; rv_s];
    let mut tau_b = vec![P::F::ZERO; batch_count.trailing_zeros() as usize];
    t.fill_chal(&h, &mut tau_j);
    t.fill_chal(&h, &mut tau_i);
    t.fill_chal(&h, &mut tau_b);

    let mut eq_tau_j = [P::F::ZERO; 64];
    fill_eq_table_f(&tau_j, &mut eq_tau_j);
    let mut eq_tau_i = vec![P::F::ZERO; 1usize << rv_s];
    fill_eq_table_f(&tau_i, &mut eq_tau_i);
    let mut eq_tau_b = vec![P::F::ZERO; batch_count];
    fill_eq_table_f(&tau_b, &mut eq_tau_b);

    let active_rows = batch_count << rv_s;
    let mut row_u64 = vec![[0u64; 3]; active_rows];
    let mut e_row = vec![P::F::ZERO; active_rows];
    for inst in 0..batch_count {
        let inst_words = &data_words[inst * single_words..(inst + 1) * single_words];
        let etb = eq_tau_b[inst];
        for (i, row) in rows.iter().enumerate() {
            let idx = (inst << rv_s) | i;
            row_u64[idx] = eval_host_row(row, inst_words);
            e_row[idx] = etb * eq_tau_i[i];
        }
    }

    let outer_vars = 6 + rv_total + 1;
    let mut r_outer = Vec::with_capacity(outer_vars);
    let mut eq_j: Vec<P::F> = eq_tau_j.to_vec();

    // Round s = 0 (j_0): exact `(da & db)` identity since `(va & vb) ^ vc == 0` on every row.
    {
        let mut acc = [P::F::ZERO; 32];
        for idx in 0..active_rows {
            let [va, vb, _] = row_u64[idx];
            if (va | vb) == 0 {
                continue;
            }
            let da = (va ^ (va >> 1)) & 0x5555_5555_5555_5555;
            let db = (vb ^ (vb >> 1)) & 0x5555_5555_5555_5555;
            let mut m = da & db;
            if m == 0 {
                continue;
            }
            let ei = e_row[idx];
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                acc[b >> 1] ^= ei;
                m &= m - 1;
            }
        }
        let g0 = P::F::ZERO;
        let (mut g2, mut g3) = (P::F::ZERO, P::F::ZERO);
        for k in 0..32 {
            let (e0, e1) = (eq_j[2 * k], eq_j[2 * k + 1]);
            let de = e0 ^ e1;
            let ex = e0 ^ de.mul_x0();
            g2 ^= ex * acc[k];
            g3 ^= (ex ^ de) * acc[k];
        }
        let r0 = send_outer_round::<P>(t, proof, &mut mask, [g0, g2, g3]);
        r_outer.push(r0);
        eq_j = fold_ext_vec(&eq_j, r0);
    }

    // Round s = 1 (j_1): 256-entry nibble histogram (`0` field muls per row!).
    {
        let r0 = r_outer[0];
        let tbl2 = [P::F::ZERO, P::F::ONE ^ r0, r0, P::F::ONE];
        let mut lut0 = [P::F::ZERO; 256];
        let mut lut2 = [P::F::ZERO; 256];
        let mut lut3 = [P::F::ZERO; 256];
        for an in 0..16usize {
            let a0 = tbl2[an & 3];
            let a1 = tbl2[an >> 2];
            let da = a0 ^ a1;
            let ax = a0 ^ da.mul_x0();
            let ax1 = ax ^ da;
            for bn in 0..16usize {
                let cn = an & bn;
                let b0 = tbl2[bn & 3];
                let b1 = tbl2[bn >> 2];
                let c0 = tbl2[cn & 3];
                let c1 = tbl2[cn >> 2];
                let (db, dc) = (b0 ^ b1, c0 ^ c1);
                let (bx, cx) = (b0 ^ db.mul_x0(), c0 ^ dc.mul_x0());
                let (bx1, cx1) = (bx ^ db, cx ^ dc);
                let key = (an << 4) | bn;
                lut0[key] = (a0 * b0) ^ c0;
                lut2[key] = (ax * bx) ^ cx;
                lut3[key] = (ax1 * bx1) ^ cx1;
            }
        }
        let mut hist = vec![P::F::ZERO; 16 * 256];
        for idx in 0..active_rows {
            let [va, vb, _] = row_u64[idx];
            if (va | vb) == 0 {
                continue;
            }
            let ei = e_row[idx];
            for k in 0..16 {
                let an = ((va >> (4 * k)) & 0xF) as usize;
                let bn = ((vb >> (4 * k)) & 0xF) as usize;
                let key = (an << 4) | bn;
                if key != 0 {
                    hist[k * 256 + key] ^= ei;
                }
            }
        }
        let (mut g0, mut g2, mut g3) = (P::F::ZERO, P::F::ZERO, P::F::ZERO);
        for k in 0..16 {
            let (mut s0, mut s2, mut s3) = (P::F::ZERO, P::F::ZERO, P::F::ZERO);
            let base = k * 256;
            for key in 1..256 {
                let w = hist[base + key];
                if !w.is_zero() {
                    s0 ^= w * lut0[key];
                    s2 ^= w * lut2[key];
                    s3 ^= w * lut3[key];
                }
            }
            let (e0, e1) = (eq_j[2 * k], eq_j[2 * k + 1]);
            let de = e0 ^ e1;
            let ex = e0 ^ de.mul_x0();
            g0 ^= e0 * s0;
            g2 ^= ex * s2;
            g3 ^= (ex ^ de) * s3;
        }
        let r1 = send_outer_round::<P>(t, proof, &mut mask, [g0, g2, g3]);
        r_outer.push(r1);
        eq_j = fold_ext_vec(&eq_j, r1);
    }

    // Rounds s = 2, 3, 4, 5 (half_j = 8, 4, 2, 1): byte-LUT chunk evaluation, 0 heap for a/b/c.
    for s in 2..6usize {
        let half_j = 1usize << (5 - s);
        let width = 1usize << s;
        let eq_prev_len = width;
        let mut eq_prev = vec![P::F::ZERO; eq_prev_len];
        fill_eq_table_f(&r_outer[..s], &mut eq_prev);

        // Build 16-entry nibble LUT (s=2) or 256-entry byte LUTs (s=3..5).
        let n_bytes = (width + 7) / 8;
        let mut byte_luts: Vec<[P::F; 256]> = vec![[P::F::ZERO; 256]; n_bytes];
        if s == 2 {
            for nib in 0..16usize {
                let mut acc = P::F::ZERO;
                for bit in 0..4 {
                    if ((nib >> bit) & 1) == 1 {
                        acc ^= eq_prev[bit];
                    }
                }
                byte_luts[0][nib] = acc;
            }
        } else {
            for b_idx in 0..n_bytes {
                let base_bit = b_idx * 8;
                for byte in 0..256usize {
                    let mut acc = P::F::ZERO;
                    for bit in 0..8 {
                        if ((byte >> bit) & 1) == 1 {
                            acc ^= eq_prev[base_bit + bit];
                        }
                    }
                    byte_luts[b_idx][byte] = acc;
                }
            }
        }

        let eval_chunk = |word: u64, chunk_idx: usize| -> P::F {
            let shifted = word >> (chunk_idx * width);
            if s == 2 {
                byte_luts[0][(shifted & 0xF) as usize]
            } else {
                let mut acc = P::F::ZERO;
                for b_idx in 0..n_bytes {
                    acc ^= byte_luts[b_idx][((shifted >> (8 * b_idx)) & 0xFF) as usize];
                }
                acc
            }
        };

        let mut e0v = [P::F::ZERO; 8];
        let mut exv = [P::F::ZERO; 8];
        let mut ex1v = [P::F::ZERO; 8];
        for k in 0..half_j {
            let (e0, e1) = (eq_j[2 * k], eq_j[2 * k + 1]);
            let de = e0 ^ e1;
            let ex = e0 ^ de.mul_x0();
            e0v[k] = e0;
            exv[k] = ex;
            ex1v[k] = ex ^ de;
        }

        let (mut g0, mut g2, mut g3) = (P::F::ZERO, P::F::ZERO, P::F::ZERO);
        for idx in 0..active_rows {
            let [va, vb, vc] = row_u64[idx];
            if (va | vb | vc) == 0 {
                continue;
            }
            let (mut r0, mut r2, mut r3) = (P::F::ZERO, P::F::ZERO, P::F::ZERO);
            for k in 0..half_j {
                let a0 = eval_chunk(va, 2 * k);
                let a1 = eval_chunk(va, 2 * k + 1);
                let b0 = eval_chunk(vb, 2 * k);
                let b1 = eval_chunk(vb, 2 * k + 1);
                let c0 = eval_chunk(vc, 2 * k);
                let c1 = eval_chunk(vc, 2 * k + 1);
                r0 ^= e0v[k] * ((a0 * b0) ^ c0);
                let (da, db, dc) = (a0 ^ a1, b0 ^ b1, c0 ^ c1);
                let (ax, bx, cx) = (a0 ^ da.mul_x0(), b0 ^ db.mul_x0(), c0 ^ dc.mul_x0());
                r2 ^= exv[k] * ((ax * bx) ^ cx);
                r3 ^= ex1v[k] * (((ax ^ da) * (bx ^ db)) ^ (cx ^ dc));
            }
            let ei = e_row[idx];
            g0 ^= ei * r0;
            g2 ^= ei * r2;
            g3 ^= ei * r3;
        }
        let r_s = send_outer_round::<P>(t, proof, &mut mask, [g0, g2, g3]);
        r_outer.push(r_s);
        eq_j = fold_ext_vec(&eq_j, r_s);
    }

    // Materialize the compact `2^{rv_total + 1}` folded tables after all 6 bit rounds!
    let mut eq_r_j = [P::F::ZERO; 64];
    fill_eq_table_f(&r_outer[0..6], &mut eq_r_j);
    let ej_dot = eq_j[0];
    let outer_tail_size = 1usize << (rv_total + 1);
    let rb1_base = 1usize << rv_total;
    let mut e_tbl = vec![P::F::ZERO; outer_tail_size];
    let mut a_tbl = vec![P::F::ZERO; outer_tail_size];
    let mut b_tbl = vec![P::F::ZERO; outer_tail_size];
    let mut c_tbl = vec![P::F::ZERO; outer_tail_size];

    for idx in 0..active_rows {
        e_tbl[idx] = e_row[idx] * ej_dot;
        let [va, vb, vc] = row_u64[idx];
        a_tbl[idx] = mle_u64_with_eq_f(va, &eq_r_j);
        b_tbl[idx] = mle_u64_with_eq_f(vb, &eq_r_j);
        c_tbl[idx] = mle_u64_with_eq_f(vc, &eq_r_j);
    }
    drop(row_u64);
    drop(e_row);

    for i in 0..(1usize << mv) {
        a_tbl[rb1_base | i] = mle_u64_with_eq_f(blind_words[i], &eq_r_j);
        b_tbl[rb1_base | i] = mle_u64_with_eq_f(blind_words[quad_stride + i], &eq_r_j);
        c_tbl[rb1_base | i] = mle_u64_with_eq_f(blind_words[2 * quad_stride + i], &eq_r_j);
    }

    for _ in 6..outer_vars {
        let half = e_tbl.len() / 2;
        let (mut g0, mut g2, mut g3) = (P::F::ZERO, P::F::ZERO, P::F::ZERO);
        for k in 0..half {
            let (e0, e1) = (e_tbl[2 * k], e_tbl[2 * k + 1]);
            let (a0, a1) = (a_tbl[2 * k], a_tbl[2 * k + 1]);
            let (b0, b1) = (b_tbl[2 * k], b_tbl[2 * k + 1]);
            let (c0, c1) = (c_tbl[2 * k], c_tbl[2 * k + 1]);
            g0 ^= e0 * ((a0 * b0) ^ c0);
            let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
            let ex = e0 ^ de.mul_x0();
            let ax = a0 ^ da.mul_x0();
            let bx = b0 ^ db.mul_x0();
            let cx = c0 ^ dc.mul_x0();
            g2 ^= ex * ((ax * bx) ^ cx);
            g3 ^= (ex ^ de) * (((ax ^ da) * (bx ^ db)) ^ (cx ^ dc));
        }
        let r = send_outer_round::<P>(t, proof, &mut mask, [g0, g2, g3]);
        r_outer.push(r);
        e_tbl = fold_ext_vec(&e_tbl, r);
        a_tbl = fold_ext_vec(&a_tbl, r);
        b_tbl = fold_ext_vec(&b_tbl, r);
        c_tbl = fold_ext_vec(&c_tbl, r);
    }
    (r_outer, [a_tbl[0], b_tbl[0], c_tbl[0]], mask.eval())
}

/// Op-bucketed 6-bit-round inner sumcheck (`s = 0..6`), then materialized `2^{wv_total + 1}`
/// word+b sumcheck (`40x` less RAM and `20x` faster than materializing `2^{6 + wv_total + 1}`!).
#[allow(clippy::too_many_arguments)]
fn run_masked_inner_sumcheck_low_ram<P: ProverTier>(
    t: &mut P::T,
    proof: &mut Vec<u8>,
    vk: &VkView<'_>,
    rows: &[HostRow],
    data_words: &[u64],
    blind_words: &[u64],
    pub_words_batch: &[&[(u16, u64)]],
    batch_count: usize,
    wv_s: usize,
    wv_total: usize,
    rv_s: usize,
    mv: usize,
    quad_stride: usize,
    r_j: &[P::F],
    r_i: &[P::F],
    r_b: &[P::F],
    r_rows: &[P::F],
    r_rb: P::F,
    scale_data: P::F,
    pad_tail: P::F,
    gamma_word: P::F,
    tau_k_shout: &[P::F],
    tau_j_shout: &[P::F; 6],
    r_gkr_b: &[P::F],
    r_gkr_k: &[P::F],
    tau_j_pub: &[P::F; 6],
    eta_pub: P::F,
    eta_batch: P::F,
    beta_sv: P::F,
    beta_sa: P::F,
    beta_shi: P::F,
    beta_pub: P::F,
    mask: &InnerMask<P::F>,
    zk_lambda: P::F,
) -> (Vec<P::F>, P::F, P::F) {
    let h = HostKeccak256;
    let half_words = 1usize << wv_total;
    let mut eq_r_j = [P::F::ZERO; 64];
    fill_eq_table_f(r_j, &mut eq_r_j);
    let mut eq_r_i = vec![P::F::ZERO; 1usize << rv_s];
    fill_eq_table_f(r_i, &mut eq_r_i);
    let mut eq_r_b = vec![P::F::ZERO; batch_count];
    fill_eq_table_f(r_b, &mut eq_r_b);
    let g2 = gamma_word * gamma_word;

    // Discover occurring shift ops (`<= 512`, typically `<= 30` in Keccak/WPRG circuits).
    let mut op_slot_map = [u16::MAX; 512];
    let mut ops_list: Vec<LeanShiftOp> = Vec::new();
    // Always reserve slot 0 for `LeanShiftOp::Id` so we accumulate Id words into one dense vector!
    let id_bucket = LeanShiftOp::Id.bucket().unwrap();
    let id_slot = (id_bucket.0 as usize) * 64 + id_bucket.1 as usize;
    op_slot_map[id_slot] = 0;
    ops_list.push(LeanShiftOp::Id);

    for (_, sides) in rows {
        for side in sides {
            for &(_, op) in side {
                if let Some((tag, amt)) = op.bucket() {
                    let s_idx = (tag as usize) * 64 + amt as usize;
                    if op_slot_map[s_idx] == u16::MAX {
                        op_slot_map[s_idx] = ops_list.len() as u16;
                        ops_list.push(LeanShiftOp::decode(tag, amt).unwrap());
                    }
                }
            }
        }
    }
    let num_ops = ops_list.len();

    // Build `(F_list, G_list)` pairs of 64-element vectors for rounds `0..6`.
    // Indices `0..num_ops`: WPRG shift ops (index 0 = Id).
    let mut g_ops: Vec<[P::F; 64]> = vec![[P::F::ZERO; 64]; num_ops];
    let mut id_coeff = vec![P::F::ZERO; half_words];

    #[inline(always)]
    fn scatter_word<F: SlabExt>(word: u64, coeff: F, dst: &mut [F; 64]) {
        let mut x = word;
        while x != 0 {
            let u = x.trailing_zeros() as usize;
            dst[u] ^= coeff;
            x &= x - 1;
        }
    }

    for inst in 0..batch_count {
        let inst_scale = scale_data * eq_r_b[inst];
        for (i, (_, sides)) in rows.iter().enumerate() {
            let ei = inst_scale * eq_r_i[i];
            let coeffs = [ei, ei * gamma_word, ei * g2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                for &(w, op) in &sides[side] {
                    let Some((tag, amt)) = op.bucket() else { continue };
                    let k = op_slot_map[(tag as usize) * 64 + amt as usize] as usize;
                    let w_tot = (inst << wv_s) | w;
                    if k == 0 {
                        id_coeff[w_tot] ^= coeff;
                    } else {
                        scatter_word(data_words[w_tot], coeff, &mut g_ops[k]);
                    }
                }
            }
        }
    }
    for w_tot in 0..half_words {
        let c = id_coeff[w_tot];
        if !c.is_zero() {
            scatter_word(data_words[w_tot], c, &mut g_ops[0]);
        }
    }

    // Blinding half (`b = 1`): shares `F = eq_r_j` (`op = Id`), so fold directly into `g_ops[0]`!
    let mut eq_r_rows_lo = vec![P::F::ZERO; 1usize << mv];
    fill_eq_table_f(&r_rows[..mv], &mut eq_r_rows_lo);
    let scale_blind = r_rb * pad_tail;
    for i in 0..(1usize << mv) {
        let si = scale_blind * eq_r_rows_lo[i];
        scatter_word(blind_words[i], si, &mut g_ops[0]);
        scatter_word(blind_words[quad_stride + i], gamma_word * si, &mut g_ops[0]);
        scatter_word(blind_words[2 * quad_stride + i], g2 * si, &mut g_ops[0]);
    }

    let mut f_pairs: Vec<Vec<P::F>> = Vec::with_capacity(num_ops + 4);
    let mut g_pairs: Vec<Vec<P::F>> = Vec::with_capacity(num_ops + 4);
    for (k, &op) in ops_list.iter().enumerate() {
        let mut f_op = vec![P::F::ZERO; 64];
        for dst in 0..64 {
            if let Some(src) = op.src_bit(dst) {
                f_op[src] ^= eq_r_j[dst];
            }
        }
        f_pairs.push(f_op);
        g_pairs.push(g_ops[k].to_vec());
    }

    // Public I/O pair (`F_pub = eq_tau_j_pub`).
    let mut eq_jp = [P::F::ZERO; 64];
    fill_eq_table_f(tau_j_pub, &mut eq_jp);
    let mut g_pub = [P::F::ZERO; 64];
    let mut eta_b_pow = P::F::ONE;
    for (inst, pub_words) in pub_words_batch.iter().enumerate() {
        let mut eta_p_pow = P::F::ONE;
        for &(w_idx, _) in *pub_words {
            let w_tot = (inst << wv_s) | (w_idx as usize);
            let sc = beta_pub * eta_b_pow * eta_p_pow;
            scatter_word(data_words[w_tot], sc, &mut g_pub);
            eta_p_pow *= eta_pub;
        }
        eta_b_pow *= eta_batch;
    }
    f_pairs.push(eq_jp.to_vec());
    g_pairs.push(g_pub.to_vec());

    // Optional ShoutRead pairs (`F_sv`, `F_sa`, `F_shi`).
    let mut eq_js = [P::F::ZERO; 64];
    if vk.shout.enabled() {
        let rvars_s = vk.shout.read_vars();
        let log_t = vk.shout.log_table;
        fill_eq_table_f(tau_j_shout, &mut eq_js);
        let mut f_sa = vec![P::F::ZERO; 64];
        for b in 0..log_t {
            f_sa[b] = eq_at_index_f(r_gkr_b, b);
        }
        let mut f_shi = vec![P::F::ZERO; 64];
        f_shi[log_t..64].copy_from_slice(&eq_js[log_t..64]);

        let mut g_sv = [P::F::ZERO; 64];
        let mut g_sa = [P::F::ZERO; 64];
        let mut g_shi = [P::F::ZERO; 64];
        for inst in 0..batch_count {
            for k in 0..vk.shout.num_reads {
                let (aw, vw) = vk.shout.read_pair(k);
                let k_tot = (inst << rvars_s) | k;
                let aw_tot = (inst << wv_s) | aw;
                let vw_tot = (inst << wv_s) | vw;
                let ek_tau = eq_at_index_f(tau_k_shout, k_tot);
                let ek_gkr = eq_at_index_f(r_gkr_k, k_tot);
                scatter_word(data_words[vw_tot], beta_sv * ek_tau, &mut g_sv);
                scatter_word(data_words[aw_tot], beta_sa * ek_gkr, &mut g_sa);
                scatter_word(data_words[aw_tot], beta_shi * ek_tau, &mut g_shi);
            }
        }
        f_pairs.push(eq_js.to_vec());
        g_pairs.push(g_sv.to_vec());
        f_pairs.push(f_sa);
        g_pairs.push(g_sa.to_vec());
        f_pairs.push(f_shi);
        g_pairs.push(g_shi.to_vec());
    }

    // Run bit-folding rounds `0..6` directly on `(f_pairs, g_pairs)`.
    let n = mask.d.len();
    let mut rho = Vec::with_capacity(n);
    let (mut p, mut acc) = (P::F::ONE, P::F::ZERO);
    for k in 0..6 {
        let (mut f0, mut f2) = (P::F::ZERO, P::F::ZERO);
        for (fv, gv) in f_pairs.iter().zip(&g_pairs) {
            let [p0, p2] = quad_round_msg(fv, gv);
            f0 ^= p0;
            f2 ^= p2;
        }
        let c0 = f0 ^ (zk_lambda * p * mask.d[k]);
        let c2 = f2 ^ (zk_lambda * p * mask.c[k]);
        P::push_elem(c0, proof);
        P::push_elem(c2, proof);
        t.absorb_elems(&h, TAG_INNER_RD, &[c0, c2]);
        let r = t.challenge(&h);
        #[cfg(test)]
        P::record_inner_round([f0, f2], [c0, c2], [P::F::ZERO; 2], [P::F::ZERO; 2], r);
        rho.push(r);
        acc = (r * acc) ^ (p * (mask.d[k] ^ (mask.c[k] * r * r)));
        p *= r;
        for fv in &mut f_pairs {
            *fv = fold_ext_vec(fv, r);
        }
        for gv in &mut g_pairs {
            *gv = fold_ext_vec(gv, r);
        }
    }
    drop(f_pairs);
    drop(g_pairs);

    // Materialize compact `w_tbl` and `m_tbl` of length `2 * half_words` (`2^{wv_total + 1}`).
    let mut eq_rho_j = [P::F::ZERO; 64];
    fill_eq_table_f(&rho[0..6], &mut eq_rho_j);

    let sb_vals: Vec<P::F> = ops_list.iter().map(|&op| shift_bilinear_f(op, &eq_r_j, &eq_rho_j)).collect();
    let sb_id = sb_vals[0];

    let mut w_tbl = vec![P::F::ZERO; 2 * half_words];
    let pre_sb_id = sb_id.pre_mul();
    for w_tot in 0..half_words {
        if !id_coeff[w_tot].is_zero() {
            w_tbl[w_tot] = P::F::pre_mul_apply(&pre_sb_id, id_coeff[w_tot]);
        }
    }
    drop(id_coeff);

    for inst in 0..batch_count {
        let inst_scale = scale_data * eq_r_b[inst];
        for (i, (_, sides)) in rows.iter().enumerate() {
            let ei = inst_scale * eq_r_i[i];
            let coeffs = [ei, ei * gamma_word, ei * g2];
            for (side, &coeff) in coeffs.iter().enumerate() {
                for &(w, op) in &sides[side] {
                    let Some((tag, amt)) = op.bucket() else { continue };
                    let k = op_slot_map[(tag as usize) * 64 + amt as usize] as usize;
                    if k != 0 {
                        let w_tot = (inst << wv_s) | w;
                        w_tbl[w_tot] ^= coeff * sb_vals[k];
                    }
                }
            }
        }
    }

    // Blinding half (`b = 1`).
    let blind_scale = scale_blind * sb_id;
    for i in 0..(1usize << mv) {
        let si = blind_scale * eq_r_rows_lo[i];
        w_tbl[half_words + i] ^= si;
        w_tbl[half_words + quad_stride + i] ^= gamma_word * si;
        w_tbl[half_words + 2 * quad_stride + i] ^= g2 * si;
    }

    // Public I/O weights (`b = 0`).
    let pub_j_dot = crate::field::eq_eval_f(tau_j_pub, &rho[0..6]);
    let mut eta_b_pow = P::F::ONE;
    for (inst, pub_words) in pub_words_batch.iter().enumerate() {
        let mut eta_p_pow = P::F::ONE;
        for &(w_idx, _) in *pub_words {
            let w_tot = (inst << wv_s) | (w_idx as usize);
            w_tbl[w_tot] ^= beta_pub * pub_j_dot * eta_b_pow * eta_p_pow;
            eta_p_pow *= eta_pub;
        }
        eta_b_pow *= eta_batch;
    }

    // Optional ShoutRead weights (`b = 0`).
    if vk.shout.enabled() {
        let rvars_s = vk.shout.read_vars();
        let log_t = vk.shout.log_table;
        let eq_js_rho = crate::field::eq_eval_f(tau_j_shout, &rho[0..6]);
        let mut lo_bit_dot = P::F::ZERO;
        let mut hi_bit_dot = eq_js_rho;
        for b in 0..log_t {
            lo_bit_dot ^= eq_at_index_f(r_gkr_b, b) * eq_rho_j[b];
            hi_bit_dot ^= eq_js[b] * eq_rho_j[b];
        }
        for inst in 0..batch_count {
            for k in 0..vk.shout.num_reads {
                let (aw, vw) = vk.shout.read_pair(k);
                let k_tot = (inst << rvars_s) | k;
                let aw_tot = (inst << wv_s) | aw;
                let vw_tot = (inst << wv_s) | vw;
                let ek_tau = eq_at_index_f(tau_k_shout, k_tot);
                let ek_gkr = eq_at_index_f(r_gkr_k, k_tot);
                w_tbl[vw_tot] ^= beta_sv * ek_tau * eq_js_rho;
                w_tbl[aw_tot] ^= (beta_sa * ek_gkr * lo_bit_dot) ^ (beta_shi * ek_tau * hi_bit_dot);
            }
        }
    }

    let mut m_tbl = Vec::with_capacity(2 * half_words);
    for &word in data_words.iter().chain(blind_words) {
        m_tbl.push(mle_u64_with_eq_f(word, &eq_rho_j));
    }

    // Remaining `wv_total + 1` inner sumcheck rounds (`k = 6..n`).
    for k in 6..n {
        let [f0, f2] = quad_round_msg(&w_tbl, &m_tbl);
        let c0 = f0 ^ (zk_lambda * p * mask.d[k]);
        let c2 = f2 ^ (zk_lambda * p * mask.c[k]);
        P::push_elem(c0, proof);
        P::push_elem(c2, proof);
        t.absorb_elems(&h, TAG_INNER_RD, &[c0, c2]);
        let r = t.challenge(&h);
        #[cfg(test)]
        P::record_inner_round([f0, f2], [c0, c2], [w_tbl[0], w_tbl[1]], [m_tbl[0], m_tbl[1]], r);
        rho.push(r);
        acc = (r * acc) ^ (p * (mask.d[k] ^ (mask.c[k] * r * r)));
        p *= r;
        w_tbl = fold_ext_vec(&w_tbl, r);
        m_tbl = fold_ext_vec(&m_tbl, r);
    }

    (rho, m_tbl[0], (mask.a0 * p) ^ acc)
}

fn prove_solana_slab_batch_tier<P: ProverTier>(
    vk: VkView<'_>,
    witnesses: &[&[u64]],
    pub_words_batch: &[&[(u16, u64)]],
    tier: SolanaSecurityTier,
    entropy: &[u8; 32],
    vk_digest: Digest,
    code_w_limit: usize,
) -> Result<ProvedSlab, SlbcProveError> {
    let batch_count = witnesses.len();
    assert_eq!(batch_count, pub_words_batch.len());
    assert!(batch_count.is_power_of_two() && batch_count <= MAX_BATCH_COUNT);
    let log_b = batch_count.trailing_zeros() as usize;

    let wv_s = vk.wprg.word_vars_for_tier(tier.tag());
    let wv_total = wv_s + log_b;
    let params = P::params(tier, wv_total).ok_or(SlbcProveError::BatchSize)?;
    let mut rows = Some(host_rows(&vk));
    for inst in 0..batch_count {
        let w = witnesses[inst];
        assert_eq!(w.len(), vk.wprg.num_words);
        if !host_rows_hold(rows.as_ref().unwrap(), w) {
            return Err(SlbcProveError::Unsatisfied(inst));
        }
        assert!(vk.shout.eval_check(w), "witness[{inst}] must satisfy ShoutRead table lookups");
        for &(w_idx, val) in pub_words_batch[inst] {
            assert_eq!(w[w_idx as usize], val, "witness[{inst}] must satisfy PublicIO word {w_idx}");
        }
    }

    let (pub_blocks, statements_root) = encode_batched_statements(pub_words_batch);
    let rv_s = vk.row_vars();
    let rv_total = rv_s + log_b;
    let m = params.code_word_vars;
    let d0 = params.d0();
    let h = HostKeccak256;
    let dom = CosetDomain::disjoint(d0, m + 1);

    let half_words = 1usize << wv_total;
    let mv = rv_total.min(wv_total - 2);
    assert!(
        64usize << mv >= P::F::BITS,
        "outer finals cannot be blinded with {mv} blind row variables for {}-bit field",
        P::F::BITS
    );

    let mut witness_bytes = Vec::with_capacity(8 * batch_count * vk.wprg.num_words);
    for w in witnesses {
        w.iter().for_each(|x| witness_bytes.extend_from_slice(&x.to_le_bytes()));
    }
    let witness_digest = host_keccak256(&witness_bytes);
    drop(witness_bytes);

    let mut attempt = 0u64;
    loop {
        let mut rng = ProverTape::derive(
            entropy,
            tier.tag(),
            &vk_digest,
            &statements_root,
            &witness_digest,
            attempt,
        );
        attempt += 1;

        let mut data_words = vec![0u64; half_words];
        for (inst, w) in witnesses.iter().enumerate() {
            let base = inst << wv_s;
            data_words[base..base + w.len()].copy_from_slice(w);
        }
        let blind_words: Vec<u64> = (0..half_words).map(|_| rng.next_u64()).collect();

        // Build `P_M[0..2^m]`: lower half `M` (`b = 0` then `b = 1`), HVZK mask block, upper pads.
        let mut p_m = vec![GF2_64::ZERO; 1usize << m];
        for i in 0..half_words {
            p_m[i] = GF2_64(data_words[i]);
            p_m[half_words + i] = GF2_64(blind_words[i]);
        }
        let pad_start = (1usize << m) - (1usize << params.pad_vars);
        for slot in &mut p_m[pad_start..] {
            *slot = GF2_64(rng.next_u64());
        }
        let inner_vars = 6 + wv_total + 1;
        let mask_coeffs: Vec<P::F> = (0..zk_mask_coeff_count(inner_vars))
            .map(|_| P::next_elem(&mut rng))
            .collect();
        let outer_vars = 6 + rv_total + 1;
        let outer_mask_coeffs: Vec<P::F> = (0..zk_outer_mask_coeff_count(outer_vars))
            .map(|_| P::next_elem(&mut rng))
            .collect();
        let mask_off = zk_mask_offset(m);
        assert!(half_words << 1 <= mask_off && mask_off + zk_mask_block_slots::<P::F>() <= pad_start);
        let slots = (0..).zip(&mask_coeffs).chain((ZK_OUTER_MASK_BASE..).zip(&outer_mask_coeffs));
        for (slot, coeff) in slots {
            for limb in 0..P::F::LIMBS {
                p_m[mask_off + zk_mask_slot::<P::F>(slot, limb)] = GF2_64(coeff.limb(limb));
            }
        }
        let omega: Vec<P::F> = (0..(1usize << m)).map(|_| P::next_elem(&mut rng)).collect();
        let salts_seed = rng.next_seed32();

        // Compute Stage-0 coset codewords and upper Merkle tree ONCE (avoiding 3x LCH butterfly
        // encoding and 2x full Stage-0 Merkle hashing!). When `code_w > 16 MiB` (`S128` at `m=16`),
        // stream `blk_w` (`2.5 MiB`) instead of holding `20 MiB` `code_w` so peak heap stays `< 35 MiB`.
        let keep_code_w = (1usize << d0) * P::F::BYTES <= code_w_limit;
        let mut p_m_coeffs = p_m.clone();
        mobius_gf64(&mut p_m_coeffs);
        let mut omega_coeffs = omega.clone();
        xor_transform_f(&mut omega_coeffs);

        let n_leaves0 = params.stage0_leaves();
        let (code_m, code_w_opt, upper_tree) = build_stage0_cache::<P>(
            &p_m_coeffs,
            &omega_coeffs,
            d0,
            &dom,
            n_leaves0,
            salts_seed,
            keep_code_w,
        );
        drop(p_m_coeffs);
        let omega_coeffs_opt = if keep_code_w {
            drop(omega_coeffs);
            None
        } else {
            Some(omega_coeffs)
        };
        let root0 = upper_tree.root();

        // Assemble the proof header + batched public I/O blocks.
        let mut proof = Vec::with_capacity(if P::DIGEST_BYTES == 48 { 280_000 } else { 120_000 });
        proof.extend_from_slice(PROOF_MAGIC);
        proof.push(PROOF_VERSION);
        proof.push(params.security_tier);
        proof.push(wv_s as u8);
        proof.push(rv_s as u8);
        proof.push(log_b as u8);
        proof.push(0u8);
        proof.extend_from_slice(&(pub_blocks.len() as u16).to_le_bytes());
        proof.extend_from_slice(&root0[..P::DIGEST_BYTES]);
        proof.extend_from_slice(&pub_blocks);

        let mut t = P::T::init(&h, b"solana-keccak-slab");
        t.absorb_bytes(&h, TAG_VK, &vk_digest);
        t.absorb_bytes(&h, TAG_PUB_IO, &statements_root);
        t.absorb_u64_val(&h, TAG_BATCH, batch_count as u64);
        t.absorb_bytes(&h, TAG_PARAMS, &params.descriptor());
        t.absorb_bytes(&h, TAG_ROOT0, &root0[..P::DIGEST_BYTES]);

        let sub_total = wv_total - 2;
        let quad_stride = 1usize << sub_total;

        // 1. WPRG Outer Zerocheck (streaming 6 bit rounds -> compact `2^{rv_total + 1}` tail) on
        // `eq (a b + c) + lambda g`, `g` the committed outer mask: its hypercube sum first, then
        // `lambda`, then the rounds.
        #[cfg(not(test))]
        let outer_mask = OuterMask::new(&outer_mask_coeffs, outer_vars);
        #[cfg(test)]
        let outer_mask = {
            let mut shifted = outer_mask_coeffs.clone();
            shifted[0] ^= P::uncommitted_outer_mask_shift().unwrap_or(P::F::ZERO);
            OuterMask::new(&shifted, outer_vars)
        };
        let outer_mask_sum = outer_mask.hypercube_sum();
        P::push_elem(outer_mask_sum, &mut proof);
        t.absorb_elems(&h, TAG_ZK_OUTER_SUM, &[outer_mask_sum]);
        let outer_lambda = t.challenge_nonzero(&h);
        let (r_outer, finals, outer_mask_eval) = run_outer_zerocheck::<P>(
            &mut t,
            &mut proof,
            &outer_mask,
            outer_lambda,
            rows.as_ref().unwrap(),
            &data_words,
            &blind_words,
            batch_count,
            wv_s,
            rv_s,
            rv_total,
            mv,
            quad_stride,
        );
        for f in finals {
            P::push_elem(f, &mut proof);
        }
        t.absorb_elems(&h, TAG_OUTER_FIN, &finals);
        P::push_elem(outer_mask_eval, &mut proof);
        t.absorb_elems(&h, TAG_ZK_OUTER_EVAL, &[outer_mask_eval]);
        let gamma_word = t.challenge_nonzero(&h);
        // A zero challenge would leave the rounds after it without their mask terms.
        if r_outer.iter().any(|r| r.is_zero()) {
            continue;
        }

        let r_j = &r_outer[0..6];
        let r_i = &r_outer[6..6 + rv_s];
        let r_b = &r_outer[6 + rv_s..6 + rv_total];
        let r_rows = &r_outer[6..6 + rv_total];
        let r_rb = r_outer[6 + rv_total];
        if r_rb.is_zero() || r_rb == P::F::ONE {
            continue;
        }
        let pad_tail = r_rows[mv..rv_total]
            .iter()
            .fold(P::F::ONE, |acc, &x| acc * (P::F::ONE ^ x));
        if pad_tail.is_zero() || !outer_finals_masked(r_j, &r_rows[..mv]) {
            continue;
        }
        let scale_data = P::F::ONE ^ r_rb;

        // 2. Optional batched ShoutRead sub-protocol.
        let mut tau_k_shout = Vec::new();
        let mut tau_j_shout = [P::F::ZERO; 6];
        let mut r_gkr_b = Vec::new();
        let mut r_gkr_k = Vec::new();
        if vk.shout.enabled() {
            let rvars_s = vk.shout.read_vars();
            let rvars_total = rvars_s + log_b;
            let num_reads_total = vk.shout.num_reads * batch_count;
            let log_t = vk.shout.log_table;
            let depth = vk.shout.gkr_depth();
            tau_k_shout = vec![P::F::ZERO; rvars_total];
            t.fill_chal(&h, &mut tau_k_shout);
            t.fill_chal(&h, &mut tau_j_shout);

            let mut eq_tk = vec![P::F::ZERO; 1usize << rvars_total];
            fill_eq_table_f(&tau_k_shout, &mut eq_tk);
            let mut eq_tj = [P::F::ZERO; 64];
            fill_eq_table_f(&tau_j_shout, &mut eq_tj);

            let mut v_read = P::F::ZERO;
            let mut e_vec = vec![P::F::ZERO; 1usize << log_t];
            for inst in 0..batch_count {
                for k in 0..vk.shout.num_reads {
                    let (aw, vw) = vk.shout.read_pair(k);
                    let k_tot = (inst << rvars_s) | k;
                    let aw_tot = (inst << wv_s) | aw;
                    let vw_tot = (inst << wv_s) | vw;
                    v_read ^= eq_tk[k_tot] * mle_u64_with_eq_f(data_words[vw_tot], &eq_tj);
                    e_vec[data_words[aw_tot] as usize] ^= eq_tk[k_tot];
                }
            }
            P::push_elem(v_read, &mut proof);
            t.absorb_elems(&h, TAG_SHOUT_VREAD, &[v_read]);

            let mut t_vec: Vec<P::F> = (0..(1usize << log_t))
                .map(|ti| mle_u64_with_eq_f(vk.shout.table_entry(ti), &eq_tj))
                .collect();
            let mut r_t = Vec::with_capacity(log_t);
            for _ in 0..log_t {
                let [c0, c2] = quad_round_msg(&t_vec, &e_vec);
                P::push_elem(c0, &mut proof);
                P::push_elem(c2, &mut proof);
                t.absorb_elems(&h, TAG_SHOUT_T_RD, &[c0, c2]);
                let r = t.challenge(&h);
                r_t.push(r);
                t_vec = fold_ext_vec(&t_vec, r);
                e_vec = fold_ext_vec(&e_vec, r);
            }
            let ek_val = e_vec[0];
            P::push_elem(ek_val, &mut proof);
            t.absorb_elems(&h, TAG_SHOUT_EK, &[ek_val]);

            let mut layers: Vec<Vec<P::F>> = vec![Vec::new(); depth + 1];
            let mut leaves = vec![P::F::ZERO; num_reads_total * log_t];
            for inst in 0..batch_count {
                for k in 0..vk.shout.num_reads {
                    let (aw, _) = vk.shout.read_pair(k);
                    let k_tot = (inst << rvars_s) | k;
                    let addr = data_words[(inst << wv_s) | aw];
                    for b in 0..log_t {
                        let bit = ((addr >> b) & 1) == 1;
                        leaves[(k_tot << depth) | b] = (P::F::ONE ^ r_t[b]) ^ P::F::from_bit(bit);
                    }
                }
            }
            layers[depth] = leaves;
            for d in (0..depth).rev() {
                let child = &layers[d + 1];
                layers[d] = child.chunks_exact(2).map(|p| p[0] * p[1]).collect();
            }

            let mut cur_z = tau_k_shout.clone();
            for layer in 0..depth {
                let child = &layers[layer + 1];
                let mut left_v: Vec<P::F> = child.chunks_exact(2).map(|p| p[0]).collect();
                let mut right_v: Vec<P::F> = child.chunks_exact(2).map(|p| p[1]).collect();
                let mut eq_z = vec![P::F::ZERO; 1usize << cur_z.len()];
                fill_eq_table_f(&cur_z, &mut eq_z);

                let mut r_layer = Vec::with_capacity(cur_z.len());
                for _ in 0..cur_z.len() {
                    let half = eq_z.len() / 2;
                    let (mut g0, mut g2, mut g3) = (P::F::ZERO, P::F::ZERO, P::F::ZERO);
                    for k in 0..half {
                        let (e0, e1) = (eq_z[2 * k], eq_z[2 * k + 1]);
                        let (l0, l1) = (left_v[2 * k], left_v[2 * k + 1]);
                        let (r0, r1) = (right_v[2 * k], right_v[2 * k + 1]);
                        g0 ^= e0 * l0 * r0;
                        let (de, dl, dr) = (e0 ^ e1, l0 ^ l1, r0 ^ r1);
                        let ex = e0 ^ de.mul_x0();
                        let lx = l0 ^ dl.mul_x0();
                        let rx = r0 ^ dr.mul_x0();
                        g2 ^= ex * lx * rx;
                        g3 ^= (ex ^ de) * (lx ^ dl) * (rx ^ dr);
                    }
                    P::push_elem(g0, &mut proof);
                    P::push_elem(g2, &mut proof);
                    P::push_elem(g3, &mut proof);
                    t.absorb_elems(&h, TAG_SHOUT_GKR_RD, &[g0, g2, g3]);
                    let r = t.challenge(&h);
                    r_layer.push(r);
                    eq_z = fold_ext_vec(&eq_z, r);
                    left_v = fold_ext_vec(&left_v, r);
                    right_v = fold_ext_vec(&right_v, r);
                }
                let (lv, rv_elem) = (left_v[0], right_v[0]);
                P::push_elem(lv, &mut proof);
                P::push_elem(rv_elem, &mut proof);
                t.absorb_elems(&h, TAG_SHOUT_GKR_LR, &[lv, rv_elem]);
                let chal = t.challenge(&h);
                let mut next_z = Vec::with_capacity(r_layer.len() + 1);
                next_z.push(chal);
                next_z.extend_from_slice(&r_layer);
                cur_z = next_z;
            }
            r_gkr_b = cur_z[..depth].to_vec();
            r_gkr_k = cur_z[depth..].to_vec();
        }

        // 3. Batched Public I/O challenges.
        let mut tau_j_pub = [P::F::ZERO; 6];
        t.fill_chal(&h, &mut tau_j_pub);
        let eta_pub = t.challenge_nonzero(&h);
        let eta_batch = t.challenge_nonzero(&h);

        // 4. Unified Inner Sumcheck (bucketed 6 bit rounds -> compact `2^{wv_total + 1}` tail).
        let beta_sv = t.challenge_nonzero(&h);
        let beta_sa = t.challenge_nonzero(&h);
        let beta_shi = t.challenge_nonzero(&h);
        let beta_pub = t.challenge_nonzero(&h);

        let mask = InnerMask::new(&mask_coeffs, inner_vars);
        let mask_sum = mask.hypercube_sum();
        #[cfg(test)]
        let forge_e = P::forge_mask_sum_override();
        #[cfg(test)]
        let mask_sum = mask_sum ^ forge_e.unwrap_or(P::F::ZERO);
        P::push_elem(mask_sum, &mut proof);
        t.absorb_elems(&h, TAG_ZK_MASK_SUM, &[mask_sum]);
        let zk_lambda = t.challenge_nonzero(&h);

        let (rho, seg_val, mask_eval) = run_masked_inner_sumcheck_low_ram::<P>(
            &mut t,
            &mut proof,
            &vk,
            rows.as_ref().unwrap(),
            &data_words,
            &blind_words,
            pub_words_batch,
            batch_count,
            wv_s,
            wv_total,
            rv_s,
            mv,
            quad_stride,
            r_j,
            r_i,
            r_b,
            r_rows,
            r_rb,
            scale_data,
            pad_tail,
            gamma_word,
            &tau_k_shout,
            &tau_j_shout,
            &r_gkr_b,
            &r_gkr_k,
            &tau_j_pub,
            eta_pub,
            eta_batch,
            beta_sv,
            beta_sa,
            beta_shi,
            beta_pub,
            &mask,
            zk_lambda,
        );
        P::push_elem(seg_val, &mut proof);
        t.absorb_elems(&h, TAG_SEG_VAL, &[seg_val]);
        #[cfg(test)]
        let mask_eval =
            mask_eval ^ forge_e.map_or(P::F::ZERO, |e| rho.iter().fold(e, |acc, &r| acc * r));
        P::push_elem(mask_eval, &mut proof);
        t.absorb_elems(&h, TAG_ZK_MASK_EVAL, &[mask_eval]);

        let rho_w = &rho[6..6 + wv_total];
        let rho_b = rho[6 + wv_total];
        if rho_b.is_zero()
            || rho_b == P::F::ONE
            || !eq_spans_ext(rho_w)
            || rho.iter().any(|r| r.is_zero())
        {
            continue;
        }

        // 5. Wiedemann-Tower Galois–Vandermonde Ring-Switching.
        let z_hi = &rho[6..6 + wv_total + 1];
        let mut eq_zhi = vec![P::F::ZERO; 1usize << (wv_total + 1)];
        fill_eq_table_f(z_hi, &mut eq_zhi);
        let mut s_vec = [P::F::ZERO; 64];
        for (y, &word) in data_words.iter().chain(&blind_words).enumerate() {
            let ey = eq_zhi[y];
            let mut bits = word;
            while bits != 0 {
                let u = bits.trailing_zeros() as usize;
                s_vec[u] ^= ey;
                bits &= bits - 1;
            }
        }
        let s_start = proof.len();
        for su in s_vec {
            P::push_elem(su, &mut proof);
        }
        // No `continue` remains after the span check above; free circuit rows and witness words
        // before BaseFold allocates `w_rs`, `p_gamma`, `code_cur`, and inner Merkle trees.
        drop(rows.take());
        drop(data_words);
        drop(blind_words);
        t.absorb_bytes(&h, TAG_RS_S, &proof[s_start..]);
        let alpha_rs = t.challenge_nonzero(&h);
        let zk_mu = t.challenge_nonzero(&h);

        // 6. Interleaved mask fold + Lockstep BaseFold sumcheck & Merkle commitments.
        let mut w_rs = vec![P::F::ZERO; 1usize << m];
        let active_y = 1usize << (wv_total + 1);
        #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
        if active_y >= 2_048 {
            let n_threads = scoped_threads(8);
            let chunk = active_y.div_ceil(n_threads);
            let eq_ref = &eq_zhi[..active_y];
            std::thread::scope(|s| {
                for (w_chunk, eq_chunk) in w_rs[..active_y].chunks_mut(chunk).zip(eq_ref.chunks(chunk)) {
                    s.spawn(move || {
                        for (dst, &ez) in w_chunk.iter_mut().zip(eq_chunk) {
                            *dst = eval_phi_f(alpha_rs, ez);
                        }
                    });
                }
            });
        } else {
            for y in 0..active_y {
                w_rs[y] = eval_phi_f(alpha_rs, eq_zhi[y]);
            }
        }
        #[cfg(all(target_arch = "wasm32", not(feature = "wasm-threads")))]
        for y in 0..active_y {
            w_rs[y] = eval_phi_f(alpha_rs, eq_zhi[y]);
        }
        drop(eq_zhi);
        // The mask block's weight: `mu` times the inner mask's monomials at `rho` and `mu^2`
        // times the outer mask's at the outer point, each on its coefficient's limb slots.
        zk_mask_monomials_with(&rho, |v, mono| {
            for limb in 0..P::F::LIMBS {
                w_rs[mask_off + zk_mask_slot::<P::F>(v, limb)] = zk_mu * P::F::limb_basis(limb) * mono;
            }
        });
        let zk_mu2 = zk_mu.square();
        zk_outer_mask_monomials_with(&r_outer, |v, mono| {
            for limb in 0..P::F::LIMBS {
                w_rs[mask_off + zk_mask_slot::<P::F>(ZK_OUTER_MASK_BASE + v, limb)] =
                    zk_mu2 * P::F::limb_basis(limb) * mono;
            }
        });
        // The mask joins the committed word by the affine combiner ([CWYZ26]), as a fold does:
        // `m + (gamma + delta Y) omega` on the step-0 domain, `Y` its coordinate. The sum-check runs
        // on `m + gamma omega + delta T` (`T` the values of `low(Y omega)`) against the claim
        // `<m, w> + gamma <omega, w> + delta <T, w>`; the coefficient of `Y omega` past the end
        // starts `high`, which every fold keeps and adds to.
        let mut mask_claim = P::F::ZERO;
        for (om, wr) in omega.iter().zip(&w_rs) {
            mask_claim ^= *om * *wr;
        }
        let scales_mask = dom.times_y_scales(0, m);
        let (t_mask, top_mask) = times_y_values(&omega, &scales_mask[..=m]);
        let mut e_mask = P::F::ZERO;
        for (tv, wr) in t_mask.iter().zip(&w_rs) {
            e_mask ^= *tv * *wr;
        }
        P::push_elem(mask_claim, &mut proof);
        P::push_elem(e_mask, &mut proof);
        t.absorb_elems(&h, TAG_BF_MASK, &[mask_claim, e_mask]);
        let gamma_bf = t.challenge_nonzero(&h);
        let delta_bf = t.challenge(&h);
        let mut high = delta_bf * top_mask.mul_gf64(scales_mask[m]);

        let pre_gamma_bf = gamma_bf.pre_mul();
        let pre_delta_bf = delta_bf.pre_mul();
        let mut p_gamma: Vec<P::F> = p_m
            .iter()
            .zip(&omega)
            .zip(&t_mask)
            .map(|((&pm, &om), &tv)| {
                P::F::from_gf64(pm) ^ P::F::pre_mul_apply(&pre_gamma_bf, om) ^ P::F::pre_mul_apply(&pre_delta_bf, tv)
            })
            .collect();
        drop(p_m);
        drop(omega);
        drop(t_mask);

        let total_folds = params.total_folds();
        let mut inner_trees: Vec<(Vec<P::F>, MerkleTree<P>)> = Vec::with_capacity(params.num_trees - 1);
        let mut tree_idx = 0usize;
        let mut next_commit_step = params.fold_schedule[0];
        let mut code_cur: Option<Vec<P::F>> = None;

        // The affine fold ([CWYZ26]): round `step` sends `(c0, c2)` and `(e0, e1)`, draws
        // `(r, beta)`, and the polynomial (hypercube values) becomes `p_e + r p_o + beta T` with `T`
        // the values of `low(Y p_o)`; the coefficient of `Y p_o` past the end goes to `high`, which
        // every later fold keeps (its basis polynomial takes one value on each folded pair).
        for step in 0..total_folds {
            let [c0, c2] = quad_round_msg(&p_gamma, &w_rs);
            let after = m - step - 1;
            let scales = dom.times_y_scales(step + 1, after);
            let (t_vals, top) = times_y_odd_values(&p_gamma, &scales[..=after]);
            let [e0, e1] = affine_round_terms(&t_vals, &w_rs);
            for v in [c0, c2, e0, e1] {
                P::push_elem(v, &mut proof);
            }
            t.absorb_elems(&h, TAG_BF_RD, &[c0, c2, e0, e1]);
            let r = t.challenge(&h);
            let beta = t.challenge(&h);
            high ^= beta * top.mul_gf64(scales[after]);

            p_gamma = fold_ext_vec(&p_gamma, r);
            let pre_beta_t = beta.pre_mul();
            for (p, &tv) in p_gamma.iter_mut().zip(&t_vals) {
                *p ^= P::F::pre_mul_apply(&pre_beta_t, tv);
            }
            drop(t_vals);
            w_rs = fold_ext_vec(&w_rs, r);
            let next_code: Vec<P::F> = if step == 0 {
                if let Some(cw) = code_w_opt.as_deref() {
                    let mut folded = vec![P::F::ZERO; n_leaves0];
                    #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
                    if n_leaves0 >= 8_192 {
                        let n_threads = scoped_threads(8);
                        let chunk = n_leaves0.div_ceil(n_threads);
                        let dom_ref = &dom;
                        let cm_ref = &code_m;
                        std::thread::scope(|s| {
                            for (tid, out_chunk) in folded.chunks_mut(chunk).enumerate() {
                                let j_start = tid * chunk;
                                s.spawn(move || {

                                    for (k, dst) in out_chunk.iter_mut().enumerate() {
                                        let j = j_start + k;
                                        *dst = fold0_pair(
                                            r,
                                            beta,
                                            gamma_bf,
                                            delta_bf,
                                            [cm_ref[2 * j], cm_ref[2 * j + 1]],
                                            [cw[2 * j], cw[2 * j + 1]],
                                            dom_ref.twiddle(0, j),
                                            dom_ref.point(1, j),
                                        );
                                    }
                                });
                            }
                        });
                    } else {
                        for (j, dst) in folded.iter_mut().enumerate() {
                            *dst = fold0_pair(
                                r,
                                beta,
                                gamma_bf,
                                delta_bf,
                                [code_m[2 * j], code_m[2 * j + 1]],
                                [cw[2 * j], cw[2 * j + 1]],
                                dom.twiddle(0, j),
                                dom.point(1, j),
                            );
                        }
                    }
                    #[cfg(all(target_arch = "wasm32", not(feature = "wasm-threads")))]
                    for (j, dst) in folded.iter_mut().enumerate() {
                        *dst = fold0_pair(
                            r,
                            beta,
                            gamma_bf,
                            delta_bf,
                            [code_m[2 * j], code_m[2 * j + 1]],
                            [cw[2 * j], cw[2 * j + 1]],
                            dom.twiddle(0, j),
                            dom.point(1, j),
                        );
                    }
                    folded
                } else {
                    // Stream `omega_coeffs` per block (`<= 4` workers × `2.5 MiB` transient) while
                    // reading cached `code_m` so `S128 m=16` peak heap stays strictly `< 45 MiB`!
                    let oc = omega_coeffs_opt.as_deref().unwrap();
                    let block_m = 1usize << m;
                    let n_blocks = 1usize << (d0 - m);
                    let leaves_per_block = block_m >> 1;
                    let mut folded = vec![P::F::ZERO; n_leaves0];
                    #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
                    {
                        let workers = n_blocks.min(4);
                        let blocks_per_worker = n_blocks.div_ceil(workers);
                        let dom_ref = &dom;
                        let cm_ref = &code_m;
                        std::thread::scope(|s| {
                            for (wid, out_grp) in
                                folded.chunks_mut(blocks_per_worker * leaves_per_block).enumerate()
                            {
                                let u_start = wid * blocks_per_worker;
                                s.spawn(move || {

                                    let mut blk_w = vec![P::F::ZERO; block_m];
                                    for (local_u, out_blk) in
                                        out_grp.chunks_mut(leaves_per_block).enumerate()
                                    {
                                        let u = u_start + local_u;
                                        encode_coset_block_ext(oc, u, dom_ref, &mut blk_w);
                                        let j_base = u * leaves_per_block;
                                        for (jl, dst) in out_blk.iter_mut().enumerate() {
                                            let j = j_base + jl;
                                            *dst = fold0_pair(
                                                r,
                                                beta,
                                                gamma_bf,
                                                delta_bf,
                                                [cm_ref[2 * j], cm_ref[2 * j + 1]],
                                                [blk_w[2 * jl], blk_w[2 * jl + 1]],
                                                dom_ref.twiddle(0, j),
                                                dom_ref.point(1, j),
                                            );
                                        }
                                    }
                                });
                            }
                        });
                    }
                    #[cfg(all(target_arch = "wasm32", not(feature = "wasm-threads")))]
                    {
                        let mut blk_w = vec![P::F::ZERO; block_m];
                        for u in 0..n_blocks {
                            encode_coset_block_ext(oc, u, &dom, &mut blk_w);
                            let j_base = u * leaves_per_block;
                            for jl in 0..leaves_per_block {
                                let j = j_base + jl;
                                folded[j] = fold0_pair(
                                    r,
                                    beta,
                                    gamma_bf,
                                    delta_bf,
                                    [code_m[2 * j], code_m[2 * j + 1]],
                                    [blk_w[2 * jl], blk_w[2 * jl + 1]],
                                    dom.twiddle(0, j),
                                    dom.point(1, j),
                                );
                            }
                        }
                    }
                    folded
                }
            } else {
                let prev: &[P::F] = match &code_cur {
                    Some(v) => v.as_slice(),
                    None => inner_trees.last().unwrap().0.as_slice(),
                };
                let half_n = prev.len() / 2;
                let mut folded = vec![P::F::ZERO; half_n];
                #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
                if half_n >= 8_192 {
                    let n_threads = scoped_threads(8);
                    let chunk = half_n.div_ceil(n_threads);
                    let dom_ref = &dom;
                    std::thread::scope(|s| {
                        for (tid, out_chunk) in folded.chunks_mut(chunk).enumerate() {
                            let j_start = tid * chunk;
                            s.spawn(move || {

                                for (k, dst) in out_chunk.iter_mut().enumerate() {
                                    let j = j_start + k;
                                    *dst = affine_fold_pair(
                                        r,
                                        beta,
                                        prev[2 * j],
                                        prev[2 * j + 1],
                                        dom_ref.twiddle(step, j),
                                        dom_ref.point(step + 1, j),
                                    );
                                }
                            });
                        }
                    });
                } else {
                    for (j, dst) in folded.iter_mut().enumerate() {
                        *dst = affine_fold_pair(
                            r,
                            beta,
                            prev[2 * j],
                            prev[2 * j + 1],
                            dom.twiddle(step, j),
                            dom.point(step + 1, j),
                        );
                    }
                }
                #[cfg(all(target_arch = "wasm32", not(feature = "wasm-threads")))]
                for (j, dst) in folded.iter_mut().enumerate() {
                    *dst = affine_fold_pair(
                        r,
                        beta,
                        prev[2 * j],
                        prev[2 * j + 1],
                        dom.twiddle(step, j),
                        dom.point(step + 1, j),
                    );
                }
                folded
            };
            code_cur = Some(next_code);

            if step + 1 == next_commit_step && tree_idx + 1 < params.num_trees {
                tree_idx += 1;
                let committed = code_cur.take().unwrap();
                let n_inner_leaves = committed.len() / 4;
                let d_bytes = P::DIGEST_BYTES;
                let mut leaves = vec![0u8; n_inner_leaves * d_bytes];
                #[cfg(any(not(target_arch = "wasm32"), feature = "wasm-threads"))]
                if n_inner_leaves >= 2_048 {
                    let n_threads = scoped_threads(8);
                    let chunk = n_inner_leaves.div_ceil(n_threads);
                    let com_ref = &committed;
                    std::thread::scope(|s| {
                        for (tid, out_chunk) in leaves.chunks_mut(chunk * d_bytes).enumerate() {
                            let l_start = tid * chunk;
                            let count = out_chunk.len() / d_bytes;
                            s.spawn(move || {
                                for k in 0..count {
                                    let i = (l_start + k) * 4;
                                    let dig = P::hash_inner4(&[
                                        com_ref[i],
                                        com_ref[i + 1],
                                        com_ref[i + 2],
                                        com_ref[i + 3],
                                    ]);
                                    out_chunk[k * d_bytes..(k + 1) * d_bytes]
                                        .copy_from_slice(&dig[..d_bytes]);
                                }
                            });
                        }
                    });
                } else {
                    for (k, ch) in committed.chunks_exact(4).enumerate() {
                        let dig = P::hash_inner4(&[ch[0], ch[1], ch[2], ch[3]]);
                        leaves[k * d_bytes..(k + 1) * d_bytes].copy_from_slice(&dig[..d_bytes]);
                    }
                }
                #[cfg(all(target_arch = "wasm32", not(feature = "wasm-threads")))]
                for (k, ch) in committed.chunks_exact(4).enumerate() {
                    let dig = P::hash_inner4(&[ch[0], ch[1], ch[2], ch[3]]);
                    leaves[k * d_bytes..(k + 1) * d_bytes].copy_from_slice(&dig[..d_bytes]);
                }
                let tree = MerkleTree::<P>::build(leaves);
                let root_t = tree.root();
                proof.extend_from_slice(&root_t[..P::DIGEST_BYTES]);
                t.absorb_bytes(&h, TAG_BF_ROOT, &root_t[..P::DIGEST_BYTES]);
                inner_trees.push((committed, tree));
                next_commit_step += params.fold_schedule[tree_idx];
            }
        }
        drop(code_cur);

        let mut final_coeffs = p_gamma;
        xor_transform_f(&mut final_coeffs);
        let fc_start = proof.len();
        for &c in final_coeffs.iter().chain(core::iter::once(&high)) {
            P::push_elem(c, &mut proof);
        }
        t.absorb_bytes(&h, TAG_BF_FINAL, &proof[fc_start..]);

        // 7. PoW grinding + streaming Stage-0 & inner Octopus openings.
        let pow_nonce = grind_pow_generic(t.state_slice(), P::T::pow_domain(), params.pow_bits);
        proof.extend_from_slice(&pow_nonce.to_le_bytes());
        assert!(t.check_pow(&h, params.pow_bits, pow_nonce));

        let mut q_buf = [0u32; MAX_QUERIES_S128];
        let unique_q = t.sample_queries(&h, params.stage0_leaves(), params.queries, &mut q_buf);
        let mut active: Vec<usize> = q_buf[..unique_q].iter().map(|&q| q as usize).collect();

        emit_stage0_openings_and_octopus_cached::<P>(
            &code_m,
            code_w_opt.as_deref(),
            omega_coeffs_opt.as_deref(),
            &dom,
            n_leaves0,
            salts_seed,
            &upper_tree,
            &active,
            &mut proof,
        );
        drop(code_m);
        drop(code_w_opt);
        drop(omega_coeffs_opt);
        drop(upper_tree);

        for (stage_code, stage_tree) in &inner_trees {
            let mut next_active = Vec::with_capacity(active.len());
            let mut pos = 0usize;
            while pos < active.len() {
                let fib = active[pos] >> 2;
                let mut present = [false; 4];
                while pos < active.len() && (active[pos] >> 2) == fib {
                    present[active[pos] & 3] = true;
                    pos += 1;
                }
                for slot in 0..4 {
                    if !present[slot] {
                        P::push_elem(stage_code[4 * fib + slot], &mut proof);
                    }
                }
                next_active.push(fib);
            }
            stage_tree.emit_octopus_siblings(&next_active, &mut proof);
            active = next_active;
        }

        return Ok(ProvedSlab {
            proof_bytes: proof,
            vk_digest,
            statements_root,
            batch_count: batch_count as u16,
            security_tier: params.security_tier,
        });
    }
}

/// Host builder for a canonical 36-byte Lean `WPRG` v1 binary circuit.
pub struct LeanWprgBuilder {
    pub num_words: usize,
    pub input_words: usize,
    pub output_offset: usize,
    pub output_words: usize,
    rows: Vec<([u64; 3], [Vec<(usize, LeanShiftOp)>; 3])>,
}

impl LeanWprgBuilder {
    pub fn new(input_words: usize) -> Self {
        Self { num_words: input_words, input_words, output_offset: 0, output_words: 0, rows: Vec::new() }
    }

    pub fn alloc_word(&mut self) -> usize {
        let id = self.num_words;
        self.num_words += 1;
        id
    }

    pub fn push_row(
        &mut self,
        ca: u64,
        ta: Vec<(usize, LeanShiftOp)>,
        cb: u64,
        tb: Vec<(usize, LeanShiftOp)>,
        cc: u64,
        tc: Vec<(usize, LeanShiftOp)>,
    ) {
        self.rows.push(([ca, cb, cc], [ta, tb, tc]));
    }

    pub fn encode(&self) -> Vec<u8> {
        let num_and_rows = self.rows.len();
        let num_lins = 3 * num_and_rows;
        let total_terms: usize = self.rows.iter().map(|(_, t)| t[0].len() + t[1].len() + t[2].len()).sum();
        let mut out = Vec::with_capacity(36 + 8 * num_lins + 4 * (num_lins + 1) + 6 * total_terms);
        out.extend_from_slice(b"WPRG");
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&(self.num_words as u32).to_le_bytes());
        out.extend_from_slice(&(self.input_words as u32).to_le_bytes());
        out.extend_from_slice(&(self.output_offset as u32).to_le_bytes());
        out.extend_from_slice(&(self.output_words as u32).to_le_bytes());
        out.extend_from_slice(&(num_and_rows as u32).to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&(total_terms as u32).to_le_bytes());
        for (c, _) in &self.rows {
            for &cv in c {
                out.extend_from_slice(&cv.to_le_bytes());
            }
        }
        let mut off = 0u32;
        out.extend_from_slice(&off.to_le_bytes());
        for (_, t) in &self.rows {
            for side in t {
                off += side.len() as u32;
                out.extend_from_slice(&off.to_le_bytes());
            }
        }
        for (_, t) in &self.rows {
            for side in t {
                for &(w, op) in side {
                    let (tag, arg) = op.encode();
                    out.extend_from_slice(&(w as u32).to_le_bytes());
                    out.push(tag);
                    out.push(arg);
                }
            }
        }
        assert!(WprgView::parse(&out).is_some());
        out
    }
}

pub type HostRow = ([u64; 3], [Vec<(usize, LeanShiftOp)>; 3]);

pub fn eval_host_row(row: &HostRow, words: &[u64]) -> [u64; 3] {
    let (consts, sides) = row;
    let mut out = *consts;
    for (side, terms) in sides.iter().enumerate() {
        for &(w, op) in terms {
            out[side] ^= op.apply(words[w]);
        }
    }
    out
}

pub fn host_rows_hold(rows: &[HostRow], words: &[u64]) -> bool {
    rows.iter().all(|row| {
        let [a, b, c] = eval_host_row(row, words);
        (a & b) ^ c == 0
    })
}

fn decode_terms(bytes: &[u8]) -> Vec<(u32, LeanShiftOp)> {
    bytes
        .chunks_exact(6)
        .map(|t| {
            let idx = u32::from_le_bytes([t[0], t[1], t[2], t[3]]);
            (idx, LeanShiftOp::decode(t[4], t[5]).expect("validated shift op"))
        })
        .collect()
}

pub fn host_rows(vk: &VkView<'_>) -> Vec<HostRow> {
    let empty = || ([0u64; 3], [Vec::new(), Vec::new(), Vec::new()]);
    let flat_row = |i: usize| -> HostRow {
        let f = &vk.wprg;
        let consts = f.row_consts(i);
        let sides = [0, 1, 2].map(|side| {
            let (lo, hi) = f.row_term_range(i, side);
            (lo..hi).map(|idx| f.term(idx)).collect()
        });
        (consts, sides)
    };
    let Some(s) = &vk.slbc else {
        return (0..vk.wprg.num_and_rows).map(flat_row).collect();
    };
    let mut rows: Vec<HostRow> = (0..s.row_span).map(|_| empty()).collect();
    for i in 0..vk.wprg.num_and_rows {
        rows[s.flat_base + i] = flat_row(i);
    }
    for b in 0..s.n_blocks {
        let blk = s.block(b).expect("frozen block");
        for t in 0..blk.n_rows {
            let tpl = [0, 1, 2].map(|side| decode_terms(blk.side_terms(t, side)));
            for r in 0..blk.count {
                let mut consts = blk.row_consts(t);
                let mut sides: [Vec<(usize, LeanShiftOp)>; 3] = [Vec::new(), Vec::new(), Vec::new()];
                for side in 0..3 {
                    for &(code, op) in &tpl[side] {
                        match blk.reference(code as usize) {
                            BlockRef::Affine { off, stride } => {
                                sides[side].push((off as usize + r * stride as usize, op));
                            }
                            BlockRef::Index => consts[side] ^= op.apply((blk.idx_base + r) as u64),
                        }
                    }
                }
                rows[blk.row_base | (r << blk.tpl_vars) | t] = (consts, sides);
            }
        }
    }
    rows
}

#[derive(Default)]
struct CsrRows {
    consts: Vec<u64>,
    offsets: Vec<u32>,
    terms: Vec<u8>,
}

impl CsrRows {
    fn push(&mut self, row: &LRow<'_>) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        for side in row {
            self.consts.push(side.constant());
            self.terms.extend_from_slice(side.lin_terms());
            for t in side.extras() {
                self.terms.extend_from_slice(&t.bytes());
            }
            self.offsets.push((self.terms.len() / 6) as u32);
        }
    }
    fn rows(&self) -> usize {
        self.consts.len() / 3
    }
    fn total_terms(&self) -> usize {
        self.terms.len() / 6
    }
    fn write(&self, out: &mut Vec<u8>) {
        for c in &self.consts {
            out.extend_from_slice(&c.to_le_bytes());
        }
        let offsets: &[u32] = if self.offsets.is_empty() { &[0] } else { &self.offsets };
        for o in offsets {
            out.extend_from_slice(&o.to_le_bytes());
        }
        out.extend_from_slice(&self.terms);
    }
}

struct BlockRec {
    count: u32,
    idx_base: u32,
    refs: Vec<BlockRef>,
    rows: CsrRows,
}

#[derive(Default)]
struct SlirBuilder {
    flat: CsrRows,
    blocks: Vec<BlockRec>,
    open: Option<BlockRec>,
}

impl LowerSink for SlirBuilder {
    fn flat_row(&mut self, row: &LRow<'_>, _def: Option<u32>) -> Result<(), SlbcError> {
        self.flat.push(row);
        Ok(())
    }
    fn block_begin(&mut self, count: u32, idx_base: u32) -> Result<(), SlbcError> {
        self.open = Some(BlockRec { count, idx_base, refs: Vec::new(), rows: CsrRows::default() });
        Ok(())
    }
    fn block_ref(&mut self, r: BlockRef) -> Result<(), SlbcError> {
        self.open.as_mut().ok_or(SlbcError::Malformed)?.refs.push(r);
        Ok(())
    }
    fn block_row(&mut self, row: &LRow<'_>, _def: Option<u32>) -> Result<(), SlbcError> {
        self.open.as_mut().ok_or(SlbcError::Malformed)?.rows.push(row);
        Ok(())
    }
    fn block_end(&mut self) -> Result<(), SlbcError> {
        let b = self.open.take().ok_or(SlbcError::Malformed)?;
        self.blocks.push(b);
        Ok(())
    }
}

/// Encode `[slbc_len: u32][SLBC][SLIR]` and its flat Keccak digest (including EVM fixtures).
/// For a Solana key account use [`encode_slbc_vk_payload_for_sbf`].
pub fn encode_slbc_vk_payload(slbc: &[u8]) -> Result<(Vec<u8>, Digest), SlbcError> {
    let payload = lower_slbc_vk_payload(slbc)?;
    let digest = host_keccak256(&payload);
    Ok((payload, digest))
}

/// Encode a Lean `SLBC` v1/v2 circuit and the digest pinned by `OP_FREEZE_VK`.
/// The size check and hash policy apply to the complete lowered key, including `SLIR`.
pub fn encode_slbc_vk_payload_for_sbf(slbc: &[u8]) -> Result<(Vec<u8>, Digest), SlbcError> {
    if slbc.len() > MAX_VK_BYTES {
        return Err(SlbcError::Unsupported);
    }
    let payload = lower_slbc_vk_payload(slbc)?;
    let digest = checked_sbf_vk_digest(&payload)?;
    Ok((payload, digest))
}

fn lower_slbc_vk_payload(slbc: &[u8]) -> Result<Vec<u8>, SlbcError> {
    let hdr = SlbcHeader::parse(slbc)?;
    let mut sink = SlirBuilder::default();
    let (_, pos) = lower_and_rows(slbc, &hdr, hdr.and_off, hdr.n_and, usize::MAX, &mut sink)?;
    let ext_words = lower_tail(slbc, &hdr, pos, &mut sink)?;
    if sink.flat.rows() == 0 {
        sink.flat.push(&[LSide::ZERO; 3]);
    }
    if sink.blocks.len() > crate::slbc::MAX_SLIR_BLOCKS {
        return Err(SlbcError::Unsupported);
    }

    let mut vars = vec![ceil_log2(sink.flat.rows()) as u8];
    for b in &sink.blocks {
        vars.push((ceil_log2(b.rows.rows()) + ceil_log2(b.count as usize)) as u8);
    }
    if vars.iter().any(|&v| v as usize > crate::wprg::MAX_ROW_VARS) {
        return Err(SlbcError::Unsupported);
    }
    let mut bases = vec![0u32; vars.len()];
    let span = slir_layout(&vars, &mut bases)?;

    let mut wprg = Vec::new();
    wprg.extend_from_slice(b"WPRG");
    for v in [1, ext_words, hdr.num_words, 0, 0, sink.flat.rows(), 0, sink.flat.total_terms()] {
        wprg.extend_from_slice(&(v as u32).to_le_bytes());
    }
    sink.flat.write(&mut wprg);

    let mut blocks = Vec::new();
    for (k, b) in sink.blocks.iter().enumerate() {
        let n_rows = b.rows.rows();
        for v in [b.count, b.idx_base, bases[k + 1]] {
            blocks.extend_from_slice(&v.to_le_bytes());
        }
        blocks.push(ceil_log2(n_rows) as u8);
        blocks.push(ceil_log2(b.count as usize) as u8);
        blocks.extend_from_slice(&[0, 0]);
        for v in [b.refs.len(), n_rows, b.rows.total_terms()] {
            blocks.extend_from_slice(&(v as u32).to_le_bytes());
        }
        for r in &b.refs {
            let (tag, off, stride) = match *r {
                BlockRef::Affine { off, stride } => (0u32, off, stride),
                BlockRef::Index => (1, 0, 0),
            };
            for v in [tag, off, stride] {
                blocks.extend_from_slice(&v.to_le_bytes());
            }
        }
        b.rows.write(&mut blocks);
    }

    let mut out = Vec::with_capacity(4 + slbc.len() + 32 + wprg.len() + blocks.len());
    out.extend_from_slice(&(slbc.len() as u32).to_le_bytes());
    out.extend_from_slice(slbc);
    out.extend_from_slice(SLIR_MAGIC);
    for v in [SLIR_VERSION as usize, ext_words, span, bases[0] as usize] {
        out.extend_from_slice(&(v as u32).to_le_bytes());
    }
    out.push(vars[0]);
    out.push(sink.blocks.len() as u8);
    out.extend_from_slice(&[0, 0]);
    out.extend_from_slice(&(wprg.len() as u32).to_le_bytes());
    out.extend_from_slice(&(blocks.len() as u32).to_le_bytes());
    out.extend_from_slice(&wprg);
    out.extend_from_slice(&blocks);
    debug_assert_eq!(&out[4..8], SLBC_MAGIC);
    SlbcVk::parse(&out)?;
    Ok(out)
}

#[derive(Clone)]
struct HostSide {
    konst: u64,
    terms: Vec<(u32, LeanShiftOp)>,
}

fn host_side(s: &LSide<'_>) -> HostSide {
    let mut terms = Vec::with_capacity(s.term_count());
    s.for_each_term(|t| terms.push((t.idx, t.op().expect("lowered op decodes"))));
    HostSide { konst: s.constant(), terms }
}

fn solve_def(w: &mut [u64], target: usize, eval: impl Fn(&[u64]) -> [u64; 3]) {
    let mut val = 0u64;
    for bit in 0..64 {
        w[target] = val;
        let [a, b, c] = eval(w);
        val |= (((a & b) ^ c) >> bit & 1) << bit;
    }
    w[target] = val;
}

struct WitnessSolver {
    w: Vec<u64>,
    open: Option<(u32, u32, Vec<BlockRef>, Vec<([HostSide; 3], Option<u32>)>)>,
}

impl WitnessSolver {
    fn eval_flat(row: &[HostSide; 3], w: &[u64]) -> [u64; 3] {
        row.each_ref().map(|s| s.terms.iter().fold(s.konst, |acc, &(i, op)| acc ^ op.apply(w[i as usize])))
    }
}

impl LowerSink for WitnessSolver {
    fn flat_row(&mut self, row: &LRow<'_>, def: Option<u32>) -> Result<(), SlbcError> {
        if let Some(target) = def {
            let row = row.each_ref().map(host_side);
            solve_def(&mut self.w, target as usize, |w| Self::eval_flat(&row, w));
        }
        Ok(())
    }
    fn block_begin(&mut self, count: u32, idx_base: u32) -> Result<(), SlbcError> {
        self.open = Some((count, idx_base, Vec::new(), Vec::new()));
        Ok(())
    }
    fn block_ref(&mut self, r: BlockRef) -> Result<(), SlbcError> {
        self.open.as_mut().ok_or(SlbcError::Malformed)?.2.push(r);
        Ok(())
    }
    fn block_row(&mut self, row: &LRow<'_>, def: Option<u32>) -> Result<(), SlbcError> {
        self.open.as_mut().ok_or(SlbcError::Malformed)?.3.push((row.each_ref().map(host_side), def));
        Ok(())
    }
    fn block_end(&mut self) -> Result<(), SlbcError> {
        let (count, idx_base, refs, rows) = self.open.take().ok_or(SlbcError::Malformed)?;
        for r in 0..count as usize {
            for (tpl, def) in &rows {
                let Some(code) = def else { continue };
                let inst = tpl.each_ref().map(|s| {
                    let mut out = HostSide { konst: s.konst, terms: Vec::with_capacity(s.terms.len()) };
                    for &(c, op) in &s.terms {
                        match refs[c as usize] {
                            BlockRef::Affine { off, stride } => out.terms.push((off + r as u32 * stride, op)),
                            BlockRef::Index => out.konst ^= op.apply((idx_base as usize + r) as u64),
                        }
                    }
                    out
                });
                let BlockRef::Affine { off, stride } = refs[*code as usize] else {
                    return Err(SlbcError::Malformed);
                };
                solve_def(&mut self.w, (off + r as u32 * stride) as usize, |w| Self::eval_flat(&inst, w));
            }
        }
        Ok(())
    }
}

// The standalone API lacks a frozen key. Count auxiliary words by walking the
// same lowering without materializing rows. Batch proving already has that count.
struct WitnessSize;

impl LowerSink for WitnessSize {
    fn flat_row(&mut self, _: &LRow<'_>, _: Option<u32>) -> Result<(), SlbcError> { Ok(()) }
    fn block_begin(&mut self, _: u32, _: u32) -> Result<(), SlbcError> { Ok(()) }
    fn block_ref(&mut self, _: BlockRef) -> Result<(), SlbcError> { Ok(()) }
    fn block_row(&mut self, _: &LRow<'_>, _: Option<u32>) -> Result<(), SlbcError> { Ok(()) }
    fn block_end(&mut self) -> Result<(), SlbcError> { Ok(()) }
}

pub fn extend_slbc_witness(slbc: &[u8], lean: &[u64]) -> Result<Vec<u64>, SlbcError> {
    let hdr = SlbcHeader::parse(slbc)?;
    if lean.len() != hdr.num_words {
        return Err(SlbcError::Malformed);
    }
    let (_, pos) = lower_and_rows(slbc, &hdr, hdr.and_off, hdr.n_and, usize::MAX, &mut WitnessSize)?;
    let ext_words = lower_tail(slbc, &hdr, pos, &mut WitnessSize)?;
    solve_slbc_tail(slbc, &hdr, pos, ext_words, lean)
}

fn solve_slbc_tail(
    slbc: &[u8], hdr: &SlbcHeader, pos: usize, ext_words: usize, lean: &[u64],
) -> Result<Vec<u64>, SlbcError> {
    if lean.len() != hdr.num_words || ext_words < lean.len() {
        return Err(SlbcError::Malformed);
    }
    let mut w = vec![0u64; ext_words];
    w[..lean.len()].copy_from_slice(lean);
    let mut solver = WitnessSolver { w, open: None };
    if lower_tail(slbc, hdr, pos, &mut solver)? != ext_words {
        return Err(SlbcError::Malformed);
    }
    Ok(solver.w)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlbcProveError {
    Circuit(SlbcError),
    BatchSize,
    Unsatisfied(usize),
}

impl From<SlbcError> for SlbcProveError {
    fn from(e: SlbcError) -> Self {
        Self::Circuit(e)
    }
}

pub struct SlbcSbfProof {
    pub vk_payload: Vec<u8>,
    pub proved: ProvedSlab,
    pub pub_words: Vec<Vec<(u16, u64)>>,
}

/// Prove `B` statements of one `SLBC` v1/v2 circuit under `Everyday80`.
pub fn prove_slbc_for_sbf(
    slbc: &[u8],
    lean_witnesses: &[&[u64]],
    entropy: &[u8; 32],
) -> Result<SlbcSbfProof, SlbcProveError> {
    prove_slbc_for_sbf_with_tier(slbc, lean_witnesses, SolanaSecurityTier::Everyday80, entropy)
}

/// Prove `B` statements of one `SLBC` v1/v2 circuit for a Solana key account.
/// Supports `Everyday80` and `Standard128`. The proof binds the digest returned by
/// [`encode_slbc_vk_payload_for_sbf`], including for keys frozen in two halves.
pub fn prove_slbc_for_sbf_with_tier(
    slbc: &[u8],
    lean_witnesses: &[&[u64]],
    tier: SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<SlbcSbfProof, SlbcProveError> {
    let b = lean_witnesses.len();
    if b == 0 || !b.is_power_of_two() || b > MAX_BATCH_COUNT {
        return Err(SlbcProveError::BatchSize);
    }
    check_sbf_tier(tier)?;
    let (vk_payload, digest) = encode_slbc_vk_payload_for_sbf(slbc)?;
    // The encoder has already checked this exact buffer against the canonical lowering.
    let vk = VkView::from_frozen(&vk_payload).ok_or(SlbcError::Malformed)?;
    let s = vk.slbc.ok_or(SlbcError::Malformed)?;
    // Flat AND rows define no auxiliary words. Find the tail once per batch.
    let (_, pos) = lower_and_rows(slbc, &s.hdr, s.hdr.and_off, s.hdr.n_and, usize::MAX, &mut WitnessSize)?;
    let mut exts = Vec::with_capacity(b);
    let mut pub_words = Vec::with_capacity(b);
    for (k, lean) in lean_witnesses.iter().enumerate() {
        let ext = solve_slbc_tail(slbc, &s.hdr, pos, s.ext_words, lean).map_err(|_| SlbcProveError::Unsatisfied(k))?;
        let pubs = (0..s.hdr.n_pub)
            .map(|p| {
                let w = s.hdr.pub_word(slbc, p);
                (w as u16, ext[w])
            })
            .collect();
        exts.push(ext);
        pub_words.push(pubs);
    }
    let ext_refs: Vec<&[u64]> = exts.iter().map(Vec::as_slice).collect();
    let pub_refs: Vec<&[(u16, u64)]> = pub_words.iter().map(Vec::as_slice).collect();
    let proved = prove_batch_with_digest(vk, &ext_refs, &pub_refs, tier, entropy, digest)?;
    Ok(SlbcSbfProof { vk_payload, proved, pub_words })
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SlbcLin {
    pub constant: u64,
    pub terms: Vec<(u32, LeanShiftOp)>,
}

impl SlbcLin {
    pub fn new(constant: u64, terms: &[(u32, LeanShiftOp)]) -> Self {
        Self { constant, terms: terms.to_vec() }
    }
    pub fn word(w: u32) -> Self {
        Self::new(0, &[(w, LeanShiftOp::Id)])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlbcTable {
    Public { addr_bits: u32, tuple: u32, rows: Vec<u64> },
    Witness { addr_bits: u32, tuple: u32, off: u32 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlbcRead {
    pub table: u32,
    pub addr: SlbcLin,
    pub vals: Vec<SlbcLin>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlbcBlock {
    pub count: u32,
    pub idx_base: u32,
    pub refs: Vec<BlockRef>,
    pub and_rows: Vec<[SlbcLin; 3]>,
    pub reads: Vec<SlbcRead>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SlbcBuilder {
    pub num_words: u32,
    pub pub_words: Vec<u32>,
    pub and_rows: Vec<[SlbcLin; 3]>,
    pub mul_rows: Vec<[SlbcLin; 4]>,
    pub tables: Vec<SlbcTable>,
    pub reads: Vec<SlbcRead>,
    pub blocks: Vec<SlbcBlock>,
}

impl SlbcBuilder {
    pub fn encode(&self) -> Vec<u8> {
        fn u32s(o: &mut Vec<u8>, vs: &[u32]) {
            vs.iter().for_each(|v| o.extend_from_slice(&v.to_le_bytes()));
        }
        fn lin(o: &mut Vec<u8>, l: &SlbcLin) {
            o.extend_from_slice(&l.constant.to_le_bytes());
            u32s(o, &[l.terms.len() as u32]);
            for &(i, op) in &l.terms {
                let (tag, amt) = op.encode();
                u32s(o, &[i]);
                o.extend_from_slice(&[tag, amt]);
            }
        }
        fn read(o: &mut Vec<u8>, r: &SlbcRead) {
            u32s(o, &[r.table, r.vals.len() as u32]);
            lin(o, &r.addr);
            r.vals.iter().for_each(|v| lin(o, v));
        }
        let v2 = !self.blocks.is_empty();
        let mut o = SLBC_MAGIC.to_vec();
        u32s(&mut o, &[if v2 { 2 } else { 1 }, self.num_words, self.pub_words.len() as u32]);
        u32s(&mut o, &[self.and_rows.len() as u32, self.mul_rows.len() as u32]);
        u32s(&mut o, &[self.tables.len() as u32, self.reads.len() as u32]);
        if v2 {
            u32s(&mut o, &[self.blocks.len() as u32]);
        }
        u32s(&mut o, &self.pub_words);
        self.and_rows.iter().flatten().for_each(|l| lin(&mut o, l));
        self.mul_rows.iter().flatten().for_each(|l| lin(&mut o, l));
        for t in &self.tables {
            match t {
                SlbcTable::Public { addr_bits, tuple, rows } => {
                    u32s(&mut o, &[*addr_bits, *tuple]);
                    o.push(0);
                    rows.iter().for_each(|r| o.extend_from_slice(&r.to_le_bytes()));
                }
                SlbcTable::Witness { addr_bits, tuple, off } => {
                    u32s(&mut o, &[*addr_bits, *tuple]);
                    o.push(1);
                    u32s(&mut o, &[*off]);
                }
            }
        }
        self.reads.iter().for_each(|r| read(&mut o, r));
        for b in &self.blocks {
            u32s(&mut o, &[b.count, b.idx_base, b.refs.len() as u32, b.and_rows.len() as u32, b.reads.len() as u32]);
            for r in &b.refs {
                match *r {
                    BlockRef::Affine { off, stride } => {
                        o.push(0);
                        u32s(&mut o, &[off, stride]);
                    }
                    BlockRef::Index => o.push(1),
                }
            }
            b.and_rows.iter().flatten().for_each(|l| lin(&mut o, l));
            b.reads.iter().for_each(|r| read(&mut o, r));
        }
        o
    }
}

#[cfg(test)]
mod hvzk_tests {
    use super::*;
    use crate::field::{eq_at_index, fill_eq_table, quad_next_claim};
    use crate::pcs::{TIER_EVERYDAY80, TIER_STANDARD128};
    use crate::slab::{
        verify_crank_step, zk_mask_limb_basis, zk_mask_monomials, zk_mask_weights_f,
    };
    use core::cell::{Cell, RefCell};

    #[derive(Clone, Copy)]
    pub(super) struct RoundTrace {
        pub f: [Ext3; 2],
        pub c: [Ext3; 2],
        pub w: [Ext3; 2],
        pub m: [Ext3; 2],
        pub r: Ext3,
    }

    /// One outer round: the zero-check's values at `0, X_0, X_0 + 1` without the mask, the values
    /// sent, and the round's challenge.
    #[derive(Clone, Copy)]
    pub(super) struct OuterRound {
        pub g: [Ext3; 3],
        pub sent: [Ext3; 3],
        pub r: Ext3,
    }

    std::thread_local! {
        pub(super) static INNER_TRACE: RefCell<Vec<RoundTrace>> = const { RefCell::new(Vec::new()) };
        pub(super) static TAPE_TRACE: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
        pub(super) static FORGE_MASK_SUM: Cell<Option<Ext3>> = const { Cell::new(None) };
        pub(super) static UNCOMMITTED_OUTER_SHIFT: Cell<Option<Ext3>> = const { Cell::new(None) };
        pub(super) static OUTER_SCRIPT: RefCell<Option<Vec<[Ext3; 3]>>> = const { RefCell::new(None) };
        pub(super) static OUTER_TRACE: RefCell<Vec<OuterRound>> = const { RefCell::new(Vec::new()) };
    }

    fn take_tape() -> Vec<u64> {
        TAPE_TRACE.with(|t| core::mem::take(&mut *t.borrow_mut()))
    }

    fn take_trace() -> Vec<RoundTrace> {
        INNER_TRACE.with(|tr| core::mem::take(&mut *tr.borrow_mut()))
    }

    fn g_at<F: SlabExt>(mask: &InnerMask<F>, x: &[F]) -> F {
        let n = x.len();
        let prod_except = |skip: Option<usize>| {
            (0..n).filter(|&l| Some(l) != skip).fold(F::ONE, |acc, l| acc * x[l])
        };
        let mut v = mask.a0 * prod_except(None);
        for i in 0..n {
            v ^= (mask.d[i] ^ (mask.c[i] * x[i] * x[i])) * prod_except(Some(i));
        }
        v
    }

    fn ext_rng(tag: u8) -> ProverTape {
        ProverTape(XofRng::from_seed([tag; 32]))
    }

    #[test]
    fn masked_sumcheck_matches_brute_force_mask_polynomial() {
        let n = 5;
        let mut rng = ext_rng(0x5E);
        let w: Vec<Ext3> = (0..1 << n).map(|_| rng.next_ext3()).collect();
        let m: Vec<Ext3> = (0..1 << n).map(|_| Ext3::from_bit(rng.next_u64() & 1 == 1)).collect();
        let coeffs: Vec<Ext3> = (0..zk_mask_coeff_count(n)).map(|_| rng.next_ext3()).collect();
        let mask = InnerMask::new(&coeffs, n);
        let lambda = rng.next_ext3();

        let mut g_sum = Ext3::ZERO;
        for x in 0..1usize << n {
            let pt: Vec<Ext3> = (0..n).map(|i| Ext3::from_bit((x >> i) & 1 == 1)).collect();
            g_sum ^= g_at(&mask, &pt);
        }
        assert_eq!(mask.hypercube_sum(), g_sum);

        let f_sum = w.iter().zip(&m).fold(Ext3::ZERO, |acc, (&a, &b)| acc ^ (a * b));
        let mut claim = f_sum ^ (lambda * g_sum);
        let challenges: Vec<Ext3> = (0..n).map(|_| rng.next_ext3()).collect();
        let mut k = 0;
        let (rho, seg, g_eval) = masked_inner_sumcheck(w.clone(), m.clone(), &mask, lambda, |c0, c2| {
            let r = challenges[k];
            k += 1;
            claim = quad_next_claim(claim, c0, c2, r);
            r
        });
        let _ = take_trace();
        assert_eq!(rho, challenges);
        assert_eq!(g_eval, g_at(&mask, &rho));
        let mut mono = [Ext3::ZERO; ZK_MASK_MAX_COEFFS];
        zk_mask_monomials(&rho, &mut mono);
        let via_mono = coeffs.iter().zip(&mono).fold(Ext3::ZERO, |acc, (&c, &mv)| acc ^ (c * mv));
        assert_eq!(g_eval, via_mono);
        let mut eq_rho = vec![Ext3::ZERO; 1 << n];
        fill_eq_table(&rho, &mut eq_rho);
        let w_rho = w.iter().zip(&eq_rho).fold(Ext3::ZERO, |acc, (&a, &e)| acc ^ (a * e));
        assert_eq!(claim, (w_rho * seg) ^ (lambda * g_eval));
    }

    /// The mask block's two half weights against a dense fold of the block: the inner mask's
    /// monomials times `mu` and the outer mask's times `mu^2`, each on its coefficient's limb
    /// slots, folded over the low variables of a half; and a coefficient read back from its limb
    /// slots against those weights is the coefficient times its monomial.
    fn mask_block_weights_match_a_dense_fold<F: SlabExt>(mut next: impl FnMut() -> F) {
        let (n_in, n_out) = (15, 24);
        let rho: Vec<F> = (0..n_in).map(|_| next()).collect();
        let r_outer: Vec<F> = (0..n_out).map(|_| next()).collect();
        let mu = next();
        let low = 6 + F::MASK_LIMB_VARS;
        let half = 1usize << low;
        let mut dense = vec![F::ZERO; 2 * half];
        zk_mask_monomials_with(&rho, |v, m| {
            for limb in 0..F::LIMBS {
                dense[zk_mask_slot::<F>(v, limb)] = mu * F::limb_basis(limb) * m;
            }
        });
        zk_outer_mask_monomials_with(&r_outer, |v, m| {
            for limb in 0..F::LIMBS {
                let at = zk_mask_slot::<F>(ZK_OUTER_MASK_BASE + v, limb);
                assert_eq!(dense[at], F::ZERO, "the two masks' slots are disjoint");
                dense[at] = mu.square() * F::limb_basis(limb) * m;
            }
        });
        assert_eq!(zk_mask_block_slots::<F>(), 2 * half);
        assert!(ZK_OUTER_MASK_BASE + zk_outer_mask_coeff_count(n_out) > ZK_MASK_MAX_COEFFS, "the outer mask reaches the second half");
        // Committed coefficients against the weights: `mu g_in(rho) + mu^2 g_out(r_outer)`.
        let c_in: Vec<F> = (0..zk_mask_coeff_count(n_in)).map(|_| next()).collect();
        let c_out: Vec<F> = (0..zk_outer_mask_coeff_count(n_out)).map(|_| next()).collect();
        let mut packed = F::ZERO;
        for (slot, c) in (0..).zip(&c_in).chain((ZK_OUTER_MASK_BASE..).zip(&c_out)) {
            for limb in 0..F::LIMBS {
                packed ^= dense[zk_mask_slot::<F>(slot, limb)].mul_gf64(GF2_64(c.limb(limb)));
            }
        }
        let (mut g_in, mut g_out) = (F::ZERO, F::ZERO);
        zk_mask_monomials_with(&rho, |v, m| g_in ^= c_in[v] * m);
        zk_outer_mask_monomials_with(&r_outer, |v, m| g_out ^= c_out[v] * m);
        assert_eq!(packed, (mu * g_in) ^ (mu.square() * g_out));
        // The outer mask's monomials are its evaluation's: `OuterMask` through its rounds.
        let mask = OuterMask::new(&c_out, n_out);
        let mut run = OuterMaskRun::new(&mask, F::ONE);
        let mut claim = mask.hypercube_sum();
        for &r in &r_outer {
            let [m0, m2, m3] = run.message();
            claim = crate::field::deg3_next_claim_f(claim, m0, m2, m3, r);
            run.bind(r);
        }
        assert_eq!(run.eval(), g_out);
        assert_eq!(claim, g_out, "the mask's rounds are a sum-check of its hypercube sum");
        // The verifier's two values are the dense fold of each half.
        let r_low: Vec<F> = (0..low).map(|_| next()).collect();
        let fold = |part: &[F]| r_low.iter().fold(part.to_vec(), |cur, &r| fold_ext_vec(&cur, r))[0];
        assert_eq!(zk_mask_weights_f(&rho, &r_outer, mu, &r_low), [fold(&dense[..half]), fold(&dense[half..])]);
    }

    #[test]
    fn mask_block_weights_match_a_dense_fold_for_ext3_and_ext5() {
        let mut rng = ext_rng(0xFA);
        mask_block_weights_match_a_dense_fold::<Ext3>(|| rng.next_ext3());
        mask_block_weights_match_a_dense_fold::<Ext5>(|| rng.next_ext5());
        // The inner mask alone, in its `Ext3` monomial table.
        let rho: Vec<Ext3> = (0..15).map(|_| rng.next_ext3()).collect();
        let mut mono = [Ext3::ZERO; ZK_MASK_MAX_COEFFS];
        zk_mask_monomials(&rho, &mut mono);
        zk_mask_monomials_with(&rho, |v, m| assert_eq!(mono[v], m));
        assert_eq!(zk_mask_limb_basis(2), Ext3::limb_basis(2));
    }

    fn secret_word_circuit() -> Vec<u8> {
        let mut b = LeanWprgBuilder::new(2);
        let w2 = b.alloc_word();
        let _secret = b.alloc_word();
        b.push_row(0, vec![(0, LeanShiftOp::Id)], 0, vec![(1, LeanShiftOp::Id)], 0, vec![(w2, LeanShiftOp::Id)]);
        b.encode()
    }

    fn host_verify(vk_payload: &[u8], proof: &ProvedSlab) -> Result<(), u32> {
        host_verify_at(vk_payload, proof).map_err(|(_, e)| e)
    }

    fn host_verify_at(vk_payload: &[u8], proof: &ProvedSlab) -> Result<(), (u8, u32)> {
        let vk = VkView::parse(vk_payload).expect("payload parses");
        let tier = proof.security_tier;
        let payload_off = stage_payload_off_for_tier(tier).ok_or((0, ERR_PROOF_FORMAT))?;
        let tail_len = vk.wprg.scratch_tail_bytes_for_tier(tier);
        let p = &proof.proof_bytes;
        let mut stage = vec![0u8; payload_off + p.len() + tail_len];
        stage[0..8].copy_from_slice(STAGE_MAGIC);
        stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&proof.vk_digest);
        stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&proof.statements_root);
        stage[STAGE_TIER] = tier;
        stage[STAGE_PHASE] = PHASE_FROZEN;
        stage[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(p.len() as u32).to_le_bytes());
        stage[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&proof.batch_count.to_le_bytes());
        stage[STAGE_TAIL_LEN..STAGE_MERKLE_LVL].copy_from_slice(&(tail_len as u32).to_le_bytes());
        stage[payload_off..payload_off + p.len()].copy_from_slice(p);
        let mut n = 0;
        loop {
            let step = stage[STAGE_CRANK_STEP];
            match verify_crank_step(&HostKeccak256, &vk, &mut stage, 0) {
                Ok(true) => break,
                Ok(false) => {}
                Err(e) => return Err((step, e)),
            }
            n += 1;
            assert!(n < 25_000);
        }
        Ok(())
    }

    #[test]
    fn s1_last_inner_round_no_longer_reveals_the_data_half() {
        let wprg = secret_word_circuit();
        let (vk_payload, _) = encode_vk_payload(&wprg, &[], &[]);
        let secret_word = 3usize;
        let mut residuals = Vec::new();
        for secret in [0u64, 5, 11, 15] {
            for entropy in [[11u8; 32], [12; 32]] {
                let (a, b) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_FFFF_0000_1111u64);
                let witness = [a, b, a & b, 0xDEAD_BEEF_0000_0000 | secret];
                let _ = take_trace();
                let proved = prove_solana_slab(&vk_payload, &witness, &[(2, a & b)], &entropy);
                let trace = take_trace();
                host_verify(&vk_payload, &proved).expect("masked proof verifies");

                let vk = VkView::parse(&vk_payload).unwrap();
                let wv = vk.wprg.word_vars();
                let n = 6 + wv + 1;
                let rounds = &trace[trace.len() - n..];
                let last = rounds[n - 1];
                for r in rounds {
                    assert!(r.c[0] != r.f[0] && r.c[1] != r.f[1]);
                }
                let m_data = last.m[0];
                assert_eq!(last.f[0], last.w[0] * m_data);
                let estimate_unmasked = last.f[0] * last.w[0].inverse();
                let estimate = last.c[0] * last.w[0].inverse();
                assert_eq!(estimate_unmasked, m_data);
                assert_ne!(estimate, m_data);

                let rho_vals: Vec<Ext3> = rounds.iter().map(|r| r.r).collect();
                let word_eq = eq_at_index(&rho_vals[6..6 + wv], secret_word);
                let mut matches_unmasked = Vec::new();
                let mut matches_published = Vec::new();
                for cand in 0..16u64 {
                    let mut v = m_data;
                    for bit in 0..4 {
                        if ((cand ^ secret) >> bit) & 1 == 1 {
                            v ^= eq_at_index(&rho_vals[..6], bit) * word_eq;
                        }
                    }
                    if v == estimate_unmasked {
                        matches_unmasked.push(cand);
                    }
                    if v == estimate {
                        matches_published.push(cand);
                    }
                }
                assert_eq!(matches_unmasked, vec![secret]);
                assert!(matches_published.is_empty());
                residuals.push(last.c[0] ^ last.f[0]);
            }
        }
        let mut sorted: Vec<[u64; 3]> = residuals.iter().map(|r| r.0).collect();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), residuals.len());
    }

    /// What a proof shows of the outer zero-check: the mask's hypercube sum, each round's three
    /// values, and the mask's evaluation (after the three finals).
    fn outer_view(vk: &VkView<'_>, proved: &ProvedSlab) -> (Ext3, Vec<[Ext3; 3]>, Ext3) {
        let p = &proved.proof_bytes;
        let off = 12 + ProverE80::DIGEST_BYTES + u16::from_le_bytes([p[10], p[11]]) as usize;
        let at = |i: usize| Ext3::read_le(p, off + i * crate::field::EXT3_BYTES);
        let rounds = 6 + vk.row_vars() + 1;
        (at(0), (0..rounds).map(|k| [at(1 + 3 * k), at(2 + 3 * k), at(3 + 3 * k)]).collect(), at(1 + 3 * rounds + 3))
    }

    /// The outer zero-check run for the data words `words` with all-zero blind rows and an
    /// all-zero mask on the public transcript of `proved` (its header, stage-0 root and mask sum),
    /// sending `script`'s rounds when given: the mask's scalar `lambda` and each round.
    fn replay_outer(
        vk: &VkView<'_>,
        proved: &ProvedSlab,
        words: &[u64],
        script: Option<Vec<[Ext3; 3]>>,
    ) -> (Ext3, Vec<OuterRound>) {
        let tier = SolanaSecurityTier::Everyday80;
        let wv = vk.wprg.word_vars_for_tier(tier.tag());
        let rv = vk.row_vars();
        let params = ProverE80::params(tier, wv).unwrap();
        let p = &proved.proof_bytes;
        let h = HostKeccak256;
        let mut t = <ProverE80 as ProverTier>::T::init(&h, b"solana-keccak-slab");
        t.absorb_bytes(&h, TAG_VK, &proved.vk_digest);
        t.absorb_bytes(&h, TAG_PUB_IO, &proved.statements_root);
        t.absorb_u64_val(&h, TAG_BATCH, 1);
        t.absorb_bytes(&h, TAG_PARAMS, &params.descriptor());
        t.absorb_bytes(&h, TAG_ROOT0, &p[12..12 + ProverE80::DIGEST_BYTES]);
        t.absorb_elems(&h, TAG_ZK_OUTER_SUM, &[outer_view(vk, proved).0]);
        let lambda = t.challenge_nonzero(&h);
        let mut data_words = vec![0u64; 1 << wv];
        data_words[..words.len()].copy_from_slice(words);
        let outer_vars = 6 + rv + 1;
        let no_mask = OuterMask::new(&vec![Ext3::ZERO; zk_outer_mask_coeff_count(outer_vars)], outer_vars);
        OUTER_SCRIPT.with(|s| *s.borrow_mut() = script);
        OUTER_TRACE.with(|tr| tr.borrow_mut().clear());
        run_outer_zerocheck::<ProverE80>(
            &mut t,
            &mut Vec::new(),
            &no_mask,
            lambda,
            &host_rows(vk),
            &data_words,
            &vec![0u64; 1 << wv],
            1,
            wv,
            rv,
            rv,
            rv.min(wv - 2),
            1 << (wv - 2),
        );
        OUTER_SCRIPT.with(|s| *s.borrow_mut() = None);
        (lambda, OUTER_TRACE.with(|tr| core::mem::take(&mut *tr.borrow_mut())))
    }

    /// The one outer mask (coefficients `a0, d, c, b`) with hypercube sum `sum` whose rounds,
    /// times `lambda`, are the differences `sent - g` of `rounds`. Round `k` fixes `d_k` at the
    /// point `0` and `(c_k, b_k)` at `X_0, X_0 + 1`, where they enter as `c_k + (X_0 + 1) b_k`
    /// and `c_k + X_0 b_k`; `a0` is what the sum leaves.
    fn explain_outer(sum: Ext3, lambda: Ext3, rounds: &[OuterRound]) -> Vec<Ext3> {
        let n = rounds.len();
        let (w, w2) = (Ext3::X0, Ext3::X0_PLUS_ONE);
        let l_inv = lambda.inverse();
        let (mut d, mut c, mut b) = (vec![Ext3::ZERO; n], vec![Ext3::ZERO; n], vec![Ext3::ZERO; n]);
        let (mut p, mut acc, mut before) = (Ext3::ONE, Ext3::ZERO, Ext3::ZERO);
        for (k, round) in rounds.iter().enumerate() {
            let m: [Ext3; 3] = core::array::from_fn(|i| (round.sent[i] ^ round.g[i]) * l_inv);
            let p_inv = p.inverse();
            let rest = (p * (sum ^ before)) ^ acc;
            d[k] = m[0] * p_inv;
            let at_w = (m[1] ^ m[0] ^ (w * rest)) * p_inv;
            let at_w2 = (m[2] ^ m[0] ^ (w2 * rest)) * p_inv;
            b[k] = at_w ^ at_w2;
            c[k] = at_w ^ (w2 * b[k]);
            before ^= c[k] ^ b[k];
            let r = round.r;
            acc = (r * acc) ^ (p * (d[k] ^ (c[k] * r * r) ^ (b[k] * r * r * r)));
            p *= r;
        }
        core::iter::once(sum ^ before).chain(d).chain(c).chain(b).collect()
    }

    /// The row `w0 & w1 = w2` reads two private words; `w` and `other` are two witnesses of one
    /// statement (the public word `w2 = 0`).
    fn private_operand_witnesses() -> (Vec<u8>, [u64; 4], [u64; 4]) {
        let (vk_payload, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let w = [0x5555_5555_5555_5555u64, 0xAAAA_AAAA_AAAA_AAAA, 0, 7];
        let other = [0x0F0F_0F0F_0F0F_0F0Fu64, 0xF0F0_F0F0_F0F0_F0F0, 0, 7];
        (vk_payload, w, other)
    }

    /// The outer zero-check's rounds are part of a proof's view, so they must not follow from the
    /// data rows and the public transcript: recomputed from the proved witness, or from another
    /// witness of the statement, with no blind rows and no mask, every round differs from the
    /// one sent.
    #[test]
    fn outer_rounds_do_not_follow_from_the_data_rows() {
        let (vk_payload, w, other) = private_operand_witnesses();
        let vk = VkView::parse(&vk_payload).unwrap();
        let proved = prove_solana_slab(&vk_payload, &w, &[(2, 0)], &[0x31; 32]);
        host_verify(&vk_payload, &proved).expect("the proof verifies");
        let (_, sent, _) = outer_view(&vk, &proved);
        let same = |words: &[u64]| {
            let (_, rounds) = replay_outer(&vk, &proved, words, None);
            rounds.iter().zip(&sent).filter(|(r, s)| r.sent == **s).count()
        };
        assert_eq!(
            (same(&w), same(&other)),
            (0, 0),
            "of {} outer rounds, the proved witness's data rows alone give this many of the sent ones, and another witness of the same statement this many",
            sent.len()
        );
    }

    /// What a proof sends in the outer rounds is what any witness of the statement sends under
    /// some mask: on the proof's own challenges, each witness's zero-check rounds (with other
    /// blind rows than the prover's) differ from the sent ones by `lambda` times the rounds of
    /// one mask with the sent hypercube sum. So the rounds and the sum together are as likely
    /// under one witness as under another.
    #[test]
    fn outer_rounds_are_explained_by_a_mask_for_every_witness() {
        let (vk_payload, w, other) = private_operand_witnesses();
        let vk = VkView::parse(&vk_payload).unwrap();
        let proved = prove_solana_slab(&vk_payload, &w, &[(2, 0)], &[0x32; 32]);
        host_verify(&vk_payload, &proved).expect("the proof verifies");
        let (sum, sent, _) = outer_view(&vk, &proved);
        let mut challenges = Vec::new();
        for words in [&w, &other] {
            let (lambda, rounds) = replay_outer(&vk, &proved, words, Some(sent.clone()));
            assert_eq!(rounds.len(), sent.len());
            let coeffs = explain_outer(sum, lambda, &rounds);
            let mask = OuterMask::new(&coeffs, rounds.len());
            assert_eq!(mask.hypercube_sum(), sum);
            let mut run = OuterMaskRun::new(&mask, lambda);
            for (k, round) in rounds.iter().enumerate() {
                let m = run.message();
                assert_eq!([round.g[0] ^ m[0], round.g[1] ^ m[1], round.g[2] ^ m[2]], sent[k], "round {k}");
                run.bind(round.r);
            }
            challenges.push(rounds.iter().map(|r| r.r).collect::<Vec<_>>());
        }
        assert_eq!(challenges[0], challenges[1]);
        // The two witnesses' rounds are not the same rounds: the masks that explain them differ.
        let g = |words: &[u64]| replay_outer(&vk, &proved, words, Some(sent.clone())).1.iter().map(|r| r.g).collect::<Vec<_>>();
        assert_ne!(g(&w), g(&other));
    }

    /// The outer values a proof sends fix its mask: the one mask [`explain_outer`] finds from the
    /// prover's own rounds has the sent sum and, at the outer point, the sent evaluation; and two
    /// proofs of one witness have different masks.
    #[test]
    fn sent_outer_values_determine_the_committed_mask() {
        let (vk_payload, w, _) = private_operand_witnesses();
        let vk = VkView::parse(&vk_payload).unwrap();
        let mut masks = Vec::new();
        for entropy in [[0x33u8; 32], [0x34; 32]] {
            OUTER_TRACE.with(|tr| tr.borrow_mut().clear());
            let proved = prove_solana_slab(&vk_payload, &w, &[(2, 0)], &entropy);
            let rounds = OUTER_TRACE.with(|tr| core::mem::take(&mut *tr.borrow_mut()));
            let (sum, sent, eval) = outer_view(&vk, &proved);
            // The last attempt's rounds are the proof's.
            let rounds = &rounds[rounds.len() - sent.len()..];
            assert!(rounds.iter().zip(&sent).all(|(r, s)| r.sent == *s));
            let (lambda, _) = replay_outer(&vk, &proved, &w, None);
            let coeffs = explain_outer(sum, lambda, rounds);
            assert_eq!(coeffs.len(), zk_outer_mask_coeff_count(sent.len()));
            let r: Vec<Ext3> = rounds.iter().map(|x| x.r).collect();
            let mut at_r = Ext3::ZERO;
            zk_outer_mask_monomials_with(&r, |v, m| at_r ^= coeffs[v] * m);
            assert_eq!(at_r, eval);
            assert!(rounds.iter().all(|x| x.g != x.sent));
            masks.push(coeffs);
        }
        assert!(masks[0].iter().zip(&masks[1]).all(|(x, y)| x != y));
    }

    /// The outer mask of the rounds is the committed one: rounds, sum and evaluation of a mask
    /// whose `a0` is not the committed `a0` pass the outer step and are refused by the opening.
    #[test]
    fn an_outer_mask_other_than_the_committed_one_is_refused() {
        let (vk_payload, w, _) = private_operand_witnesses();
        for (k, e) in [Ext3([1, 0, 0]), Ext3([0x5EED, 0xC0DE, 0xF00D])].into_iter().enumerate() {
            UNCOMMITTED_OUTER_SHIFT.with(|f| f.set(Some(e)));
            let shifted = prove_solana_slab(&vk_payload, &w, &[(2, 0)], &[0x50 + k as u8; 32]);
            UNCOMMITTED_OUTER_SHIFT.with(|f| f.set(None));
            let _ = (take_trace(), take_tape());
            assert_eq!(host_verify_at(&vk_payload, &shifted), Err((STEP_BF_WFINAL, ERR_BASEFOLD_SUMCHECK)));
        }
        let honest = prove_solana_slab(&vk_payload, &w, &[(2, 0)], &[0x50; 32]);
        let _ = (take_trace(), take_tape());
        host_verify(&vk_payload, &honest).expect("the committed mask verifies");
        // A changed evaluation alone fails the outer step's own check.
        let vk = VkView::parse(&vk_payload).unwrap();
        let mut changed = honest.clone();
        let p = &changed.proof_bytes;
        let off = 12 + ProverE80::DIGEST_BYTES + u16::from_le_bytes([p[10], p[11]]) as usize;
        let eval_at = off + (1 + 3 * (6 + vk.row_vars() + 1) + 3) * crate::field::EXT3_BYTES;
        changed.proof_bytes[eval_at] ^= 1;
        assert_eq!(host_verify_at(&vk_payload, &changed), Err((STEP_OUTER, ERR_OUTER_SUMCHECK)));
        let mut changed = honest;
        changed.proof_bytes[off] ^= 1;
        assert_eq!(host_verify_at(&vk_payload, &changed), Err((STEP_OUTER, ERR_OUTER_SUMCHECK)));
    }

    #[test]
    fn s5_shout_read_vks_are_not_reported_hvzk() {
        let (plain, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        assert!(VkView::parse(&plain).unwrap().hvzk());
        let (shout, _) = encode_vk_payload(&secret_word_circuit(), &[(0, 1)], &(0..16).collect::<Vec<u64>>());
        assert!(!VkView::parse(&shout).unwrap().hvzk());
    }

    #[test]
    fn masked_proofs_of_wv8_commit_in_the_m11_code() {
        let p = BaseFoldParams::everyday80(8).unwrap();
        assert_eq!(p.code_word_vars, 11);
        let n = 6 + 8 + 1;
        assert!(zk_mask_offset(11) + zk_mask_block_slots::<Ext3>() <= (1 << 11) - (1 << p.pad_vars));
        assert!(zk_mask_coeff_count(n) <= ZK_OUTER_MASK_BASE);
    }

    fn prove_secret(secret: u64, entropy: &[u8; 32]) -> (Vec<u8>, ProvedSlab, Vec<u64>) {
        let (vk_payload, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let (a, b) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_FFFF_0000_1111u64);
        let witness = [a, b, a & b, secret];
        let _ = take_tape();
        let proved = prove_solana_slab(&vk_payload, &witness, &[(2, a & b)], entropy);
        let tape = take_tape();
        let _ = take_trace();
        host_verify(&vk_payload, &proved).expect("honest proof verifies");
        (vk_payload, proved, tape)
    }

    fn shared_words(x: &[u64], y: &[u64]) -> usize {
        x.iter().zip(y).filter(|(a, b)| a == b).count()
    }

    #[test]
    fn r1_tape_is_fresh_per_entropy_and_per_witness() {
        let (_, p1, t1) = prove_secret(0xDEAD_BEEF_0000_0005, &[0x11; 32]);
        let (_, p2, t2) = prove_secret(0xDEAD_BEEF_0000_0005, &[0x22; 32]);
        assert!(t1.len() > 4096 && t2.len() > 4096);
        assert_eq!(shared_words(&t1, &t2), 0);
        assert_eq!(p1.statements_root, p2.statements_root);
        let root0 = PROOF_HEADER_BYTES - 32..PROOF_HEADER_BYTES;
        assert_ne!(p1.proof_bytes[root0.clone()], p2.proof_bytes[root0.clone()]);

        let (_, q1, u1) = prove_secret(0xDEAD_BEEF_0000_0005, &[0x33; 32]);
        let (_, q2, u2) = prove_secret(0xDEAD_BEEF_0000_000B, &[0x33; 32]);
        assert_eq!(q1.statements_root, q2.statements_root);
        assert_eq!(shared_words(&u1, &u2), 0);

        let (_, again, t1_again) = prove_secret(0xDEAD_BEEF_0000_0005, &[0x11; 32]);
        assert_eq!(t1_again, t1);
        assert_eq!(again.proof_bytes, p1.proof_bytes);
    }

    #[test]
    fn os_entropy_is_fresh() {
        let (e1, e2) = (os_entropy().unwrap(), os_entropy().unwrap());
        assert_ne!(e1, e2);
        assert_ne!(e1, [0; 32]);
    }

    #[test]
    fn r2_unbound_mask_evaluation_is_rejected_by_the_ring_switch_binding() {
        let (vk_payload, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let (a, b) = (0x1234_5678_9ABC_DEF0u64, 0x0F0F_0F0F_F0F0_F0F0u64);
        let witness = [a, b, a & b, 7];
        for (k, e) in [Ext3([1, 0, 0]), Ext3([0x5EED, 0xC0DE, 0xF00D])].into_iter().enumerate() {
            FORGE_MASK_SUM.with(|f| f.set(Some(e)));
            let forged = prove_solana_slab(&vk_payload, &witness, &[(2, a & b)], &[0x40 + k as u8; 32]);
            FORGE_MASK_SUM.with(|f| f.set(None));
            let _ = (take_trace(), take_tape());
            assert_eq!(
                host_verify_at(&vk_payload, &forged),
                Err((STEP_BF_WFINAL, ERR_BASEFOLD_SUMCHECK)),
            );
        }
        let honest = prove_solana_slab(&vk_payload, &witness, &[(2, a & b)], &[0x40; 32]);
        let _ = (take_trace(), take_tape());
        host_verify_at(&vk_payload, &honest).expect("the same statement proves honestly");
    }

    #[test]
    fn r5_row_floor_is_what_masks_the_outer_finals() {
        use crate::wprg::MIN_ROW_VARS;
        let (vk_payload, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let vk = VkView::parse(&vk_payload).unwrap();
        assert_eq!(vk.wprg.num_and_rows, 1);
        assert_eq!(vk.row_vars(), MIN_ROW_VARS);
        let mv = vk.row_vars().min(vk.wprg.word_vars() - 2);

        let mut rng = ext_rng(0x55);
        let r: Vec<Ext3> = (0..6 + MIN_ROW_VARS).map(|_| rng.next_ext3()).collect();
        for blind_rows in 0..2 {
            assert!(!outer_finals_masked(&r[..6], &r[6..6 + blind_rows]));
        }
        assert!(outer_finals_masked(&r[..6], &r[6..6 + mv]));
        prove_secret(3, &[0x66; 32]);
    }

    /// Standard128 (`Ext5`, `48 B` digests, `223` or `255` queries, `20` PoW bits): round-trip positive,
    /// batching (`B = 2`), SLBC round-trip, downgrade rejection (`E80 -> S128`), header-flip tamper
    /// rejection, and HVZK witness-hiding tape independence!
    #[test]
    fn standard128_roundtrip_downgrade_rejection_and_hvzk_hiding() {
        let (vk_payload, vk_digest) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let (a, b) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_FFFF_0000_1111u64);
        let w_s1 = [a, b, a & b, 0xDEAD_BEEF_0000_0001];
        let w_s2 = [a, b, a & b, 0xDEAD_BEEF_0000_0002];

        // 1. Positive S128 single proof (`B = 1`).
        let _ = take_tape();
        let s128_1 = prove_solana_slab_with_tier(
            &vk_payload,
            &w_s1,
            &[(2, a & b)],
            SolanaSecurityTier::Standard128,
            &[0x91; 32],
        );
        let tape_1 = take_tape();
        // Exercise the m=16 storage strategy on this small circuit with identical entropy.
        let streamed = prove_solana_slab_batch_tier::<ProverS128>(
            VkView::parse(&vk_payload).unwrap(),
            &[&w_s1],
            &[&[(2, a & b)]],
            SolanaSecurityTier::Standard128,
            &[0x91; 32],
            vk_digest,
            0,
        ).unwrap();
        assert_eq!(streamed, s128_1);
        assert_eq!(take_tape(), tape_1);
        assert_eq!(s128_1.security_tier, TIER_STANDARD128);
        assert_eq!(s128_1.proof_bytes[5], TIER_STANDARD128);
        assert_eq!(
            verify_solana_slab_host_min_tier(&vk_payload, &s128_1, SolanaSecurityTier::Standard128),
            Ok(SolanaSecurityTier::Standard128)
        );
        // S128 proof also satisfies an Everyday80 minimum requirement.
        assert_eq!(
            verify_solana_slab_host_min_tier(&vk_payload, &s128_1, SolanaSecurityTier::Everyday80),
            Ok(SolanaSecurityTier::Standard128)
        );

        // 2. HVZK witness hiding for S128: distinct witnesses under the SAME entropy have zero
        //    shared tape words and distinct 48-byte Stage-0 roots.
        let s128_2 = prove_solana_slab_with_tier(
            &vk_payload,
            &w_s2,
            &[(2, a & b)],
            SolanaSecurityTier::Standard128,
            &[0x91; 32],
        );
        let tape_2 = take_tape();
        assert_eq!(s128_1.statements_root, s128_2.statements_root);
        assert_eq!(shared_words(&tape_1, &tape_2), 0);
        assert_ne!(&s128_1.proof_bytes[12..60], &s128_2.proof_bytes[12..60]);
        verify_solana_slab_host(&vk_payload, &s128_2).unwrap();

        // 3. Downgrade rejection: Everyday80 proof MUST be refused when Standard128 is required!
        let e80 = prove_solana_slab_with_tier(
            &vk_payload,
            &w_s1,
            &[(2, a & b)],
            SolanaSecurityTier::Everyday80,
            &[0x92; 32],
        );
        assert_eq!(e80.security_tier, TIER_EVERYDAY80);
        verify_solana_slab_host(&vk_payload, &e80).unwrap();
        assert_eq!(
            verify_solana_slab_host_min_tier(&vk_payload, &e80, SolanaSecurityTier::Standard128),
            Err(ERR_TIER_DOWNGRADE)
        );

        // 4. Forged tier header downgrade attack: relabeling an E80 proof as S128 fails verification.
        let mut spoofed = e80.clone();
        spoofed.security_tier = TIER_STANDARD128;
        assert_eq!(host_verify(&vk_payload, &spoofed), Err(ERR_TIER_DOWNGRADE));
        spoofed.proof_bytes[5] = TIER_STANDARD128;
        assert!(host_verify(&vk_payload, &spoofed).is_err());

        // 5. Receipt minimum-tier gate refuses E80 -> S128 downgrade!
        let make_receipt = |tier: u8, proof_len: u32| -> [u8; RECEIPT_BYTES] {
            let mut r = [0u8; RECEIPT_BYTES];
            r[0..8].copy_from_slice(RECEIPT_MAGIC);
            r[RECEIPT_VK_DIGEST..RECEIPT_STATEMENTS_ROOT].copy_from_slice(&vk_digest);
            r[RECEIPT_STATEMENTS_ROOT..RECEIPT_BATCH_COUNT].copy_from_slice(&e80.statements_root);
            r[RECEIPT_BATCH_COUNT..RECEIPT_TIER].copy_from_slice(&1u16.to_le_bytes());
            r[RECEIPT_TIER] = tier;
            r[RECEIPT_PROOF_LEN..RECEIPT_BYTES].copy_from_slice(&proof_len.to_le_bytes());
            r
        };
        let r_e80 = make_receipt(TIER_EVERYDAY80, e80.proof_bytes.len() as u32);
        let r_s128 = make_receipt(TIER_STANDARD128, s128_1.proof_bytes.len() as u32);
        assert_eq!(
            check_receipt_min_tier(&r_e80, &vk_digest, &e80.statements_root, 1, SolanaSecurityTier::Standard128),
            Err(ERR_TIER_DOWNGRADE)
        );
        assert_eq!(
            check_receipt_min_tier(&r_s128, &vk_digest, &s128_1.statements_root, 1, SolanaSecurityTier::Standard128),
            Ok(SolanaSecurityTier::Standard128)
        );
        assert_eq!(
            check_receipt_min_tier(&r_s128, &vk_digest, &s128_1.statements_root, 1, SolanaSecurityTier::Everyday80),
            Ok(SolanaSecurityTier::Standard128)
        );

        // 6. Batched `B = 2` Standard128 proof round-trip!
        let s128_b2 = prove_solana_slab_batch_with_tier(
            &vk_payload,
            &[&w_s1, &w_s2],
            &[&[(2, a & b)], &[(2, a & b)]],
            SolanaSecurityTier::Standard128,
            &[0x93; 32],
        );
        assert_eq!(s128_b2.batch_count, 2);
        verify_solana_slab_host_min_tier(&vk_payload, &s128_b2, SolanaSecurityTier::Standard128).unwrap();

        // 7. Single-byte tamper in S128 proof body rejected.
        let mut tampered = s128_1.clone();
        let last = tampered.proof_bytes.len() - 17;
        tampered.proof_bytes[last] ^= 0x01;
        assert!(verify_solana_slab_host(&vk_payload, &tampered).is_err());

        // 8. SLBC v2 Standard128 round-trip!
        let slbc = SlbcBuilder {
            num_words: 4,
            pub_words: vec![2],
            and_rows: vec![[SlbcLin::word(0), SlbcLin::word(1), SlbcLin::word(2)]],
            ..Default::default()
        }
        .encode();
        let slbc_s128 = prove_slbc_for_sbf_with_tier(
            &slbc,
            &[&w_s1],
            SolanaSecurityTier::Standard128,
            &[0x94; 32],
        )
        .unwrap();
        assert_eq!(slbc_s128.proved.security_tier, TIER_STANDARD128);
        verify_solana_slab_host_min_tier(
            &slbc_s128.vk_payload,
            &slbc_s128.proved,
            SolanaSecurityTier::Standard128,
        )
        .unwrap();
    }

    /// `EvmUnique80` / `EvmJohnson128` (`Ext3`, `rho = 1/16`, `97` or `108` / `66` or `74` queries, `20` PoW bits):
    /// round trip, the tier gate in both directions, relabelling across the three `Ext3` tiers
    /// (the params descriptor in the transcript differs, so every relabel fails), a body tamper,
    /// and the size order the query counts promise.
    #[test]
    fn evm_tiers_roundtrip_relabel_and_gate() {
        use crate::pcs::{TIER_EVM_JOHNSON128, TIER_EVM_UNIQUE80};
        let (vk_payload, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let (a, b) = (0x1357_9BDF_2468_ACE0u64, 0xFFFF_0000_FFFF_0000u64);
        let w = [a, b, a & b, 0x0BAD_F00D_0000_0003];
        let pubs = [(2u16, a & b)];
        let prove = |tier| prove_solana_slab_with_tier(&vk_payload, &w, &pubs, tier, &[0xA5; 32]);
        let e80 = prove(SolanaSecurityTier::Everyday80);
        let u80 = prove(SolanaSecurityTier::EvmUnique80);
        let j128 = prove(SolanaSecurityTier::EvmJohnson128);
        let j106 = prove(SolanaSecurityTier::EvmJohnson106);
        assert_eq!(j106.proof_bytes[5], crate::pcs::TIER_EVM_JOHNSON106);
        assert_eq!(
            verify_solana_slab_host_min_tier(&vk_payload, &j106, SolanaSecurityTier::EvmJohnson106),
            Ok(SolanaSecurityTier::EvmJohnson106)
        );
        assert_eq!(
            verify_solana_slab_host_min_tier(&vk_payload, &j106, SolanaSecurityTier::EvmJohnson128),
            Err(ERR_TIER_DOWNGRADE)
        );
        assert_eq!(
            verify_solana_slab_host_min_tier(&vk_payload, &j128, SolanaSecurityTier::EvmJohnson106),
            Ok(SolanaSecurityTier::EvmJohnson128)
        );
        assert_eq!((u80.security_tier, u80.proof_bytes[5]), (TIER_EVM_UNIQUE80, TIER_EVM_UNIQUE80));
        assert_eq!((j128.security_tier, j128.proof_bytes[5]), (TIER_EVM_JOHNSON128, TIER_EVM_JOHNSON128));
        for (p, t) in [(&u80, SolanaSecurityTier::EvmUnique80), (&j128, SolanaSecurityTier::EvmJohnson128)] {
            assert_eq!(verify_solana_slab_host_min_tier(&vk_payload, p, t), Ok(t));
            for other in [SolanaSecurityTier::Everyday80, SolanaSecurityTier::Standard128] {
                assert_eq!(verify_solana_slab_host_min_tier(&vk_payload, p, other), Err(ERR_TIER_DOWNGRADE));
            }
        }
        assert_eq!(
            verify_solana_slab_host_min_tier(&vk_payload, &e80, SolanaSecurityTier::EvmJohnson128),
            Err(ERR_TIER_DOWNGRADE)
        );

        // Relabel each proof as each other `Ext3` tier (stage tier and header byte together).
        for src in [&e80, &u80, &j128, &j106] {
            for tag in [TIER_EVERYDAY80, TIER_EVM_UNIQUE80, TIER_EVM_JOHNSON128, crate::pcs::TIER_EVM_JOHNSON106] {
                if tag == src.security_tier {
                    continue;
                }
                let mut relabelled = src.clone();
                relabelled.security_tier = tag;
                relabelled.proof_bytes[5] = tag;
                assert!(host_verify(&vk_payload, &relabelled).is_err(), "{} as {tag}", src.security_tier);
            }
        }

        // One flipped bit in the last opening.
        for p in [&u80, &j128, &j106] {
            let mut t = p.clone();
            let at = t.proof_bytes.len() - 9;
            t.proof_bytes[at] ^= 0x01;
            assert!(host_verify(&vk_payload, &t).is_err());
        }
        assert!(j128.proof_bytes.len() < u80.proof_bytes.len());
        assert!(j128.proof_bytes.len() < e80.proof_bytes.len());
        assert!(j106.proof_bytes.len() < j128.proof_bytes.len());
    }

    /// `word_vars = 14` (`m = 16`, `d0 = 20` at `rho = 1/16`): the final code has `2^7` points,
    /// twice what the `Everyday80` final check ever held, and the Stage-0 tree `2^19` leaves.
    #[test]
    fn evm_tiers_at_m16_verify_the_128_point_final_code() {
        let mut b = LeanWprgBuilder::new(2);
        let w2 = b.alloc_word();
        b.num_words = 12_000;
        b.push_row(0, vec![(0, LeanShiftOp::Id)], 0, vec![(1, LeanShiftOp::Id)], 0, vec![(w2, LeanShiftOp::Id)]);
        let (vk_payload, _) = encode_vk_payload(&b.encode(), &[], &[]);
        assert_eq!(VkView::parse(&vk_payload).unwrap().wprg.word_vars(), 14);
        let mut w = vec![0u64; 12_000];
        for (i, x) in w.iter_mut().enumerate() {
            *x = (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
        w[2] = w[0] & w[1];
        for tier in [
            SolanaSecurityTier::EvmUnique80,
            SolanaSecurityTier::EvmJohnson128,
            SolanaSecurityTier::EvmJohnson106,
        ] {
            let p = BaseFoldParams::for_tier(tier, 14).unwrap();
            assert_eq!((p.d0(), p.d_final()), (20, 7));
            let proved = prove_solana_slab_with_tier(&vk_payload, &w, &[(2, w[2])], tier, &[0xC3; 32]);
            assert_eq!(verify_solana_slab_host_min_tier(&vk_payload, &proved, tier), Ok(tier));
            let mut t = proved.clone();
            let at = t.proof_bytes.len() - 1;
            t.proof_bytes[at] ^= 0x80;
            assert!(host_verify(&vk_payload, &t).is_err());
        }
    }
}

//! 1-Round Interleaved Hiding Circle-BaseFold over `C(F_{p_256})`.
//!
//! * **Single Merkle tree (no Round-1 commitment):** Each leaf `i` of the Octopus-deduplicated
//!   TurboSHAKE256 Merkle tree interleaves:
//!   1. the `2^fold0` contiguous base-field symbols of `f_0` on its folding fiber (`256 B` at `fold0 = 3`),
//!   2. the single scalar symbol `R[i]` of the independent folded mask polynomial (`32 B` for
//!      `Everyday80`, `64 B` for `Standard128`), and
//!   3. a per-leaf random salt (`16 B` for `Everyday80`, `32 B` for `Standard128`).
//! * **Two security profiles (default: `Everyday80`):**
//!   - [`CircleP256Profile::Everyday80`]: `>= 80`-bit QROM (`[CDHZ25]` at `t = 2^40`) and
//!     `>= 128`-bit classical ROM, `32 B` TurboSHAKE256 digests, base-field `Fp256` challenges,
//!     refereed `[BCIKS20]` Thm 1.5 Johnson bound (`m = 8`, `rho = 1/32`, `grind = 20`, `q = 73`).
//!   - [`CircleP256Profile::Standard128`]: `>= 128`-bit QROM (`[CDHZ25]` at `t = 2^64`), `50 B`
//!     TurboSHAKE256 digests, `Fp256Ext2` (`|E| ≈ 2^512`) challenges, refereed `[BCIKS20]` Thm 1.5
//!     Johnson bound (`m = 12`, `rho = 1/32`, `grind = 22`, `q = 104`, MCA `<= 2^-446.6`).
//!   - The QROM figures credit half the grinding bits (Grover), the classical ones all of them, the
//!     rule the binary openings use (`lean/Dsig/ConcreteSecurity/BinZkPlan.lean`). They are this
//!     opening's own soundness: P-256 ECDSA itself is classical, and a quantum adversary recovers
//!     the signing key, so the QROM figure adds no post-quantum security to what the signature
//!     vouches for.
//! * **Unconditional statistical hiding:** The lowest [`CircleBaseFoldParams::pad_slots`]
//!   (`queries * 2^fold0 + 32`, rounded up to even) coefficients of `f_0` are uniform pads in the
//!   Riemann–Roch MDS subspace (isomorphic to RS by HLP24 Thm 2), masking every opened base symbol
//!   plus the `fold0` sumcheck rounds; the independent degree-`2^(log_deg - fold0)` polynomial `R`
//!   masks the revealed folded polynomial `g = Fold_r(f_0) + beta * R`.

use std::collections::BTreeSet;

use dsig_field::keccak::pow::{grind_pow, pow_ok};
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, RATE, State, keccak_p12_batch, turboshake256};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::Transcript;

use crate::domain::{FoldDomain, fold_scalar_in_place};
use crate::field::{PrimeField, Scalar};

/// Pad slots of the unit tests' fixed toy layouts (`quad_gkr`, `mac_link` tests). Deployed layouts
/// reserve [`CircleBaseFoldParams::pad_slots`], which grows with the query count.
pub const PAD_SLOTS: usize = 832;

const LEAF_PREFIX: u8 = 0x00;
const NODE_PREFIX: u8 = 0x01;
const WIRE_MAGIC: &[u8; 4] = b"CBF1";

/// Security profile for native `Circle-P256`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CircleP256Profile {
    /// Default shipping profile: `>= 80`-bit QROM (`t = 2^40`) & `>= 128`-bit classical ROM,
    /// `Fp256` scalars (`32 B`), `256-bit` (`32 B`) TurboSHAKE256 Merkle (`~60 KiB` proof).
    #[default]
    Everyday80,
    /// Reference `128-bit` QROM (`[CDHZ25]` at `t = 2^64`), `Fp256Ext2` scalars (`64 B`),
    /// `400-bit` (`50 B`) TurboSHAKE256 Merkle (`~113 KiB` proof).
    Standard128,
}

impl CircleP256Profile {
    pub const fn tag(self) -> u8 {
        match self {
            Self::Everyday80 => 0,
            Self::Standard128 => 1,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Everyday80),
            1 => Some(Self::Standard128),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Everyday80 => "everyday-80",
            Self::Standard128 => "standard-128",
        }
    }
}

/// Pinned Circle-BaseFold parameters mirrored verbatim in `lean/Dsig/Crypto/CircleP256.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CircleBaseFoldParams {
    pub profile: CircleP256Profile,
    pub log_deg: usize,
    pub log_inv_rate: usize,
    pub fold0: usize,
    pub queries: usize,
    pub grind_bits: u32,
    pub digest_bytes: usize,
    pub salt_bytes: usize,
    pub list_m: usize,
}

impl CircleBaseFoldParams {
    /// Pinned production parameters for standalone (`log_deg = 12`) or linked (`log_deg = 12` for
    /// `Everyday80`, `log_deg = 13` at rate `1/256` with 16-point fibers for `Standard128`) proofs.
    pub const fn for_profile(profile: CircleP256Profile, log_deg: usize) -> Self {
        match profile {
            CircleP256Profile::Everyday80 => Self {
                profile,
                log_deg,
                log_inv_rate: 5, // rho = 1/32
                fold0: 3,        // 8-point base fibers
                queries: 73,     // RBR 194.5 bits (MCA-capped; 186.1 with grind/2): 97.8b QROM@2^40, 133.2b classical@2^60
                grind_bits: 20,
                digest_bytes: 32,
                salt_bytes: 16,
                list_m: 8,       // [BCIKS20] Thm 1.5 MCA <= 2^-194.5
            },
            CircleP256Profile::Standard128 => {
                if log_deg >= 13 {
                    Self {
                        profile,
                        log_deg,
                        log_inv_rate: 8, // rho = 1/256
                        fold0: 4,        // 16-point fibers, 512 final_g coeffs
                        queries: 64,     // 64 * 3.970 + 22/2 = 265.1 RBR bits: 128.8b QROM@2^64 (63 misses)
                        grind_bits: 22,
                        digest_bytes: 50,
                        salt_bytes: 32,
                        list_m: 24,      // [BCIKS20] Thm 1.5 MCA <= 2^-427
                    }
                } else {
                    Self {
                        profile,
                        log_deg,
                        log_inv_rate: 5, // rho = 1/32
                        fold0: 3,        // 8-point base fibers
                        queries: 104,    // 104 * 2.441 + 22/2 = 264.9 RBR bits: 128.5b QROM@2^64 (103 misses)
                        grind_bits: 22,
                        digest_bytes: 50,
                        salt_bytes: 32,
                        list_m: 12,      // [BCIKS20] Thm 1.5 MCA <= 2^-447
                    }
                }
            }
        }
    }

    /// Even Riemann–Roch MDS pad dimension `>= queries * 2^fold0 + 32` reserved in `f_0[0..pad_slots]`.
    pub const fn pad_slots(self) -> usize {
        let min_pads = self.queries * self.fiber_len() + 32;
        if min_pads % 2 == 0 { min_pads } else { min_pads + 1 }
    }

    pub const fn log_domain(self) -> usize {
        self.log_deg + self.log_inv_rate
    }

    pub const fn num_leaves(self) -> usize {
        1usize << (self.log_domain() - self.fold0)
    }

    pub const fn fiber_len(self) -> usize {
        1usize << self.fold0
    }

    pub const fn folded_deg(self) -> usize {
        1usize << (self.log_deg - self.fold0)
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-circle-basefold/v1".to_vec();
        out.push(self.profile.tag());
        for x in [
            self.log_deg,
            self.log_inv_rate,
            self.fold0,
            self.queries,
            self.grind_bits as usize,
            self.digest_bytes,
            self.salt_bytes,
            self.list_m,
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out
    }

    /// Sanity-check structural invariants (and verify `PAD_SLOTS` covers all opened symbols).
    pub fn validate(&self) -> Result<(), BaseFoldError> {
        if self.log_deg < 11
            || self.log_deg > 18
            || !(3..=8).contains(&self.log_inv_rate)
            || self.log_domain() > 24
            || !(2..=4).contains(&self.fold0)
            || self.log_deg <= self.fold0
            || self.queries == 0
            || self.pad_slots() >= (1usize << self.log_deg)
            || !(self.digest_bytes == 32 || self.digest_bytes == 50)
            || !(16..=64).contains(&self.salt_bytes)
            || self.grind_bits > 28
        {
            return Err(BaseFoldError::Params);
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BaseFoldError {
    Params,
    Shape,
    Sumcheck,
    ClaimCheck,
    ProofOfWork,
    Merkle,
    FoldConsistency,
    Wire,
}

// ------------------------------------------------------------------------------------------------
// Variable-digest (32 B / 50 B) TurboSHAKE256 Octopus-deduplicated Merkle tree
// ------------------------------------------------------------------------------------------------

#[cfg(test)]
#[inline]
fn hash_bytes(digest_bytes: usize, input: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; digest_bytes];
    turboshake256(input, DOMAIN_IDEAL_ORACLE, &mut out);
    out
}

/// Byte length of an interleaved leaf message `LEAF_PREFIX || fiber || R(idx) || salt`.
const fn leaf_message_len<S: Scalar>(fiber_len: usize, salt_bytes: usize) -> usize {
    1 + fiber_len * <S::Base as PrimeField>::BYTES + S::BYTES + salt_bytes
}

/// Write the interleaved leaf message `LEAF_PREFIX || fiber || R(idx) || salt` into `buf`
/// (exactly [`leaf_message_len`] bytes).
fn write_leaf_message<S: Scalar>(fiber: &[S::Base], r_val: S, salt: &[u8], buf: &mut [u8]) {
    let fb = <S::Base as PrimeField>::BYTES;
    let (prefix, rest) = buf.split_first_mut().expect("non-empty leaf message");
    *prefix = LEAF_PREFIX;
    let (fib_bytes, rest) = rest.split_at_mut(fiber.len() * fb);
    for (dst, f) in fib_bytes.chunks_exact_mut(fb).zip(fiber) {
        f.write_le(dst);
    }
    let (r_bytes, salt_dst) = rest.split_at_mut(S::BYTES);
    let mut slots = [<S::Base as PrimeField>::ZERO; 2];
    r_val.write_base_slots(&mut slots[..S::BASE_SLOTS]);
    for (dst, f) in r_bytes.chunks_exact_mut(fb).zip(&slots) {
        f.write_le(dst);
    }
    salt_dst.copy_from_slice(salt);
}

/// XOR `bytes` (`<= RATE`) into the rate part of `st` starting at byte 0.
#[inline(always)]
fn xor_into_state(st: &mut State, bytes: &[u8]) {
    let mut lanes = bytes.chunks_exact(8);
    for (lane, chunk) in st.iter_mut().zip(&mut lanes) {
        *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
    }
    let tail_lane = bytes.len() / 8;
    for (i, &b) in lanes.remainder().iter().enumerate() {
        st[tail_lane] ^= (b as u64) << (8 * i);
    }
}

/// Keccak lanes absorbed in lockstep by [`hash_lockstep`] (two AVX2 4-way or one AVX-512 8-way
/// permutation per rate block).
const HASH_LANES: usize = 8;

/// `TurboSHAKE256(msg_k, DOMAIN_IDEAL_ORACLE, d)` for the `msgs.len() / msg_len <= HASH_LANES`
/// equal-length messages packed in `msgs`, written to `out[k * d..(k + 1) * d]`. Byte-identical
/// to `turboshake256` on each message; every rate block costs one multi-way permutation.
fn hash_lockstep(d: usize, msg_len: usize, msgs: &[u8], out: &mut [u8]) {
    let count = msgs.len() / msg_len;
    debug_assert!(count <= HASH_LANES && out.len() == count * d && d <= RATE);
    if count == 0 {
        return;
    }
    if count == 1 {
        turboshake256(&msgs[..msg_len], DOMAIN_IDEAL_ORACLE, out);
        return;
    }
    let mut lanes = [[0u64; 25]; HASH_LANES];
    let states = &mut lanes[..count];
    let full_blocks = msg_len / RATE;
    for blk in 0..full_blocks {
        for (k, st) in states.iter_mut().enumerate() {
            let at = k * msg_len + blk * RATE;
            xor_into_state(st, &msgs[at..at + RATE]);
        }
        keccak_p12_batch(states);
    }
    let tail = msg_len - full_blocks * RATE;
    for (k, st) in states.iter_mut().enumerate() {
        xor_into_state(st, &msgs[k * msg_len + full_blocks * RATE..(k + 1) * msg_len]);
        st[tail / 8] ^= (DOMAIN_IDEAL_ORACLE as u64) << (8 * (tail % 8));
        st[RATE / 8 - 1] ^= 0x80 << 56;
    }
    keccak_p12_batch(states);
    for (st, o) in states.iter().zip(out.chunks_exact_mut(d)) {
        let mut chunks = o.chunks_exact_mut(8);
        for (i, chunk) in (&mut chunks).enumerate() {
            chunk.copy_from_slice(&st[i].to_le_bytes());
        }
        let rem = chunks.into_remainder();
        if !rem.is_empty() {
            let tail_bytes = st[d / 8].to_le_bytes();
            rem.copy_from_slice(&tail_bytes[..rem.len()]);
        }
    }
}

/// Sequential lockstep batch hashing over a pre-packed message slice.
fn hash_batch_packed(d: usize, msg_len: usize, msgs: &[u8], out: &mut [u8]) {
    let total = out.len() / d;
    debug_assert_eq!(msgs.len(), total * msg_len);
    for (m_chunk, o_chunk) in msgs.chunks(HASH_LANES * msg_len).zip(out.chunks_mut(HASH_LANES * d)) {
        hash_lockstep(d, msg_len, m_chunk, o_chunk);
    }
}

/// Sequential lockstep hashing into `out` using a caller-supplied scratch buffer `msgs`.
fn hash_many_seq(
    d: usize,
    msg_len: usize,
    out: &mut [u8],
    msgs: &mut [u8],
    fill: impl Fn(usize, &mut [u8]),
) {
    for (g, outs) in out.chunks_mut(HASH_LANES * d).enumerate() {
        let count = outs.len() / d;
        for (k, buf) in msgs.chunks_exact_mut(msg_len).take(count).enumerate() {
            fill(g * HASH_LANES + k, buf);
        }
        hash_lockstep(d, msg_len, &msgs[..count * msg_len], outs);
    }
}

/// Hash the `out.len() / d` equal-length messages written by `fill(i, buf)` into
/// `out[i * d..(i + 1) * d]`.
#[cfg(test)]
fn hash_many(d: usize, msg_len: usize, out: &mut [u8], fill: impl Fn(usize, &mut [u8]) + Sync) {
    par::for_each_aligned_chunk_mut(out, HASH_LANES * d, 8, |off, part| {
        let mut msgs = vec![0u8; HASH_LANES * msg_len];
        let first = off / d;
        for (g, outs) in part.chunks_mut(HASH_LANES * d).enumerate() {
            let count = outs.len() / d;
            for (k, buf) in msgs.chunks_exact_mut(msg_len).take(count).enumerate() {
                fill(first + g * HASH_LANES + k, buf);
            }
            hash_lockstep(d, msg_len, &msgs[..count * msg_len], outs);
        }
    });
}

/// Complete binary Merkle tree stored as L1-cache-resident subtrees (`subtrees[s]` in 1-indexed
/// heap layout) plus a tiny `top_nodes` heap over subtree roots — built in ONE parallel dispatch
/// instead of `log2(N)` separate thread-pool barriers.
#[derive(Clone)]
struct VarMerkleTree {
    digest_bytes: usize,
    num_leaves: usize,
    num_subtrees: usize,
    top_depth: usize,
    subtrees: Vec<Vec<u8>>,
    top_nodes: Vec<u8>,
}

impl VarMerkleTree {
    /// Build the tree over `num_leaves` leaves whose `leaf_len`-byte messages are written by
    /// `fill_leaf(i, buf)`; leaves and internal levels hash in 8-way SIMD lockstep batches.
    fn build(
        digest_bytes: usize,
        num_leaves: usize,
        leaf_len: usize,
        fill_leaf: impl Fn(usize, &mut [u8]) + Sync,
    ) -> Self {
        let (n, d) = (num_leaves, digest_bytes);
        assert!(n.is_power_of_two() && n >= 2);
        let node_msg_len = 1 + 2 * d;

        let sub_leaves = if n >= 512 { 256 } else { n };
        let num_subtrees = n / sub_leaves;
        let top_depth = num_subtrees.trailing_zeros() as usize;

        let build_subtree = |s: usize| -> Vec<u8> {
            let mut local = vec![0u8; 2 * sub_leaves * d];
            let mut msgs = vec![0u8; HASH_LANES * leaf_len.max(node_msg_len)];
            let base_leaf = s * sub_leaves;
            hash_many_seq(d, leaf_len, &mut local[sub_leaves * d..], &mut msgs[..HASH_LANES * leaf_len], |i, buf| {
                fill_leaf(base_leaf + i, buf);
            });
            let mut level_size = sub_leaves / 2;
            while level_size >= 1 {
                let (upper, lower) = local.split_at_mut(2 * level_size * d);
                let children = &lower[..2 * level_size * d];
                hash_many_seq(
                    d,
                    node_msg_len,
                    &mut upper[level_size * d..],
                    &mut msgs[..HASH_LANES * node_msg_len],
                    |j, buf| {
                        buf[0] = NODE_PREFIX;
                        buf[1..].copy_from_slice(&children[2 * j * d..(2 * j + 2) * d]);
                    },
                );
                level_size /= 2;
            }
            local
        };

        let subtrees: Vec<Vec<u8>> = if num_subtrees >= 2 {
            par::map_range(num_subtrees, 1, build_subtree)
        } else {
            vec![build_subtree(0)]
        };

        let top_nodes = if num_subtrees >= 2 {
            let mut top = vec![0u8; 2 * num_subtrees * d];
            for (s, st) in subtrees.iter().enumerate() {
                top[(num_subtrees + s) * d..(num_subtrees + s + 1) * d].copy_from_slice(&st[d..2 * d]);
            }
            let mut msgs = vec![0u8; HASH_LANES * node_msg_len];
            let mut level_size = num_subtrees / 2;
            while level_size >= 1 {
                let (upper, lower) = top.split_at_mut(2 * level_size * d);
                let children = &lower[..2 * level_size * d];
                hash_many_seq(
                    d,
                    node_msg_len,
                    &mut upper[level_size * d..],
                    &mut msgs,
                    |j, buf| {
                        buf[0] = NODE_PREFIX;
                        buf[1..].copy_from_slice(&children[2 * j * d..(2 * j + 2) * d]);
                    },
                );
                level_size /= 2;
            }
            top
        } else {
            Vec::new()
        };

        Self { digest_bytes: d, num_leaves: n, num_subtrees, top_depth, subtrees, top_nodes }
    }

    #[inline]
    fn node_slice(&self, node: usize) -> &[u8] {
        let d = self.digest_bytes;
        if self.num_subtrees == 1 {
            return &self.subtrees[0][node * d..(node + 1) * d];
        }
        if node < 2 * self.num_subtrees {
            return &self.top_nodes[node * d..(node + 1) * d];
        }
        let bits = (usize::BITS as usize) - (node.leading_zeros() as usize);
        let local_depth = bits - 1 - self.top_depth;
        let pos_in_level = node - (1usize << (bits - 1));
        let s = pos_in_level >> local_depth;
        let local_node = (1usize << local_depth) | (pos_in_level & ((1usize << local_depth) - 1));
        &self.subtrees[s][local_node * d..(local_node + 1) * d]
    }

    fn root(&self) -> Vec<u8> {
        self.node_slice(1).to_vec()
    }

    /// Octopus-deduplicated multi-proof sibling digests for sorted unique leaf indices.
    fn open_octopus(&self, sorted_unique_indices: &[usize]) -> Vec<u8> {
        let depth = self.num_leaves.trailing_zeros() as usize;
        let mut cur: Vec<usize> = sorted_unique_indices.iter().map(|&i| self.num_leaves + i).collect();
        let mut out = Vec::new();
        for _ in 0..depth {
            let mut next = Vec::with_capacity(cur.len());
            let mut k = 0;
            while k < cur.len() {
                let node = cur[k];
                let sib = node ^ 1;
                if k + 1 < cur.len() && cur[k + 1] == sib {
                    next.push(node >> 1);
                    k += 2;
                } else {
                    out.extend_from_slice(self.node_slice(sib));
                    next.push(node >> 1);
                    k += 1;
                }
            }
            cur = next;
        }
        out
    }

    /// Reconstruct Merkle root from sorted unique leaf indices, packed flat `leaf_digests`
    /// (`count * digest_bytes`), and Octopus siblings using 8-way SIMD lockstep hashing per level.
    fn verify_octopus(
        digest_bytes: usize,
        num_leaves: usize,
        sorted_unique_indices: &[usize],
        leaf_digests_flat: &[u8],
        siblings_flat: &[u8],
        expected_root: &[u8],
    ) -> bool {
        let d = digest_bytes;
        let count = sorted_unique_indices.len();
        if count == 0
            || leaf_digests_flat.len() != count * d
            || expected_root.len() != d
            || !siblings_flat.len().is_multiple_of(d)
        {
            return false;
        }
        let depth = num_leaves.trailing_zeros() as usize;
        let node_msg_len = 1 + 2 * d;

        let mut cur_ids: Vec<usize> = sorted_unique_indices.iter().map(|&i| num_leaves + i).collect();
        let mut cur_hashes: Vec<u8> = leaf_digests_flat.to_vec();
        let mut next_ids: Vec<usize> = Vec::with_capacity(count);
        let mut next_hashes: Vec<u8> = vec![0u8; count * d];
        let mut msg_buf: Vec<u8> = Vec::with_capacity(count * node_msg_len);

        let mut sib_pos = 0usize;
        for _ in 0..depth {
            next_ids.clear();
            msg_buf.clear();
            let mut k = 0;
            while k < cur_ids.len() {
                let node = cur_ids[k];
                let h = &cur_hashes[k * d..(k + 1) * d];
                let sib = node ^ 1;
                let (l, r) = if k + 1 < cur_ids.len() && cur_ids[k + 1] == sib {
                    let h_sib = &cur_hashes[(k + 1) * d..(k + 2) * d];
                    k += 2;
                    if node < sib { (h, h_sib) } else { (h_sib, h) }
                } else {
                    if sib_pos + d > siblings_flat.len() {
                        return false;
                    }
                    let h_sib = &siblings_flat[sib_pos..sib_pos + d];
                    sib_pos += d;
                    k += 1;
                    if node < sib { (h, h_sib) } else { (h_sib, h) }
                };
                msg_buf.push(NODE_PREFIX);
                msg_buf.extend_from_slice(l);
                msg_buf.extend_from_slice(r);
                next_ids.push(node >> 1);
            }
            let out_len = next_ids.len() * d;
            next_hashes.resize(out_len, 0);
            hash_batch_packed(d, node_msg_len, &msg_buf, &mut next_hashes);
            core::mem::swap(&mut cur_ids, &mut next_ids);
            core::mem::swap(&mut cur_hashes, &mut next_hashes);
        }
        sib_pos == siblings_flat.len() && cur_ids.len() == 1 && cur_ids[0] == 1 && cur_hashes == expected_root
    }
}

// ------------------------------------------------------------------------------------------------
// PoW grinding (`dsig_field::keccak::pow`)
// ------------------------------------------------------------------------------------------------

/// The PoW seed: four transcript words, the 32 little-endian bytes ahead of the nonce.
fn squeeze_pow_seed(t: &mut Transcript) -> [u64; 4] {
    [t.next_u64(), t.next_u64(), t.next_u64(), t.next_u64()]
}

/// Sample `count` sorted unique leaf indices in `0..num_leaves` from `t`.
fn sample_query_indices(t: &mut Transcript, num_leaves: usize, count: usize) -> Vec<usize> {
    let bits = num_leaves.trailing_zeros() as usize;
    let mut set = BTreeSet::new();
    while set.len() < count {
        set.insert(t.challenge_index(bits));
    }
    set.into_iter().collect()
}

// ------------------------------------------------------------------------------------------------
// Circle-BaseFold Commitment, Prover State, Proof & Codec
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircleCommitment {
    pub root: Vec<u8>,
}

pub struct CircleProverState<S: Scalar> {
    pub params: CircleBaseFoldParams,
    pub domain: &'static FoldDomain<S::Base>,
    pub coeffs: Vec<S::Base>,
    pub code0: Vec<S::Base>,
    pub mask_r: Vec<S>,
    pub code_r: Vec<S>,
    salts: Vec<u8>,
    tree: VarMerkleTree,
}

impl<S: Scalar> CircleProverState<S> {
    pub fn commitment(&self) -> CircleCommitment {
        CircleCommitment { root: self.tree.root() }
    }
}

/// 1-Round Interleaved Hiding Circle-BaseFold opening proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircleBaseFoldProof<S: Scalar> {
    /// `fold0` degree-2 sumcheck round polynomials `(p(0), p(2))` (`p(1) = claim - p(0)`).
    pub fold_sumcheck: Vec<[S; 2]>,
    /// Claimed inner product `<R, W_folded>`.
    pub mask_claim: S,
    /// Clear coefficients of the masked folded polynomial `g = Fold_r(f_0) + beta * R`.
    pub final_g: Vec<S>,
    /// PoW grinding nonce.
    pub pow_nonce: u64,
    /// Opened base-field fibers (`queries * 2^fold0` `Fp256` elements).
    pub opened_fibers: Vec<S::Base>,
    /// Opened folded mask symbols `R[idx]` (`queries` elements of `S`).
    pub opened_r: Vec<S>,
    /// Opened per-leaf salts (`queries * salt_bytes` bytes).
    pub opened_salts: Vec<u8>,
    /// Octopus-deduplicated Merkle sibling digests (packed flat).
    pub merkle_siblings: Vec<u8>,
}

impl<S: Scalar> CircleBaseFoldProof<S> {
    pub fn to_bytes(&self, params: &CircleBaseFoldParams) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len(params));
        out.extend_from_slice(WIRE_MAGIC);
        out.push(params.profile.tag());
        out.push(params.log_deg as u8);
        out.push(params.log_inv_rate as u8);
        out.push(params.fold0 as u8);
        for pair in &self.fold_sumcheck {
            pair[0].append_bytes(&mut out);
            pair[1].append_bytes(&mut out);
        }
        self.mask_claim.append_bytes(&mut out);
        for g in &self.final_g {
            g.append_bytes(&mut out);
        }
        out.extend_from_slice(&self.pow_nonce.to_le_bytes());
        for f in &self.opened_fibers {
            let at = out.len();
            out.resize(at + <S::Base as PrimeField>::BYTES, 0);
            f.write_le(&mut out[at..]);
        }
        for r in &self.opened_r {
            r.append_bytes(&mut out);
        }
        out.extend_from_slice(&self.opened_salts);
        out.extend_from_slice(&(self.merkle_siblings.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.merkle_siblings);
        out
    }

    pub fn from_bytes(bytes: &[u8], expected: &CircleBaseFoldParams) -> Option<Self> {
        expected.validate().ok()?;
        if bytes.len() < 8 || &bytes[0..4] != WIRE_MAGIC {
            return None;
        }
        if bytes[4] != expected.profile.tag()
            || bytes[5] as usize != expected.log_deg
            || bytes[6] as usize != expected.log_inv_rate
            || bytes[7] as usize != expected.fold0
        {
            return None;
        }
        let mut rest = &bytes[8..];
        let mut fold_sumcheck = Vec::with_capacity(expected.fold0);
        for _ in 0..expected.fold0 {
            let p0 = S::read_bytes(&mut rest)?;
            let p2 = S::read_bytes(&mut rest)?;
            fold_sumcheck.push([p0, p2]);
        }
        let mask_claim = S::read_bytes(&mut rest)?;
        let g_len = expected.folded_deg();
        let mut final_g = Vec::with_capacity(g_len);
        for _ in 0..g_len {
            final_g.push(S::read_bytes(&mut rest)?);
        }
        if rest.len() < 8 {
            return None;
        }
        let pow_nonce = u64::from_le_bytes(rest[..8].try_into().ok()?);
        rest = &rest[8..];

        let fib_count = expected.queries * expected.fiber_len();
        let fb = <S::Base as PrimeField>::BYTES;
        if rest.len() < fib_count * fb {
            return None;
        }
        let mut opened_fibers = Vec::with_capacity(fib_count);
        for _ in 0..fib_count {
            opened_fibers.push(<S::Base as PrimeField>::read_le(&rest[..fb])?);
            rest = &rest[fb..];
        }
        let mut opened_r = Vec::with_capacity(expected.queries);
        for _ in 0..expected.queries {
            opened_r.push(S::read_bytes(&mut rest)?);
        }
        let salt_total = expected.queries * expected.salt_bytes;
        if rest.len() < salt_total + 4 {
            return None;
        }
        let opened_salts = rest[..salt_total].to_vec();
        rest = &rest[salt_total..];

        let sib_len = u32::from_le_bytes(rest[..4].try_into().ok()?) as usize;
        rest = &rest[4..];
        if rest.len() != sib_len || !sib_len.is_multiple_of(expected.digest_bytes) {
            return None;
        }
        let merkle_siblings = rest.to_vec();

        Some(Self {
            fold_sumcheck,
            mask_claim,
            final_g,
            pow_nonce,
            opened_fibers,
            opened_r,
            opened_salts,
            merkle_siblings,
        })
    }

    pub fn byte_len(&self, params: &CircleBaseFoldParams) -> usize {
        8 + self.fold_sumcheck.len() * 2 * S::BYTES
            + S::BYTES
            + self.final_g.len() * S::BYTES
            + 8
            + self.opened_fibers.len() * <S::Base as PrimeField>::BYTES
            + self.opened_r.len() * S::BYTES
            + self.opened_salts.len()
            + 4
            + self.merkle_siblings.len()
            + params.digest_bytes * 0 // root accounted in commitment
    }
}

/// Commit a `2^log_deg`-element `Fp256` coefficient vector (whose low `PAD_SLOTS` entries are
/// uniform random `Fp256` pads) together with a fresh folded mask polynomial `R` into ONE
/// interleaved Octopus-deduplicated Merkle tree.
pub fn commit<S: Scalar>(
    params: &CircleBaseFoldParams,
    coeffs: Vec<S::Base>,
    rng: &mut XofRng,
) -> Result<(CircleCommitment, CircleProverState<S>), BaseFoldError> {
    params.validate()?;
    let deg = 1usize << params.log_deg;
    if coeffs.len() != deg {
        return Err(BaseFoldError::Shape);
    }
    let domain = <S::Base as PrimeField>::domain(params.log_domain());
    let code0 = domain.fft_base(&coeffs);

    let r_deg = params.folded_deg();
    let mask_r: Vec<S> = (0..r_deg).map(|_| S::sample_rng(rng)).collect();
    let code_r = domain.fft_folded_scalar(&mask_r, params.fold0);

    let num_leaves = params.num_leaves();
    debug_assert_eq!(code_r.len(), num_leaves);
    let mut salts = vec![0u8; num_leaves * params.salt_bytes];
    {
        let mut chunks = salts.chunks_exact_mut(8);
        for chunk in &mut chunks {
            chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
        }
        let rem = chunks.into_remainder();
        if !rem.is_empty() {
            rem.copy_from_slice(&rng.next_u64().to_le_bytes()[..rem.len()]);
        }
    }
    let fiber_len = params.fiber_len();
    let d = params.digest_bytes;
    let s_bytes = params.salt_bytes;

    let tree = VarMerkleTree::build(d, num_leaves, leaf_message_len::<S>(fiber_len, s_bytes), |i, buf| {
        write_leaf_message(
            &code0[i * fiber_len..(i + 1) * fiber_len],
            code_r[i],
            &salts[i * s_bytes..(i + 1) * s_bytes],
            buf,
        );
    });
    let commitment = CircleCommitment { root: tree.root() };
    let state = CircleProverState {
        params: *params,
        domain,
        coeffs,
        code0,
        mask_r,
        code_r,
        salts,
        tree,
    };
    Ok((commitment, state))
}

/// Evaluate univariate degree-2 polynomial given `p(0), p(1), p(2)` at point `r`:
/// `p(r) = p0*(1-r)(2-r)/2 + p1*r*(2-r) + p2*r*(r-1)/2`.
#[inline]
fn eval_deg2<S: Scalar>(p0: S, p1: S, p2: S, r: S) -> S {
    let one = S::ONE;
    let two = one + one;
    let inv2 = S::from_base(<S::Base as PrimeField>::INV2);
    let l0 = (one - r) * (two - r) * inv2;
    let l1 = r * (two - r);
    let l2 = r * (r - one) * inv2;
    p0 * l0 + p1 * l1 + p2 * l2
}

/// Open a single linear query `<coeffs, weights> = claim` against a committed Circle-BaseFold
/// state (1 round: `fold0` lockstep sumcheck + folding steps, clear masked folded poly `g`,
/// PoW grinding, and Octopus Merkle fiber openings).
pub fn open<S: Scalar>(
    state: &CircleProverState<S>,
    weights: &[S],
    claim: S,
    t: &mut Transcript,
) -> Result<CircleBaseFoldProof<S>, BaseFoldError> {
    let params = &state.params;
    if weights.len() != state.coeffs.len() {
        return Err(BaseFoldError::Shape);
    }
    t.absorb(b"cbf/params", &params.descriptor());
    t.absorb(b"cbf/root", &state.tree.root());
    S::absorb_slice(t, b"cbf/claim", &[claim]);

    let mut cur_claim = claim;
    let mut fold_sumcheck = Vec::with_capacity(params.fold0);

    // Round 0 operates directly on base-field `state.coeffs: &[Fp256]` via lazy `WideAcc`.
    let (mut cur_c, mut cur_w) = {
        let mut a0 = S::wide_zero();
        let mut a1 = S::wide_zero();
        let mut a2 = S::wide_zero();
        for (c_pair, w_pair) in state.coeffs.chunks_exact(2).zip(weights.chunks_exact(2)) {
            let (c0, c1) = (c_pair[0], c_pair[1]);
            let (w0, w1) = (w_pair[0], w_pair[1]);
            S::wide_add_prod_base(&mut a0, w0, c0);
            S::wide_add_prod_base(&mut a1, w1, c1);
            let c2 = PrimeField::double(c1) - c0;
            let w2 = w1.double() - w0;
            S::wide_add_prod_base(&mut a2, w2, c2);
        }
        let p0 = S::wide_reduce(a0);
        let p1 = S::wide_reduce(a1);
        let p2 = S::wide_reduce(a2);
        if p0 + p1 != cur_claim {
            return Err(BaseFoldError::Sumcheck);
        }
        S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
        let r0 = S::sample_transcript(t);
        fold_sumcheck.push([p0, p2]);
        cur_claim = eval_deg2(p0, p1, p2, r0);

        let half = state.coeffs.len() / 2;
        let mut next_c = Vec::with_capacity(half);
        let mut next_w = Vec::with_capacity(half);
        for i in 0..half {
            let c0 = state.coeffs[2 * i];
            let c1 = state.coeffs[2 * i + 1];
            next_c.push(S::from_base(c0) + r0.mul_base(c1 - c0));
            let w0 = weights[2 * i];
            let w1 = weights[2 * i + 1];
            next_w.push(w0 + r0 * (w1 - w0));
        }
        (next_c, next_w)
    };

    // Rounds 1..fold0 fold in place with lazy `WideAcc`.
    for _ in 1..params.fold0 {
        let mut a0 = S::wide_zero();
        let mut a1 = S::wide_zero();
        let mut a2 = S::wide_zero();
        for (c_pair, w_pair) in cur_c.chunks_exact(2).zip(cur_w.chunks_exact(2)) {
            let (c0, c1) = (c_pair[0], c_pair[1]);
            let (w0, w1) = (w_pair[0], w_pair[1]);
            S::wide_add_prod(&mut a0, c0, w0);
            S::wide_add_prod(&mut a1, c1, w1);
            let c2 = c1.double() - c0;
            let w2 = w1.double() - w0;
            S::wide_add_prod(&mut a2, c2, w2);
        }
        let p0 = S::wide_reduce(a0);
        let p1 = S::wide_reduce(a1);
        let p2 = S::wide_reduce(a2);
        if p0 + p1 != cur_claim {
            return Err(BaseFoldError::Sumcheck);
        }
        S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
        let r = S::sample_transcript(t);
        fold_sumcheck.push([p0, p2]);
        cur_claim = eval_deg2(p0, p1, p2, r);
        fold_scalar_in_place(&mut cur_c, r);
        fold_scalar_in_place(&mut cur_w, r);
    }

    // Mask claim `s_R = <R, W_folded>`.
    let mut mc_acc = S::wide_zero();
    for (&r_val, &w_val) in state.mask_r.iter().zip(cur_w.iter()) {
        S::wide_add_prod(&mut mc_acc, r_val, w_val);
    }
    let mask_claim = S::wide_reduce(mc_acc);
    S::absorb_slice(t, b"cbf/mask_claim", &[mask_claim]);
    let beta = S::sample_transcript(t);

    // Clear masked folded polynomial `g = Fold_r(f_0) + beta * R` (reuses `cur_c` directly!).
    for (fc, &rm) in cur_c.iter_mut().zip(state.mask_r.iter()) {
        *fc += beta * rm;
    }
    let final_g = cur_c;
    S::absorb_slice(t, b"cbf/final_g", &final_g);

    // PoW grinding before sampling query indices.
    let pow_seed = squeeze_pow_seed(t);
    let pow_nonce = grind_pow(&pow_seed, params.grind_bits);
    t.absorb(b"cbf/pow_nonce", &pow_nonce.to_le_bytes());

    let indices = sample_query_indices(t, params.num_leaves(), params.queries);
    let fiber_len = params.fiber_len();
    let s_bytes = params.salt_bytes;

    let mut opened_fibers = Vec::with_capacity(indices.len() * fiber_len);
    let mut opened_r = Vec::with_capacity(indices.len());
    let mut opened_salts = Vec::with_capacity(indices.len() * s_bytes);
    for &idx in &indices {
        opened_fibers.extend_from_slice(&state.code0[idx * fiber_len..(idx + 1) * fiber_len]);
        opened_r.push(state.code_r[idx]);
        opened_salts.extend_from_slice(&state.salts[idx * s_bytes..(idx + 1) * s_bytes]);
    }
    let merkle_siblings = state.tree.open_octopus(&indices);

    Ok(CircleBaseFoldProof {
        fold_sumcheck,
        mask_claim,
        final_g,
        pow_nonce,
        opened_fibers,
        opened_r,
        opened_salts,
        merkle_siblings,
    })
}

/// Verify a 1-Round Interleaved Hiding Circle-BaseFold opening proof.
pub fn verify<S: Scalar>(
    params: &CircleBaseFoldParams,
    commitment: &CircleCommitment,
    weights: &[S],
    claim: S,
    proof: &CircleBaseFoldProof<S>,
    t: &mut Transcript,
) -> Result<(), BaseFoldError> {
    params.validate()?;
    let deg = 1usize << params.log_deg;
    if commitment.root.len() != params.digest_bytes
        || weights.len() != deg
        || proof.fold_sumcheck.len() != params.fold0
        || proof.final_g.len() != params.folded_deg()
        || proof.opened_fibers.len() != params.queries * params.fiber_len()
        || proof.opened_r.len() != params.queries
        || proof.opened_salts.len() != params.queries * params.salt_bytes
    {
        return Err(BaseFoldError::Shape);
    }

    t.absorb(b"cbf/params", &params.descriptor());
    t.absorb(b"cbf/root", &commitment.root);
    S::absorb_slice(t, b"cbf/claim", &[claim]);

    let mut cur_claim = claim;
    let mut challenges = Vec::with_capacity(params.fold0);
    for &[p0, p2] in &proof.fold_sumcheck {
        let p1 = cur_claim - p0;
        S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
        let r = S::sample_transcript(t);
        challenges.push(r);
        cur_claim = eval_deg2(p0, p1, p2, r);
    }

    S::absorb_slice(t, b"cbf/mask_claim", &[proof.mask_claim]);
    let beta = S::sample_transcript(t);
    S::absorb_slice(t, b"cbf/final_g", &proof.final_g);

    // Fold weights sequentially in-place and check `<final_g, W_folded> == cur_claim + beta * mask_claim`.
    let r0 = challenges[0];
    let mut w_folded = Vec::with_capacity(weights.len() / 2);
    for pair in weights.chunks_exact(2) {
        w_folded.push(pair[0] + r0 * (pair[1] - pair[0]));
    }
    for &r in &challenges[1..] {
        fold_scalar_in_place(&mut w_folded, r);
    }
    let mut lhs_acc = S::wide_zero();
    for (&gv, &wv) in proof.final_g.iter().zip(w_folded.iter()) {
        S::wide_add_prod(&mut lhs_acc, gv, wv);
    }
    let lhs = S::wide_reduce(lhs_acc);
    if lhs != cur_claim + beta * proof.mask_claim {
        return Err(BaseFoldError::ClaimCheck);
    }

    // Verify PoW nonce.
    let pow_seed = squeeze_pow_seed(t);
    if !pow_ok(&pow_seed, proof.pow_nonce, params.grind_bits) {
        return Err(BaseFoldError::ProofOfWork);
    }
    t.absorb(b"cbf/pow_nonce", &proof.pow_nonce.to_le_bytes());

    let indices = sample_query_indices(t, params.num_leaves(), params.queries);
    let fiber_len = params.fiber_len();
    let s_bytes = params.salt_bytes;
    let d = params.digest_bytes;

    // Hash all opened interleaved leaves in 8-way SIMD lockstep batches.
    let leaf_len = leaf_message_len::<S>(fiber_len, s_bytes);
    let mut leaf_digests_flat = vec![0u8; indices.len() * d];
    let mut leaf_msgs = vec![0u8; HASH_LANES * leaf_len];
    hash_many_seq(d, leaf_len, &mut leaf_digests_flat, &mut leaf_msgs, |k, buf| {
        let fib = &proof.opened_fibers[k * fiber_len..(k + 1) * fiber_len];
        let salt = &proof.opened_salts[k * s_bytes..(k + 1) * s_bytes];
        write_leaf_message(fib, proof.opened_r[k], salt, buf);
    });
    if !VarMerkleTree::verify_octopus(
        d,
        params.num_leaves(),
        &indices,
        &leaf_digests_flat,
        &proof.merkle_siblings,
        &commitment.root,
    ) {
        return Err(BaseFoldError::Merkle);
    }

    // Verify `Fold_r(fiber) + beta * R[idx] == g(idx)` at every queried fiber using pruned DIF FFT.
    let domain = <S::Base as PrimeField>::domain(params.log_domain());
    let g_evals = domain.eval_folded_batch(&proof.final_g, params.fold0, &indices);
    for (k, &idx) in indices.iter().enumerate() {
        let fib = &proof.opened_fibers[k * fiber_len..(k + 1) * fiber_len];
        let folded = domain.fold_fiber(idx, fib, &challenges);
        if folded + beta * proof.opened_r[k] != g_evals[k] {
            return Err(BaseFoldError::FoldConsistency);
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp256::{Fp256, Fp256Ext2};

    #[test]
    fn lockstep_hashing_matches_scalar_turboshake() {
        for (d, msg_len, count) in [(32, 65, 13), (50, 101, 8), (32, RATE, 9), (50, 2 * RATE, 3), (32, 305, 17), (50, 609, 5), (32, 1, 1)] {
            let msg = |i: usize, buf: &mut [u8]| {
                for (k, b) in buf.iter_mut().enumerate() {
                    *b = (i * 131 + k * 7 + msg_len) as u8;
                }
            };
            let mut out = vec![0u8; count * d];
            hash_many(d, msg_len, &mut out, msg);
            for i in 0..count {
                let mut buf = vec![0u8; msg_len];
                msg(i, &mut buf);
                assert_eq!(out[i * d..(i + 1) * d], hash_bytes(d, &buf)[..], "d {d}, len {msg_len}, msg {i}");
            }
        }
    }

    #[test]
    fn grind_pow_returns_the_sequential_minimum_nonce() {
        for seed_byte in [0x01u8, 0x5a, 0xc3] {
            let seed = [u64::from_le_bytes([seed_byte; 8]); 4];
            let bits = 16;
            let want = (0u64..).find(|&n| pow_ok(&seed, n, bits)).unwrap();
            assert_eq!(grind_pow(&seed, bits), want, "seed byte {seed_byte:#x}");
        }
    }

    fn run_roundtrip<S: Scalar<Base = Fp256>>(profile: CircleP256Profile) -> usize {
        let mut params = CircleBaseFoldParams::for_profile(profile, 12);
        params.grind_bits = 10; // fast unit-test grinding (real grind tested in bench)
        let mut rng = XofRng::from_seed([0x21; 32]);
        let coeffs: Vec<Fp256> = (0..(1 << params.log_deg)).map(|_| Fp256::sample_rng(&mut rng)).collect();
        let weights: Vec<S> = (0..(1 << params.log_deg)).map(|_| S::sample_rng(&mut rng)).collect();
        let mut claim = S::ZERO;
        for (&c, &w) in coeffs.iter().zip(weights.iter()) {
            claim += w.mul_base(c);
        }

        let (com, state) = commit::<S>(&params, coeffs, &mut rng).unwrap();
        let mut tp = Transcript::new(b"test-cbf");
        let proof = open(&state, &weights, claim, &mut tp).unwrap();

        let bytes = proof.to_bytes(&params);
        let decoded = CircleBaseFoldProof::<S>::from_bytes(&bytes, &params).expect("wire roundtrip");
        assert_eq!(decoded, proof);

        let mut tv = Transcript::new(b"test-cbf");
        verify(&params, &com, &weights, claim, &decoded, &mut tv).unwrap();

        // Negative: wrong claim rejected.
        let mut tv_bad = Transcript::new(b"test-cbf");
        assert_eq!(
            verify(&params, &com, &weights, claim + S::ONE, &decoded, &mut tv_bad),
            Err(BaseFoldError::ClaimCheck)
        );

        // Negative: tampered fiber rejected by Merkle check.
        let mut tampered = decoded.clone();
        tampered.opened_fibers[0] += Fp256::ONE;
        let mut tv_bad = Transcript::new(b"test-cbf");
        assert_eq!(
            verify(&params, &com, &weights, claim, &tampered, &mut tv_bad),
            Err(BaseFoldError::Merkle)
        );

        // Negative: tampered PoW nonce rejected.
        let mut bad_pow = decoded.clone();
        bad_pow.pow_nonce ^= 1;
        let mut tv_bad = Transcript::new(b"test-cbf");
        assert!(matches!(
            verify(&params, &com, &weights, claim, &bad_pow, &mut tv_bad),
            Err(BaseFoldError::ProofOfWork | BaseFoldError::Merkle)
        ));

        // Negative: invalid salt_bytes rejected by validate & from_bytes.
        let mut bad_params = params;
        bad_params.salt_bytes = 0;
        assert_eq!(bad_params.validate(), Err(BaseFoldError::Params));
        assert!(CircleBaseFoldProof::<S>::from_bytes(&bytes, &bad_params).is_none());

        bytes.len() + com.root.len()
    }

    #[test]
    fn circle_basefold_everyday80_and_standard128_roundtrip_and_rejections() {
        let e80_bytes = run_roundtrip::<Fp256>(CircleP256Profile::Everyday80);
        let s128_bytes = run_roundtrip::<Fp256Ext2>(CircleP256Profile::Standard128);
        assert!(e80_bytes < 60_000, "Everyday80 BaseFold opening was {e80_bytes} B");
        assert!(s128_bytes < 105_000, "Standard128 BaseFold opening was {s128_bytes} B");
    }
}

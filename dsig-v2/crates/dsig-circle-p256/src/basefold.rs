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
//!     Johnson bound (`m = 12`, `rho = 1/32`, `grind = 22`, `q = 100`, MCA `<= 2^-447`).
//! * **Unconditional statistical hiding:** The lowest `PAD_SLOTS = 1024` coefficients of `f_0`
//!   live in the Riemann–Roch MDS subspace `L_1024(C)` (isomorphic to RS by HLP24 Thm 2), masking
//!   all `<= 800` opened base symbols plus the `fold0` sumcheck rounds; the independent degree-
//!   `2^(log_deg - fold0)` polynomial `R` masks the revealed folded polynomial `g = Fold_r(f_0) + beta * R`.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};

use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, RATE, State, keccak_p12_batch, turboshake256};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::Transcript;

use crate::circle::{CircleDomain, cached_domain, fold_coeffs_base, fold_scalar_step};
use crate::fp256::{CircleScalar, Fp256};

/// Number of low-degree uniform `Fp256` pad slots reserved in `f_0[0..PAD_SLOTS]` for
/// unconditional MDS zero-knowledge (`832 = 2 * 416` is an exact Riemann–Roch dimension `L_832(C)`
/// exceeding `8 * 100 + 16 = 816` opened symbols + sumcheck views).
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
    /// `Everyday80`, `log_deg = 13, r64, f4` for `Standard128`) proofs.
    pub const fn for_profile(profile: CircleP256Profile, log_deg: usize) -> Self {
        match profile {
            CircleP256Profile::Everyday80 => Self {
                profile,
                log_deg,
                log_inv_rate: 5, // rho = 1/32
                fold0: 3,        // 8-point base fibers
                queries: 73,     // 73 * 2.4126 + 20 = 196.1 RBR bits (>= 103b QROM@2^40, >= 128b classical)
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
                        log_inv_rate: 6, // rho = 1/64
                        fold0: 4,        // 16-point fibers, 512 final_g coeffs
                        queries: 83,     // 83 * 2.941 + 22 = 266.1 RBR bits (>= 128.1b QROM@2^64)
                        grind_bits: 22,
                        digest_bytes: 50,
                        salt_bytes: 32,
                        list_m: 12,      // [BCIKS20] Thm 1.5 MCA <= 2^-441
                    }
                } else {
                    Self {
                        profile,
                        log_deg,
                        log_inv_rate: 5, // rho = 1/32
                        fold0: 3,        // 8-point base fibers
                        queries: 100,    // 100 * 2.441 + 22 = 266.1 RBR bits (>= 128.1b QROM@2^64)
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
            || !(3..=6).contains(&self.log_inv_rate)
            || !(2..=4).contains(&self.fold0)
            || self.log_deg <= self.fold0
            || self.queries == 0
            || self.pad_slots() >= (1usize << self.log_deg)
            || !(self.digest_bytes == 32 || self.digest_bytes == 50)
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

#[inline]
fn hash_bytes(digest_bytes: usize, input: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; digest_bytes];
    turboshake256(input, DOMAIN_IDEAL_ORACLE, &mut out);
    out
}

fn hash_node(digest_bytes: usize, left: &[u8], right: &[u8]) -> Vec<u8> {
    let mut buf = Vec::with_capacity(1 + 2 * digest_bytes);
    buf.push(NODE_PREFIX);
    buf.extend_from_slice(left);
    buf.extend_from_slice(right);
    hash_bytes(digest_bytes, &buf)
}

/// Byte length of an interleaved leaf message `LEAF_PREFIX || fiber || R(idx) || salt`.
const fn leaf_message_len<S: CircleScalar>(fiber_len: usize, salt_bytes: usize) -> usize {
    1 + fiber_len * Fp256::BYTES + S::BYTES + salt_bytes
}

/// Write the interleaved leaf message `LEAF_PREFIX || fiber || R(idx) || salt` into `buf`
/// (exactly [`leaf_message_len`] bytes).
fn write_leaf_message<S: CircleScalar>(fiber: &[Fp256], r_val: S, salt: &[u8], buf: &mut [u8]) {
    let (prefix, rest) = buf.split_first_mut().expect("non-empty leaf message");
    *prefix = LEAF_PREFIX;
    let (fib_bytes, rest) = rest.split_at_mut(fiber.len() * Fp256::BYTES);
    for (dst, f) in fib_bytes.chunks_exact_mut(Fp256::BYTES).zip(fiber) {
        dst.copy_from_slice(&f.to_le_bytes());
    }
    let (r_bytes, salt_dst) = rest.split_at_mut(S::BYTES);
    let mut slots = [Fp256::ZERO; 2];
    r_val.write_base_slots(&mut slots[..S::BASE_SLOTS]);
    for (dst, f) in r_bytes.chunks_exact_mut(Fp256::BYTES).zip(&slots) {
        dst.copy_from_slice(&f.to_le_bytes());
    }
    salt_dst.copy_from_slice(salt);
}

fn hash_interleaved_leaf<S: CircleScalar>(
    digest_bytes: usize,
    fiber: &[Fp256],
    r_val: S,
    salt: &[u8],
) -> Vec<u8> {
    let mut buf = vec![0u8; leaf_message_len::<S>(fiber.len(), salt.len())];
    write_leaf_message(fiber, r_val, salt, &mut buf);
    hash_bytes(digest_bytes, &buf)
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
/// to [`hash_bytes`] on each message; every rate block costs one multi-way permutation.
fn hash_lockstep(d: usize, msg_len: usize, msgs: &[u8], out: &mut [u8]) {
    let count = msgs.len() / msg_len;
    debug_assert!(count <= HASH_LANES && out.len() == count * d && d <= RATE);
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
        for (i, b) in o.iter_mut().enumerate() {
            *b = (st[i / 8] >> (8 * (i % 8))) as u8;
        }
    }
}

/// Hash the `out.len() / d` equal-length messages written by `fill(i, buf)` into
/// `out[i * d..(i + 1) * d]`: [`HASH_LANES`] messages per SIMD batch, batches spread across the
/// shared pool. `fill` must overwrite all `msg_len` bytes of `buf`.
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

/// Complete binary Merkle tree storing digests packed flat (`nodes[idx * d .. (idx+1) * d]`,
/// 1-indexed heap layout with leaves at `n .. 2*n`).
#[derive(Clone)]
struct VarMerkleTree {
    digest_bytes: usize,
    num_leaves: usize,
    nodes: Vec<u8>,
}

impl VarMerkleTree {
    /// Build the tree over `num_leaves` leaves whose `leaf_len`-byte messages are written by
    /// `fill_leaf(i, buf)`; leaves and every internal level are hashed in SIMD lockstep batches.
    fn build(
        digest_bytes: usize,
        num_leaves: usize,
        leaf_len: usize,
        fill_leaf: impl Fn(usize, &mut [u8]) + Sync,
    ) -> Self {
        let (n, d) = (num_leaves, digest_bytes);
        assert!(n.is_power_of_two() && n >= 2);
        let mut nodes = vec![0u8; 2 * n * d];
        hash_many(d, leaf_len, &mut nodes[n * d..], fill_leaf);
        let mut level_size = n / 2;
        while level_size >= 1 {
            let (upper, lower) = nodes.split_at_mut(2 * level_size * d);
            let children = &lower[..2 * level_size * d];
            hash_many(d, 1 + 2 * d, &mut upper[level_size * d..], |j, buf| {
                buf[0] = NODE_PREFIX;
                buf[1..].copy_from_slice(&children[2 * j * d..(2 * j + 2) * d]);
            });
            level_size /= 2;
        }
        Self { digest_bytes, num_leaves: n, nodes }
    }

    fn root(&self) -> Vec<u8> {
        self.nodes[self.digest_bytes..2 * self.digest_bytes].to_vec()
    }

    /// Octopus-deduplicated multi-proof sibling digests for sorted unique leaf indices.
    fn open_octopus(&self, sorted_unique_indices: &[usize]) -> Vec<u8> {
        let d = self.digest_bytes;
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
                    out.extend_from_slice(&self.nodes[sib * d..(sib + 1) * d]);
                    next.push(node >> 1);
                    k += 1;
                }
            }
            cur = next;
        }
        out
    }

    /// Reconstruct Merkle root from sorted unique leaf indices, leaf digests, and Octopus siblings.
    fn verify_octopus(
        digest_bytes: usize,
        num_leaves: usize,
        sorted_unique_indices: &[usize],
        leaf_digests: &[Vec<u8>],
        siblings_flat: &[u8],
        expected_root: &[u8],
    ) -> bool {
        if sorted_unique_indices.is_empty()
            || sorted_unique_indices.len() != leaf_digests.len()
            || expected_root.len() != digest_bytes
            || !siblings_flat.len().is_multiple_of(digest_bytes)
        {
            return false;
        }
        let depth = num_leaves.trailing_zeros() as usize;
        let mut cur: Vec<(usize, Vec<u8>)> = sorted_unique_indices
            .iter()
            .zip(leaf_digests.iter())
            .map(|(&i, dig)| (num_leaves + i, dig.clone()))
            .collect();
        let mut sib_pos = 0usize;
        for _ in 0..depth {
            let mut next = Vec::with_capacity(cur.len());
            let mut k = 0;
            while k < cur.len() {
                let (node, ref h) = cur[k];
                let sib = node ^ 1;
                let (l, r) = if k + 1 < cur.len() && cur[k + 1].0 == sib {
                    let h_sib = &cur[k + 1].1;
                    k += 2;
                    if node < sib { (h.as_slice(), h_sib.as_slice()) } else { (h_sib.as_slice(), h.as_slice()) }
                } else {
                    if sib_pos + digest_bytes > siblings_flat.len() {
                        return false;
                    }
                    let h_sib = &siblings_flat[sib_pos..sib_pos + digest_bytes];
                    sib_pos += digest_bytes;
                    k += 1;
                    if node < sib { (h.as_slice(), h_sib) } else { (h_sib, h.as_slice()) }
                };
                next.push((node >> 1, hash_node(digest_bytes, l, r)));
            }
            cur = next;
        }
        sib_pos == siblings_flat.len() && cur.len() == 1 && cur[0].0 == 1 && cur[0].1 == expected_root
    }
}

// ------------------------------------------------------------------------------------------------
// PoW grinding (parallel multi-core TurboSHAKE256)
// ------------------------------------------------------------------------------------------------

fn pow_state(challenge_seed: &[u8; 32], nonce: u64) -> State {
    // 40-byte input = 4 seed lanes + 1 nonce lane + domain byte at byte 40 (lane 5) + 0x80 at byte 135 (lane 16).
    let mut s = [0u64; 25];
    s[0] = u64::from_le_bytes(challenge_seed[0..8].try_into().unwrap());
    s[1] = u64::from_le_bytes(challenge_seed[8..16].try_into().unwrap());
    s[2] = u64::from_le_bytes(challenge_seed[16..24].try_into().unwrap());
    s[3] = u64::from_le_bytes(challenge_seed[24..32].try_into().unwrap());
    s[4] = nonce;
    s[5] = DOMAIN_IDEAL_ORACLE as u64;
    s[16] = 0x8000_0000_0000_0000;
    s
}

fn pow_digest_ok(challenge_seed: &[u8; 32], nonce: u64, grind_bits: u32) -> bool {
    if grind_bits == 0 {
        return true;
    }
    let mut s = [pow_state(challenge_seed, nonce)];
    keccak_p12_batch(&mut s);
    s[0][0].trailing_zeros() >= grind_bits
}

/// Smallest nonce whose PoW digest has `>= grind_bits` trailing zero bits.
///
/// Workers claim fixed-size nonce chunks in increasing order on the shared pool and stop once
/// every unclaimed chunk lies above the best hit, so the result is the sequential minimum at every
/// thread count and the proof bytes do not depend on scheduling.
fn grind_pow(challenge_seed: &[u8; 32], grind_bits: u32) -> u64 {
    const CHUNK: u64 = 1 << 14;
    if grind_bits == 0 {
        return 0;
    }
    let base = pow_state(challenge_seed, 0);
    let scan_chunk = |start: u64| -> Option<u64> {
        let mut batch = [base; 8];
        for n in (start..start + CHUNK).step_by(batch.len()) {
            for (k, st) in batch.iter_mut().enumerate() {
                *st = base;
                st[4] = n + k as u64;
            }
            keccak_p12_batch(&mut batch);
            if let Some(k) = batch.iter().position(|st| st[0].trailing_zeros() >= grind_bits) {
                return Some(n + k as u64);
            }
        }
        None
    };

    let threads = par::threads();
    if threads <= 1 || grind_bits <= 14 {
        return (0u64..).step_by(CHUNK as usize).find_map(scan_chunk).expect("nonce space exhausted");
    }
    let best = AtomicU64::new(u64::MAX);
    let next_chunk = AtomicU64::new(0);
    par::for_each_worker(threads, |_| {
        loop {
            let start = next_chunk.fetch_add(CHUNK, Ordering::Relaxed);
            if start >= best.load(Ordering::Acquire) {
                return;
            }
            if let Some(hit) = scan_chunk(start) {
                best.fetch_min(hit, Ordering::AcqRel);
                return;
            }
        }
    });
    best.into_inner()
}

fn squeeze_pow_seed(t: &mut Transcript) -> [u8; 32] {
    let mut seed = [0u8; 32];
    for chunk in seed.chunks_exact_mut(8) {
        chunk.copy_from_slice(&t.next_u64().to_le_bytes());
    }
    seed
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

pub struct CircleProverState<S: CircleScalar> {
    pub params: CircleBaseFoldParams,
    pub domain: &'static CircleDomain,
    pub coeffs: Vec<Fp256>,
    pub code0: Vec<Fp256>,
    pub mask_r: Vec<S>,
    pub code_r: Vec<S>,
    salts: Vec<u8>,
    tree: VarMerkleTree,
}

impl<S: CircleScalar> CircleProverState<S> {
    pub fn commitment(&self) -> CircleCommitment {
        CircleCommitment { root: self.tree.root() }
    }
}

/// 1-Round Interleaved Hiding Circle-BaseFold opening proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircleBaseFoldProof<S: CircleScalar> {
    /// `fold0` degree-2 sumcheck round polynomials `(p(0), p(2))` (`p(1) = claim - p(0)`).
    pub fold_sumcheck: Vec<[S; 2]>,
    /// Claimed inner product `<R, W_folded>`.
    pub mask_claim: S,
    /// Clear coefficients of the masked folded polynomial `g = Fold_r(f_0) + beta * R`.
    pub final_g: Vec<S>,
    /// PoW grinding nonce.
    pub pow_nonce: u64,
    /// Opened base-field fibers (`queries * 2^fold0` `Fp256` elements).
    pub opened_fibers: Vec<Fp256>,
    /// Opened folded mask symbols `R[idx]` (`queries` elements of `S`).
    pub opened_r: Vec<S>,
    /// Opened per-leaf salts (`queries * salt_bytes` bytes).
    pub opened_salts: Vec<u8>,
    /// Octopus-deduplicated Merkle sibling digests (packed flat).
    pub merkle_siblings: Vec<u8>,
}

impl<S: CircleScalar> CircleBaseFoldProof<S> {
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
            out.extend_from_slice(&f.to_le_bytes());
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
        if rest.len() < fib_count * 32 {
            return None;
        }
        let mut opened_fibers = Vec::with_capacity(fib_count);
        for _ in 0..fib_count {
            let arr: [u8; 32] = rest[..32].try_into().ok()?;
            opened_fibers.push(Fp256::from_le_bytes(&arr)?);
            rest = &rest[32..];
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
            + self.opened_fibers.len() * 32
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
pub fn commit<S: CircleScalar>(
    params: &CircleBaseFoldParams,
    coeffs: Vec<Fp256>,
    rng: &mut XofRng,
) -> Result<(CircleCommitment, CircleProverState<S>), BaseFoldError> {
    params.validate()?;
    let deg = 1usize << params.log_deg;
    if coeffs.len() != deg {
        return Err(BaseFoldError::Shape);
    }
    let domain = cached_domain(params.log_domain());
    let code0 = domain.fft_base(&coeffs);

    let r_deg = params.folded_deg();
    let mask_r: Vec<S> = (0..r_deg).map(|_| S::sample_rng(rng)).collect();
    let code_r = domain.fft_folded_scalar(&mask_r, params.fold0);

    let num_leaves = params.num_leaves();
    debug_assert_eq!(code_r.len(), num_leaves);
    let mut salts = vec![0u8; num_leaves * params.salt_bytes];
    for chunk in salts.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    // Handle any tail if salt_bytes wasn't a multiple of 8 (16 and 32 are multiples of 8).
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
fn eval_deg2<S: CircleScalar>(p0: S, p1: S, p2: S, r: S) -> S {
    let one = S::ONE;
    let two = one + one;
    let inv2 = S::from_base(Fp256::INV2);
    let l0 = (one - r) * (two - r) * inv2;
    let l1 = r * (two - r);
    let l2 = r * (r - one) * inv2;
    p0 * l0 + p1 * l1 + p2 * l2
}

/// Open a single linear query `<coeffs, weights> = claim` against a committed Circle-BaseFold
/// state (1 round: `fold0` lockstep sumcheck + folding steps, clear masked folded poly `g`,
/// PoW grinding, and Octopus Merkle fiber openings).
pub fn open<S: CircleScalar>(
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

    let mut cur_c: Vec<S> = state.coeffs.iter().copied().map(S::from_base).collect();
    let mut cur_w: Vec<S> = weights.to_vec();
    let mut cur_claim = claim;
    let mut fold_sumcheck = Vec::with_capacity(params.fold0);
    let mut challenges = Vec::with_capacity(params.fold0);

    for _ in 0..params.fold0 {
        let mut p0 = S::ZERO;
        let mut p1 = S::ZERO;
        let mut p2 = S::ZERO;
        for (c_pair, w_pair) in cur_c.chunks_exact(2).zip(cur_w.chunks_exact(2)) {
            let (c0, c1) = (c_pair[0], c_pair[1]);
            let (w0, w1) = (w_pair[0], w_pair[1]);
            p0 += c0 * w0;
            p1 += c1 * w1;
            let c2 = c1 + c1 - c0;
            let w2 = w1 + w1 - w0;
            p2 += c2 * w2;
        }
        if p0 + p1 != cur_claim {
            return Err(BaseFoldError::Sumcheck);
        }
        S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
        let r = S::sample_transcript(t);
        fold_sumcheck.push([p0, p2]);
        challenges.push(r);
        cur_claim = eval_deg2(p0, p1, p2, r);
        cur_c = fold_scalar_step(&cur_c, r);
        cur_w = fold_scalar_step(&cur_w, r);
    }

    // Mask claim `s_R = <R, W_folded>`.
    let mut mask_claim = S::ZERO;
    for (&r_val, &w_val) in state.mask_r.iter().zip(cur_w.iter()) {
        mask_claim += r_val * w_val;
    }
    S::absorb_slice(t, b"cbf/mask_claim", &[mask_claim]);
    let beta = S::sample_transcript(t);

    // Clear masked folded polynomial `g = Fold_r(f_0) + beta * R`.
    let folded_c = fold_coeffs_base(&state.coeffs, &challenges);
    debug_assert_eq!(folded_c, cur_c);
    let final_g: Vec<S> = folded_c
        .iter()
        .zip(state.mask_r.iter())
        .map(|(&fc, &rm)| fc + beta * rm)
        .collect();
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
pub fn verify<S: CircleScalar>(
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

    // Fold weights by `challenges` and check `<final_g, W_folded> == cur_claim + beta * mask_claim`.
    let mut w_folded = weights.to_vec();
    for &r in &challenges {
        w_folded = fold_scalar_step(&w_folded, r);
    }
    let mut lhs = S::ZERO;
    for (&gv, &wv) in proof.final_g.iter().zip(w_folded.iter()) {
        lhs += gv * wv;
    }
    if lhs != cur_claim + beta * proof.mask_claim {
        return Err(BaseFoldError::ClaimCheck);
    }

    // Verify PoW nonce.
    let pow_seed = squeeze_pow_seed(t);
    if !pow_digest_ok(&pow_seed, proof.pow_nonce, params.grind_bits) {
        return Err(BaseFoldError::ProofOfWork);
    }
    t.absorb(b"cbf/pow_nonce", &proof.pow_nonce.to_le_bytes());

    let indices = sample_query_indices(t, params.num_leaves(), params.queries);
    let fiber_len = params.fiber_len();
    let s_bytes = params.salt_bytes;

    // Verify Octopus Merkle proof on the interleaved leaves.
    let leaf_digests: Vec<Vec<u8>> = (0..indices.len())
        .map(|k| {
            let fib = &proof.opened_fibers[k * fiber_len..(k + 1) * fiber_len];
            let salt = &proof.opened_salts[k * s_bytes..(k + 1) * s_bytes];
            hash_interleaved_leaf(params.digest_bytes, fib, proof.opened_r[k], salt)
        })
        .collect();
    if !VarMerkleTree::verify_octopus(
        params.digest_bytes,
        params.num_leaves(),
        &indices,
        &leaf_digests,
        &proof.merkle_siblings,
        &commitment.root,
    ) {
        return Err(BaseFoldError::Merkle);
    }

    // Verify `Fold_r(fiber) + beta * R[idx] == g(idx)` at every queried fiber, evaluating `g` on
    // the folded domain `D^{(fold0)}` only at the queried points.
    let domain = cached_domain(params.log_domain());
    for (k, &idx) in indices.iter().enumerate() {
        let fib = &proof.opened_fibers[k * fiber_len..(k + 1) * fiber_len];
        let folded = domain.fold_fiber(idx, fib, &challenges);
        if folded + beta * proof.opened_r[k] != domain.eval_folded_at(&proof.final_g, params.fold0, idx) {
            return Err(BaseFoldError::FoldConsistency);
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp256::Fp256Ext2;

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
            let seed = [seed_byte; 32];
            let bits = 16;
            let want = (0u64..).find(|&n| pow_digest_ok(&seed, n, bits)).unwrap();
            assert_eq!(grind_pow(&seed, bits), want, "seed byte {seed_byte:#x}");
        }
    }

    fn run_roundtrip<S: CircleScalar>(profile: CircleP256Profile) -> usize {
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

        bytes.len() + com.root.len()
    }

    #[test]
    fn circle_basefold_everyday80_and_standard128_roundtrip_and_rejections() {
        let e80_bytes = run_roundtrip::<Fp256>(CircleP256Profile::Everyday80);
        let s128_bytes = run_roundtrip::<Fp256Ext2>(CircleP256Profile::Standard128);
        // Verify concrete wire sizes are right on target (~55 KiB Everyday80, ~100 KiB Standard128 before GKR)!
        assert!(e80_bytes < 60_000, "Everyday80 BaseFold opening was {e80_bytes} B");
        assert!(s128_bytes < 105_000, "Standard128 BaseFold opening was {s128_bytes} B");
    }
}
